import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s36954 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 936830093601931284) (lf 57349)) (node (lf 1368103) (lf 14228414548) (lf 990900776921169990) (lf 1368103)) (node (lf 1053955576127045770) (lf 7822203208151649861676) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16443547845) (lf 945846088077295652) (lf 16443547845) (lf 16443547845))) (node (node (lf 10403029131) (lf 3359035) (lf 8117477209723059650596) (lf 10403029131)) (node (lf 26941055082509) (lf 1008926176385433690) (lf 26941055082509) (lf 26941055082509)) (node (lf 50033618231379) (lf 819750794525327406) (lf 50033618231379) (lf 50033618231379)) (node (lf 110016824881924623630630956) (lf 936852082962071612) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 117108525670547) (lf 3309923) (lf 8560235099588448108586) (lf 117108525670547)) (node (lf 101717107859607) (lf 963853888912949272) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101255893) (lf 138555109113976) (lf 15101255893) (lf 15101255893)) (node (lf 139104933028053) (lf 1099005867393450088) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 85835946946058649289785356) (lf 10940022812) (lf 7453367412465659838520) (lf 85835946946058649289785356)) (node (lf 1540280) (lf 8855419025868775440412) (lf 1540280) (lf 1540280)) (node (lf 139103053717661) (lf 9298276037806919712880) (lf 139103053717661) (lf 139103053717661)) (node (lf 68727329235005) (lf 8117477196528920117260) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1597579) (lf 3473693) (lf 8560036937906308562980) (lf 1597579)) (node (lf 31338833174565) (lf 16643981379) (lf 1044946171472969802) (lf 31338833174565)) (node (lf 7315628113) (lf 819749695013699628) (lf 7315628113) (lf 7315628113)) (node (lf 16577781927) (lf 945847187588923430) (lf 16577781927) (lf 16577781927))) (node (node (lf 11610988677) (lf 3293511) (lf 765703203366191142) (lf 11610988677)) (node (lf 103365704237220) (lf 9297861658262689251352) (lf 103365704237220) (lf 103365704237220)) (node (lf 8929206034056162730178) (lf 102266795671606) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 62129856946281) (lf 122608700719172) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5838921751) (lf 3309941) (lf 936856480001851440) (lf 5838921751)) (node (lf 12416639145) (lf 8855446045267516456984) (lf 12416639145) (lf 12416639145)) (node (lf 1794139) (lf 963886874261880904) (lf 1794139) (lf 1794139)) (node (lf 16712130775) (lf 6936714439023520940044) (lf 16712130775) (lf 16712130775))) (node (node (lf 846763051944411276) (lf 11274838056) (lf 990893080339775544) (lf 846763051944411276)) (node (lf 6778691653) (lf 95668786282536) (lf 6778691653) (lf 6778691653)) (node (lf 1843297) (lf 882782499154460684) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345000124) (lf 9003056020057410568204) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11074117765) (lf 3227943) (lf 936838887815643172) (lf 11074117765)) (node (lf 15637749927) (lf 963877535123947578) (lf 1044956067077619804) (lf 15637749927)) (node (lf 114912858300615) (lf 8265069181109560524844) (lf 114912858300615) (lf 114912858300615)) (node (lf 108807456308923179341512744) (lf 122608700391472) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14026924173) (lf 3457359) (lf 8560181054193896308774) (lf 14026924173)) (node (lf 130853629149350) (lf 7895981166252251250712) (lf 130853629149350) (lf 130853629149350)) (node (lf 14832804051) (lf 136351925076026) (lf 14832804051) (lf 14832804051)) (node (lf 140753663541480) (lf 945866978798223434) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10268893333) (lf 3506557) (lf 990906273405468720) (lf 10268893333)) (node (lf 94905178124557991190806554) (lf 94568469331996) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9224371956933029675162) (lf 8043744299713359953998) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712130805) (lf 8560054939110678544396) (lf 16712130805) (lf 16712130805))) (node (node (lf 86441664369572614215221262) (lf 107213927022636) (lf 1044938474891575356) (lf 86441664369572614215221262)) (node (lf 56630687883271) (lf 8855274917277769089064) (lf 56630687883271) (lf 56630687883271)) (node (lf 942187) (lf 1099000914021089292) (lf 942187) (lf 942187)) (node (lf 2056439) (lf 828743699055116308) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13355835527) (lf 3211569) (lf 7453331372673524531236) (lf 13355835527)) (node (lf 6862972516324592599178) (lf 963883583041880142) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6510223439) (lf 8855446056262632734764) (lf 6510223439) (lf 6510223439)) (node (lf 7315742763) (lf 1004417078058942514) (lf 7315742763) (lf 7315742763))) (node (node (lf 14161207443) (lf 3539287) (lf 93465736511530) (lf 14161207443)) (node (lf 11289920813158002606098) (lf 119856968712216) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 121510330671253) (lf 131955623329876) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880243) (lf 1099000918584492112) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537361547) (lf 13087473688) (lf 7305793456577180106802) (lf 10537361547)) (node (lf 68723570860061) (lf 131951865233436) (lf 68723570860061) (lf 68723570860061)) (node (lf 8389402717) (lf 8855446078252865290324) (lf 8389402717) (lf 8389402717)) (node (lf 8389615675) (lf 7305739392490930634764) (lf 8389615675) (lf 8389615675))) (node (node (lf 1368227) (lf 927848737299611694) (lf 9002956971651933814852) (lf 1368227)) (node (lf 12101532530700077023300) (lf 8855401018067335692328) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1597603) (lf 1004423673115541524) (lf 1597603) (lf 1597603)) (node (lf 17249050849) (lf 9002839851673342902292) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277077) (lf 9002956945263654748180) (lf 77978150488493595035746308)) (node (lf 88859811120685952419553314) (lf 14630469667) (lf 1098987168515063878) (lf 88859811120685952419553314)) (node (lf 6241787979) (lf 9297942734051098345516) (lf 6241787979) (lf 6241787979)) (node (lf 1892455) (lf 1044925280483532836) (lf 1892455) (lf 1892455))) (node (node (lf 13624270987) (lf 3522875) (lf 8560226089090658467876) (lf 13624270987)) (node (lf 59926672416781) (lf 1080987063388209187) (lf 59926672416781) (lf 59926672416781)) (node (lf 50033618214931) (lf 954858784151896110) (lf 50033618214931) (lf 50033618214931)) (node (lf 7449731119) (lf 1004411581708681284) (lf 7449731119) (lf 7449731119))) (node (node (lf 117108525670533) (lf 3260777) (lf 882803388063301680) (lf 117108525670533)) (node (lf 828762948696850582) (lf 7896134288639582126104) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15101255833) (lf 8265069186607118663734) (lf 15101255833) (lf 15101255833)) (node (lf 1135043461982863588) (lf 6789068428839538032652) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 85837127663780156267462668) (lf 878304192388087836) (lf 8560172056890246201400) (lf 85837127663780156267462668)) (node (lf 1597507) (lf 9298239962830412316700) (lf 1597507) (lf 1597507)) (node (lf 1135030266232520860) (lf 738667311078342668) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 114852675792889672658288700) (lf 7748569336651822268428) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1089541) (lf 3408159) (lf 6936741473815424745508) (lf 1089541)) (node (lf 57728185999399) (lf 878304194132918326) (lf 945870278205522000) (lf 57728185999399)) (node (lf 6241689613) (lf 8855256905078282829868) (lf 6241689613) (lf 6241689613)) (node (lf 62129454243913) (lf 122606687453222) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 3154239495) (lf 3424585) (lf 1044926379994775590) (lf 3154239495)) (node (lf 103365704188044) (lf 756688305114120216) (lf 103365704188044) (lf 103365704188044)) (node (lf 8929206034056095482002) (lf 117659958689846) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 62129722695729) (lf 936857580520210502) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14429659287) (lf 3408249) (lf 107759387836464) (lf 14429659287)) (node (lf 136901614297257) (lf 9298239960631389061144) (lf 136901614297257) (lf 136901614297257)) (node (lf 104576584825608357357895706) (lf 981902372551442504) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577781975) (lf 7674584201973245181964) (lf 16577781975) (lf 16577781975))) (node (node (lf 990895282651824268) (lf 107213658587176) (lf 7453367414664683094076) (lf 990895282651824268)) (node (lf 116561454579844) (lf 9150368779262130241576) (lf 116561454579844) (lf 116561454579844)) (node (lf 106390194929471084095471648) (lf 909804096918732812) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1056879) (lf 7305649324896429572116) (lf 1056879) (lf 1056879)))) (node (node (node (lf 13221798021) (lf 3457321) (lf 90167201628196) (lf 13221798021)) (node (lf 15637881001) (lf 113262784528456) (lf 15637881001) (lf 15637881001)) (node (lf 114912858267791) (lf 8265096202707324796972) (lf 114912858267791) (lf 114912858267791)) (node (lf 136905372803301) (lf 114355585286192) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1204243) (lf 3244369) (lf 936839989206581286) (lf 1204243)) (node (lf 62125695688749) (lf 95667712540696) (lf 62125695688749) (lf 62125695688749)) (node (lf 121510330785989) (lf 14630469704) (lf 121510330785989) (lf 121510330785989)) (node (lf 140753663492304) (lf 1044957722653294666) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 1253527) (lf 3408255) (lf 990907372917112880) (lf 1253527)) (node (lf 103916399583387) (lf 9150359765465805717532) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555817045) (lf 9298122896727891165262) (lf 53332555817045) (lf 53332555817045)) (node (lf 17249018101) (lf 846753699786522636) (lf 17249018101) (lf 17249018101))) (node (node (lf 1237135) (lf 1008900885470511148) (lf 7748542345840383574084) (lf 1237135)) (node (lf 98531217821732469624815622) (lf 1080956277062434856) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990885) (lf 1004400583371014164) (lf 1990885) (lf 1990885)) (node (lf 2023647) (lf 990873288056373268) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1253511) (lf 3162419) (lf 7305793448880598712356) (lf 1253511)) (node (lf 8633913991695749628042) (lf 1135020368882270286) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62128917192783) (lf 9298276000423524368428) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040943787) (lf 122607492759602) (lf 16040943787) (lf 16040943787))) (node (node (lf 7748434236364146507923) (lf 3490139) (lf 7231952432688632627242) (lf 7748434236364146507923)) (node (lf 1089973376620322978) (lf 138548666662936) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1761367) (lf 123159664394326) (lf 1761367) (lf 1761367)) (node (lf 9224480056519836713138) (lf 1044957723190165586) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14698111123) (lf 927831143637172248) (lf 8117450195821876772914) (lf 14698111123)) (node (lf 16980091067) (lf 927827290380369948) (lf 16980091067) (lf 16980091067)) (node (lf 6241820701) (lf 9150566962934502342742) (lf 6241820701) (lf 6241820701)) (node (lf 16980599027) (lf 828739304498331660) (lf 16980599027) (lf 16980599027))) (node (node (lf 24741763391493) (lf 12215148598) (lf 1044942872938086468) (lf 24741763391493)) (node (lf 1663051) (lf 9298140890235679752232) (lf 1663051) (lf 1663051)) (node (lf 7852597349) (lf 1099000914557960212) (lf 7852597349) (lf 7852597349)) (node (lf 2105593) (lf 7748515297854340235284) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 1335429) (lf 3408153) (lf 1044916484659019796) (lf 1335429)) (node (lf 127005338443943) (lf 15033172035) (lf 936859780415881290) (lf 127005338443943)) (node (lf 7315480645) (lf 113261241024556) (lf 7315480645) (lf 7315480645)) (node (lf 6912794663) (lf 1004400584578973734) (lf 6912794663) (lf 6912794663))) (node (node (lf 7453250302387237781643) (lf 3195205) (lf 945846088949710884) (lf 7453250302387237781643)) (node (lf 59927477723149) (lf 1135030262339436640) (lf 59927477723149) (lf 59927477723149)) (node (lf 102158438020455122562727954) (lf 9298086850338686091310) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16175194287) (lf 1004417079266902084) (lf 16175194287) (lf 16175194287))) (node (node (lf 954846693886673028) (lf 3408241) (lf 936849882931986480) (lf 954846693886673028)) (node (lf 1107986125593821334) (lf 9150512885654113337368) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16711852185) (lf 8265123229802647207990) (lf 16711852185) (lf 16711852185)) (node (lf 1135043461982748884) (lf 8117234002149041668108) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 121506572230805) (lf 963877533110681628) (lf 8560181064089500958776) (lf 121506572230805)) (node (lf 680003) (lf 774711499716657192) (lf 680003) (lf 680003)) (node (lf 794719) (lf 1004396184787566604) (lf 794719) (lf 794719)) (node (lf 139105067245757) (lf 9002947933666353479692) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 2483200005) (lf 3178789) (lf 8560054952304818077732) (lf 2483200005)) (node (lf 57728186064937) (lf 963877534855512118) (lf 1044949470007853136) (lf 57728186064937)) (node (lf 12249124504285802479628) (lf 954857684640268332) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 66527500738633) (lf 1004410480452206634) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1433743) (lf 3162443) (lf 7674674288259443916838) (lf 1433743)) (node (lf 91277957943850287122169870) (lf 8855193843688383250456) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51132995624981) (lf 136351656640566) (lf 51132995624981) (lf 51132995624981)) (node (lf 111225898279995991999184944) (lf 990900776048754758) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 14429642887) (lf 3506553) (lf 1044943972181000240) (lf 14429642887)) (node (lf 16711622809) (lf 92369446043676) (lf 16711622809) (lf 16711622809)) (node (lf 138003542139083) (lf 1135024762163740744) (lf 138003542139083) (lf 138003542139083)) (node (lf 2039929) (lf 9002749775282748817420) (lf 2039929) (lf 2039929))) (node (node (lf 516129) (lf 1080956280485314600) (lf 7674737350748855124028) (lf 516129)) (node (lf 1630279) (lf 113260972589096) (lf 1630279) (lf 1630279)) (node (lf 141302345474257) (lf 1004418175020449804) (lf 141302345474257) (lf 141302345474257)) (node (lf 1007711) (lf 8560027921910960783380) (lf 1007711) (lf 1007711)))) (node (node (node (lf 2617434119) (lf 3195179) (lf 8117369123332002562084) (lf 2617434119)) (node (lf 90068884478223274941366282) (lf 119859854393416) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131405532684431) (lf 8265105209906579554348) (lf 131405532684431) (lf 131405532684431)) (node (lf 1117024664621465828) (lf 127550328922160) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5570207763) (lf 3227987) (lf 9003001991155533185062) (lf 5570207763)) (node (lf 11216124826914795126824) (lf 8264925054926368129048) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 134704470319253) (lf 16912449608) (lf 134704470319253) (lf 134704470319253)) (node (lf 7852679251) (lf 945870277333106768) (lf 7852679251) (lf 7852679251))) (node (node (lf 1515673) (lf 3539327) (lf 120953527566384) (lf 1515673)) (node (lf 846779546229620890) (lf 783712101901647900) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6241869909) (lf 8855446074954330406990) (lf 6241869909) (lf 6241869909)) (node (lf 141303956185273) (lf 936825693676109836) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 2214830105) (lf 1116999921515298860) (lf 9002920942854914785348) (lf 2214830105)) (node (lf 963883583311200390) (lf 8855364989270316662824) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1990887) (lf 1004411578487455764) (lf 1990887) (lf 1990887)) (node (lf 8658067577) (lf 7231925398996240449556) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1384601) (lf 3326259) (lf 8117450188125295378468) (lf 1384601)) (node (lf 26941055131661) (lf 1080980471888609364) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192777) (lf 113261375242286) (lf 62128917192777) (lf 62128917192777)) (node (lf 1126030764498567338) (lf 1004411580903374904) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 46731190542357) (lf 3440993) (lf 846770195682263082) (lf 46731190542357)) (node (lf 1499191) (lf 7896026202248525037592) (lf 1499191) (lf 1499191)) (node (lf 14430134471) (lf 131956025983066) (lf 14430134471) (lf 14430134471)) (node (lf 112434676557187077582389332) (lf 1044956066809110620) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 8043618171440365453450) (lf 981891931351760920) (lf 8117477217419641045042) (lf 8043618171440365453450)) (node (lf 12684992669) (lf 7896134290838605381660) (lf 12684992669) (lf 12684992669)) (node (lf 139103322218715) (lf 8855446081551400173658) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846315739) (lf 7674728317161321299980) (lf 16846315739) (lf 16846315739))) (node (node (lf 10773348921001831055364) (lf 589859) (lf 8117477228414757322822) (lf 10773348921001831055364)) (node (lf 6107521035) (lf 9150666016837537234984) (lf 6107521035) (lf 6107521035)) (node (lf 7315693637) (lf 1004406082002976804) (lf 7315693637) (lf 7315693637)) (node (lf 3162371) (lf 9002893894868871446548) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335431) (lf 3522841) (lf 6789149506826970382372) (lf 1335431)) (node (lf 8486322021408760414342) (lf 16107044931) (lf 9002956974950468698186) (lf 8486322021408760414342)) (node (lf 7315480589) (lf 123156845821996) (lf 7315480589) (lf 7315480589)) (node (lf 15638257831) (lf 1004411579695415334) (lf 15638257831) (lf 15638257831))) (node (node (lf 9887652997285959254020) (lf 3162439) (lf 9003001990056021557284) (lf 9887652997285959254020)) (node (lf 95119232770189) (lf 6715317487938654404632) (lf 95119232770189) (lf 95119232770189)) (node (lf 118211795902611) (lf 8855446057362144362542) (lf 118211795902611) (lf 118211795902611)) (node (lf 16040911023) (lf 1004423676336767044) (lf 16040911023) (lf 16040911023))) (node (node (lf 1677910035) (lf 3506545) (lf 936852081955274800) (lf 1677910035)) (node (lf 66524279136281) (lf 8265123213309972791320) (lf 66524279136281) (lf 66524279136281)) (node (lf 1117015867253227672) (lf 963883575726948424) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 7986896951) (lf 6125057699778824273932) (lf 7986896951) (lf 7986896951))) (node (node (lf 103914386137229) (lf 878296496611885096) (lf 8560226100085774745656) (lf 103914386137229)) (node (lf 1728707) (lf 8264916056523206393896) (lf 1728707) (lf 1728707)) (node (lf 1843423) (lf 1004400582834143244) (lf 1843423) (lf 1843423)) (node (lf 141304224522429) (lf 8560280119092047478796) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1220741) (lf 3309861) (lf 846766893926055972) (lf 1220741)) (node (lf 11342766245) (lf 1080971125167358006) (lf 990907373990936658) (lf 11342766245)) (node (lf 43435743043599) (lf 1135001672419442732) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129453998121) (lf 93465736896554) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11745222791) (lf 3490125) (lf 7748515307749944885286) (lf 11745222791)) (node (lf 131403384971431) (lf 94568200896536) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672045637) (lf 116560715481146) (lf 64327672045637) (lf 64327672045637)) (node (lf 111225898279994892218925104) (lf 122608834936902) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 10330428900450345598996) (lf 3391869) (lf 990902974870536240) (lf 10330428900450345598996)) (node (lf 32439015923739) (lf 8264898035527627112476) (lf 32439015923739) (lf 32439015923739)) (node (lf 120410684874907) (lf 1135039055815114824) (lf 120410684874907) (lf 120410684874907)) (node (lf 13872528070710259515448) (lf 747674511205515276) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 778267) (lf 878301994438541356) (lf 8560226102284798001212) (lf 778267)) (node (lf 56630687899719) (lf 131952670539816) (lf 56630687899719) (lf 56630687899719)) (node (lf 876645) (lf 1044957718492545036) (lf 876645) (lf 876645)) (node (lf 2105595) (lf 7748380189865518874644) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1237127) (lf 3359023) (lf 7748461263454904713252) (lf 1237127)) (node (lf 129204361732267) (lf 131954482479176) (lf 129204361732267) (lf 129204361732267)) (node (lf 8781650092566125265038) (lf 8265123224305089069100) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1117024664621465768) (lf 882803389875388466) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 10403094675) (lf 3359063) (lf 909820588183650346) (lf 10403094675)) (node (lf 1466419) (lf 10201137176) (lf 1466419) (lf 1466419)) (node (lf 16443416773) (lf 131955220676686) (lf 16443416773) (lf 16443416773)) (node (lf 16846332147) (lf 1044949469739343952) (lf 16846332147) (lf 16846332147))) (node (node (lf 3959660571) (lf 774708756306296856) (lf 134148204101680) (lf 3959660571)) (node (lf 1126002723126591642) (lf 113260167282716) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 68725718605853) (lf 8855401042256591503444) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056315) (lf 76973062094860) (lf 2056315) (lf 2056315))) (node (node (lf 319523) (lf 11677491246) (lf 936856481880997956) (lf 319523)) (node (lf 44535120453701) (lf 8265096200508301541416) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925315) (lf 1004417076045676564) (lf 1925315) (lf 1925315)) (node (lf 8658034785) (lf 7748461254658811691028) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 5033271307) (lf 3522871) (lf 7674737337554715590692) (lf 5033271307)) (node (lf 59926403964965) (lf 1008923977362178134) (lf 59926403964965) (lf 59926403964965)) (node (lf 16174948559) (lf 123156980039726) (lf 16174948559) (lf 16174948559)) (node (lf 7584194605) (lf 122607895412792) (lf 7584194605) (lf 7584194605))) (node (node (lf 10182981046450943836164) (lf 3539297) (lf 891806191956049962) (lf 10182981046450943836164)) (node (lf 93696104730989123407757334) (lf 7600896311467144855576) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14430036119) (lf 136354475212896) (lf 14430036119) (lf 14430036119)) (node (lf 13724936103172250566740) (lf 1098999263142862940) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 33537319477269) (lf 1135014318682636312) (lf 9003001997752602951730) (lf 33537319477269)) (node (lf 516155) (lf 8043735265026314502172) (lf 516155) (lf 516155)) (node (lf 139103053766813) (lf 9298276025712291807322) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846119099) (lf 9002893890470824935436) (lf 16846119099) (lf 16846119099))) (node (node (lf 1026915284316102818) (lf 13825064995) (lf 936857581392625734) (lf 1026915284316102818)) (node (lf 120410416439435) (lf 6715398563727063498796) (lf 120410416439435) (lf 120410416439435)) (node (lf 6778560549) (lf 909817291058266148) (lf 6778560549) (lf 6778560549)) (node (lf 3260675) (lf 909808495837659156) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 155653) (lf 3178765) (lf 9002947938064399990804) (lf 155653)) (node (lf 30239724216359) (lf 14227767363) (lf 9003002008747719229510) (lf 30239724216359)) (node (lf 1053962173196812426) (lf 8264925065921484406828) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16443547813) (lf 1004418176631062564) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476770955) (lf 3391803) (lf 8560199067492894195748) (lf 11476770955)) (node (lf 59926672416805) (lf 1080983768276009050) (lf 59926672416805) (lf 59926672416805)) (node (lf 63227757764691) (lf 9150404811357684154414) (lf 63227757764691) (lf 63227757764691)) (node (lf 1957999) (lf 1004423675799896124) (lf 1957999) (lf 1957999))) (node (node (lf 86321931657349) (lf 3342691) (lf 990885383758381098) (lf 86321931657349)) (node (lf 135802102669479) (lf 1008889885857742872) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711868629) (lf 7896044233139708969014) (lf 16711868629) (lf 16711868629)) (node (lf 136905641205973) (lf 134148204101727) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 85837127537679366701088780) (lf 10469531676) (lf 7674728341350577111096) (lf 85837127537679366701088780)) (node (lf 17181409464) (lf 9298140883638609985564) (lf 17181409464) (lf 17181409464)) (node (lf 1135030266232520916) (lf 122610311200831) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 68726792364093) (lf 8560199054298754662412) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1335443) (lf 3490077) (lf 747687705345048612) (lf 1335443)) (node (lf 57727112241189) (lf 16644595832) (lf 1098989367538319434) (lf 57727112241189)) (node (lf 6241787917) (lf 7822239236948668891180) (lf 6241787917) (lf 6241787917)) (node (lf 15503777959) (lf 1004418176765280294) (lf 15503777959) (lf 15503777959))) (node (node (lf 11611119757) (lf 3342663) (lf 801731996492890150) (lf 11611119757)) (node (lf 95119165653132) (lf 6346436649659320827928) (lf 95119165653132) (lf 95119165653132)) (node (lf 8043744303020015894674) (lf 12214403126) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 62129856716849) (lf 1098986069003329604) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10268893331) (lf 3342709) (lf 945863679390810160) (lf 10268893331)) (node (lf 12416639129) (lf 9150593950447406153752) (lf 12416639129) (lf 12416639129)) (node (lf 51133398278219) (lf 981901273039798344) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130743) (lf 7231862344203410636812) (lf 16712130743) (lf 16712130743))) (node (node (lf 990878240020267148) (lf 13087604776) (lf 1044936275868319800) (lf 990878240020267148)) (node (lf 5704818693) (lf 783718698971414568) (lf 5704818693) (lf 5704818693)) (node (lf 12987084341976450695248) (lf 1004410478438940684) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 1153060609606779068) (lf 1098955282677858316) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 13221601413) (lf 3309863) (lf 945846087204601892) (lf 13221601413)) (node (lf 12416524453) (lf 981891933633462330) (lf 9003056064037875679324) (lf 12416524453)) (node (lf 131405666967755) (lf 8855364991469339918380) (lf 131405666967755) (lf 131405666967755)) (node (lf 108807751456828358694338600) (lf 122608834625584) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1712271) (lf 3490127) (lf 7674755353052736733222) (lf 1712271)) (node (lf 130853629149326) (lf 8264916047727113371672) (lf 130853629149326) (lf 130853629149326)) (node (lf 14295916741) (lf 13825065032) (lf 14295916741) (lf 14295916741)) (node (lf 132507124957392) (lf 990902975072010314) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 101715094462613) (lf 3539325) (lf 1044949469739221040) (lf 101715094462613)) (node (lf 103916399648939) (lf 6715389547731715719196) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029609626) (lf 8265105228598277226574) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16712130793) (lf 765688909715030028) (lf 16712130793) (lf 16712130793))) (node (node (lf 1269911) (lf 954870334929666092) (lf 1098981670956924988) (lf 1269911)) (node (lf 98531217821735768226848834) (lf 927833887450136616) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 106994141370981130044981282) (lf 1004392886789505044) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056431) (lf 882786895388868628) (lf 2056431) (lf 2056431)))) (node (node (node (lf 11208417415) (lf 3244337) (lf 7674692301558441803812) (lf 11208417415)) (node (lf 8633913991695816810658) (lf 981897981551394894) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 7583965263) (lf 9150593961442522431532) (lf 7583965263) (lf 7583965263)) (node (lf 7449960491) (lf 1004418177570586674) (lf 7449960491) (lf 7449960491))) (node (node (lf 12013756563) (lf 3359067) (lf 7231925411090868355114) (lf 12013756563)) (node (lf 11289920815357025861650) (lf 123155503644696) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 134705007206549) (lf 136353669906516) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846315731) (lf 990907373118521426) (lf 16846315731) (lf 16846315731))) (node (node (lf 12550643867) (lf 878301993096364056) (lf 7453367409167124955186) (lf 12550643867)) (node (lf 68723570745373) (lf 136349911810076) (lf 68723570745373) (lf 68723570745373)) (node (lf 6510321693) (lf 9150593983432754987092) (lf 6510321693) (lf 6510321693)) (node (lf 8255332411) (lf 7453313345080875483148) (lf 8255332411) (lf 8255332411))) (node (node (lf 1400995) (lf 963877534318641198) (lf 8560280149878373056580) (lf 1400995)) (node (lf 1477224663142154308) (lf 9298122875837170237480) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 8929278100447367282850) (lf 1044916484390510612) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105597) (lf 846758101054357524) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 1106053) (lf 3293461) (lf 8560280123490093989908) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 14631329882) (lf 7748569370736682729546) (lf 88859811084653856798556166)) (node (lf 7315529803) (lf 100067101294636) (lf 7315529803) (lf 7315529803)) (node (lf 7047274567) (lf 90167202013220) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476885643) (lf 3350935) (lf 936838889694953508) (lf 11476885643)) (node (lf 33538124849165) (lf 1080987066810892384) (lf 33538124849165) (lf 33538124849165)) (node (lf 102158438020456222141603906) (lf 1008901980485648430) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194347) (lf 909834883244310596) (lf 16175194347) (lf 16175194347))) (node (node (lf 702645114753925252) (lf 3244397) (lf 936846584397054000) (lf 702645114753925252)) (node (lf 1107986675685277862) (lf 8043708241229526974488) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 16711868569) (lf 8265105215404137693238) (lf 16711868569) (lf 16711868569)) (node (lf 1135043461982863572) (lf 7231790286609372577804) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 85837127663781805736230924) (lf 89620667236380) (lf 882806689282687032) (lf 85837127663781805736230924)) (node (lf 565315) (lf 6420241649148895789096) (lf 565315) (lf 565315)) (node (lf 1135028616763703452) (lf 1004392886252634124) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 114852675792889672121417788) (lf 8117504218126684389388) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1409392645) (lf 3473695) (lf 7231889378995314442276) (lf 1409392645)) (node (lf 31339370061861) (lf 100066497462326) (lf 8560280156475442823248) (lf 31339370061861)) (node (lf 7315431437) (lf 9150404810258172526636) (lf 7315431437) (lf 7315431437)) (node (lf 66527500755017) (lf 1099000915765919782) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5301985295) (lf 3457353) (lf 91266713255974) (lf 5301985295)) (node (lf 1433647) (lf 7600815246673852039192) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 119858981978166) (lf 1744981) (lf 1744981)) (node (lf 62129722499121) (lf 1004417079401119814) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12282159251) (lf 3424633) (lf 1098986069003108400) (lf 12282159251)) (node (lf 136901614297241) (lf 9298275989428408090648) (lf 136901614297241) (lf 136901614297241)) (node (lf 121510733439179) (lf 1008923970718318664) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577781943) (lf 8117306059743079727116) (lf 16577781943) (lf 16577781943))) (node (node (lf 270363) (lf 927848736896958504) (lf 7674728343549600366652) (lf 270363)) (node (lf 125357547602052) (lf 100066832859176) (lf 125357547602052) (lf 125357547602052)) (node (lf 12987084341976450596896) (lf 1004413776973873164) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1056863) (lf 7674584206371291693076) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1105927) (lf 3506473) (lf 1098968476816900132) (lf 1105927)) (node (lf 1044936279962468516) (lf 116559171977288) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 131405532717255) (lf 8855392013067104190508) (lf 131405532717255) (lf 131405532717255)) (node (lf 132506789388457) (lf 122609505796144) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1543675923) (lf 3342673) (lf 9002947947960004640806) (lf 1543675923)) (node (lf 62125695688745) (lf 6715398552731947221016) (lf 62125695688745) (lf 62125695688745)) (node (lf 134705007206611) (lf 15033172040) (lf 134705007206611) (lf 134705007206611)) (node (lf 1990771) (lf 111057922941002) (lf 1990771) (lf 1990771))) (node (node (lf 12416393365) (lf 3441023) (lf 115455969345584) (lf 12416393365)) (node (lf 138001394393259) (lf 9297933718055750565916) (lf 138001394393259) (lf 138001394393259)) (node (lf 6510321755) (lf 8265123242996786741326) (lf 6510321755) (lf 6510321755)) (node (lf 16712114409) (lf 882782497342357516) (lf 16712114409) (lf 16712114409))) (node (node (lf 1826967) (lf 1008913530458210348) (lf 8117477227315245695044) (lf 1826967)) (node (lf 98531217821735768159698950) (lf 1134999473396187176) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876163) (lf 1004403881905946644) (lf 1876163) (lf 1876163)) (node (lf 1958111) (lf 1044916484390125588) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1384583) (lf 3195187) (lf 7453367401470543560740) (lf 1384583)) (node (lf 1417261) (lf 981901280086278228) (lf 1417261) (lf 1417261)) (node (lf 6510223433) (lf 100067235512366) (lf 6510223433) (lf 6510223433)) (node (lf 16846250187) (lf 1099000916571226162) (lf 16846250187) (lf 16846250187))) (node (node (lf 1220629) (lf 3318163) (lf 7305739408983605051434) (lf 1220629)) (node (lf 1089971177395601554) (lf 6863008534118911098904) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12617996332616565440534) (lf 131955757547606) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2007157) (lf 115455969452114) (lf 2007157) (lf 2007157))) (node (node (lf 12550627467) (lf 927848735823216664) (lf 8560172053591711318066) (lf 12550627467)) (node (lf 103916399599773) (lf 963856087936204828) (lf 103916399599773) (lf 103916399599773)) (node (lf 68725718556701) (lf 8855446079352376918102) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599019) (lf 846753703007846412) (lf 16980599019) (lf 16980599019))) (node (node (lf 55528357437477) (lf 13087719478) (lf 9003056050843736145988) (lf 55528357437477)) (node (lf 6107553867) (lf 8855446054063609479208) (lf 6107553867) (lf 6107553867)) (node (lf 7047258181) (lf 1004393987374891044) (lf 7047258181) (lf 7047258181)) (node (lf 17248952545) (lf 8117450179329202356244) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1597573) (lf 3424537) (lf 9003056024455457079316) (lf 1597573)) (node (lf 6715398561535624495238) (lf 15033983072) (lf 9002947967751213940810) (lf 6715398561535624495238)) (node (lf 5033730061) (lf 116559775957036) (lf 5033730061) (lf 5033730061)) (node (lf 16040927463) (lf 1004403883113906214) (lf 16040927463) (lf 16040927463))) (node (node (lf 1155085) (lf 3260741) (lf 9002956954059747770404) (lf 1155085)) (node (lf 90673421238059478307651596) (lf 1135030264486920288) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 102158438020456222074355730) (lf 9298122879135705120814) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16040943823) (lf 945863680263340100) (lf 16040943823) (lf 16040943823))) (node (node (lf 954848892909928580) (lf 3441009) (lf 945857082320945200) (lf 954848892909928580)) (node (lf 1515577) (lf 9298086838244058185752) (lf 1515577) (lf 1515577)) (node (lf 16711950489) (lf 8265069188806141919290) (lf 16711950489) (lf 16711950489)) (node (lf 2023543) (lf 8559955859918876213260) (lf 2023543) (lf 2023543))) (node (node (lf 103914386186381) (lf 981891931620196380) (lf 7674755362948341383224) (lf 103914386186381)) (node (lf 1614019) (lf 7600833269868454576168) (lf 1614019) (lf 1614019)) (node (lf 778331) (lf 76970042195980) (lf 778331) (lf 778331)) (node (lf 139105067049149) (lf 8117513225325939146764) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 4630683653) (lf 3195173) (lf 765702103854563364) (lf 4630683653)) (node (lf 10920724719606218145828) (lf 981891933365026870) (lf 9003056057440805912656) (lf 10920724719606218145828)) (node (lf 12249124504285802430476) (lf 1008900880974020652) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 57731139051561) (lf 1004411579963850794) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1695887) (lf 3244363) (lf 8560118003799113007142) (lf 1695887)) (node (lf 91277957943850287122137102) (lf 9150341748868272947224) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327135158341) (lf 138550679928886) (lf 64327135158341) (lf 64327135158341)) (node (lf 111225344864161882050265136) (lf 1004423676470984774) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14429905047) (lf 3187075) (lf 108858899480624) (lf 14429905047)) (node (lf 1116994424628641944) (lf 756690504137375772) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 121510733373595) (lf 1008926169741606984) (lf 121510733373595) (lf 121510733373595)) (node (lf 66528440393833) (lf 747674507178983436) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 778273) (lf 1116985077504344104) (lf 8560181066288524214332) (lf 778273)) (node (lf 47834058006599) (lf 116559507521576) (lf 47834058006599) (lf 47834058006599)) (node (lf 17248821457) (lf 990868890211549196) (lf 17248821457) (lf 17248821457)) (node (lf 974959) (lf 738671709997269012) (lf 974959) (lf 974959)))) (node (node (node (lf 4764917767) (lf 3309867) (lf 8560090981101837107236) (lf 4764917767)) (node (lf 90068884532266470469812234) (lf 123156241842248) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8781650092566125297862) (lf 8855401020266358947884) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9150666052579048063144) (lf 7248273456) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 3422773267) (lf 3277139) (lf 1044926380263669798) (lf 3422773267)) (node (lf 11216124826914795126824) (lf 9297942723055982067736) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14832804037) (lf 116562057658446) (lf 14832804037) (lf 14832804037)) (node (lf 7852679219) (lf 1004418179583852624) (lf 7852679219) (lf 7852679219))) (node (node (lf 1269787) (lf 878287699444989976) (lf 1098999263142838320) (lf 1269787)) (node (lf 1126003273486450858) (lf 100066027552796) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 68725718605909) (lf 9150593980134220103758) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249018041) (lf 945832893065068556) (lf 17249018041) (lf 17249018041))) (node (node (lf 6509830173) (lf 1135014320024813612) (lf 7748569367438147846212) (lf 6509830173)) (node (lf 1035941177349128326) (lf 9150512894450206359592) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1892547) (lf 909808494965243924) (lf 1892547) (lf 1892547)) (node (lf 8658067569) (lf 8117369114535909539860) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 92369178378372) (lf 3359031) (lf 8560172045895129923620) (lf 92369178378372)) (node (lf 59926672416811) (lf 1135023667417153620) (lf 59926672416811) (lf 59926672416811)) (node (lf 12396716473473078771784) (lf 116559910174766) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 8389501035) (lf 936849883938816056) (lf 8389501035) (lf 8389501035))) (node (node (lf 10182728842672787832836) (lf 3473761) (lf 8117450191423830261802) (lf 10182728842672787832836)) (node (lf 31339772796967) (lf 8264961083723387158552) (lf 31339772796967) (lf 31339772796967)) (node (lf 16577650899) (lf 136354072559706) (lf 16577650899) (lf 16577650899)) (node (lf 13724936103172250681428) (lf 1044957723861254236) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1286173) (lf 1080953530968047640) (lf 8117504239017405317170) (lf 1286173)) (node (lf 16980091053) (lf 8043708243428550230044) (lf 16980091053) (lf 16980091053)) (node (lf 123709890977949) (lf 9150593986731289870426) (lf 123709890977949) (lf 123709890977949)) (node (lf 16846315707) (lf 8117450174931155845132) (lf 16846315707) (lf 16846315707))) (node (node (lf 10773348923200854310916) (lf 1335368) (lf 909835983628353606) (lf 10773348923200854310916)) (node (lf 58829979639883) (lf 9298239969427482083368) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315693605) (lf 882795693293994020) (lf 7315693605) (lf 7315693605)) (node (lf 3187075) (lf 8560181044298291658772) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597575) (lf 3375389) (lf 7231871364596804927524) (lf 1597575)) (node (lf 8486322024707295297670) (lf 16107724912) (lf 8560280153176907939914) (lf 8486322024707295297670)) (node (lf 6241787973) (lf 131952938975276) (lf 6241787973) (lf 6241787973)) (node (lf 16040911047) (lf 1004413778718703654) (lf 16040911047) (lf 16040911047))) (node (node (lf 10537246859) (lf 3211591) (lf 1044925280752042020) (lf 10537246859)) (node (lf 103915460059277) (lf 8043483061248158040088) (lf 103915460059277) (lf 103915460059277)) (node (lf 133605361361107) (lf 9150593962542034059310) (lf 133605361361107) (lf 133605361361107)) (node (lf 16040714415) (lf 1044942872669577284) (lf 16040714415) (lf 16040714415))) (node (node (lf 1677910023) (lf 3539313) (lf 103361341259824) (lf 1677910023)) (node (lf 66524279021593) (lf 8855419023669752184856) (lf 66524279021593) (lf 66524279021593)) (node (lf 136353804877976) (lf 1008919572671742024) (lf 136353804877976) (lf 136353804877976)) (node (lf 7986667575) (lf 6272631652368769122316) (lf 7986667575) (lf 7986667575))) (node (node (lf 121506572181645) (lf 783718705078321192) (lf 936849884811231288) (lf 121506572181645)) (node (lf 1613893) (lf 8855211866882985787432) (lf 1613893) (lf 1613893)) (node (lf 1827035) (lf 1004403881369075724) (lf 1827035) (lf 1827035)) (node (lf 139104664395965) (lf 990868891083964428) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1351813) (lf 3326245) (lf 882795691481890852) (lf 1351813)) (node (lf 128104447402149) (lf 1135014320695902262) (lf 9003002015344788996178) (lf 128104447402149)) (node (lf 100949364644900102929465414) (lf 7822347323339725979692) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 66527500509225) (lf 122606955888682) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13892706439) (lf 3359055) (lf 8117450189224807006246) (lf 13892706439)) (node (lf 131403384971407) (lf 6715389545532692463640) (lf 131403384971407) (lf 131403384971407)) (node (lf 51132995510293) (lf 119859250413626) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507192074449) (lf 1099000917913403462) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1261038683667218452) (lf 3416479) (lf 111057922768944) (lf 1261038683667218452)) (node (lf 94902964506261946789871642) (lf 8855193845887406506012) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 138003407855771) (lf 7896161339924160348238) (lf 138003407855771) (lf 138003407855771)) (node (lf 13872528070710259417144) (lf 765688905688498188) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 188431) (lf 878304193461829676) (lf 936852083834486844) (lf 188431)) (node (lf 47833655336967) (lf 136350717116456) (lf 47833655336967) (lf 47833655336967)) (node (lf 942181) (lf 76973062479884) (lf 942181) (lf 942181)) (node (lf 2105591) (lf 8560036929110215540756) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1368199) (lf 3457327) (lf 8560118002699601379364) (lf 1368199)) (node (lf 129205167038635) (lf 138549404860488) (lf 129205167038635) (lf 129205167038635)) (node (lf 8781650092016033906830) (lf 8855419034664868462636) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1117024664621449384) (lf 1004410480989077554) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 12013707411) (lf 3408215) (lf 936842186350526506) (lf 12013707411)) (node (lf 32439284424723) (lf 113259898847256) (lf 32439284424723) (lf 32439284424723)) (node (lf 14295802005) (lf 136353267253326) (lf 14295802005) (lf 14295802005)) (node (lf 16443662547) (lf 114356457824336) (lf 16443662547) (lf 16443662547))) (node (node (lf 6107144219) (lf 878296495538143256) (lf 7231952437086679138354) (lf 6107144219)) (node (lf 1548349) (lf 116558702215196) (lf 1548349) (lf 1548349)) (node (lf 6510321749) (lf 8265123246295321624660) (lf 6510321749) (lf 6510321749)) (node (lf 8389615731) (lf 1098955282677366796) (lf 8389615731) (lf 8389615731))) (node (node (lf 352291) (lf 13087653934) (lf 9002947964452679057476) (lf 352291)) (node (lf 57729259987013) (lf 8855392010868080934952) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925283) (lf 945837291984273428) (lf 1925283) (lf 1925283)) (node (lf 8657969249) (lf 8117396136133673811988) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2885804043) (lf 3178809) (lf 8560181053094384680996) (lf 2885804043)) (node (lf 59927477723179) (lf 1080981571400237142) (lf 59927477723179) (lf 59927477723179)) (node (lf 16175079633) (lf 131953073193006) (lf 16175079633) (lf 16175079633)) (node (lf 8389501029) (lf 1099000916973879352) (lf 8389501029) (lf 8389501029))) (node (node (lf 10182981046451145187332) (lf 3162467) (lf 8117477213021594533930) (lf 10182981046451145187332)) (node (lf 93696104730988573316399126) (lf 7896044216647034552344) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16577650839) (lf 138553498501216) (lf 16577650839) (lf 16577650839)) (node (lf 139104933028083) (lf 1099000919389798492) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 33537050976269) (lf 878296495806578716) (lf 1044932977333436466) (lf 33537050976269)) (node (lf 516151) (lf 8265096193911231774748) (lf 516151) (lf 516151)) (node (lf 139103322218709) (lf 9150666047623862812768) (lf 139103322218709) (lf 139103322218709)) (node (lf 2072701) (lf 891789699281633292) (lf 2072701) (lf 2072701))) (node (node (lf 8412490009117514285188) (lf 13825761358) (lf 9002947965552190685254) (lf 8412490009117514285188)) (node (lf 129206509461643) (lf 6862972516317008347180) (lf 129206509461643) (lf 129206509461643)) (node (lf 16443580645) (lf 1004413778584485924) (lf 16443580645) (lf 16443580645)) (node (lf 3285391) (lf 9002920916466635718676) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 90119) (lf 3293453) (lf 8117513229723985657876) (lf 90119)) (node (lf 30239724199943) (lf 14228676692) (lf 1044943972449714246) (lf 30239724199943)) (node (lf 8634058124478159274122) (lf 8855220876281263800364) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15369543845) (lf 990882084351082532) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624254603) (lf 3440955) (lf 909817291930681380) (lf 13624254603)) (node (lf 33538393350157) (lf 1080983770423492698) (lf 33538393350157) (lf 33538393350157)) (node (lf 63228026200147) (lf 9297978763947629002798) (lf 63228026200147) (lf 63228026200147)) (node (lf 7584211023) (lf 122608163848252) (lf 7584211023) (lf 7584211023))) (node (node (lf 117108525703317) (lf 3178857) (lf 9003001993354556440618) (lf 117108525703317)) (node (lf 100617327796375) (lf 1080947480969412632) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430150809) (lf 927841584031531062) (lf 14430150809) (lf 14430150809)) (node (lf 139104664461525) (lf 134155384815724) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 85837127663781805736280084) (lf 13087506460) (lf 7748515317645549535288) (lf 85837127663781805736280084)) (node (lf 2097340) (lf 8855446047466539712540) (lf 2097340) (lf 2097340)) (node (lf 1008927827197329564) (lf 666609717040283660) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 114852675792889672658419804) (lf 909804097791148044) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1597587) (lf 3522845) (lf 765702099828031524) (lf 1597587)) (node (lf 31339370061863) (lf 16912769148) (lf 8117513262709334491216) (lf 31339370061863)) (node (lf 7315529741) (lf 7896026213243641315372) (lf 7315529741) (lf 7315529741)) (node (lf 9076870068535266164902) (lf 1004423674323501094) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 774704907278172292) (lf 3375433) (lf 828753594659766310) (lf 774704907278172292)) (node (lf 103365704237196) (lf 6420223625954293252120) (lf 103365704237196) (lf 103365704237196)) (node (lf 8929188018558074372242) (lf 113261912113206) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 70926084186217) (lf 1099000917779185732) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10268893319) (lf 3252619) (lf 990899676335603760) (lf 10268893319)) (node (lf 16711622839) (lf 9298167903037351002136) (lf 16711622839) (lf 16711622839)) (node (lf 67626072694859) (lf 1008922871206674504) (lf 67626072694859) (lf 67626072694859)) (node (lf 16577880279) (lf 7305649320498383061004) (lf 16577880279) (lf 16577880279))) (node (node (lf 990895282651873428) (lf 819747502097350696) (lf 1098979471933669432) (lf 990895282651873428)) (node (lf 97926681115941660810297348) (lf 7822203205952626606120) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12986944728738600452128) (lf 891789698409218060) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1056891) (lf 738671705970737172) (lf 1056891) (lf 1056891)))) (node (node (node (lf 11074183301) (lf 3326247) (lf 990882084149395492) (lf 11074183301)) (node (lf 128105521160357) (lf 1008913531397734458) (lf 1098999263142969436) (lf 128105521160357)) (node (lf 114912858300559) (lf 9150512896649229615148) (lf 114912858300559) (lf 114912858300559)) (node (lf 136905372803303) (lf 122609103093808) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1712269) (lf 3539279) (lf 8560199068592405823526) (lf 1712269)) (node (lf 130853629116558) (lf 8855211858086892765208) (lf 130853629116558) (lf 130853629116558)) (node (lf 16443416787) (lf 14227767368) (lf 16443416787) (lf 16443416787)) (node (lf 140753663541456) (lf 1004423676739420234) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 10268893333) (lf 3359103) (lf 114356457701424) (lf 10268893333)) (node (lf 103916399648923) (lf 7600833263271384809500) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956382669815962) (lf 8855401038958056620110) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905775456441) (lf 801717702841729036) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1269903) (lf 963877534184423468) (lf 9002902928456405270596) (lf 1269903)) (node (lf 98530627489893313900199942) (lf 954855485617012776) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892581) (lf 1004393986301149204) (lf 1892581) (lf 1892581)) (node (lf 2056415) (lf 936830091722620948) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13355901063) (lf 3260721) (lf 8560136017098110894116) (lf 13355901063)) (node (lf 8633859947400709554314) (lf 1008919579315667022) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 53331750412361) (lf 9298167914032467279916) (lf 53331750412361) (lf 53331750412361)) (node (lf 7181262891) (lf 1004423675128807474) (lf 7181262891) (lf 7181262891))) (node (node (lf 14161240211) (lf 3391835) (lf 8117369126630537445418) (lf 14161240211)) (node (lf 133603213631667) (lf 131951596797976) (lf 133603213631667) (lf 133603213631667)) (node (lf 134704470204565) (lf 138552693194836) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846315699) (lf 1004423677276291154) (lf 16846315699) (lf 16846315699))) (node (node (lf 14698127515) (lf 89620398800920) (lf 7674728338052042227762) (lf 14698127515)) (node (lf 12685107373) (lf 138548935098396) (lf 12685107373) (lf 12685107373)) (node (lf 68725987057693) (lf 8265123247394833252438) (lf 68725987057693) (lf 68725987057693)) (node (lf 8255266875) (lf 8117396131735627300876) (lf 8255266875) (lf 8255266875))) (node (node (lf 1466531) (lf 1008913530592428078) (lf 990899677409542212) (lf 1466531)) (node (lf 1477237857751474246) (lf 8265123222106065813544) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 1876069) (lf 81371108990996) (lf 1876069) (lf 1876069)) (node (lf 17249018097) (lf 7453367392674450538516) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1138821) (lf 3326229) (lf 990873289130475540) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 15033172003) (lf 8117504252211544850506) (lf 88859811120682653817520134)) (node (lf 5436432397) (lf 102266124582956) (lf 5436432397) (lf 5436432397)) (node (lf 7047274535) (lf 122606553235492) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624369291) (lf 3547567) (lf 9002947946860493013028) (lf 13624369291)) (node (lf 59927477723173) (lf 1080987068958376032) (lf 59927477723173) (lf 59927477723173)) (node (lf 102157552558725185994768402) (lf 1116988373153153070) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175194343) (lf 1004413780731969604) (lf 16175194343) (lf 16175194343))) (node (node (lf 7822122132367603810436) (lf 3285391) (lf 1044932977064558640) (lf 7822122132367603810436)) (node (lf 1107986675685277846) (lf 8265069170114444247064) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 16711950549) (lf 8855401025763917086774) (lf 16711950549) (lf 16711950549)) (node (lf 1117027414004498644) (lf 7453151215494289850380) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 86322065875085) (lf 107212853280796) (lf 9002893914660080746552) (lf 86322065875085)) (node (lf 581699) (lf 94569274638376) (lf 581699) (lf 581699)) (node (lf 1135030266232471708) (lf 1004393985764278284) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 114852675792886373586534460) (lf 8560226075896518934540) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 2483134469) (lf 3490079) (lf 7305676355290286866468) (lf 2483134469)) (node (lf 57727649128485) (lf 107214598111286) (lf 990906274479308880) (lf 57727649128485)) (node (lf 7315628045) (lf 9297978762848117375020) (lf 7315628045) (lf 7315628045)) (node (lf 66527500754985) (lf 122606955397162) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1171595) (lf 3490121) (lf 1098969576328527910) (lf 1171595)) (node (lf 26941189349415) (lf 7895963151853741735960) (lf 26941189349415) (lf 26941189349415)) (node (lf 51132995625029) (lf 123157516910646) (lf 51132995625029) (lf 51132995625029)) (node (lf 62129454063665) (lf 945864779774967878) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14429642899) (lf 3449251) (lf 936857579513495600) (lf 14429642899)) (node (lf 12416524441) (lf 6346436651858344083484) (lf 12416524441) (lf 12416524441)) (node (lf 138003542139091) (lf 1080981565829988424) (lf 138003542139091) (lf 138003542139091)) (node (lf 16577650871) (lf 8560027917512914272268) (lf 16577650871) (lf 16577650871))) (node (node (lf 270359) (lf 963877533915988008) (lf 8560172059089269456956) (lf 270359)) (node (lf 1026937276495052932) (lf 102265856147496) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15101305041) (lf 936825694683004940) (lf 15101305041) (lf 15101305041)) (node (lf 1007735) (lf 7748371182666264117268) (lf 1007735) (lf 1007735)))) (node (node (node (lf 2617368583) (lf 3522857) (lf 7231925407792333471780) (lf 2617368583)) (node (lf 1400875) (lf 116561319460936) (lf 1400875) (lf 1400875)) (node (lf 113813078204559) (lf 9150539918246993887276) (lf 113813078204559) (lf 113813078204559)) (node (lf 136904835899561) (lf 122609640030256) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1812111379) (lf 3162451) (lf 9002956955159259398182) (lf 1812111379)) (node (lf 62125695672361) (lf 6862972505321892069400) (lf 62125695672361) (lf 62125695672361)) (node (lf 121510330785941) (lf 16107044936) (lf 121510330785941) (lf 121510330785941)) (node (lf 7986913395) (lf 122609103372362) (lf 7986913395) (lf 7986913395))) (node (node (lf 1253525) (lf 3473791) (lf 1098993765584617520) (lf 1253525)) (node (lf 138001394393243) (lf 95667980976156) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725987057755) (lf 9150566958536455831630) (lf 68725987057755) (lf 68725987057755)) (node (lf 16712114361) (lf 891789696731316236) (lf 16712114361) (lf 16712114361))) (node (node (lf 1826959) (lf 1080958476085649452) (lf 8560199085085080240196) (lf 1826959)) (node (lf 127008023109831) (lf 7822347321140702724136) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876131) (lf 882786897200971796) (lf 1876131) (lf 1876131)) (node (lf 1153058960071049438) (lf 81371108605972) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 1253509) (lf 3277107) (lf 7674728330355460833316) (lf 1253509)) (node (lf 26941055131685) (lf 1008922875703066708) (lf 26941055131685) (lf 26941055131685)) (node (lf 7583965257) (lf 102266258800686) (lf 7583965257) (lf 7583965257)) (node (lf 16846250155) (lf 882806688410271800) (lf 16846250155) (lf 16846250155))) (node (node (lf 15944596496403) (lf 3375457) (lf 8560118005998136262698) (lf 15944596496403)) (node (lf 1089973376418857106) (lf 819738699897421848) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 12618104422856248672278) (lf 136353804124246) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727597867109) (lf 122609640243282) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14698111115) (lf 963859940656201752) (lf 9002893911361545863218) (lf 14698111115)) (node (lf 139100906021037) (lf 1008892084880998428) (lf 139100906021037) (lf 139100906021037)) (node (lf 8389369885) (lf 9298167937122211463254) (lf 8389369885) (lf 8389369885)) (node (lf 16980599003) (lf 7305793435686459179020) (lf 16980599003) (lf 16980599003))) (node (node (lf 10773348923201055662114) (lf 12483584058) (lf 1098986069003436100) (lf 10773348923201055662114)) (node (lf 7181295691) (lf 9150593959243499175976) (lf 7181295691) (lf 7181295691)) (node (lf 7047258149) (lf 122606552743972) (lf 7047258149) (lf 7047258149)) (node (lf 2105585) (lf 8560172037099036901396) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 1138823) (lf 3473689) (lf 1098959680724369428) (lf 1138823)) (node (lf 8486322024707362447522) (lf 16107044899) (lf 8117513259410799607882) (lf 8486322024707362447522)) (node (lf 7315628107) (lf 117659287601196) (lf 7315628107) (lf 7315628107)) (node (lf 16577798375) (lf 882796792805621798) (lf 16577798375) (lf 16577798375))) (node (node (lf 1946263563) (lf 3293509) (lf 8560280132286187012132) (lf 1946263563)) (node (lf 90673421238057828838834188) (lf 1117024662070427760) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 120410953392339) (lf 8265123225404600696878) (lf 120410953392339) (lf 120410953392339)) (node (lf 16040943791) (lf 1004418178778546244) (lf 16040943791) (lf 16040943791))) (node (node (lf 954848893111279748) (lf 3457393) (lf 1044936275599491120) (lf 954848893111279748)) (node (lf 31339772715033) (lf 8855401009271242670104) (lf 31339772715033) (lf 31339772715033)) (node (lf 136354475983060) (lf 8265123232001670463546) (lf 136354475983060) (lf 136354475983060)) (node (lf 8121147479) (lf 666609717912698892) (lf 8121147479) (lf 8121147479))) (node (node (lf 121506572230797) (lf 1135014318951071772) (lf 909828287046959160) (lf 121506572230797)) (node (lf 1630403) (lf 7822194198753371848744) (lf 1630403) (lf 1630403)) (node (lf 778327) (lf 122604942131212) (lf 778327) (lf 778327)) (node (lf 141304224719069) (lf 8560235083095773691916) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 4630814725) (lf 3227941) (lf 9002776810074652622884) (lf 4630814725)) (node (lf 10920940896786848227364) (lf 1008913531129298998) (lf 1098992666073202768) (lf 10920940896786848227364)) (node (lf 1695823) (lf 1080958476085690412) (lf 1695823) (lf 1695823)) (node (lf 66528037642313) (lf 936842187357421610) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11745222795) (lf 3391821) (lf 846767996659007526) (lf 11745222795)) (node (lf 91277957943849737030778894) (lf 9297915701458217795608) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 46734814781461) (lf 12482838586) (lf 46734814781461) (lf 46734814781461)) (node (lf 111225898279995991998988336) (lf 1044943972181205062) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 7896026202252887867526) (lf 3219847) (lf 936859778536783920) (lf 7896026202252887867526)) (node (lf 1531963) (lf 7822176177757792567324) (lf 1531963) (lf 1531963)) (node (lf 138003542139035) (lf 1080987063388209224) (lf 138003542139035) (lf 138003542139035)) (node (lf 66528306077753) (lf 7231871351402665394188) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 221207) (lf 11544059948) (lf 891816087560699964) (lf 221207)) (node (lf 56630151028807) (lf 117659019165736) (lf 56630151028807) (lf 56630151028807)) (node (lf 1153045214564942032) (lf 1004423672578670604) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 974943) (lf 747678905225494548) (lf 974943) (lf 974943)))) (node (node (node (lf 4765048839) (lf 3326251) (lf 801730900873592868) (lf 4765048839)) (node (lf 102816082665643) (lf 123158389325896) (lf 102816082665643) (lf 102816082665643)) (node (lf 8191291231262545068174) (lf 9150548925446248644652) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1080992019110461608) (lf 7248535600) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 5570453523) (lf 3293523) (lf 846770192460939306) (lf 5570453523)) (node (lf 1369155862660497448) (lf 100065759117336) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 16443482325) (lf 119860592590926) (lf 16443482325) (lf 16443482325)) (node (lf 7718199347) (lf 990906273606893648) (lf 7718199347) (lf 7718199347))) (node (node (lf 1946378259) (lf 756694357796782104) (lf 127550597431344) (lf 1946378259)) (node (lf 1126003273486450842) (lf 102265050841116) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8389369947) (lf 9298167932724164952142) (lf 8389369947) (lf 8389369947)) (node (lf 16712016057) (lf 990868890009862156) (lf 16712016057) (lf 16712016057))) (node (node (lf 6509830169) (lf 11677319203) (lf 8117504248913009967172) (lf 6509830169)) (node (lf 1035945575395639430) (lf 9298086847040151207976) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892515) (lf 1004413777510744084) (lf 1892515) (lf 1892515)) (node (lf 8658067553) (lf 7231952420594004721684) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1138699) (lf 3424567) (lf 882795694166409252) (lf 1138699)) (node (lf 33538124898341) (lf 981902379597906006) (lf 33538124898341) (lf 33538124898341)) (node (lf 132506252353743) (lf 117659421818926) (lf 132506252353743) (lf 132506252353743)) (node (lf 8389533805) (lf 1004417078461595704) (lf 8389533805) (lf 8389533805))) (node (node (lf 10182981046451145187346) (lf 3490145) (lf 882798992701292586) (lf 10182981046451145187346)) (node (lf 93694038668630720082395158) (lf 9297978751853001097240) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14430134423) (lf 138553095848026) (lf 14430134423) (lf 14430134423)) (node (lf 13724918087124272316500) (lf 120953527591004) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 15944730714125) (lf 1080971123154092056) (lf 8117513246216660074546) (lf 15944730714125)) (node (lf 16980091037) (lf 8265069172313467502620) (lf 16980091037) (lf 16980091037)) (node (lf 139103053766869) (lf 9298167939321234718810) (lf 139103053766869) (lf 139103053766869)) (node (lf 16846250203) (lf 8560172032700990390284) (lf 16846250203) (lf 16846250203))) (node (node (lf 125905692598437) (lf 589891) (lf 8117504250012521594950) (lf 125905692598437)) (node (lf 99740291233317385788735498) (lf 9298275998224501112872) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7852564549) (lf 1004410480049553444) (lf 7852564549) (lf 7852564549)) (node (lf 3195139) (lf 7748542319452104507412) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204363) (lf 3391773) (lf 7453232293481722200100) (lf 1204363)) (node (lf 1384489) (lf 16643981347) (lf 990902975944425546) (lf 1384489)) (node (lf 7315529797) (lf 136350985551916) (lf 7315529797) (lf 7315529797)) (node (lf 16040911015) (lf 936839988334166054) (lf 16040911015) (lf 16040911015))) (node (node (lf 11610988683) (lf 3227975) (lf 9003056033251550101540) (lf 11610988683)) (node (lf 103915460010125) (lf 8264843990133075312664) (lf 103915460010125) (lf 103915460010125)) (node (lf 133605361377491) (lf 9298167915131978907694) (lf 133605361377491) (lf 133605361377491)) (node (lf 8855513644349823500462) (lf 1044957722250641476) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3691192343) (lf 3178869) (lf 891820483057057840) (lf 3691192343)) (node (lf 11511308765289750265880) (lf 9150566928849641881624) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 136354475983000) (lf 1080977167783411784) (lf 136354475983000) (lf 136354475983000)) (node (lf 16712130803) (lf 738667307924226060) (lf 16712130803) (lf 16712130803))) (node (node (lf 121508719730837) (lf 11274616867) (lf 8560235107285029503032) (lf 121508719730837)) (node (lf 5704851525) (lf 9150359772062875484200) (lf 5704851525) (lf 5704851525)) (node (lf 1827031) (lf 846753702135431180) (lf 1827031) (lf 1827031)) (node (lf 1153060609606975708) (lf 9003001976861882023948) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1613957) (lf 3162407) (lf 891802890870849572) (lf 1613957)) (node (lf 12416524455) (lf 107214866546746) (lf 9003056058540317540434) (lf 12416524455)) (node (lf 100949364644900102929465358) (lf 7896134299634698403884) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 108807751488355205487820872) (lf 122607894986800) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 13892968591) (lf 3408207) (lf 8560172046994641551398) (lf 13892968591)) (node (lf 131403384938639) (lf 774702703623634968) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327672045589) (lf 123157785346106) (lf 64327672045589) (lf 64327672045589)) (node (lf 141303419314385) (lf 936859779543466058) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1261038684137005078) (lf 3441021) (lf 1098989367538040880) (lf 1261038684137005078)) (node (lf 94905178124558541550665754) (lf 9150341751067296202780) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675210) (lf 8043735292514105196622) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 13872528070710125199416) (lf 7231889365801174908940) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 516119) (lf 94562832187427) (lf 945859283089244220) (lf 516119)) (node (lf 47834057990151) (lf 138549740404776) (lf 47834057990151) (lf 47834057990151)) (node (lf 876647) (lf 122604942622732) (lf 876647) (lf 876647)) (node (lf 2105583) (lf 9002758786880050085908) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1630343) (lf 3506479) (lf 828752498637864996) (lf 1630343)) (node (lf 102816082649227) (lf 138551552344136) (lf 102816082649227) (lf 102816082649227)) (node (lf 1712209) (lf 9150566939844758159404) (lf 1712209) (lf 1712209)) (node (lf 1925227) (lf 1004411580500721714) (lf 1925227) (lf 1925227))) (node (node (lf 14161191059) (lf 3424599) (lf 990885382684278826) (lf 14161191059)) (node (lf 63225878470707) (lf 116558433779736) (lf 63225878470707) (lf 63225878470707)) (node (lf 16443416725) (lf 138552290541646) (lf 16443416725) (lf 16443416725)) (node (lf 16443662515) (lf 122609506025552) (lf 16443662515) (lf 16443662515))) (node (node (lf 6107389979) (lf 878297595049787416) (lf 7674674294856513683506) (lf 6107389979)) (node (lf 33539064438813) (lf 119857237147676) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725987057749) (lf 8855419056655101018196) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389615723) (lf 801717706734059532) (lf 8389615723) (lf 8389615723))) (node (node (lf 417827) (lf 878301994572759086) (lf 8117513256112264724548) (lf 417827)) (node (lf 57729796874311) (lf 9150539916047970631720) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990851) (lf 1004418175557320724) (lf 1990851) (lf 1990851)) (node (lf 17249050873) (lf 8560117993903508357140) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 5033517067) (lf 3277113) (lf 891802893421166628) (lf 5033517067)) (node (lf 59926403964941) (lf 1135024766928781398) (lf 59926403964941) (lf 59926403964941)) (node (lf 131956429430990) (lf 136351119769646) (lf 131956429430990) (lf 131956429430990)) (node (lf 68726792429613) (lf 882808887433527356) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 86321931657363) (lf 3195235) (lf 8560226092389193351210) (lf 86321931657363)) (node (lf 101717107957927) (lf 8264979098121896673304) (lf 101717107957927) (lf 101717107957927)) (node (lf 118211661586583) (lf 136355548954736) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664576213) (lf 127550597431391) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 51129237020685) (lf 878297595318222876) (lf 846777892263657528) (lf 51129237020685)) (node (lf 516143) (lf 8855401011470265925660) (lf 516143) (lf 516143)) (node (lf 123709890928797) (lf 9298240000213807661152) (lf 123709890928797) (lf 123709890928797)) (node (lf 68727329366109) (lf 7674755338759085572108) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1026913085091496068) (lf 13826023502) (lf 8560235114981610897478) (lf 1026913085091496068)) (node (lf 1053962173398212802) (lf 783720897994670124) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15638241477) (lf 936838888822538276) (lf 15638241477) (lf 15638241477)) (node (lf 3293443) (lf 8117504222524730900500) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 286727) (lf 3178773) (lf 8560235087493820203028) (lf 286727)) (node (lf 56628540203047) (lf 14362894422) (lf 9003056051943247773766) (lf 56628540203047)) (node (lf 5436432453) (lf 9150368781461153497132) (lf 5436432453) (lf 5436432453)) (node (lf 1099005867796758692) (lf 1004423674189283364) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 11476787339) (lf 3506491) (lf 8117504231320823922724) (lf 11476787339)) (node (lf 59927477755949) (lf 1135026965952036954) (lf 59927477755949) (lf 59927477755949)) (node (lf 63228026216531) (lf 837765193034842158) (lf 63228026216531) (lf 63228026216531)) (node (lf 7584210991) (lf 891820484734795844) (lf 7584210991) (lf 7584210991))) (node (node (lf 117108257235077) (lf 3211625) (lf 1044928579286925354) (lf 117108257235077)) (node (lf 135801968320663) (lf 1134990677303164952) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711950551) (lf 1008906378532159542) (lf 16711950551) (lf 16711950551)) (node (lf 9298276040563618513108) (lf 666609713886167052) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 85837127663781805736280076) (lf 878301993364799516) (lf 8117450199120411656248) (lf 85837127663781805736280076)) (node (lf 2097336) (lf 9150593952646429409308) (lf 2097336) (lf 2097336)) (node (lf 9298167940976811344028) (lf 1004384090159480844) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 114852675792889672658419772) (lf 9002920912068589207564) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 7158066364012550996100) (lf 3359007) (lf 6789167521225479897124) (lf 7158066364012550996100)) (node (lf 57727649128487) (lf 16913031292) (lf 8560235120479169036368) (lf 57727649128487)) (node (lf 7315628101) (lf 8264961094718503436332) (lf 7315628101) (lf 7315628101)) (node (lf 1908841) (lf 91266713640998) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 3408201) (lf 936839987327270950) (lf 1171471)) (node (lf 846771849111306380) (lf 92369177608216) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8929206032956583854226) (lf 116560447045686) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 62129722695761) (lf 1004413780866187334) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12282175639) (lf 3375481) (lf 1044942872669356080) (lf 12282175639)) (node (lf 101717107875993) (lf 9150666008041444212760) (lf 101717107875993) (lf 101717107875993)) (node (lf 104576584825608357357961242) (lf 1080980466318344264) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577880247) (lf 7453223273088327909388) (lf 16577880247) (lf 16577880247))) (node (node (lf 990895282651873420) (lf 92369916067880) (lf 7305793462074738245692) (lf 990895282651873420)) (node (lf 125358554259650) (lf 8264925063722461151272) (lf 125358554259650) (lf 125358554259650)) (node (lf 12987084341976450695200) (lf 1004411577950584844) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056887) (lf 7231862348601457147924) (lf 1056887) (lf 1056887)))) (node (node (node (lf 13221666949) (lf 3424553) (lf 1044925280483147812) (lf 13221666949)) (node (lf 15637749925) (lf 1135014320964337722) (lf 1099005860212736104) (lf 15637749925)) (node (lf 131405666967751) (lf 9298086849239174463532) (lf 131405666967751) (lf 131405666967751)) (node (lf 136904835915945) (lf 114354578513968) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13959807116) (lf 3211601) (lf 8560226090190170095654) (lf 13959807116)) (node (lf 26941189365801) (lf 9150359763266782461976) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295916693) (lf 14362001480) (lf 14295916693) (lf 14295916693)) (node (lf 1153054011731804368) (lf 1044946171204460618) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12416393367) (lf 3383707) (lf 1098992666072973360) (lf 12416393367)) (node (lf 138001394393267) (lf 8264916049926136627228) (lf 138001394393267) (lf 138001394393267)) (node (lf 1810525) (lf 9150548944137946316878) (lf 1810525) (lf 1810525)) (node (lf 16712130745) (lf 828739301008605196) (lf 16712130745) (lf 16712130745))) (node (node (lf 1826971) (lf 981891932693938220) (lf 7674755369545411149892) (lf 1826971)) (node (lf 98531217785703672605851654) (lf 1008898681950765096) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925349) (lf 122605479002132) (lf 1925349) (lf 1925349)) (node (lf 2023663) (lf 945837291111579668) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13356032135) (lf 3326257) (lf 846766897147379748) (lf 13356032135)) (node (lf 8633913990596238000266) (lf 1080977173353726030) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62127843434569) (lf 9150666019036560490540) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040943819) (lf 97863783407666) (lf 16040943819) (lf 16040943819))) (node (node (lf 14161436819) (lf 3473755) (lf 8560090984400371990570) (lf 14161436819)) (node (lf 837769598262853778) (lf 136349643374616) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9003002017000365523092) (lf 119861129461846) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16309182643) (lf 1044950569250971730) (lf 16309182643) (lf 16309182643))) (node (node (lf 12550627475) (lf 107212584845336) (lf 7748515314347014651954) (lf 12550627475)) (node (lf 12685107357) (lf 8855256896282189807644) (lf 12685107357) (lf 12685107357)) (node (lf 8389369941) (lf 8855419057754612645974) (lf 8389369941) (lf 8389369941)) (node (lf 8255135803) (lf 8560117989505461846028) (lf 8255135803) (lf 8255135803))) (node (node (lf 1351717) (lf 1080971124630487086) (lf 9003002007648207601732) (lf 1351717)) (node (lf 1477237857751474244) (lf 8855419032465845207080) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 7315726437) (lf 122605479493652) (lf 7315726437) (lf 7315726437)) (node (lf 17249018081) (lf 7674728321559367811092) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 1204357) (lf 3375385) (lf 9003001981259928535060) (lf 1204357)) (node (lf 100617059377319) (lf 15033720928) (lf 8560226109981379395658) (lf 100617059377319)) (node (lf 6241738821) (lf 11543314476) (lf 6241738821) (lf 6241738821)) (node (lf 7986798663) (lf 1099000915631702052) (lf 7986798663) (lf 7986798663))) (node (node (lf 13624500363) (lf 3178821) (lf 8560235096289913225252) (lf 13624500363)) (node (lf 59926403915789) (lf 1117015865977405536) (lf 59926403915789) (lf 59926403915789)) (node (lf 102158438002440724053245970) (lf 1135002771931070510) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194319) (lf 936856481008582724) (lf 16175194319) (lf 16175194319))) (node (node (lf 954848893111279762) (lf 3375473) (lf 882806686598234160) (lf 954848893111279762)) (node (lf 1107986675685179542) (lf 8855364980474223640600) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 15101239449) (lf 9298122883533751631926) (lf 15101239449) (lf 15101239449)) (node (lf 1135041812513980628) (lf 7674512144379207122956) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 103914386186389) (lf 927848736091652124) (lf 7674737348549831868472) (lf 103914386186389)) (node (lf 614467) (lf 6715389554328785485864) (lf 614467) (lf 614467)) (node (lf 1826911) (lf 765688908842614796) (lf 1826911) (lf 1826911)) (node (lf 139105067245789) (lf 936825695555420172) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 4630618117) (lf 3522847) (lf 7674611236765148987428) (lf 4630618117)) (node (lf 57728185999397) (lf 927848737836482614) (lf 9003002014245277368400) (lf 57728185999397)) (node (lf 12249052440094292082700) (lf 927836086473392172) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 57731273269289) (lf 882798991828877354) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1171591) (lf 3539273) (lf 7231925408891845099558) (lf 1171591)) (node (lf 26941189316623) (lf 8264898033328603856920) (lf 26941189316623) (lf 26941189316623)) (node (lf 64327672045651) (lf 131953610063926) (lf 64327672045651) (lf 64327672045651)) (node (lf 111225898279995991999184976) (lf 1004418178912763974) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 12282159239) (lf 3473785) (lf 990900775847247920) (lf 12282159239)) (node (lf 16711622825) (lf 6420223628153316507676) (lf 16711622825) (lf 16711622825)) (node (lf 121510733439131) (lf 1117010363385823304) (lf 121510733439131) (lf 121510733439131)) (node (lf 9150697582724241866934) (lf 738667311950757900) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 270351) (lf 1008898686447255592) (lf 882808888305942588) (lf 270351)) (node (lf 1026937276495052932) (lf 11274879016) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 17248821469) (lf 945832893937762316) (lf 17248821469) (lf 17248821469)) (node (lf 1007727) (lf 8117306064141126238228) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4764852231) (lf 3162411) (lf 7748434241857140441124) (lf 4764852231)) (node (lf 32438747504683) (lf 117660831105096) (lf 32438747504683) (lf 32438747504683)) (node (lf 131405532717199) (lf 9298113870836938735660) (lf 131405532717199) (lf 131405532717199)) (node (lf 136905372803241) (lf 122610311200816) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 3422724115) (lf 3195219) (lf 990883184735125542) (lf 3422724115)) (node (lf 1369121227842879528) (lf 783709902878392344) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 117112149942421) (lf 16643981384) (lf 117112149942421) (lf 117112149942421)) (node (lf 8255348851) (lf 1099000918181838922) (lf 8255348851) (lf 8255348851))) (node (node (lf 12416393365) (lf 3506559) (lf 1044956066809086000) (lf 12416393365)) (node (lf 102816351084699) (lf 6715398554930970476572) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555816989) (lf 9298140911126400680014) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249018089) (lf 909804095509233676) (lf 17249018089) (lf 17249018089))) (node (node (lf 122056126677134) (lf 1080971124496269356) (lf 909834884116725828) (lf 122056126677134)) (node (lf 1035945575865442498) (lf 8265069178910537269288) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1925351) (lf 1004410478975811604) (lf 1925351) (lf 1925351)) (node (lf 2105473) (lf 1098959680723877908) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1384581) (lf 3309875) (lf 7748515306650433257508) (lf 1384581)) (node (lf 33538393350187) (lf 1008922877850550356) (lf 33538393350187) (lf 33538393350187)) (node (lf 7584096337) (lf 11677532206) (lf 7584096337) (lf 7584096337)) (node (lf 15772246187) (lf 1004410481391730744) (lf 15772246187) (lf 15772246187))) (node (node (lf 15944596496389) (lf 3408225) (lf 828755797172748330) (lf 15944596496389)) (node (lf 8929061901273685835922) (lf 7600878297068635340824) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12618104422856248573974) (lf 123159932829786) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727597867093) (lf 1099000918718709842) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14698373275) (lf 963877532842246168) (lf 8117459203021131530290) (lf 14698373275)) (node (lf 139100906021021) (lf 1080949679992668188) (lf 139100906021021) (lf 139100906021021)) (node (lf 123709890978005) (lf 9150666042126304673878) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980598971) (lf 7453367388276404027404) (lf 16980598971) (lf 16980598971))) (node (node (lf 88255274378863047984037892) (lf 13087752250) (lf 7674755370644922777670) (lf 88255274378863047984037892)) (node (lf 7181393995) (lf 9298167911833444024360) (lf 7181393995) (lf 7181393995)) (node (lf 7852630117) (lf 1004403882979688484) (lf 7852630117) (lf 7852630117)) (node (lf 2105569) (lf 882786898073387028) (lf 2105569) (lf 2105569))))) (node (node (node (node (lf 1204359) (lf 3490073) (lf 747687701318516772) (lf 1204359)) (node (lf 8486285992611741450374) (lf 16107462768) (lf 945866979670638666) (lf 8486285992611741450374)) (node (lf 6241738765) (lf 119858310889516) (lf 6241738765) (lf 6241738765)) (node (lf 15638257863) (lf 1004410480183771174) (lf 15638257863) (lf 15638257863))) (node (node (lf 3020136461) (lf 3342661) (lf 990882085223497764) (lf 3020136461)) (node (lf 103915460059301) (lf 85772107743256) (lf 103915460059301) (lf 103915460059301)) (node (lf 133605092925651) (lf 8855419035764380090414) (lf 133605092925651) (lf 133605092925651)) (node (lf 16040911055) (lf 990899676537126980) (lf 16040911055) (lf 16040911055))) (node (node (lf 1237015) (lf 3482023) (lf 101162317971504) (lf 1237015)) (node (lf 66524279136297) (lf 9298122867041077215256) (lf 66524279136297) (lf 66524279136297)) (node (lf 123159665344664) (lf 954876376337989704) (lf 123159665344664) (lf 123159665344664)) (node (lf 8121147447) (lf 9002677717688710758412) (lf 8121147447) (lf 8121147447))) (node (node (lf 121508719730843) (lf 774711505823563816) (lf 7748569360841078079544) (lf 121508719730843)) (node (lf 1663171) (lf 7895981175048344272936) (lf 1663171) (lf 1663171)) (node (lf 778319) (lf 801717705861644300) (lf 778319) (lf 778319)) (node (lf 141304224719037) (lf 945832894810177548) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1155205) (lf 3260709) (lf 828752495148138532) (lf 1155205)) (node (lf 101716168335525) (lf 1080963977066709046) (lf 8560280157574954451026) (lf 101716168335525)) (node (lf 44535523139655) (lf 1116987273641525292) (lf 44535523139655) (lf 44535523139655)) (node (lf 66528037642281) (lf 1004423674591936554) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13892706443) (lf 3457357) (lf 7674728331454972461094) (lf 13892706443)) (node (lf 96218744414351) (lf 6420241640352802766872) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135158293) (lf 113262180548666) (lf 64327135158293) (lf 64327135158293)) (node (lf 111225898279995991730552880) (lf 108858899685446) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1253401) (lf 3375485) (lf 945866977925742640) (lf 1253401)) (node (lf 33539064487979) (lf 8043537106642709839900) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003407855819) (lf 1135030259721961544) (lf 138003407855819) (lf 138003407855819)) (node (lf 13872528070710259515496) (lf 8560036924712169029644) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 221199) (lf 13087637548) (lf 909830486070214716) (lf 221199)) (node (lf 43435608825863) (lf 123156577386536) (lf 43435608825863) (lf 43435608825863)) (node (lf 843877) (lf 1044912086343999500) (lf 843877) (lf 843877)) (node (lf 115457138689183988937637950) (lf 7231871355800711905300) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1171591) (lf 3391789) (lf 7674674287159932289060) (lf 1171591)) (node (lf 96218878664843) (lf 131952334995528) (lf 96218878664843) (lf 96218878664843)) (node (lf 8781650092566125297806) (lf 9298122878036193493036) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1117020816129425576) (lf 14966161456) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 10134659219) (lf 3342675) (lf 882798990016774186) (lf 10134659219)) (node (lf 1369155862660481064) (lf 102264782405656) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 14832803989) (lf 123159127523406) (lf 14832803989) (lf 14832803989)) (node (lf 16577896691) (lf 1004423677142073424) (lf 16577896691) (lf 16577896691))) (node (node (lf 1946378251) (lf 878294296514854936) (lf 1099005860212703280) (lf 1946378251)) (node (lf 1126003273486385306) (lf 10469572636) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 6241869853) (lf 9298239990318203011150) (lf 6241869853) (lf 6241869853)) (node (lf 9445854497302812360888) (lf 1044912086343614476) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 303139) (lf 11678277678) (lf 8560226106682844512324) (lf 303139)) (node (lf 8486466157489704943750) (lf 8043735271623384268840) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990891) (lf 936830092729516052) (lf 1990891) (lf 1990891)) (node (lf 8658034801) (lf 7674674278363839266836) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2885787659) (lf 3506487) (lf 9002893903664964468772) (lf 2885787659)) (node (lf 24741897609229) (lf 1008923975214694486) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101206735) (lf 119858445107246) (lf 15101206735) (lf 15101206735)) (node (lf 68727060930605) (lf 1004418177973239864) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10182981044251920580612) (lf 3514795) (lf 8560181056392919564330) (lf 10182981044251920580612)) (node (lf 93696104730989123407855638) (lf 837753098406936600) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16577650887) (lf 131956428636256) (lf 16577650887) (lf 16577650887)) (node (lf 13724936101522781798484) (lf 122610311331932) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 51129237069845) (lf 1116999920173121560) (lf 8560280139982768406578) (lf 51129237069845)) (node (lf 1135011022429847708) (lf 8855364982673246896156) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 121510733455517) (lf 9298239996915272777818) (lf 121510733455517) (lf 121510733455517)) (node (lf 16846250171) (lf 882782500026875916) (lf 16846250171) (lf 16846250171))) (node (node (lf 774711505958748292) (lf 1597512) (lf 8560226107782356140102) (lf 774711505958748292)) (node (lf 129207314800843) (lf 95669054717996) (lf 129207314800843) (lf 129207314800843)) (node (lf 7852564517) (lf 1004411579561197604) (lf 7852564517) (lf 7852564517)) (node (lf 3219847) (lf 8117477200926966628372) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335435) (lf 3440925) (lf 7674593222366639472676) (lf 1335435)) (node (lf 26940786663461) (lf 16644333688) (lf 9003002010946742485066) (lf 26940786663461)) (node (lf 5436383245) (lf 138550008840236) (lf 5436383245) (lf 5436383245)) (node (lf 16577781959) (lf 1004417077253636134) (lf 16577781959) (lf 16577781959))) (node (node (lf 10537246853) (lf 3260743) (lf 1098968476817391652) (lf 10537246853)) (node (lf 846771849111306380) (lf 9150287705672744402968) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 133605092909203) (lf 9298239972726016966702) (lf 133605092909203) (lf 133605092909203)) (node (lf 1974385) (lf 107759388057668) (lf 1974385) (lf 1974385))) (node (node (lf 5838675991) (lf 3277173) (lf 909834881834975280) (lf 5838675991)) (node (lf 1405189058262794264) (lf 9298140881439586730008) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 136354475966616) (lf 1135020364117164104) (lf 136354475966616) (lf 136354475966616)) (node (lf 16712130791) (lf 6789140486433576091660) (lf 16712130791) (lf 16712130791))) (node (node (lf 121508719730829) (lf 11275624488) (lf 9002956965054864048184) (lf 121508719730829)) (node (lf 4899512325) (lf 9297933724652820332584) (lf 4899512325) (lf 4899512325)) (node (lf 1827023) (lf 1004406080392364044) (lf 1827023) (lf 1827023)) (node (lf 1153060609606975676) (lf 1044912086612508684) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 10000375941) (lf 3211559) (lf 909817289648767012) (lf 10000375941)) (node (lf 128105521160359) (lf 927848738104918074) (lf 1098993765584830546) (lf 128105521160359)) (node (lf 100949364644900102929432590) (lf 8043708252224643252268) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 108807751488355205487820840) (lf 107758515421232) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1171597) (lf 3440975) (lf 9002893904764476096550) (lf 1171597)) (node (lf 96218677297294) (lf 7600833261072361553944) (lf 96218677297294) (lf 96218677297294)) (node (lf 64327135043605) (lf 131953878499386) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153054011731804368) (lf 1004417079669555274) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1261038684137005076) (lf 3473789) (lf 945870276460675120) (lf 1261038684137005076)) (node (lf 94905178124558541550600218) (lf 6420241642551826022428) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8191345281055680184474) (lf 8265096221399022469198) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905775554793) (lf 7674611223571009454092) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 778263) (lf 94568939323436) (lf 990895279363031100) (lf 778263)) (node (lf 56630151012359) (lf 9297978760649094119464) (lf 56630151012359) (lf 56630151012359)) (node (lf 942183) (lf 1098955282677751820) (lf 942183) (lf 942183)) (node (lf 2105567) (lf 765693303735009300) (lf 2105567) (lf 2105567)))) (node (node (node (lf 11208351879) (lf 3178801) (lf 7305757420083579682852) (lf 11208351879)) (node (lf 129205167055019) (lf 954876383787122766) (lf 129205167055019) (lf 129205167055019)) (node (lf 5436465225) (lf 9298140892434703007788) (lf 5436465225) (lf 5436465225)) (node (lf 7315742795) (lf 936846585403932722) (lf 7315742795) (lf 7315742795))) (node (node (lf 12013723795) (lf 3473751) (lf 1044928579018031146) (lf 12013723795)) (node (lf 11289668611578869858322) (lf 117657945423896) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 134705007206597) (lf 123159530176596) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880275) (lf 1098992666073096272) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537361555) (lf 10939990040) (lf 846774593728774194) (lf 10537361555)) (node (lf 68723570860077) (lf 123155772080156) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332555767837) (lf 9298140914424935563348) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389615707) (lf 7231952416195958210572) (lf 8389615707) (lf 8389615707))) (node (node (lf 1351843) (lf 878304193596047406) (lf 8560235113882099269700) (lf 1351843)) (node (lf 57729796874309) (lf 9298113868637915480104) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990819) (lf 990873288258060308) (lf 1990819) (lf 1990819)) (node (lf 17249050865) (lf 828743702544842772) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 9597722763) (lf 3309881) (lf 7674755351953225105444) (lf 9597722763)) (node (lf 33538393350181) (lf 1008926169741606947) (lf 33538393350181) (lf 33538393350181)) (node (lf 1728595) (lf 138550143057966) (lf 1728595) (lf 1728595)) (node (lf 8389500973) (lf 1004411581171810364) (lf 8389500973) (lf 8389500973))) (node (node (lf 117108257235091) (lf 3260771) (lf 936842188229836842) (lf 117108257235091)) (node (lf 101717107957911) (lf 927825091357114392) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798001593970114710) (lf 138554572243056) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104933028069) (lf 127558314983528) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 51131384569877) (lf 10469269532) (lf 7305793459875714990136) (lf 51131384569877)) (node (lf 17248526521) (lf 8265123215508996046876) (lf 17248526521) (lf 17248526521)) (node (lf 139103322218653) (lf 9298276029010826690656) (lf 139103322218653) (lf 139103322218653)) (node (lf 68727329366077) (lf 7748542315054057996300) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1026915284114751620) (lf 14227767331) (lf 8560280150977884684358) (lf 1026915284114751620)) (node (lf 981897982089117834) (lf 7600842279266732589100) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15638241445) (lf 1004417077119418404) (lf 15638241445) (lf 15638241445)) (node (lf 3326211) (lf 8560226080294565445652) (lf 3326211) (lf 3326211)))))))
set_option maxRecDepth 524288 in
private def p36954 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16d29bdc39526f54e961959376a6870e649a1533183c64cc29a7c5e1269d4c860ef9320a59b079496653a3808649da364c1e10d910eb602383aca74330749cfc36519814e7609c939b91e2204e4968812a733084c10c861d05854e5e34882c2a72b02c415f4829905207029c9c03307494e4607c9311a6220e929c7c4dd0e154e3606890cca71717443844847925a211a43ac92d10e94e2602f81cea70f1a44360538582c606829c1c6f527030e9444a89209f7b033c8664fb99f723ef29bfc4d7021d4df64058920857b1f3415e81cea6f7019c31183d6a6f302e405a8026874b0e2c1d253778e4642e6093830c9f734ddc7dc84bf21714dde25b84b31f6d4dd60589290a6e705640c25371896e47728efc4bf096e477a9b7c16d26db02b40e748db8fb216549b4848111c623944a3893b11da236c2d381ad09d94dae3ec855f26b2074c47c8185104b2234412536982ba1d9c2408526a6cf1dbc1a945ab8b2216aa9b2c59d0b3214529b1c6190cad4d86346868b0bc54d7e0938308a6bb16443ec85a70e6e4d6e478892b925a24aa9acc59103a6157c2d35357882210ac7c3530f8c0a4c3a9aad00f23ce12d491d50cd871600cc07b9311074942fe3ef879e9f7b3ef486684b5217d4d4e6f48eef096a3a929a8d12b1f9e12d48a6534f8ba6006c10c534d8cc201dc2e18251120621564458854a69703742535349a6824d129a3c59d0b3214629a2c05b04314d0e2cd859d09414d06310861d0f990b860ee82e0a67f0a1c1488f1ca67b1dbc1aa52d18fbe4b4299dc7e3070512961cc84a4a67300e40a68072a66f0e5430b83d2916347148e8843723b521664588858a66b1dbc1ab533382c6069a998c66f011e099a997c0a3018d07fe0ef860303fd4cb62f58642a6570b04984c6990d2a178a129c1db00ee094a7cdc7ef070d3e0667e8cf3261234027b9cf8126563dcc2088f9aa6573e04995840f1eed4cae20a8f819f0a3e042138f6ea65301140855327882e104c8f2532583b601f4129532383be0a7498b489591d62252990c605009207f298fc6030e114c760688031096e4a8c94e80f6901723ac405531b808207da98cc1e5024a037c10c85d105d54c5e02081fea62b1e6c989c4d50e154c4644b880d91162032987c04903f54996311926488af166423b80b308ad4c363f78382a6171fbc1c253098fa61d7c33a85550f161ad4983c93912762442982c0b1018d4c0e1ba93018fc60e1297fc6870cee1ad297ec869100d4bee3b487dd0f994be61ca859f0b3a0f5a97bc7450ea21f32434c93310d14bd60ef804503f94bce97985f70be647b2979d0750bde41da978c0e709510bde1bd82f6a5df17fc0fd52ed872a018405e83d6a5d701040fd52e9810a0ffa973c16502c20ffa972c59d0262009c0af81cea5c7251c42c52e191de207649d881c8ed31dac3b485e283f7077c0fd421783c2085a96fc085080149960f09264a5bb45142089134a4231fa419283869ee348448ec8f71238d4846908841308223e3a908d21108563df296dc15b0a513dc620c84111ee14b6634382cb0d6d0ace3438203056549fe2cf80bd24fd4b5e0428402a5ab1dc424d854091eb23dc47a52d3807e4a1401352d18d161f32967c59b0ef21f32966c6e701ce0baa965c6d70bc61c7c38652c9897e033c07c52c78bda07c2962c61100aa0f22961c08b0baa174c2e782692583059c01352bf8d221b1295ec1d7106207c295dc19f01494ae646c8947101d4ade3f9888ea56b172c2e283d2a5671df425e86f6a563075c016828f03e54abe1a481ce9217249448552ad8326073a955c77f0ded4aa6396813306190eae010800d075505060a081cea54f1b943bc82eca54b12dc06880f8a54717dc0f952a183a607042d38827128e23b294fc0f9253b20dc404c90d10114a6e08f8715253304f439d9297902e23dc498529589ba043a949c68f0d894a4634882c4a51f0dec08e871705f21cec4398947124d04562ff81f8821f0454007810ea51b1d0c945c74f0f994a261cb92888d93186411f830100c608620a1d285039e050c08546c38d861ef436452898cde023c20052878bc61a7436c87cca50b036406b81cea507077c11b81f6a50321a4499891ca4ff1a6c22b527d8d360b1292ec59f0d36116a483c1e524b921162cf84569003200442248a191d62282458c947121d226649988b08fe71fcc44c48b7922e22da1d6c3930759213e499884e91a704a40e747fb8ff6234a3fbc7f7120d21b63fd886c91371fdc44d527b8726136c1d45279872618141d5483f926a20fa1d6c601075949de1c985fd07550eb627283aca4eb20fc49a8850a4e7136c938c393075949ae9358f230bfa3cb241ec933107949be1c983aaa4db077c0ff526b8bfe18147ba4131825a04c4013412f825e04ac0135269824a048c01352678eda05942a0526580ce0862931c367070949864408947126d497e06d82ea8e2301ac03780268e171c442e4870a9e773d0c79d828f21c13d0e141828104da3d0a812cf1d209209f48124f31a13e412c1448f30a4bb036c36e82eaa4b705840b28402a4b349648ca842b2301496620c84132315495e0e281a683df075c0f7525583c21744172821aa4a71ee40b18354a4a311b4927c46f08c6346a926c05f00c6073a1d7c043075d492e01f8112a49309ec143828d2049) (ReplayFast.packedGroup 6 0x1cb49e084ff076202543ad88490f1208d436686270c7223fc67e86830d8121261ad875b0f121e2c3698289067a4e82319c6332642333c5dd8ae716c60744680939f25b6043c67180f11f9204fc7e185ad102a3f1442483df04694b6e9908ccf17762b9c0e88d010a0233b408f813d102a212411a863919fa4b6c9dec47b0b694b6e1ad92db0ade33cc3af93bca73f16649908bbb15ce07441ad90430b6a4b6c28d8ce3026603c409f8811103a06140a981cf015e00ec03952db83a20d6c280856f19da33cc08f815b0ebe04f4407881111c6207448b818707d210340498f70a0870d6c23d8cfd059a4ef460e8faf8ec24e7a319cb631a0215b43198ccf17762b9c5b181d11a020d6c8228faf19f21f549d588f111de147428f931526fe130440988a9103a247c39681330956412c7d2904309fe04f436880ef01da0ec40da811b012a061a7d7d04515ce2d8c68093bf26fe4b6a319cccf15ce2d8c0e88d0106b63ebc67c87d50aca4eac47888ed11de204c471881d027a04fc08b81b5023e032c08d80ef01e2061c6768ce30e5a4f0431984fea09f1fec449463387622b9c2b281d10faa4eac477891f11e222a45dd835b00ba01cc00780950d961d6c3c4878b0da21b4c144904f183a0d941764095944228742b287d508d602541f283e30fe218cc215891d0dea1e329e0c47f092a33cc3af85269f5f2d8c680856d199e2eec5738b6303a234041ad93bf021e338c0788faf027e16b4408881d031606140498159260a330463e8365058e30729dfcbbb15ce07442808ced023e04f44078811102a238c40e8915277e16d422e847b08ee33f466d87d30c7219d434286aea77f16b4269856f19e6056c3af8917030e1034209906ca77b117423d847719fa336c3e986390cea1a1435793070f154eee3c593b9923e23ba9dbc855105d4ed62ff81fca76723fc47653b180ae01640e753af8ffa20b29ccc68f08b14dbe2fa9382a6d324342e1534d8d1e1b1a9a4c03b03ed4cfe2b08cf8a64f1f5498ec56527554c662598fc2a5ff02d415f52db99c603c47d252d1858e0b3463e937519f9222644488f8a593093419f52c781ce1b9c17652b3902604f2951c1db26994a862c892a0a51f07849cc48db8e2a236a4a8c1e12691169e3ec85a6929f1f4c97f494d8bde4aca159c2cb0565252e18c928e928f166c9b7493b8b264da249cc419264d1dae3b592d0926b0a3499f4933824e4c62496c1d7263924963f686c4922f164c96d48f78fd60e1a475c031254523a60eb92c6911b00cc96442df83ba0b7a158c37d056109460ed825087eb0e3c1fa45a98b2216a21e1c38d07850f261c683c885f30dec17c420d83b20832104c1d90411082e0ec820a85f70dec17d42f586f60bd215ac37d056907c60eb81f083db075c0f641f383ae07ca171c1dd05c5123e1c8848e878b0e341e243c7871a0f1a1e5c38d0795122e1c8848a89270e44249448d87221232294c5930a5110f62cb843c904f22344134889911a222243cc88d10f12136446884c9033223440c41c191ee0702411c8f7104522e647b88b8918723dc46148ad91ee23a2445c8f71159205e47b88168013222c00448679116219a41dc88b107521c644588708ffb23ac3fe480591d6201246ac8eb11a9245648b89149183245c46048ab922e22aa42dc91710b5212648b884891bb24b446e48a9925a22a248fc93b1271239649d88e4916b24ec45a48839276220a42bc93b10ad23fe4a388fe8fff251c3ff48e3928e238a46cc94711b122ee4a388ba9103251c4404873928e21ca486c90d123d21f6486887c9193249446448b3924a22ca431c92510c5231e49a88c690c324d443048fb926623ea3f8c9330fe1233649988cc8f6f25343db494992a21eda4a2c9490f6d240e4a787b69203252c3db48ff928a1eda2e1c8ff0b8523f647e85c291f723ec2e1482f9206170a416c9010b85070641681c0905720ac0e04827905e07023ffc827038100263ff80088ffb1ff400447f98ff200223fac7f500111fc63f88008a75b011c270927086830de41a0433b86f20cea19ec37906790cfe1bc833e8a4f164c29344ed8b2a13b2275c59509d513be2ca84ee8877165c21d443f8b2e10fa248c39109214eae2c885a68b4716442d145a58b2216929a2c1e126890ebe1c983aea6970e649a5531783be4c5a98dc1df26354c963329324a5cf0e5c97352e9872e4ba2978c6e725e14b5e1cb92d6a56317cc95852b580ba4ad2953c1e5254d04560ef8114a5bf0e5c96f52c5871a4b1296ac59b25a94ea6021926ea4cf15e49335283808a4a0a93dc04724f507f60ef81fc83ef077c0fb41f983be07e222dc59f08b509860f1826084cb078c132426383c6098a9d3c397075d14f62cd853c87530e4c1d443a787260e9a202c39708090ffe1cb83fe87fb0e5c1fe525f83ca497a22ac59f08a9114e2cf845288b3167c22c44a18732128210cc1e1043108560f082148437078410d426783c6099a173c1e505cd0bae0f282ea89530e6425444a38732128a109c1e104250f561ca83d489ff167427f42ef83ca0bba174c1e505d10bb60f282ec84d3078c13443d7872a0f5a1e9c39507a50f3e1ca83ce87a30e541e84401872e1002201c3970805129e1cc84a68a8b166c2a245418b36150229fc59b0a7d150e2cd8542a4b70e5c92d45b58b32)) (q (ReplayFast.packedGroup 6 0x1fc41fa83bf087d4f4602d8216a78709941ac52cf814e1fb496442939a024b3c14953bb8faa158433f9397a77616a2149c45d102233e43ea80a706b611e46678cdb0ac20a4c5b1837106ce3074660867f0ec21e2c4a0893711ea22042d481ab25a30cfc126824f272d0a4e4088cf90ac2029c3f6809503ce1f545dd835b144228740e985a911da23bc42488bb103a215c45a891f183a07ac04b867f030e0a4c3c5843308621e340db86650f5e1d6c1ce843f0dea0ed49b452cf88ba029c3f68095102233e468087d506b60e1c2b092cf06e20d9c60e8cc104da0a0c3b0878b128224dc47a88810b5206ac19f52cf902233e468085611776029c3f68095043e08ac0f387d506b62d8c0e985a911e223bc4248875103a247c60e8377012e4b441638283030e31f43c581b502b61a443d68cf3259e0be41818cb0902320449e180a70fd60dcc1ba8c1d16c64f442da93c90af6338c667839d012e3d4489093d3806e0ea248bc3a9073a4482457c619042d204668093d12786029c3f5881106e2307433f93c9228920466808b6327a2029c3f585b5278602545dd835b070e0c4c66788af02a22b9c9bf8fc501e2338c269856f0a024484679815b0ebe2044313822307b61b1c853912d0d1e4dea457cccf014e1fac1c3831327a216d49e1809517760d6c11693c9183a0d9466081590ec20544573881183a2151c4088ce3073a03c41f38185104a22ba408c5470ade14046798ced023e04f44078811102a238c40e88ab122e061c20983e6a7a311ec05353cf823e04f29e6cced0a02338a9e5c57f0b694f265dd82c7257e31f29e1c0a70fd64b2622e8ccf08be4a4c66d51ef8d0a10f24a7c4b723a518ce31183d4814f029c5dd894f0fc633f467c846f0f7a1f3c1ad8d010cea15848f785a90356074c5b1837106ce307466082cd0ec218cc3c58c7d126e02c41618881259147be1ad88ef11e6247c48a878b0f5e1d8435a8cc1059a0d9460e494f8fde029a488c8ad128122e62368cce8f534ab435a46338ec2253c343824f121e4b8c4408633056108d60788184814f08d405386b986ea2d8a053c373183a025c1b98c1d06d233041ad8bbb19fa4f0c33c8ccf0c7211b4359891110ae0a4c1278c7d049a243c97180a705861a6432c91548d671ae43d486b2846b2eec67e8ccf0c7211b41ad8d010fa619d49e486b91232244447a88b9123e4f2c5b1823519f215843c5876106ce330211acccf177633f423686391a024f2433a87d30d72246447a88b91222247c9e58b6306b647bc3c587af046a3e028f7c54723de16d29e5ccfd1a0219d43e9846d06b615b43c587590f5e1d847c08cc102de0d9460e8097086610c41ce83e919c6150c2b78cf903a616a29e4c6750fa60d6c16682cb183a31f4058837106ca2d8c660856d02b21d843c58937127e220448a833f0d5e093434182c2846b15cc8a840a7814e02c463e8687049e0ac204ac09506ea08d29e3c0b105854f1601d81fca7834b840c3539798fa4cfe0589396846b2d8c11a8cf9199e158c11a8cf916c64cfc04a53bf82b2061a99fc1d3267e11ac2d2533f83a60d6c477881d06e60da460e8cc102b2025c0c34fa5806e229e04280a4914b10747a5484b830e4b842d4423596c64cfc11a850f278910be34283b3087d08d604a8bbb06b6333c11a85b50a1e142422e847b08ee338c6768cfd19b60e7431c93c30d0a0ecc1f088a5114e22a445d881d122610fc21d86b3035e06dc20c8186846b02542bd8ce3199e0e743cd8bbb277e08d47d29321037a44a489084251e9508d65dd8095277e15ec6718ccf073a15c4679845d08f611dc67e8cdb0c720fac1b98387183a0c4c04b8235085e22e442553bfa78633f423d92bf18fa0b1c9e0533f96c602545dd93bf267d4f162b48ce2a77f151c2da845d08f611dc6678cfd19b615a431c93c30d0a338c2808ced07660f9445288a91176244c21d84150d654cfe5b18ae7199e2eec04a835b267e4efc2da847b19fa18e49e19045229e4ed601d93b4a7870b349e0c37318394efe0e8857b0ae2338c67980f102b604fc0c293a1903a204299fc313070d4ab69cf85aa812b0254680933f012a151c6678d010b6a2eec8f7c45d08f611dc67e8cdb0fa618e434285670cea338c3578501122633b44548846a09705240e7504388be0fac1d991ee908f0ecc1f24633836e0cfa04ac095046705441c340959a0218cc67c87d515ce07549d588ef123e23b444088f1108e204c04a835b06e20d9c60e8cc10ec21e2c1c38ae717760c4c199813d022e06d408f833d067e33b416c82730e5a08cc10083108c6702546678bbb1a020e1c1898333208616646678bbb012a340431985b5032e15f49d88ce300e60e7401d803d2075410e1b88c1d0b324b44163830118fa410c05892ad26093e96287904b029a01b47d284bf075240ea9cfc8f512314b6e0588255272d025604a838692371a6c161484d8c324d12424c8ef103a23b4440835b06ca33040ac8761067e061c366c24d01260a8a04ac151012918ce23d847719fa336c3e986390cea1a1411a86b1109a246a0dec29d2635032e2fe83a6812b0c4c5b18d01066615b46678bbb15ce2d8c0e88d0106b618cc67c85910faa4eac47888ed11de204c45488471102238c40e891f027a04fc08b81b5037a047c065811b01de03c40c38ced19c6) (q (ReplayFast.packedGroup 6 0x58c99a53ef82be04040d2539ba73604fa9f4c50902214f862099128a79b1c943e653c987d64b3e344843c8dc31b843e652c98fda0e12959c04524d933b631c8ced17753e063218f3f8fee20ca729d25b08b533b61898201041e0cb46588ae7023a0be2487d30b19f1234e04a930a8d7322a41f244eb983a4b3c66044398aca1f542d443bf84aa1ee43de8357038a4b3a0abc761067d02560ab813b012a117435c819f08720efc04a443999f21fac2da409589d6055c09d809506b60dd43f6837106ce18a46808c1d19822b9c3b088d3033e16d421c8cf891a7055c1b38cc106e2307409d80950fda0e1c2759305018e31f412180ad049e098445bd02f21b60a0479f48ad8b3a234a275c13b08f633e404a815706b60dd43f6837106ce18a46808c1d19822b9c3b0843983aa4eea218c7ed0d8d0c7e45588f28207040c07e8026827733f445c843102ae0c7c2cc8cfd012a0d6c5118a1f06ea1fbc1b88367070e18a46808c1d19820c8457387d305920de43b08cb118fa0474058881f08ee13ac66d81af036606ac34288ad0276064c04d809f039e04c4676871b0872230c481413b81620c4c11e82bf058a093434a833f04ce22140b08813034603ac09d48ad8ec233f433a87d3063e055c1ad85470ae61e2c6798941115a4f7a40fc7ef0b6a067c98244eb99fa10c40ab8371183a0b2463e80b1012a0c7c3f7862915ce0e1c1908cb1023a0dd4680836719821d8433a87d3062613ac40f482191ba13ba40fc313198202541ad823d027a0afc162880f049a4cc43e18881067e054c0ae854319e513ae0ab83751a020d9c660876106b6151c959443988ee333c2178cda8863055c18f8cfd012a0d6c1ba87ef06ce0e1c6808cc106421f4c33a91451ca639543b08cb108ee336c3428f810d6a15cc487915111fe159c38d93cc863f33f40ab8cf9063e0dd46808cf919fa19d42b087db02ae0d6c1b38cc10ec21e2c4a088f50b450bee2d5939b0279055e0ab93ef19f21f8417d88b9259233f217dc15727de33e43f08ccf012a0bec67e847b0b6a15ec2b886c30d8a338c679864b0d161a3c1ce93c9074e4b7c9f08cda85f70bec60e8b6302ae4fbc67c80970fc2333c33c84310b6a15ec7c78ce3073a4f4c8ec4431a7de33e423b8cdb0d0a055c17d8c1d0cf22d8c04b835b0fc2333c04a83690c523e6c6608ae706260c840e88cb1023a4fc41648c7d01624fd421885690aae338c67985010eda33b41d9871b09de237c47088c110f210ec17c83e90402150c15f82c502da4fa2218c1d127ea05641bc8597030e207c40d88211026237447187ff116e04e49ef843101e233cc1f4843919c61db429e850108fe13ac67653f582b2151c2b8818719e6206c47193dea7e302540ab93ef19f21f843148ae71f360c84658811d16c60744189847719b60bec60e8097199e16b49f8856919c6140467683b30e3613bc9f9c8e1103204f29f8c0c51ea94fbe1df815716c6074c17d8c1d06b60da466081590ac6025c9f353ed8ac6025c42553eb857e0b149f4c69504cd4f9e0c3881d11de16929f2c1f127c720ec44b53e187d6471a9efc76707d614a2424c12f061d2046055843e85f70dcc0abcd0116c6204467c8849183a0ddc17d8cfd0fda4b2460e85650faa074c1ad8a21143a16a4477881d116a247c04b867f0866062c3c680330bea055a7d7c7790a8918a6196838685f70bec18fc471199d0bee1ad85650cee0cd43ea81d30b5223c447788f3102621d440e891f122a1e2c3c687ad0f5e1d743af875b0d6a1abc67982c90b3605bc63e80b1039e045c66785e903a602545108a1d0c5223ec2e1887b123a21b437a82fb058a1ef41c38313065a2b9c078813885f7025410e835b0402083c65882fb05f20b8c18f80ed02aa0612424cd01102233e45b18faf109233f29eec0a1013a009a9edc5450a8612542c648498aca1f540e980950fda0e1c121884927554f661d9871b27af04842774faf96c634044088cf90aca1f540e9835b08de19d42d488ef123e3ebc3c54811812a204447b93d588f6092436153c9818e01bc056926f08023dc2408c7ef10214b4605892cf84aa0b0a408cd0119fa19d44088b63012a0d6c9678c1d06ee025c1c3832125a245147c782c918fa02c4037823d014a097415f52d196c611dc66d891119e61de40b785ad0a86150494492cd06b14b3e6808b630cea1f4c2b6809506b60e1c1b28313065a0c846608ae719621d840e8811d25671e2c959893c922319d43e9856d02b61d7c1f5878b122214a24a1c81f102604e244cc78b104b20944a14811812a22e467e87eb08ba23dc667845f19b61a3c12486c68d73117406380b319b6117c66740a7851e3cfa04ac0950d72204467c856303a64b3c053809506b60dcc1b48c1d1982025c0ac81871036207444088ef0b521e9496843bf88d6333a149c117039d07ae13482a283d302c499741b7824e0c3a04acd0105264b3c04a80a706e2204467c81b7183a1fb42b093c9228106de1b383711776067c6608c1d260a031c63e80ad058e093c13090da812b2874510835b102233e468092cf16c6074c3ea85650b52029c3f6809503ce212460e8bbb03d607a40abc7d503a615942d488ef123e22d440e88ed1176025c33f93bb0866061c0c584310f1a1ebc3ae875f0eb606dc0aa8157097e1bd448e889911f6) (ReplayFast.packedGroup 6 0x51e636e82e8a8c351840f854778bf61c32925c19b249551d60418260a53b03dc94e88e8a8e718041d35471806251be07b929d03e151b61ed860b265951ae30b83d4a8d31b5406a848ea8cf037408854658c0213641d3546383e6518637a945f921a20daa2ec5c9001e07f2a2dc03d24dd516636986f4a8af1b6c9a554558076180c0fe545380b6084a9ccc479273151461bc876111fd4f8e9f181ee893f17441e9849ea89f078c0f082c0893f127c27f544d8fda18a2370c6e50dc1512e3b0878aa89318049d453bd8fd64ef2a23c6fd0e0a4c22967c0ab259d51163dd87c70d81510e38a811f09dd51060b787790a81333e3ea8cce815f02b4057802682bf05840af943f80da01a4013433d82b21d8419e543d8e560c42a1dc54b07d61184906543986e20e12a1bc71b02420be2a1ac32f285150ce16293eb0f7a498aa18c565030d50be08f871509d9221643a8884a85b220c4a2542b907620ba9dcd3b90f1950a63f4838691330d8444c48f991e223cc49589150e761ecc35748798b56507c43c88f8a5a7020c0f192d2a84f020c052542588e211945bb542388d22dbaa10c1d302b6153c9e0d3c12755503e18c940ea83f0c6408e871705f13d1e7a3828f0512411a7a3cf5705063cb278fd41f1e8e0a0c78f541f851e0a2481b541d9ed20a0482e541ba13645541408f9ea83318ec4a5535d8dde4d72a0bd33103c61514045816904ce17640135415826613fa550c54d154132c63af8cb0a827075409e54118e2a1ce2612c11d023e3092a07c11d27f948767b98939239610ac90e540d81ca03840e7540b8c720f92a04c4950a392e0e2b085630a962e0aa03c03d00e550161449096a80715842b18aa082331f6c08c5401801a4ffe00a8072a7fb1f6417dc1d505f54fee3de8386a7ef002c00a80a4a7eb058c0e753cb8ae616d29d0c16306ad495692a93f48567099434982b2a7371a6c05e8458918b0484462539784ca021c04180c6a66b0dbc99a465b82c64cf232cc6dd0e19041e32c85c50cb503fe07f8107004d33e667c816905cd4b463e18540983b1a6c60e4cf9a59a33e417452c18cda099a953c1d308de10e292bc75f0f15394e09e881710ed34064a1818a970f15842b68b8699fb0bb495386e70a8133e6372854099e71f04953830c99db04ac1844ce3918223ca080c15f0202068a66dc55d03aa333e9d593b90f11330625484e699631f549cb4c7d87320e5c29f4c1d817a0b12462c71b05ed06069d081809043208445f4827904e23125ddc169039d2d8e3f785b495cf1ee43de854314470714422420f86420e1c3dd87bd041d22660ac87611132061a412c8250f11246e0e28542841f083c16281c9061d0d061b2834081fb02f448d4095812a03f49648cfc943f00e49d8802691734ee49d546b3807a0ea2159c66f1089095e03284f90c3e0f5207ec8b901f904fe0e880f1027e4e840c1411983a603c49cd935881fb046404a92c907020e1407e8cfd0f7a095a08cc2b3183a025408c9301259234043598cfc922f02b406342b38566046404a8a23143e028c99781c5015a02bc0d08039004e040448b40fd812a0acc0518119265e07140d08a23143e02bc05680fd15ce03ac92b854726160e141c08cf90f9e0c4c0ea939b0b5128860b592c0922f338c08c8917199d243e96e912089d7171c2eb870c85670acc04a930085672d8c08c80951a020acc60e83630cfe46ea159cb631a0213ac487856d012a28841b08cc126160e149648381068233e43e78cfd062631f42d482cb11e22eec40982b29443340408c8095259233f433a91ba89d7243c04a930b259233e42758cfc921f02540e9890e943b23944774933a7c60e92146d145051a4102469c7e127951ace33b9144877f19d48a24341877e0e1212cc8ed0b5503f6036802702be03f40d041198232025496441b182be0584388411991a606c467c8cfd012a0e041c287bd0f7e04640e981d516c62b9c1968bbb05960b3463e8c1d01620b0c12c82c4823302540d883850f7a0e0467e811904af307416682c9177631f405893f88237027c972411999fa33e43ed809503624c0468085610b5223bc48f88ed11c6220447888130cea0e143df87bd07020c4c5118a1f144228744998b630d6631f405892d105860b14660824d04ae08f402d87610f0a0964573833305e20c040e7815302ca057c1a08cf3004e1b4c294802907e204f408d811905c21fe643687f884b308f4191926504b124ce3ed8095260234042b085a911da22041c287bd0d6631f405892d10586330442cc24d02af05640ab46b38fb602549808d010ac216a4478881307020c4c1658bbb05670cb41908ae727ee32c20d8ccf90d66075457381d316c606c40d78cfd0fb602541c09303070a0c8c1968d010f7a1efc6588bbb0cea0acc63e80b105860b149328259183a446c1af8cc102c6494c49981ce84b302c40a38259039e394c23e42b38d0e0acc42c86b48d6733f43598cf88f5f057c0b080268d6713ac5b187db012a0e0498183851a021ef42b086750b5223c44798875122a1ad435987b30d0a1a1c66d8c7d01660b146768cce89d71f6c2b185a911de23cc48f8915012a4c041c28d010f7a19d435a87af0d0a1a1c3c58cdb18fa0d841b180b309d54fe611e82c482af0d840ab53f7823a04f29fac30505d54fc647288bca66b)))) (q (q (ReplayFast.packedGroup 6 0x10b42158e4f275a39024e6cf012ac212247164805851e09dc71d44899e021f2c3df85990b3e1b042448de7084a11f46ec44898f961efc3608db9100a1224aaa84e51dee10a475044e5885610b474c4489aac2079c04982a32b6e20c4140802d03ae16742cd859f2ab60ffc1fe8075002a19742e792f909ca1aa46298c5b188627342168ee509123aca272c83b0bda075c77b8eed1d7210a41c8860b1d4220bc27286d11e0920166dc84d72b6e20e44028281005a16642cd859f07fe161403a817301313c06aab953309ae56bc78055b986b60e12adbc02d0bda0a0411681eeab6b11f474855b389ae5632ad8c19d0b0956be271958cab5b3ae49bd8e28aabf06742cc859b09c6557aad5c3db07be55a475555a98c1a182c6f5937b1bed54cea998dd4ab431cc4a3655878b321674abdc1510a3954ceabc958689bf16642cd84df2af654caac3c40d1bb1555eaab95869293252409c55898b3a167c306860b1b8a4dec6e85557ab12555c26d8f00aaaf555c21495a0ab4f16742cf860d0c16386c9bd8ea6ab4b203c09e4827904e10f24a4c8191291122624483bd0fe1568e0068266ab43105c746559f8b3a167c306860b1c2e4dec744559d845a3902acdc0390296566611e959780b601caacac59d0b3e38ac9bd8ebaaa7716742cd953aab2755cc77255579d8a563426d84131d313c063df87c91e02555aac8c59d0b3e18343058e2526f63acaac4d5892b1a561aac7c04b0b3a167c1e8558d8b321674ac5c14d0a2d4e7e1408e4c8d6b4e7c35a558989ba561e6f084171ba9561629194e6ab071b74ac0c0db05d953ee2fc94faaaff00ec936557d8b36167c9745533875e16640e3859b075a54caabdc79b0b050f1e02a8611078d55be269956eaaf31f2c3df85990b3e1b0423e557787fa55d62e3945aaaaf16642ce85169dff1d5c28e4ee9a6b61cea764c59b254a1bdc0b995569d3b1b4c37b4db99b723b2477f8ee908223a72aa8c29d2aa155ce2639530aae3171c133556b80ba4be2774c7c50f7e16642cd94652ad63ba42c1858506ea1e7aab7c7c50f7e16642cd85830b0a55b60cf879e9e03053c779c75726c93ba6ab594a31dd251947808eff1b723b243e287bf0b363bcc3ce84af1abf148c3be8d5eaad736e47648eff09a6105477954a38986166c2ce84a326861724a5155698b3a167ca95556789a60e9a267c4cf2a61559626183a6aab716742cd859f07fe0ff400e85d7095136e62cd859f2ab64ba46dc5563854a5512ab0c59b0b3e023c3378404aabf1e6c2c3555d8dba0bb2aadceff08563a74aad84d32aa9556e2168ef2aab31e6c2c455578ef6162293cc04924f155562cd859f07fe0ff400685c724e1554e495873aaaa3180c98b554f8b3a166ca97554d8b3a166c2cf83cf07a2173c00a8404aa971f143df879d06e65512aa4c04709b6044254dca9b2a922c642b28b1eaa93153c2ac8b24aa8f1efc1c35545808a07faaa1c6b70b51550636893aeaa7f1f2c3df86c08d6f4e7c35b553d855a082aa9dc0dd095154e63df83849b3316742cd80c901a2033c6d88d990dce12a2a98c59d0b3654c2a9bc0db265154d636d9342aa6706842c2553181ba128aa97c39925e154b66d3937b1b1954ae02e83d0aa531de40b78356a84b158439c935b2755508e1988386954307840ef824a8c67019c31945a78b22157437785a726b61ce254ed42528462da254dca9b15422a72a93c33504cd549602a820aaa470a3c47555178516545aa90c8cd100d547e46a886eaa3b1f1c35f551b8eda14f2a8cc7290bc5545e0bd929f03e554562e78216aa2719bc20155118bce534479f81eeaa1f16b423e550d8a3e5414a85c7e50f9954262c181650b19541e0b28544aa0b147c3908516aa070bf410c550181ee1bd4247813709d21cc428d54ff8e5a5052a7ec5c70b8a11041e98015080153ee01a81f2a9f3218c42054f7803a0292a7ac21f03dd53ce295934aa9e30b8c44683610ded53be493873aa9db17dc36981f105c221a441854eb8e9a4c52a74c0370149539e06a86d509215396a4e890280f71d34385404d85c621c4417400983b201ec0268008a5fb033c01980f725fa0b82400c801112d538e30b9486a9c300cc07c54df907a082aa6ec4b725571b4495542d1855a0b42a6dc4b30de9536639a86f4a9af175c17454d5907623a2a69c28f03dd534630586a729a1533e30594cea9a30f7432054cf87ba53363568640a9971b6c25254c981a203daa63c6c50ca153163a58650a76f19949db9324a92b098ca4a8260a9874a5c09c54c18a5612827dec4bf1f7952d601a94b503e152fe3ab94bd8e6a0252a5dc7310c7d52e62eb8708a96f3cfc31f54b590661fdca3654b38ce623eaa58c93303e152be398870ca95b19bc0478268a957526424754a9a8be2532a53cf3f0c81529633088faa5eb08dc97a54a3801e49c2a50c5cf0801527e06886d1091d3e062f68f8111d152762cb80ab03811fd644d87f4a53b033c94e549b8922526646a8838a92f188c033821aa92b173c00a821aa92712ac9385491808e13841d4548f8ef61632a46c4412511522e30583c2a91314ac96b548789e2521602e83d4a90716b428b43af8c020ebaa40c4df074d51fe36d8706875f137c1d7547d81ce1b9c177490b8bfa516a340c90b0d0151ee024860524e14df607b937d0de9) (ReplayFast.packedGroup 6 0x12fc37a4f019c3217a4418888f123a3c0401881f1045e39c43178e89097e0e949bdc63b0de93c0648e88311c3217a431685c50c4e1e0c79f803903e200d4744862f1ce21cd4a4986f49013386431685c504724f12316c62d1b923c04738956b0f7e1f24313937b1d123bcc404537baad64dec7348eb988563ae29bdd56b0b36167c9748ea7080e03147554e5d896e1bd2316d56b1c32016c0bf87cb039a072c3e481dd05b218b418682190436087411c8df7058617b4ab08ea7071e3974aca937b006207c4418848912421b541f688faa6535584753838f03ba020c994829b10d2077447d82e30cba549a9bdce19047237dc2f68e43043a07740bf862704a61e0c7348d7912421b54994819900e24a52994d5611d4e0e3c73f827f03da20c447d865f1d71397673887bf0f92189c37594be8c5b55ac70c8e451cba18b46fb52bd847a016c0a880729cbb4af406782f11c3208f402d859d0b3617b40188e43045a07c4a76883110725654434880b1cba1b2c36a89212a6a12a4255800f01ee04dc03952f997d611945e84f3f845a390a6bbc5ed045a35dc79f81f0a57b3864313959b0f053c06ab58f009d5f08e4a2a4dc98b3a167c75745bf8b32167426c874d0a3105fe305860d0c1205fc2df959f2ad63864317c151007a56622dfc60b0c1a18bc2df84ab097e12d4aca9535124116fe0bf860b0c1a16fcaca874d1b91397617882fd1cba033c1704dc9ab0e05fa2dfc62f0066182c306817f0c1216742cf85bf1b920f3c316ce1902a2090c01d95968b7f16dc2df862c8c5f182c306817f0b6e16fc31381f70f063724ab98d9f006a2484aca84b30c5b18bc9c183a50c5a4f92317c5b70b7e18ac3179460a507517c0f84f019c3208f402d95029dff066c2c24eaf9cba4dec70849218b3a167c711937b1d5d2026a5f959482ff1efc2cc859d0f92189c4048eff10124a0caa7860b2ad23abc780958925f24af406885bf0b3216740bf883110722334405849101f2155c28b84d52b2105feaa7860b2ad205fc7574701845e07c20bfd2f9257a0344306860b2ad2386402d85b70b32167428e85170e061c0426a9591124203e40bf817d1cfe39a401b932300e6372410e81f0924316fc40388cd0922152c2aa8cfa90134a0caa7860b2ad23abc780958925f24af4068860d1ce216dc313813701ee202440588371126248499495951de6567c1d2862f03e2372403894549de7136477953298b6e16fca6c4ef38f7e1f24a398ef2a5f3182c30684ab096a12dcacf94732b294af695e80311b914af6306860b0c4e07dc01580331cd2567c30293a8a5071834305860903961f241868f012b124af470c92830062372497ac23926894af6304956aa5071824ab58f012506072c3e4830d0c1a182c70c86090f96073402d821b05865584ad387bf0b3216743e486270a3a145c3ab84d909aa567c2079590a50756240e587c9061a182c30686090f7e189c09b95691c3239749a2821d0472372494e84ab26ca1d5ca9a94731d5e12d4acf4f01829a16642ce8f0109ba145a780c6270f7e16642ce87c91dfd39c62ce859f1ce24dec7094e8583ae013447d8003257939a62ce859f2a59391611e93449c5b00d4a584dc98b3a167cad44dc7810609926cfc74d029e13749a34d7989a254c23c1c7831bcd0fb62cd859f07de0fb466a4d778bda08b4a66478384a6361c2cd859f0f06102cabc8dd89007166c2cf808508091e0e9748dd483ef1e0c0fb86030f7e4c8c1c241f79006379c40181f71aee373a0fbc7832ade07da6bbc8030b3e1e0c2cd92e90822375264bcddd2a5e3722401c1f70f06066c2cc859b1006161262dc4371a39200e26b81f68f0707dc12995b31b0d133e0ed85e7294907de3e287bf18b607dcaa587a283ef316c12981f72a8e133ca9c87cb0f8a07343df81c7053a066499181bd25060b141bb85c70b9218a4190932924be00749e144cf9b721f2c0e687bf0b32166c6da8dbd0efa1e0c6e08d9f0c06551414b92f5058636443608d951b1a0ab43548c970a9a32620fbcc5b04a636e43e587bf0d8207dc7168d77099e200c6da4d778f7e166c6bb86a91b7a200e14e8384899f38b4135859d0b36371c3548dbd10060a7414c957d1d0a38ec7668d7903b60e3c1cc92f1099e54ec7348ea10d960cdc2f593b69b8f16646e34e2d8b36167c6ca8e571c9e10549748e4483ef07dcaa34dc78a9635f20fbc045048607da6bccecd0a463bb262dcde11bce094c6c3859b0b3e4ba420a8dd4939b152c6bc4489898a54d2129cf0104a6122462d8dc709a627326e3d5551399316e1298489085a37824e6c42b1b9d201626595348913094c78095b30911139626b8731029a4d1a244c48909c9094e7808db91bce094c2f584891d41094e6dc8f011bce0264706955b1dda558471d8c5b1006024c2cd859f07fa19742e384891d4200bc129888f074a10a42598ef71e0a557cab1425383b6094c13592b28913136caaa40999e0236e44e684891bce200c04c955b1dd9200e2ce859f0c1a182cad640998132558440285ed03ae166c2cf82530cba0ff204cc0772ac2201401685ed0b36167c401883103de08bc73c8039029602640b983ff003a042a129c391109e23ec12986d50da20cd473495831e09316eaa68eb907b63a8426d958c891312246e38f010912166c2cf83fd0b8e)) (q (ReplayFast.packedGroup 6 0x98a2dfc00701320f6c2f586270b7e00d43208d9b04a60fb41d28897107656dc71e46418b7e00d404c83db0bd6189c6cf878307da52c22dfc00703da16fc7578d8a8b7f07b42df84848c5b05ec07c45bf81320f6c0bf85eb0c4e094c01583ed074a22443fb86430e62561a11bc00701320f6c2f5848903da189c6d8825300560fb41d28897107608dcadb8e4c846f3abc701400781321224003823707da00cc2df8e4d07b617ac1d288910fee05fc2cc859f04621904a67869f08fa3b4a2dfc007091239dc1e4c74d2b0d08de2f585990b3a189c0fb87832ae6367c26e8e031cee08bc1e440078132189c003813b046e1e0c6cf8e0d1cf208bc2df42378276001c31682371c1918b604c83db0bd600cc1f683a5112e20ec0f88e0c8b7f17ac2cc859d0c4e1e0c26e8e0d079352d4398814d0a3108de1168e5682773abc0f6400783da001c09d8603008208dc0fe413b8c4e001c6cf8783006602641ed85eb07da0e9444887f7112e20ec40680d10e9a024ca9c835b0c4e1f2c3df86c10b32166c07c83c9027618dc272ccf119ee120e3ec9420879305fc241400783da001c272822f04620f22272c1ed1c7a08b4242ceaf1bdd0f267578dec800f02641ed85eb02fe189c00381f707da00cc1d288910fee1904a6886a9018a392a003c09907b617ac0bf8627000e0f243c18033074a225c448883b0fee120e32086a903e237b21e4c4dd2b19001e04c862707da12b43c18007006a381c0a6819b2529001e25684ab07b617ac1c6817f0b3613942df87f3090623ec00383c909022822241c59d0b36120c2428ce68b7f16642cd883103e23bfc70344e58bd6197432f88031bf63b1427294b483db02641c6817f03961f2431381ed04a607dc3c18d8d1bd655cc0eb85ed1c4618b44048d9f1c260c3c11789071c221b544498e1710da07c471488310b7e23ea449c62703da1e0c1298d8d2ae6388c3169465101338ac25984af1c2e55bc712462d8c4e07b43c182531b1a07dc6f595731c4617b40eb8099071a05fc3168e2b0da2202470b83db10da0e9444788fb0b7e38a2404ce2b2ae6388c3e287bf0b36136cabe956f1c363894714879d1abd18b631381ed0f0607dc6f585ed0132367c709822f28ca385c1ed886d296107b604c83ed1b9207b470b85eb07b643343168e2b1bee0fb404c81ed1c2e0f6c313886d0bd60e9444887f703961f2409b93470e621d34a368e13061e0c54653462d9bee0fb404c81ed1c2e0f6c313886d0bd60e94449890d0c5a388c6e486d1219a1bd409b88089c3300349364df787da02640f68e1707b6189c43685eb074a224c4868897101a18b47118df71c4a135471586d10b323b226fbc1ed1c2e166c2cf840f1c364ba4714842d1b1907b6313957903da134c7128e1f0812386cabe8d8d084a38a20f6c3ed0132167c0f68e1f07ba555470d84371a2d18b61f680990c4e528c70b85eb10da0f6ca518e170b3a166c1cc92f11c2237242cc8df7098a38ac36990cd0c5a4e0a6fbd4a31c2e16742cc85152a6a4d0c3988e2b0d964e0a6e4c59d0b3603440678e232a5e3842490c24300e521b6019803503ee37aa1f6c4ab07da54d46e485ed013216642ce8921096a37dc73b822f10d9248625583ed1b9200c42f68d79013216642ce8df71cde08bc0f8892110661fdc2f6817f0b32167c321863f07ba1a7cada4df78b3216743a681510a310fb66e480311af212ac2ce859b07da385c75284b71d2a0e6497884a32686396c06485d11bee3914178959d29d937de75287bf0f92189c3ab94bd1cdd0fb66e485ed03ae35e425580eb01320e340bf85990b3a166c2cf84bf26a638ac1cc92f109464d0c73580c9003a005c2e886cb0bae101476783ed05c20bc410c821d10db2484a5a43ed90da0fb42e14dc99af237246fb8e191bea12fc7074e19895603ac2ce859b1c32390c25f93531c6638aa721c4ab0b3a166c70b8e951c6708dc251945d2685386625581cb0b3a1f242cd8e331c2e386474a4e33895603ac0e5859d0f92166c25f93531c5638661cc92f126860c342e892f49bef372425595351c063abc7114dc99af212d425b8df51c2e3abc7524d7989561aca490c7310a29202639893468c5b1cc409b851c8b7f197432f88031c35121e06d8112813355a404c8eab03db189cabc4099aad2372473f8e430d5a1efc22e86270f961b1c70c88090c5a173c0bf8eaf1bee17b404c822d04fe39a44018ea703da16fc3c141ed871e075c2ce859b0b3e35e44908cd919d633c40f683f3090e50aa6e4d5691c861ab43df845d0c4e1f2c36388090c5a173c2cd8dc904a61e0c7348d792abe200c4908eb31d4e148c6784dc9aad2202470c8eaf1bee1efc22e86270f961b1c72185bf80621ab40bf85990b3e336467b84651aed0266ab488090c5a174431385ed01323724018828b02f6545c0f984ab107254d4405892101e612d409b8e890b7e3bca6e4c59d0b36032406884a91241202631685d32b2a3724ab488089b9316742cd86d10da624849788dc8901320246fb81d71c32016caca85e90c5a17542e985d10b9e05fc3138f011ce2094c3c18f3f1cd200e4a9d880312423a9c1c888fb0cca38cc04180270192036c72193291b9139c6aca87bf0f92189c9d694bf1ce14eb64048df72b2a00c470c85e91c8608b40f88837121a18bcac38e890e62) (q (ReplayFast.packedGroup 6 0x1aa48ec55bdab7e56f2ae2c69b08f9570e6658b5709063322829c69b0f9613e470d80150172414aae0cfed1c26404aadfc6ad0d564042aded0010d523ffa364c6c9039d56ee02d805906210cb61968c1aab6b1f640ea85aaab5f55cc6cf432d865a4feaad6d09b20fa0f6c83a55a980aa4272400c80103d90cb619694938492524aad3cab705962a8aacfd59d05962fe4ac58c02ab3b2e3c5cc958b823a0beaaabcb8d05962fdaa96c06520a74fac95782be865b54b42e385c52ad6414c10e823d28560cb4354907b2042015430880c51e5a42741559556a4eb49d4105546190862284962432daa5a55ac829942b047a0cbc190832d043a426c83e90230c165184ab7c6350129518602a845d0b8e171455e8c21186e503c61984770d3a0aac84ed58b0415414ea96956b2846171c2e294610d52030c0628f2d20a6427401e92a3262a555e34e84430832420a98ac7cb272a4c5403981472ab2073a98ac7cb002a555c9d852a38f861f2c3de895100b60c8c039509d8c0e4c542169094a0a7031479680c3285641ec1c685c90b8e17943e187cb0f7a0c9419889512a76408482986112b2a1804a03909d002a4ec4369955704ca40c415692a2aaaf55bc9ca5461aad650ac2e385c5213641f40628f2f2b3a555c1ed869d20ea110ca3086b2ab1b5634842559d8f861f2c3de8b910c6e089c61b9023064a2542accc301043156563a68606ab2319d461c556bab221aacab55591a1361ab4845558d882e425aac5c84110c60b3aaabc5c70f96426c356908b285641f41ed9075007a18bc0a89556ab13134c9e955738102064c052556f86924faaab5c6a921111ae635c88beaac7147428f84c329fd554e5c995531721557e18f85aaaab30d2404593eaaaaf01cc9ca8015276255561a48266aaa70ecc5cb554d8fb23ba2aa5c31906362e3aa9dc7cb05d60ba41a280df039d54e633a8c1eaa670674087553181060afaa97d39d0b554bfe221928925fd54b6a5293faaa4f4a14085552381661a72a8bc57b0f3954463b393b2a9b3171c9ca894701060d9c05254d3812a18d46074d0183a23402774cee90b5553462219288a99f135428f54b5a96a16aaa66c7170e7541aea669071082a41aaa66c411084e4202a5ac8f10e2e554aa58c05d266d4d6e9ad85aaa94b090c9a454a38fae1c5c489c6af0e7624ac489549d91e6245435754938eaa041aa37cb9b173a18d45c85461a10a105c2699096a8bf47b491184131f454bfe34e92ff0801517633f8bf2a8af047c17d543180ba0f4a790cf21050e0a147974f219e420a24833542b888e4ad2a0ac5c70b8a5052a11c7bd0709506e0678484a82b0ae410b93e5802a09929efc2cb18694ede1c793b6a54709f495153c98bd253629e1c02d2a2d169e3e885a699631534658529d80624a729dcc5eb296949560319254a76b3d1ca0d53ad83a650c266dc7d519b537ae0718dea92df074c4b745bf8a9e16fa9ccc02d29a54e4e01881f083db17ac0f6539183ae548a9c1c37d29394d4e05593c8a68f05749ef442f88ce10ba40fc81f261547ee13e91fa9d93090476453298fda0e1a6cdc72d1b350cf61b0833c8873074c21c48eb83ae23aa721c03b1c8513462689456a5eb02cc9cc52678b36499a978c1e103c643f687e82ad218d4bbe0e280c6a53f27ec507846513e541a61ee83df20d125a64b2845f12d14a56008801326c148ce02188a6a3f701dc3308250a0f314ac2014f3fa7d60982780c0451dff06740894ef3807205340884ec98bf61d2c9b14ea78c2618543e64e698aee39a273fc71705ed39e6041807f058539c62d48ce3087d39a624a8e409c9b1f6c33a93b9254d390e12392ee9c8305942a04e3d862a504a719c7c70f861ba49b04e258ba6172c328449f802e04b424f4e238cce101270dc61b07a5385e03081ce9c2712e425f900a9c230f6c1ef90789bf737ec1ed83d9246537ee90383df23f537de067813a9be318341054def848e4ed26f5c1c71b931b841764d9f8b3e02cc0e74d9b898a50524b7c54f275525b64b6896f0bc5357e337808f0af2100a673c37326012eee34985e2941302342998402928f020c13348978f7a1f0c3ce4893928e50fc436c59b177520263f49422900711ec06345bf82b616fa316c1d3030916fe0e9818689131f64a0844858da60b820f6c3db272502660be813a800f001ca3280991d4104ee018929f03e10266003946501323a4409d80c51b4504ee003946503da04ec6fa85ed10060fb401884891d2a12140f78839101603442cc859d28de03e409b817d0a2e135474c4099800e51942cd859f0c4e02641298da308164ba47464099800e04eca328df5013207b40189511090b0a0c7204237979a2f642348bda83db07b4757800728ca56746fa40078132189c2f583db000e08dc24285bf0c5a08bc09d8df11b16094c015817b07da03449c8462d83da3abc2df8237000e200c04c83db0bd60fb401980d1074a225c406883b03e237c43168d8a9007189c40445bf8c4e202409d8803046e001c04c83db0bd60fb401980d1074a225c406883b03e216fa404c5990b3a1e0c26e958a900707b47578485045e08dc003809907b617ac3138d8b04a600ac1f680d1074a225c40685bf81f216642cd81732ab216fa242c3c9090916fe6c5817d1c0d12160f684850b7e08b471e46418b9e) (ReplayFast.packedGroup 6 0xc842e6818b27f60c4c03886832c1a2b0c5638abb0fb611c431a87170e7624c449788f5111624542d183e7084e1abab06d60d08e23062b06d60d1856318cb07c11d0fb60beab06cc192c17503c6055609a1fa1aac86982ad220d581e04080851b3e54b422a525988d2503a7b1d2591ed23d7c2088f62ac0b07bca04c83510c60b5a7b6d4090a3d3cd679a93151ed9580e30883caac0305bc0b384a6abff134c93d84c32016034491b55fd89a647faafdc2ad219157e61248f9aabe304cc18755ef89860ea2af6cf9f0d5a3e3aaf0d3030e15252e3eb894aaba300d40f855959e72082c7bd54dfa9be20c248cc88b1231082e1db83b50415549688390f507b643e2a0acf9f1eee0f6c7bd53ffaa760d629f2c6ad220d1a063408834a62b1844a92484b918610fa0c5c32d03164c54425828105063d0ca0a8f39043e2ee298ac84b05020a0c7a194151e72087ca91942b1ef6015430880c30f7a0e141c381e70bca0b24105883d10624c5408393b52be24ffc9515315a82a1ef41c283870b8e179419893ff00e64c549f253ff805207c2425c84b043e08b4a91845d0f7a0e1c2e385c52b2a4ffc34e93d108ee110c63095d106260c941988c29158a047471e82fb0f4f203c3d3959f90e60be29ffd52328561ef41c283870b8e1a6c951800d00da00f4af084012b3e4ffaaf0c1e72b3e041c19995ef0c0d567e0f39090ab2b212c10f822d2a4611743de83870b8a0b2caca869b08ee110c60193d10fb6567cae8c10721a63cdc20c90c4ab3f0c4c19283312b3e569aacac84b043e08b4a91959508f9573ea9c959da4423e7c20991e8ab2b171c3de8385070e171434e92a3001a548c200803d018656540f393eb06d24244083953921a556563e187cb0f7a254419293ff820e42862d68f73127248848e684272435212ea918b9b08ba1ef41c283870b92171c2f285c510961a749e8847717321f6c8508b9d27fe054455153ff97320c4c3e393fd2b3a045c1888d9f254f038c97650a197321f6c18983250662567c551484b8f7a0e141c382ab25460b3c0148861106607ba0c5c32d10960a0c136818b043e4ffc2e385c51b8e4f44850418b83164a9c5dc41ab8f7a0e1404d819303554a9e196884b04da0a0c2e382c927fe371c5d3846f018a43fa848c7552b29212e425818ba1221ef40c58386a1231ef41c285c70b8a026c0c9819f03562d8c23b869c9097306c3de838506b62e3404982cb21220dd41b493ff167e300c5fd87db03a611bc2b18159109542465c682cb065a08b42e2868321224ffc59f8c0918061f4c33a92a708de52729ffc7bd070a57841c350918f7a0e1404d81932aae06ae3de838701624244a19418b806e02940a893fe831306240d5818aab1b00c40f74b978a0e2e5aac2cf130d523c520c2c1b5030953e613f949385060a047b550918f861f2c3de87c72b320af282ac8751cfd02e61e980b9057d40b6aea80670d36386a813c4e90a39408628f851d098213fa793c273204d3c960b38710865b0cb49fd4f1b846208948104c9f812a32bc18c8ae491fb018c10c43f39e36573a196d4932846529419685c90b8e171464f821d047a01ac038806f205a4ed4af6860d06420cbca91942b01863c94a9d805507e623f4155869d086a11dc22195db2b5a1acc25584d30986147427483cb113e1fec82a82891e4e10547955055a0aa421484b9585212123f66f894f905a90fce19695ed00aa4ed430681d92846171c2e287cb059257443548df120aa210c41f88a111aa0fcc34e8265086a007404583cb039e13a409a43f39e5e1f2c34d9559039e0e342e585e52b1a13a409884f50796023c848908501aa1b5424983f311f9563628e85ad25125632a91c5c70b8a4c14a9180c6abef19fc65855cd962a0ecc58754d980aa37c2816cc9f00de08f4a1194a5065a171c2e280c529b21a742e38dc72b9a5724ab585c5205a3332afad4eb0c0e56be26983a8a05b0f74816952d2b5d40b6816827320f957ae9638310a8bb517483a4c9fa8460cb464f95eaa0d705840b58376993f327ca1594a50b8e17143e3815120d61a7423b851f0a3a579c3039407098657ce02c84feabe30b241668ba30c6a2ea2835d4a50b8e1a6c951800d007a181ca75906aabdf147c6cd851ca0d7100483555ad9e4a4ed41ed95ad28bb0a247914c9f8f861ef43e5832512a20cc4a5280c5276a030c22e835b0b8e17143e1874d0c0e57bca03869d002a11dc22182650d66574426984c3112e14f4a2e82c7044e327c33f9022a8bb2ac45f9945d17d62f9c0ea8cb09e4b3c94144907cabdf5294303803d0c5e4c52af6d02305123c62af5c5c72846578c2e2869d0166031c01b87cb02a25792af4c51d2bcf366c19955e580e655cc9d855e3a60a578601b92a2abbf00dcab952a381624a8c98a55dda1160a2479455db98de0b246664ba385920b345d155d982de0d62aebc67f1a7141ae835908520ea103c84b55cdab9a426aaeac067042d4be697c8bc8ab33018cacc55d39f621aa47d955d1a76a1aa4ae7d03304e23cbaae6c2732061572e84595c90512251c7945531816a54c278dc28904e63c6aae4d08b04e640baa8bc7c30f7a545a686c11f023a3432aacc1c52ab20afaae3c16f02ca0ddaa96c06509f20f52976c34505d9414e098851c87af414c34d87cb07ae4bb400a952cab7f))))) (q (q (q (ReplayFast.packedGroup 6 0x309460c87198faa0bea307c3252ac50ce630390912bd21c2a17ac313157a30cc5fe89bd185e30dc5c885910faa07542b0837d01560c942d48e71184223c4476811d040621d497188bb0ffe0be417a82b5087a0ce43078719276d58161f788faabcf1d74af2c2070099463e8cc918f07b6460aa12c0d102752d1626184fe8f17050c3c5864b168a11ec8e2c6c302852d160a1868f211a2d126fdcdfb23d60f748e2508d999e30625a2c78b0f7a0e1c1908c192c162ae23c5d42502861b0c2ff85fd0bf6189c3e8868f0d221a7c2e385e50b8a1ef496483870f160d6c18985b527a2151c5a2908d0e7a24a448f878d084a102c20e91d125be3de25a2c7bd0b6a0c4c3e8884b0ade15f428083fd181e2ae45a294b58f963dc401b95e4a84b050c23d878a968b117c5a28c3d2537074494d4c51ac225932425c6ef18251e2e0a1868f0f7a1a0c964838706b6212c361862715720c4c3e88c190ac207549d588f111da23bc454892b1176247c39d8b8d0f5a1e2c607846b27fa31440dd8411087a3042865c1d3296942368ed908d219600d410f9604999f30442328c0e90971ef41c3814325921a3c348868308ba1aec55c94a51096181c60c839b0fa215842d188f111522e346078c518c760f9a425c31306b61f44398877b0dd61c2c6678b991806310461980ab11be18ec628873d2bce24c41d8884a999f1f442b081d5199e1eb4a12564f892a53fab26d089043e431ab25c861106558461168227203d3d0e3e886ef2c210fce7a183f299b71c14a8b45a783aa169c37787ad19b5414e829878cac93530c39c56478686098ab22c71728a1590e3ec85aaac83582c04a563fa73a1692b1ec1330621569e2a284c10b192a96ad382cd05922a92b1dcad929462b52b1cc467294558de23894a2ac6b2d840788ce0ac672d040788c12ac63033c026562f98c60c6461352e1a5c24eaab16cb5301e2329aaabd557059a0b245d0562b8fb6515a1ebd02d07ad58a69fe8cf6ac4f56140525625a81e32bab11cceb0a023382b10c2c718f5587e97681cea94718d4a51561b81621ef41c283870f861f2c9518951001a4faab0bcc150a02304aaf6c3d920e5062e238818aa8c3518498a5595aa6211f49824d07823a1f5ca0794130d5a205c49894cc9a0b1f2c6408d070d3602c4aac8d05039e11a408b93fc91c311c44705523823a3cd2410c821087d237e1d9929d2a46237c0d788c1087d54ee7089088aa47047c9f9929ca93b1cd49fe542b82a21d5a470c1d52939206607584e689df04741d9871b09de237c47088c1103210bc0d7813ca7cb37ec8ed4e119c2241b294ec11f25394efe08e8e7ea6d3074c1ae93bea5cb1f6443c529d876643e638a84eea0a7247c494487983aa21e27bdc7db0b553d763ed85a2830307440c0813892271f5c489494b873a15a40788fea925f4da437b47f58c6a252a196c0970905062e31a949c828717340c587f500e22b642e687cb028602c43de838503160e1c11e9559039e171434d9431055601c43fa832d125e0a04141821d1eba2c3c16a885f107a4b94aca4f5d8f7a0e1c124943503ce3d74ab78f9e9ebb1ef41c3823d049250d4037807120a53ce61d991f8828717340c5806f0fea0cb44978281050608742e485c70b8a1f2c3de869d01660e1c1908385049254ec79c8f9f1e86548c7ae826304ca50ac931816b2bb6050ca0a8f150d6612ac94e4f398b9a24bc0c585c70f7a0e1c124832d04da0a0c13f8dc72c364f9487c4c83aab2073a3fac5cd065a24bc1408283031608742e28c8327f61fd4155869b05aa217c41e823d28624b9479c93151ef54b9611e806f016254c4a1980a48feb4fec64181370b9a0cb4497828104da0a0c13f81d7031617242e385c50f961ef434e8435016601ac0378249047a0c841c2953b21f23ce47cf8f432a463d74306826304ca50ac931816b00ea00747bd810b039e04d41c680551e2a13a401880cf0fea0f2a87cc5c70b8a1a740f38ccd049201bc03580b30b9a172c2e385c50f861ef40628dc72c3643c488383df07ba43d487c86012bea56141ea952d0f3a1c449728d9f02ce0dda641c5cd03164fec1978c8327f624bc16481370b9a0cb41408283031608740f385e50b8a1f2c3de8321070a0924af6869b016201ac11e94312ab2073cb0b8f391f3e3dec98a8843107a228441887cb012a07c431a8031258a3c54274961da50a04d2b0bc23d00de04dc829c5cd0b960314a98960d20a557b649782c90b9a0cb4140826d0506171c2e2869d2c2e586c7cf95ed08ee322c31a8c9aac3703146e390feac3324446645615869e073a641d3fb0b9a062c19793fb062617340c587cb0f7a0e1464180b1047a55640e781171e6a1a6c3ed82fb08d2330a641d3fb0b9a062c196892f2c2a0c8418982c9050209b414185c70d06320cb0bc45d0d5a57b46e39106990707543ed82fb2c2e04746415617a93a18d46375615a7f61734124818aac271c5c18c873aa93b1f6ca4e85aaac23159c3c6492f925e306ab03c0e3039d56160599606925f24bc6075297a52e04f2497c5cd03164fec197892e9e6b1f6c23882fa925f17340c593fb047a0924037821d065a079c2e385e50b8a24bcb0680c5285611dc34e82ab059e217c430883d106607bc01a8031005a3cd493d9584ac1b1ef41c295f516c524be2e693fb0316) (ReplayFast.packedGroup 6 0x33445a192c919f6268628e835b0f8607544d08e6919ea152c2d288ed11764d4c66e49a183aa2d942b180970b4a23b447788bb103a16fc0c38cdd19ea054c4d092ce96871f0c34187c718d2319462387d903aa16ac47888ed11ba22ec94e935310224b3c62b8c5f07620fa424a89f58a8a070c27f429582861aec22e87bd070e0c4c964835b0d22171c3e18b4926060da4131851f064a1bfc3ce8547052a52944fa4295ac6630640ea963f0b4a06d408e88ef052a2d0a5a4c2f5019a147ca1a8c1f0f170b1c5de432d98720b1c5e542f78f7a0e1c3e38369066604cc3c595eb09fd0bd60a1868f0d2226742e381430d224b2417a85ff0d760cb41b482f717ed2cfe1418b48865b050c34880cd18fd0bd60a186c302861a4406692c905ea117423d8bf70f7a0e1c189835b0d1e1f0c1969435064a1c0c2818c6f167e4c0c3ce85470aea31e40ea85a511e223bc409881d169e025c2df8c76969f2cbc5a78b51823a38f259fcc91193a3214649811d27b218b695c9412865b050c34880cd25920bd423d8bf70f7a0d6c3e18c7f26061c143ce8575012a31e45a6832d18ed0bd60a186c3028611ec28f943502861a4406692c908ba11ec17a862d0f7a0e1c2e387c30a3e1d34639839d18fe4c0c1b4879d021e098c4fa860526362cfc0788b4c967f3fbc1448f0a93eb0fcc84880432be918b66458c89191e07542ad930306d216945a88c8711de025c40e936885eb0d6c6018c091802075498183690ab6169459f963317f623bc0ac8295903a18b2066c14305ea033414a82c713ea192c5534c4595b22b6c56f8ad508be22fe05587b78242208214ac0cd0f6e050a066c143019a11ec9db829491730b1c5d78bb113b22eac5da873d815604744104295828603343de8387277a4b2423d82f50d1e1a442e385c50d0627d4313864b0bfe02542a382950cfe0b1c189835b0e7a22fc5d78bb113b214041e78f3917690a5618994eb0a8e3114141827311720a52622c31306b622e439e4b49a1fe09b484548b9933a22e214ac2951e611cf63e890530e7927d60a180cd08f61b0a4f8c45f19a527665d7845f17612676637845f18e122fe3778bb2917b0df46618ca319922d5c2cb80ab023a558a45cc6ef18de31c463988df0a0231d243cc883105106060788180873f11842358afe819b050c0668b49073d1ede3488ac8873f050c4ce80cd02864edc0a180cd05ea0e7c3db82c716922eda3dbc69118f10e7e0a180cd05ea1edc5a485610cfe0b1c0ea87d525920d6c34785e50d062ec405584611ce24eec2d4838d0eb61d7447788b5175e0ed41cf86c30bfe422a1cfc1d7050223ec2198831073e07c242bc8b928951ede3de83870626050c964835b019a0bd434786910d3e179463884610f6e087443c8c6e8f6f15843ea81d50d221a3c96487bd06b631c423085a911e224ac9dd87ad0cfe0e1c18985c527a21b0c31385ff0e764324845821f17510bde13195cb04da0a0c87f42959b8e40d2066c29515c60a543de83870626033419094350286117417a868f0d221a0c2c887d50cfe158404a8ad915922b6c56a80ab0e2e168c47888ed11de24ac45d9451116a533421f8ad707b6498c2198097152d0a563de83870626050c964835b019a0c84a1a821d08ba0bd43bd868f0d2217943e1868305ee19fc04a8a1118f2335c65687d106fa165c08e87170a3a147c4ec88bf117a230443a88570f6e507c73f875f0ec21d7415682070eb63a1467782951cd2025c5af49d9a59e4d4c1f48cef13ab571c24a854485ef17940a186910d1e0bd422e92c9019a50d43de838706420bdc189835b043a1dec34f87c30faa07542d5851d0a3e23b445d88790cfe32c404a940f194a32ac96795c7134312541f4854490f307543ea85ab11e224ac16a885f27761eb43ad875d012a27544ec873b0c5623ea17bc7bd070e0c4c6378ccb06b61a0c0ea867f27761eb43ad875d0ac207543ea85ab11e223bc43a891f289602546618ca313ea27c4055811d10f20bdc738952f0c2258c2066c0cd0286267617a869106732a9c1638ac8819b0bd419c814308ba1a443de8387064a0c4c06682c718f21c6408e8c6a819b050c5d78691174203345db482187661c6c41040cd86fa1ef41c3831302864b241ad832508ba1a3c2f286830b221f540ea85ab11e223b447788751176247c33f85612776512c3d6875b0eba26844ce8bb1175602ac21f811d0ffe0ed4a9782f7019a0132307c51d2c9e147a19cc1430d224b2435d868f0f7a0e1c199877b0b92171428e81330f16183ca5283388f171f2c3e395d507a60c4400b80612c3d0bd60a182f50f1611ec5a4c64b0d851e2e17a878b1692050c23d93b7158d2d260a182f508f62d2432491c49693050c17a93bd0b8a1a4423d93d10f161a3c3418b9d180e31141be80ab186e47142fe85ff08be2d246268c55873a41b410f90b69693165c280856f0afa315462e8b49023e558e1f5815b104f074441342f582860bd43c58095276f192436142f58f160bd4a1a809485eb1ef41c394a505e926f608e8c0a85eb1a0c2f281430d221a3c3c5845d0f7a0e1c17a89bd158e2b0c2b083250faa2aec0a1868f157e117484885a311e223749ec8ac10a061aca971c11d0e3130be08f8718937b050c34785c52862050c22e87bd070e0c4c35d877b0672183c19986b30a06)) (q (ReplayFast.packedGroup 6 0x22ec314868b0d1e1a346088bf713aa515c4088c15076222e4a7f46298876306a1dac47f076910ee3de820b0876555c3148ab8977f03c41ce894b0b5a3f9a4a4c697016611dc063806f2c4d222e2ec869c9097054c950443b8876082ca1a9556887702543de8385041610ec2e8869f0bae1a74059884b111611dc2da819f018d222e105884b0f7a555c5cb8c549097082c21d85d10d3e175c34e80b317d211dc06380372c4d16fe07896488877025461d87bd070a0e1c1898bbf019a1a0c21d930324c61c242df857d11162d8a2dfc7d706b61a0c6058c1f181a54e460987171096159ca258f030b7d10ee3eb8c3b0f7a0e1c189843b129212ac2bd8b6308ee303ca69961711b230424a4c0cd187610ec3de838506d21f5c1c38313177e1a0c3869633112e15c46058b41181a305c1bd811d0e2e07442c98767129110ee3de838706262efc341843b08da303a62ec46d2945315660c87d70f7a498c981838706261a0c2c881d518aa16ac4768c0b183e59146064c5588e2341c6104c3b812a2fa65df8c190f7a0e1c1898d0718152f8e0f081e506152f563348dc6977f082c3de8b972aad06160e893ab11e223bc409881d030a04e2472c8e512892eee3098650972f0c841c34b4f8d2e2eea5a4c7d10dde1ce2105c6910416306a4dec133137a53fa5a1c01300420292382c7cb250a0432105c705286a082a59fc49b1c812c7e3de857b2a2e0f842da84d9072e004c01080a521412bf61ce91e923ae16b48f1842d082a3dd496f91cc91871a6c3e39309093e1c42105c20b01290be62b792d484170be43c58705041e3e6c189820b0d06303c4db846d08760f86a23951684171c143de862915720aac382821d059e217c41e82f91f360c4c10787bd0c521a4434c80cd0ca21a0c10583a707c24c0c40f888b88ba10ee6058c0f2a72528a1f0c10f2c66303c31a839d1fd9082e3eb869b05561a0c6188c23187618d43fa8467299a082ca5189311116230c1f084110875236646c929c95a324ac27686eb282127564db89b50bc526f63738310887f126c37443b7807e04321dac6eb0dd10be660c8705286a303c3ed84710e0a083c3de8629043a1a6c1558683070e0c4c4de8abf158e2aec31a8717299a3ba44988927035e06b44618873087e0be41db83b5213926f610789bc93970b9c374495992b2256c2f149c99392272c2f149a1832a0292217c7150fb63ba439d81af1262230c2174847806e01ca276c71b02421f0c3e388dd10ea13b2413c1d501e24e749ac470582861a6460787bd070e1e2c1c283d71342209c382850d0d222b1455186390d362afc2338313019a0ccc56388c50fae2b0438a873b1262222c42347058e0a209c4d0850d0d3630440668683181e1ef41c38313104e275423388df012927563c586990f7a0e141eb83870666231460a48d98e2a2364a7748278d22306c55c8c0f019a26844ea88270c721ef41c38325070a07e434886990caa1f0c3e592a32c36254401c92632c663eec10f8fb0904f1ef41c3832506261a6c5518b93104e2e3a4eac9a1181e03345c686390f7a0e1c1998699070a0f5c3488655074e4a8c0068037260a1e2c34d851b29fe0e6498486db093a388c2d688972b9d26863828c0f0f7a0e1c4d08325157230643de8387137b0c4c4de8f3493431a643de838507ae1e2c1c380cd0666147c28e88c5a9fe0e6424b93089173125c28f482789de2e5a410c6350c762e6a3c5c1e303c24e5239ed63315711c163488c1a89db13b4462847f05b21ba2381c79b0e15192e59f95c885ef1f5417b45bfa8a224da17bc5610b450a56a268b8c819b03340a1c7bd0465033606682f70f861ef4382879d0aea151c3cf8cdb02860a5434786910d060da42df8b03161a2b4458c8afd01560fac22f934727e210f22dfc0cd0f861ef417b87050f3e1e742c085750a8e0d6c0a185bf052a1a3c1cf832d95c22a5c0e9832c85ef03340a1868f0d2217242e287c30f7a1c0c23d86c30bf61924325879f05ee146a381c1430b7e0a543488ac9058e2a9ca1a851e819b050c2df8295019a1a3c34887c315a62c4c1638ab52592192ca1a86c31656117423d8b250fb2147c28e87030b4623b445d92cf26a60fa44ea8b1e8e07500c2a58e69163d16fe14a8ab8865b16944778097103a16fa17ac08704c90a560a1829508f64edc0a1829508f64ef4964868f0d2217242e282f50af61b0c28d864b05ef4f4417b42f582861a4434780cd05ea0a5496493bd08f6171c2e286c30bfa192c2ff93d1065a1c0c280856f079e0ff439e82c717aa2f8c8218be88e7b311c22f94b48e071e2c6238b9f189e117c62a429582860a549db829502864b2434786910b92171438186c30c964f4417b851c8e0703340a1868f0e061cf469b845f1aa91cf623584611a3d1c0e0668cfb02861a3c06682f519a2147c5a189a125910a5617a87bd070e050c96480cd0d1e1f0c341845d052a2d24a1a83250e06140c39e930306d21e742ba88270f861ef4341873d0f3a151c45c81d50b4a23b445d8b4e8e7b0cb441082c717c62f5439e8bbe9043311c6128c2d18ae02ac410482786fa335c6568cbd19de2d7c2cb80ab023a05641f588269693050c14a8b490f861ef4382879d0d761ef41c384d3294a181a5fdd34727e24d4a5a7cc1126a6305a5a4c2f502861a3c066845d052a) (q (ReplayFast.packedGroup 6 0xe1c1898b970d2a31e240fd3d106211a5663f81d10416060c63987d90d1a05cc06687c70aca275c4ed93ab0d2a4d84478881313aa4f3c63a469593b630ec1bb443b8aca4b849d641838fb2060a1f0c2731e810be604a818104161ef417c8b970f7a0e1c18982c90d0619e414942f98302555a149cc6b18ba31ba0dac66904c5060e0ea855f087603c49ac8827050a23bc0da881d030506ae18c94a283030a4c34886950d321a6c10580cd0f86060417c93030f160f840d58975161e2c8459493090a0215f459f8b05079e573458d83fd0cfe230a0d5c09504161ef417c838706260604149868315c6207c22e86790356083cb1d43e18d2206044628ae485f306043488ae50f1606041498691019a1ef417c88c515c615ec5dd85b507c2545c26c839712ce25dc5a188df8c6a4282462c095019a1a44149818115c61a5434d8bbb074e2b6456e863508da2bf217cc20b059a1ef41c2835b0f160604149869b019a231446f891312ee2c4454f8b2b2612244417c8b1c92271ef41058181059a0e1c1898683154e083c489867715b2317456a49138d062c1c57a863508da1c5c48942f9ab8e0be246fc7bd070e0c4c34d868316462c345578b25041e19dc57996391605231604a820b030203343de83870d221c2c16683130d361a0c553820f17762b644d48ae891870fac8f9462980b204d2276d5ad050250520c0c09505261a4434d80cd0f7a1a0c0c086292606498c1c3831309da285c50d8cd919fe32fc98485970fa20de43b081ab041e32bc38b94511202249c5688b492c4518a60c086910d361a0c4618f9b0626333466c86290a0233ac22f88de8c531a445b0869b19b23334066810f19c20e9c31448c383020a4c276c69119ed10be6578b6119fe33841ebc7d11189060614986910d2a1a6410580cd0f7a2eec3c58387070a0c4c1ad81812606498c0d5820f085e18d41eb442f8fae1a6c3418ccb1946334465a89f719860dec38b86770ec24c242cb89451202247c7a18787198a1bac28084ed198d0f5e7228946835703343de9263070a0e1c34a8699041606ac0fc83f32b464a8a0c0c7bd070a0d6c1c383130f1603343488bbb0526082c1eb8333085e0da40c0863511862c7c4d548c38c6a03343488bbb04161a0c087846d118658b433c94a28303332c6518b57196a27dc08e815907c2025c0c08cc4935718d43de838506d20e1c189878b0fae1a544d587f50402251e9ca894704864ed24d5ca35288e1a6c3e187c71a1228d446c93091a16127e24f84971395244e33c89129187082c066901105060a24ae993171e2510be1eb87bd070a0d6c1c383130f1603343488bbb0d36082c3418377085e230c4d5846d0cf218d43eb94a30a02276665288d9195126ae31a87d70e1626a46598b6519ca0474a6681d101e2530a4d4c6350cee491c3778ca72c72334a461c7d70d36328c6688b5713ee330c98488c5198a24444618cc8918b074407886ef18a9230e2b7849b288110be1eb87bd070e0c4c149869b04161a0c6658cad19ae230c67d43d78f7a0e1c18983850f1603343488bbb04160b3414986950d321a6c5cb83d7155a10bc46283a7175e27645d9863515f923163eb869b07c223144d489ad155626aa556c0cd03f21a445dd820b059a1a6c5d78bb1177a18d42338677276a03149184aab8c6a2362461c4670cee528a217c20b059a2eda149c293085e082c3488b27059a2acc2d080cd0a3a083c3de83870d3239143c589770d221a6c2d09595118510be1498691085e2b924abc575093633e4374442f85261a6c217847112a711a457f442f819a0a4c3c587bd070e0e1410582cd12ae0c4c3488bbb0d062b6431a842f2c6e0a0c1218f47018a4222217c6830f7a0e1c189820f12a618d43c5869117761a6434d8aef085e2bc47228243118654c49da49538c6a1f644b187172c6e3ba433b81d312f24c0c4a949578626168434c869b0f8e2aac19983d712ae2aa423493090c6a10bc5568133117322e427f42938526025254ec073006e031a149ccdb01621f640ea86910d2a1a6c3e587bd070e0e141898ccf260a00dc9518293047a4e54aac953104ce073ca198369022e2a74a09881311e24eac2b28d5708ca34e266dc0b10b420aac3de8387070a0c4c66d820f047a0a4c68384711a090a4e18987cb047a4ff4aac829299b71ef41c283872bc6333e2d086912b8932c678f941c8877209c0da843a977f15dc59f443b81e24daa105c43b286a082a314c45f177d082e21d88090f7a0e1c10586290876306423d87a78eaa1b0a105cab90f7a0e1c066843b03f2082c314868d19620854189868f0eaa2e342d087a7211a31423d3c45d17ee302c08e820305f61e9ca094cb1864a10ea649c4650766324c2d54c9d8c261952649cce31021324600c83d2991f02ac23287b688771ef4119843a991337ec9f24c878e1a32162e885d70d3923962cb93470ece23920aac717023a0df43e881d110e61ffc47f941f1cfe0554af3443b88763e6c64293d50c51321621d86290d1a033462fc47b0cae1b0a62ac11d0e2e59224e2c399072a53fc4e24c3b85ca4d825f4c16b04c910ee55c8095087630624eac133092e0c44aea94fe887710ec60d89d50d1e42324ead60b087627545f48c1a981b07240634be98d1e333a4eac7bd070e1f640ea831304160334341964311da) (ReplayFast.packedGroup 6 0xf6c2194259988a2b220c2c2450a3d05de33392de809b09641058185058e0be40268bb881a70ad4325404d81a64c0c02640d382ee034c02681810f7a15ec2da87bd0f861e8c1c38369036a0cfa171c2e30415034e069817784b205dc04a40d3830201343de838506d206d41c38313172e033412c82f904161f0c06984770b5a321c3ce40d386b658d415a85b507e6151c0498caf023a34045b0404d84b2082c0c282c705f22ee4069804d0129034e0c087bd01a6498c0da838505ca0e1a19fc43f04150b963de80cd041610fc15a82e50b69034e04a87bd070a0ddc1c38313172e09640c080d3067e10bc2eb86690f7a2e5c1c2820b019a0ad41f987c3076910be3de8b97070a0e1c10587cb085e10fc1328349002a007404381cf0a0204d221fd4a505c510be3de8b97070a082c06687c3056a4e5c1f989490d3a17441dac06f017e55cc9ff433f84b20be421742e5833e0fca171c0c507e5096612c809485ab007408642b580de49b212cc68d019a034c23d86c30cae034c122c7bd27aa0e1a103c4d5098238ca0c2c2f9030231ec04a80d308f61a2c06686c303024e5c3de83870d1a1a3c1058c5f048a267432541838af64ef209cd261289503b62af963e81a7082c3de868305aa0df4163804d0ef64c0c0bb868f070e4c04189835b06d2034c5af8cd7142228345db8cbd03a2165c0558b97049e0564656811d27061ffc443880f067e04e43d280f101d9034e026930106d21ef41c3831302ee1a3c981820b05aa0b1c06687d9040e2e5c0698b5316b20b8c5ab40d38d061a3c12c824f0fb207542c8877b06fa1f0c3e3818302b2061415a871702aa0b944fd89fd19aa4d842ba8cf901a50b9608e81d50b220df405587ff101e504a15ac68f0f861a0c3e38ca3194a27ac4f48c9326c232a437e849e830b329c4ff8a03030a334a12cc7d9196e32841718cb4840f1f640ea8bad1662025c2b192e126d1061608e80ec82ef013410582d505f2033467b930106d21ef41c3831326061dec163837d0f861a0c3e3859103aa1f645b08a191772286c50b8a15197e060c5cb824f02b233846578717023a03b466c8b4f0dfa05544ab8cf082ab1644a88896e81db1c5c1be80ab270621744988903056a533439c87630eca081c2f4892e81a71bf421f404d81a60b5402692c906b61ef41c383130d1e0df410580cd0f861a0c076815524c6283c66b8cfb142632f465685970fa24d8412787610e2e2514480888312560cfc5a4815d19be2efc677415586ee33ec19a835b06261a3c34187d116be283c66b8a11141a284c65681d10b2e02ac9b08717023a1b2c0c28c550e7224c449389292706055448f81770cfa1e320c2ca0f14264d84365811d0d1e335c055859703a2283450886830dda0554ad240ed8f7a082c1638b97176d034e02682f919ed013607687d905aa0be43de81850d1e0e1c964831306b601341bb80d304b232cc6688cdd05c7047423282fa84b31a34347868b0fb207542c8837d041603343e186830b4e0b8c12c82e513d227b494f87170ec24ecc2d542598fb216444f589fd13de09644fb42e58fb216442f18bbf0ac24eac47688ef123e0b9465d964519550b963ec867f24ad0b8e3ec8591194e32e46698cc504b31c5c232945104b1034e17c82d501da0614026820b058e1ef45cb8bbd0f7a2e5c964835b0d1e07545d68bb10ec211849dd404d85f20614345868f0d1a4b241ad87bd070e0c4c10582c7019a1f0c341926305c62d9419a87d903aa16441be85a716b62d645a98981130625fc4c280ab0e2e04742f186cb05ca4eac47888ed10ea24ac47f87ff283e4efca6687390eba034c10385e900990b962a3854d16ba05bc24d854085c71ef49318b971661061610582c706fa1ef45b0926317722e5c67f87d903aa16443418cbf195e1d8438b88ff11da15849d540ed82e61f6410582d5058e0df417c8181019a1f0c3de8387070a0c4c1bb818301da1a2c347818506660b942ee82e319ca337465980ab023a0ed467a816f0936151496f9289080238641f943b58a9e056c95042e38f861f640b9837705c6082c1ad81d50aca4eac47888ed11de204c43a88bb123e0ed4241906b1e49120e0ea87c30eb60d6416c8483277e32923adc7cb04ca02b40e781170279120e16c92cd277e32ac2a283e908c24b3a1dac5650fb2120c144925685cb1f0c34782e30d160b949b042e386fa078c0f289e9144a0b8c4fd42e586fa00840128a2713d627f413282eb05c7159408e80ab10960d620c2c68d06261f640ea87c30f8e0c844d18bbd133e2ecc2b2936127560b9447889d511ba24ac5da8489076a50ba076c1730f7a0e141bb833506b60e1c18987d903aa16441be86831432285467f8bb90aca2e5c9d58185195e23c447680ed0e2e047443a892b11fe1ce4a0f8e7f0eb61d7437695e485ab060463c82d5260606041718b4c8d2b0c6463542e383020be416a87d903aa082c980835b06d231ec3478c7118da056423093ec85ab060463c818105f20b5463d820b019a147c63f81d50d1a1a3c34587bd070a0d6c3e189d713b631c45a685e3177e31dc23095f685ab1ef41c2838705f2060463d869502e60d6c18982f9030203341bb8333043a0b5442f886918f20cd40e887d918fe275c4ed8c6b0aca4d8408e93ab030a1b2c47880ed05c6415234ac7bd070a)))) (q (q (ReplayFast.packedGroup 6 0x295a4ecc46b08da2a2a4eac69325ae1e924e6c57b0b6926be4d78471136109660f28258939700cc25f936e81cf1b9c07349ab8be607c24d4c5f125e5268eaee82831f1e0a04aee4981a0820a3c7a8427584ea26024d0d04721be09e48aa499d87e6082a4c5c40b083a447a4c1d0d704f240ea4a4c9831292449c1ec91309307448489683db228509d692490e104ea41224c0d0d5223609e481c497f88da117c5bb49778a3e2d1428e4973a31e0f7c1ee917e92cb503425146b79ef618d435b495fa00a12cc7f5495789fe14724a9d3191f8d25261ee83df22391ea63ed87a8928f4d9c5f4933c8933147c24c851c911310e4444815689131f649ad8488928b199c22183fc927315d43ce49319ee6487449c842d0852473a497d2c729fd24a602a820c923f135c28f42358ad608d2489c7d1263921664408858922319d4a2541398272055a472c55111c9205608e929729991ede35686ab248d1a768ed85ad23cd1a3691a85ad248910fe48f878484b3096401340d38f96034c9c4821a81cf039c25343e78ae21e721f1c0552c050f5e6628b5715b20f5c668418990460622055c04d01561ef4a1c439f887e0916230846b149108163e187c713e902ae055824504090abe1cf8b0308be2c32102c2050f7a2e5a102c04d0156081404a80710f7a0e141c38ce706ca090c1248ae30d1e0abc36180c505450abe3ec8683049a1a72102c06b01561a3c34f8071043a013413587c30f7a1a0c1c2838719ce0d9416b83130486092442f86c30fe620f422e80c505464a243b187a3118a007408b813509d24f6c04a93fd195a1a34102839b0f6d08169fe8b5f06f64ff40e8813d101e205443988ab283e0f9c1f194d9040a18ac15783cb0b2e1ffc0ad81591a29237e2148f8290f321e44a98b0290f311c42338b0c90af039ca7f47658f961f1c18881cf04b24bb224dc56510ad09663e580df2c0d02ae038804d0f7a1a0c12c838528720e1c5cb8ce706ca090c12482a3049a2314606845d0156126c4458ae5012a1f5c34eca9715aa2ba456b8adb06f61c5c0ab87610b2e50b224dcae50f7a0e1c189804d287202543eb8ae3152e2b5424d8ad8815701343de838506ca0a8c4628c0d022e339ca1c86830d3a222c241945b0156025463d8b6119b232bc67f8765197d02ae445804d054652b4126809511be330c6378cb519a22d5c2cb80ab06fa05640ab81d110f11a7602687bd070a0d9415188c5181a117408b838706261a74b1480948d3b01343de838506ca0a8c4628c0d08ba045c1c3831319ce02549fe8683199633ec34e8cac8ecb0df40e881590fa21d92461c8c3234523163e587630f464db2461cf670856462245cc16b1e49222e0598477018d1fd6186823d06211e8e04587628ecb1d8438b859729c90cfe099851c8527557c1f2425980e201343de8683014602740628385070e2e5c673836505360c4c11e8249067e09640118171052616d42b7809512be28944f4898107ae2802149c09513e60a4c4b98a37023a1fd212cc04d013a0314217833f117a01c405f80a300de1ef41c38249047a0c4c1c2829b04860d6c1b28ce7172e01ac10e826b0f861f2c34187c70e2250340b487650b6a5834a75858b0dd2140412c476582d2024c34180950eca32bc38b87a28ecb570c149c765052619d463f47658c6a11b487e45ab911622e219fc071017e0134051806f0f7a1d941c38249062603146738b9700d61f2c0e7833f0baa173401185df28b604d438488c30a0254b427a80950b56285cade8c890c6a477c50048c3822e257c3fac9f3142e3cd4507418b8cea062a19fc0bf0f96073c038804d014601bc3de8387049208f41898385053603141218b97085e0274035821d04d61f0c34187c70e2204c4a0680df0a3a16d4b06851b29d615bc3748259969e386c04a8259199a336422f833e84b309643fa8cc308c61a323fac7d70c6a276423687f521fa47dc30895a8917b079407187108b5725942d58a4a885f0e5421748b9970e35fa445cb871399217606e810c909719d4922482788263fba3dbc58919de2d7c67d8559243910be1cb842f0f4b02cc22a47a3995e33dc65f8b6119e20dec3ec815481a7018c069478d8ac6152c5c047658f96549a3b1c66904d11d762a7855f1a451d6e2fd8bba8dfb186c1e744838b8a120a34ec67529451a3645e8c6e8cfb1f1c27f88b907322d3a2d5ca2b13160f5c52d45a783c6077c151433f999a31ec66c80ab067d127e2d691e2893718d486544838b8e1a7221fca6508be2952217c5d31115034e3e187cb0f7a034a1dac66708010cfe66c8ceb0f6e32ba19cc6dd263d0cb6040807f039d01360a1804c85771f2c15c82bb19050be63e581b505ea4aba172c0e3068a0b9a030c06107a50b8e04089a0856b05447cd41858cd209920c0c08b039d034e9a0821a809b034c105804d03022b241648ae481a7082c0268181067201341228ae3019a01343de8b9725920d6c15a8369030a0604347839f036a4c0c10587c30f8e034c171926d001e4a5417386fd0dd2225c24d854706590ad604a87bd172e013412282b524c62ba4347868315c60e7c2c887d105ee23b456a964515ad0ad612287bd03022e5c026820b15d21ef41c383130d1e1a0c571867f073e500c3e882f715b22a5c4778adb15922b540e98097116a02ac38b8ee91ce2) (ReplayFast.packedGroup 6 0x12cc827509d878a3ada835d06b097212cc20e841f080e4272835c5e5083e106c20e840720d64274827c3a5209e41ba84ec5c720ff3bd46dd8ecb29123baa837c5930b2a1b44245506b806a05142ff8e0a828b107477e40d98b8e17140a280d907be0f6475a94312a5a107c20d84071b6e3bc47638d9f0a664b5a82ac5950da2164c259848b11ae203409b814d1bc600cca6440d9828a3a6c1ee8e8701b2414e6d084251d3d411e9bd88e8a08754849524d638b2205340a8850b0a0a14246e68e6d096e1cd46b140d9806e1714a18805d2a5a17342e585c70b1e036474b8d9f065a009c0b4840925ae3a2a06cc0370b8a52142788e9328620174a9685cd0b96171c2c9858f0b22117481e80b31b3e211471f832d0d1e1ab401380d902d237346b884b70a02357281ed2d7089a3fb629981ce828b171c7f68e9f084a10842058da11d2e3a2c042948925be4b5c7498533024a233448e8145204b066c0cf8dcd18ba39f20a2c0850b8e4b7ca448e9325ae14cc09288d71076203474f85ff1be60514812903591d64dfc6e641459b3e04dc2e685cb028a49a46e68029096e5322092c6d10b9a172c2c985950926122c06480d10956373401f819b004e04340928d9ea05b066c9bf502b810a009a812c2831c7d405e3558e3ea0271714a434fed87b23fb2803c0dd1de540160a6885c9fdb17342e585c70b8a107c20e84071b763adc76592df089a00dc02e952d25ae021443680269f6f3fb47db8ea29fdb3c0c21284211b7e562477c4fe180fe02144224fd98b2e1654a454fcf845e4e4a7e4c4ab07513f1e2c9859501a212327e1c0b3018d3eee23988c910693ede20e8f029f631b541704fad8bf253d2024c0490c0a49b27c7c7db0b513e169e285c527a13e062b88b629ee71bec37f8b4e9ee31c8c3e64f41811e544a798c47901624a44033c0671e613cee39087569e73493410d4f318c460f4a792c34b258102d63489291016a0b02791c5cf0b8e195a78fc6e105d139a66688e6919893a162fb94629ce3289c7348a048d931b249484e698dde0252720d151227210647aa46df8dc61b7c3e64e3d8e4a1f3437184fe9c471fb49c340b5816a099a70cc6d90dae1f326fdc7090a1a1c3a6bfc6030e1d355e3f292be9a731fac23d92be8e3b1c7c38e85e29a3f4b2414d933e9a170cac0db4d0983921162682c4750d1e1fac3634cf9a55a4b62675cf9b0a3933961ba92c899c700e4039814102be176c92d4b7789fa01941ea422196ee08841178229202d1bf61e786fd19bb187c3e64cdb9d4e194266ac7ef2871334e1219320999f513c013937900b60b1258ecb1d23be570265dc635177132e610f822b216532de50b8a1b261132ae890914109763f12652c6d728ed32462e88650963b2c748f549c18baa32424dfc9bf1382009a643c5d100c12c46588912522a612fc7e44b77a22a2ddc81b4c838aa61bbc9aa476997ba18d45ed4047808e0ea235bc66b07f919363e187b90d81191e3eb84710d6d03ee32686470ed1001e0038db881eb17e425a80d128e1000e07d800301e931de3ed81d32a852f7e06880cf22cd184e30994c497af411c82083dd20792bf657e8bdf0a9a2f5a63ac2b914b531c66b88d7d0ab22e1257ec55f15f931b625f893292e7463c4b9918907b2464262fc2250462431a62ec5ef29b9315606f925491b7152446d4b0587e62c1254fc5f9153d21760cd885c939b1f844e64c4586324efa4dec72d137920463448810987717cc9cc4be98e5a57c25dfc6232ba9196e1b7865a97270174af94b6f806e03145b74221a15208848234b878c3a40b25c0c4471c352dde11190a496df234c0524b699ee21036206841d084a102c7b74b5b881646025acc0c50d85005e007801700e52d3620d8409223d2c168128b051e7609dc7ac48b7807a56ba053c0a7116e3e3c13b908a968b03141544b3f967e0a3c13e902a967f3cf413c8f2294e329ec542848114e1103659f840d083e473a59fcf77080e3e1259bcb9917262e3c5ce8aa324b22e6a595cbc908de2f1a587cc51161d0066008801900e52ca602e8e1a9407280c7dc4b2788da2faa501ca0307be2c6e58d8b1c964b0f641ef91b2964711b4235845f1aa12c868a783dd225d296e02d8a5a92ff155c2b18d5a88c725fc2314b1f8c6e4a6a58ed23d096a404a58dc4b3097e2c74111900694073ee45018b1b0446477c8f54b1d896612fc7d64b1b9f4e3edc1118fec942317d401984bf27021be24a9ca1112a64d42588cb111f9e12e47e14b11897a12ec8954b0fa082450c11190a68e0b135c382446396d2118c5b746b58fb61ad47ae4b0d8c2617fc32a40a7961a09e40534b0d9e5209f48174b05a04a09e479d4b03971e2e64551940f173903b60e980f101d92bfe31a88d98fae236257ec549166d2bce02a93ae926753ec2fc803512652b6e2fa938c95a303442fa84b321992ace7ea8fe109663f62557c0d1096a4332556c5f722b12aae2f69246953f17c42f5909a951717b42f985f923d1296e30e821694ab422c208907e946f088c7c04a2b945612fc25a919e9457463425b9184944b01540ec807d275d217601f84cd10b928469a884b7097e448a507c00f29ed283636886f6940741bc7d384b720ed27fe8a2827921b527ee2b181d327cd27d6a7f851c93db147c28a812909fd27a64ec8a5308de)) (q (ReplayFast.packedGroup 6 0x7c420e8efd03e210742958eeb01ae0e5c000859114da18540f88fb7083e1074157906f11ae20346dd83c50b1a05cc0cd8de500664a921e2c41f083a36ec83788cd123a1b442fa852b0b1e1dec37887310a3e27b4094903c85ab35842368d24855f00040f892df083a107c6dd41f18a6214ac000839707d2035c7db858f03e212acab38e9b1d2612dc6e682af0b5e1424283857319b60b54200868f0f9a1854011c0110046043216ac00d05a90abe15783c5055e3edc06b83e90a5607c4ab38e93096e373474d85310002163c2c883f90e4a00e4339472593b2294a339c3970c2a04c427f861708964a2c32843c58b2e16449288d50855f07c425585310a56000406b8fb7074e3a4c25b8dcd0ce6163c347814d2a1907c62998531000207c415784d3078a19ce96f9052878b14c429981f1055e15d426985910ce634dc1e28d350cea3a7a33dc58f0d1e1fb43e646158c2a1c942f146739f6e14ac298853303e20abc2698e9320de2354368839107d23a6c2ba850301ae164423683c50ca22a246be86091d3e19ec339882c878b14c429981f1055e134c28185050002163c22e868f078a1eec74f84251b4211cc35fc4f9207911ce6849020878b1a3c2c787cd09ee4bd2157c3e901ae165c2c785911a7e0abc39083a71a4a3a6c236874f0f9a1a3c6b042af8b22165c69f851f0252367a0f8c53100020fa406b858f0a0216bc28383a71d36336c22e8e9f084a368494992de80030fa406b845d0b9e19ac33384730a560fdc000841d0d7e07c428083c483e33edc212841d0bde0fa42cb85911a7e134c26b85050a0615dc2ba8e9b1b423a4c6e682af16ea3554791906f01de1dfc33f821d11ae39f4620883b053a07c46f946bf8b9e000420e83e901ae165c2c7859108ba12ac35f88670a16346ca868b2290cf3edc2cb85911aa61bbc6aa85970b22117468d8b230ed71f7c36246bf8956173c1e2c5af0a0e0e9ca638e9a80030fa406b8fb70b2e165477e8eeb2ace3a7c2fa84b320de233c44d86bf209e00041e294311d6d1afe1ec94b11d6d11ce333866f0b9e0fa406b85930b2211cc77e8e390d7e140c28086511e464cfc1208c951caa0ab471346bf81ae0fa477e95671d3e173c7db845d0d7e164c2c88d5b0b0a107c25f8dbb03363792239c5cf01ae11cc3b583a70d3e0fa406b876b10ce141c32883f490cf164c2c88585083a109433c8da1014631623b5c5930b2214042368d3288e719ac06b8fb70b2e164c2c7859108e635c46a5841d084a559c6d0886709561304749906f119a247497a902509ee1dac2c448678b0616143ef956c88e711cc33385cf01ae117435fc5af0a0e531a239c6670cd60fa406b8fb70b26163c22e84730a0216bc35f87cd1aba13cc77383a709663a6a239c6670b26164422e8d710d7e1f7c2c184d307eb107474d43e99f6e0fa420e847311920fd420584251d1636840428d2710ce3a4a693c4f1098214ac83c85d70941219e20e86a710ce066c8128dcd123a12dc85b48678c4e349c46b883b10ce017401b8b591f4a38fc1358d63206a01cc6f9821d04720a641698e15055a38ba6b1c59502a201c46b18e6d04622f82693c6d10b2616548378493095612dc064924b1b990fd61fa88c987d2035c46483e9083a432a239c3e9083a11cc69390ca913b1084212889d24e1349e23983e901ae2326210842524de22760218db288e70fa420e80d708e60f7444e447387d2107406b8473113b559c743447387d21a9c2cb85911fb22274464847287d30fa406b945a9243108c6dd43f581ae559a1f4ce9f083e248474f8fb70bd2189c22e83e90966413c0198de51caa1b0c20d86ad1dea135c69343e987d2101c76543e988360fa47758ef520fe14ac2eb90a52152379203ec5970b2601f433283f49c171a3c22b492181ae0f7ca2d8e9e824b054406cc03b1241035e7db85c501ae17f430280d9024a3bf470583dd1d6e521c01e805d290a3bac35984ab09b614148378de500e6235c018821d29a9049609285fd007a1084ad78ef09197130c35941259ca2049435984c3084a36ba092c6050bca00f41d488cb0249394630285e500864f4c0928e51119756bc4654e51a7a6130c02195af08423b8a465c4ab0da241bc46b88cd1076247421088cb1a5b136c6ef48cb8062411a092d5af0842381206cc0d701b217f40928d2d08ba1b0c4654e0980ba01ca465c6a7119534b609285fd08ba395436186ad119716542c88d2d1a6a14049e948c781b60442092c605024a382c2128d88824b04943598dbb0842134c6d941259f76109472a40d981ae17f406c8db70bfa109477e40d981ae18142fe8e091dfa3edc2cb85911ca21aac1418473119620ec4758de308423bc427093d281af171c7db85970b22036406b90c71d3e10942058da11d160214a4492df25ae3a4c2998125119e231c80b84729f77165c2c886ad1f7656da865c4211d2d431e06b8e97213b108474f40d781ae427285bc8cd20dd42ce20e8ef4a13b1074835c41b1de9035e20f906b1f6e03642e685cb0b8e17942c790b3216e12cc827906f005200cc467889b1fb210742038de51d6e3b2c84e808525be009c06b903ca16f151c2e3841d080e41fa859c41d1b7542a625f84c1215141ae7db80d920d542a62c98d22a14b13349a550a1899a53ca84ec5970b2a012c02e909ca09f) (q (ReplayFast.packedGroup 6 0x106c84e4b7d8b1e1f342988866950712ac309c70b0001113622e8b09089a184c42284550d261a3c1ca859316fa21742368a830bc52df62c98cc88c27000425594730b26184c6644b098d2e0f3422c46138c262c245bac0010d1e112c3ad86158c2a0f7c1ee8e869613117422c84f70b1e1f343358a918cf611ca309c5930b222a42226c5930b2211343098a918a0e33ba309c0010db6163c309812911930abc70c46138bae12ac28f92d7111511362c9845d108a1a3c66484ab0c2611342e483a68c2712ac00085c90c262a442e483a711912a461ef94651d3d29de353906b1d3d1a9e20e86a71d35217600086010dfb113476584071d3d1136205841d1d150fd60b4802681af071422685448003117400083f50b2e164c2c880d71a961c742c880d707ea164c2cb8d4b1a661a3c35f464f88a611543e3844f839213fa1f4c1c50a89035e53b800107ea0fa4327868f0732035c2c886fd089e1c9442e46fd800229dc1f4864f0d2e521a327c45d0e390fa65848a7707ea000406b859108ba2dd4416839507d2211452581c5152211463b6854487d329dc00083f516122dd422e882d1446193c25583e901ae3edc3e1868f08a2541c1d388c91776142c37e4b7588ba16542c88d6d1a561db42a281c508da21143478d6a9613000422e8a770e3a0fd43278a7708ba00045848b750f86541c255948e96eb117400083f514ee2dc427887a496e316542c88ce8961316542c88a23123613c4674491b88a611543e1891a944714f429f87c314452a260b78fae94ef0fd44f8c5910b2e335a327c3f50b26164467783f50b2e164466b845d00021c7406b80010c9e0fa42c787bd0f861a3c4f88503092a336c29e8ec709a63a6c2088efc93e31a3c1fa859105a9217624e8b4e8c9f16542c883f508ba00042cb8d431a56193c38ec0b31089193e2ca85910b2e350c347871c87eb00042cb859507ea193c286885d1a7634842368e0b1ab12176327851307ea00042cb859510ba2c04584846d1c162c5242ec45d0c9e1f9c2da800107ea27c49e5885d0b2e16545b58b7108da382c5be485d81ae193c28689f1074e3edc3f3845d2796144c00080f126fe21746e649f187ea00044f848c99d8e101c74d464f87ea000406b85970b2a193c2d789f10ae215bc1d38a77119234ea53bca891f6e1bbc53b4a898b2e16544648d4694ef165c2ca88c91a9127c62c985951a5216542c985971a8211b47058d668c9f0fd42c985950c9e34a423693bd1acd193e000845d0c9e2b9c2da464f8c9e0fd61fa85090a02035c1d389f094a715c42da49f180023edc4f8885d883612cc20f8407097e3b0c6d48dd310ba3b024f8c00113e1292e229884509e20f340e287710a8927c6745840b1d3d235627b87cc905b081422943f58a0e140400080d70b2e164c2c7845d101a16bc46a8d171a46292c52683a707ea114c27b83cd10592356280880d0b5e000428389f101ae0e9c464c3f508ad20b63e687718ee21dd42f143f587d2035c2c787c30d1e336c1fa8efc800300041f488c91de220b420d8e9a905b23241f480d7105a00041f488c908463bc2464c8c9083610842118dbb27463a7a464c00111924e8c6d984251de923260008867a1663a5a416d3a91b6d203622e8b628e9f12ac2ca845d0de2146c3f385b48de3117428985b51a5e1fac2368d6e8c9f165c2ca8d190b2a16442cb8d4308da4ef46a246159d6a0f6474d41f1863618520a2c5f5209d000600085970b2616540a2844f03e23504694846d25ea359a227c5970b2a16446a18d2b08da4bd46b541f18a6614ac0a2800101ae3edc2cb858f0b2a15bc2b883a703e2113c69d8d191a9211b41ce86ef1a8a3a4c6a384b70c9e37349d89338889f00040a2852b0ade035c1d381f11f6e15cc2ca86f10d1e113c5dd85130dfa1c16690846d1ab11bf637e841d084a3a4c6d084b71b9a00fc38246fd9d3e12cc77546f188ba0f3e059845883e30fa47db85951dce3ad474d84b307b234820a2c001072e0fa42cb858f0b2a16440a2852b0a6214cc0f883cf1a8634ac226844b0de23b9c37e871d88da35aa37ec5950b2229dc06b858f0dfa1c74a8546fd87d23edc28a851d09a6415474d46f18c2e1bf21e7c5330a6200042c785af079e113422586f10dfb54b40e746f18b1e33721e7c58f0df907c62e783f7079d051600085970b2616542c8845d1a823594694844b0b5e11b43628d668003035c000814503e24b5c201800d24de414a35fc46d1ae107c60a2800103e219ee04684028c2b1ed40d981bf0f564a62157c7c7089613fa0f8c1f109ea00042c781cf011241e20f8c14500023edc2c9858f03e2135c96b83fd055e12cc20f8d2307b23694239c4f9089a073a0f8cfb7028a00040f843c58b2e164c2c88d4b0a0234f20f8d2d7080602240f882af883e36ba0f8c41f0bea163c6c28033039e413c27c83d91b49051600083e91f6e163c29585310a6607c42fa82af07f2051428085af0a12141c2b983c51dce11cc1cb80d70b1e008c01c8131039e113422784ff1c7a54621e2c0d70b1e336c34787cd09f6367a0a2c397000207c415783c50a0a140c0a2853125ea13dc33d44739bc600cc827841f07b236dc35f8eb4828b0fa406b859108ba1c940a286511776185430b8472878b3edc0f8852b078a12cc20e8eea8ce702cc99743c587d2) (ReplayFast.packedGroup 6 0x21c0c0452d8a5a1282101c7d104051ed65158ab28407080ca0c475b8eb63e8c7bc841d1f2116f65b1857d2616067c2de86b303ed1ec607394fe8f5703547d8475b8eb6107c21592348eb747b421291da8e9f1d3c20f842b24611d3e8f4842523ad1c168d691ab07ba469a381d61d039d1bc62ea85cd0ca11afe2fc85ed2311194e2e785c70ca51a9e2e283d48c2b02b41ff45bd9116245c1ff45b98b9e171c32845b7a4d2057c0e7458f8256581c391830c8aa71ebc0d043bda6c21b0213bcb3f21ea41d413b8f7683ef2da42d6893083831f9436241ad8d1222fa0bac7d90c760c5c10194cd1dd2249c0d6959e80a70e1c3f68106809f014c74c85b91b7205d42c780531d32013c70385b903ee00cc6dc817f0bd60e2c1d2888f077a001c77d85b703823b14ab08e37099e3bda1dec0531d32166c2cf855300ea0ffc1de458f809e381c2dc81f700a63a6425586a7096a163c77d455380a63a640278e070b7207dc0198553071607643f8958f00aa3aca2dcc04f1bde381a2c7d5351dc90fb60ec8af280a7013c93c8e06809f014c027957d1d8a16642cf8ef7081611f476b4053aa7e014c74c93a3009d0ef676281c188223bda0bac3db2ad23aca029c04f018a167c027859b00a64ba47624053880e3b5a027cdb5009e185474c404f809e242c2dc404f8b36167c35f8e99009e55dc762404f8d7e3a6402785f728ca3bea027cdb500f21afc74c95691d660e3401685bd03ae07bc41c80530aa61ff402a817528ca013c77d417589560fb40658db880a7242c129404f8b6e16f401681ef106e243441c880b106223344278079071a075c6c185990b1e167c2a987fd278651c407c86f71d0a0154029804f1d0607440ba87ff10520704476888310ee244ca0f94ed1cca0cf4aa793251dca38dc2478343077a344a35fc6151b691a9e25f84b32b26378230ac42b1ded184e2e383aa8b7f17dc9418a0c8b7b3bdc1418e4e8aa7034406785528b7336e41168e4e8b6f1b4c36885539cca553c772451381a212dc248c6d1092105a60b480e888e711cc2dc85b724ea0942239c1ef08e620c42de884f04a111cea6f81ee87eb1fb436043c5977e02f403342af82ca15cc0d241b98aa624ea078d3610d8d00fe0e993c0800311742ca87ab037e06cc0dc85930b2e1ec43da80010dd600fc15783f51a820f142848507161635342398b730b7e0c4c5b180f1261a1e6c6a744738b2e0fd401f8593055e16546a085070a02000422e88d30e150fd61fa845d16c60aba1fac2af007e00042cb85950ade51cc1fa85070e963464a95861487eb0abc2b8856f0c2505b60b683f4889b00dc81542d58cae513432842af807e27c206bc371259100fe000803f09b21354226403f800200fc3a482d50a26035c2c7845d0d4e1e54a84870710ba14ac28a87bd0f7611cc15746a7889a00fc289845d15ce000430093a7113a2352289c5930b220b5469982d5007e164c2c887ed0d7d0b563f7803e81af00fc3f7859101ae164c22e803f0f761ef400086db0b2a359415785d70b1e02cc548884481af000406b82d528e6113216ac00109b2113206bc00109aa00fc00087950b2a164406b82d50e9e1f9438542d58b5e00fa06bc03f00021b6c3de87b90f76163c22e82af01ae21142998472855f113c22c403f80020abc26a80010d4e144c01f85910de21a3c16a46a7855e1c0c289803f0002164422e86a70e0a1354536875b169e292c1fb85e301662c223adc5910a2600fc00082af09aa11742fd934d05a91c161cc8397072a20b2353c2af0a2600fc00085930b22125626a8d5a855f164c2c8851319de1c0c22e82af144613c448d42af81660fdc381800108ba2c2415787c10f861b6424a80110b9a49bc5be4495872e00042f1860116f90abe2c780010e06125422e8b0907ee0e5c15785e30c021132157c513007e16441578a6c892b1b6c2a081c311910abe381858f08ba12542a081c3055e1a9a381cb710a27000440684d50a2600fc2ca87050a26117497a88252699144e406800109aa203400085070e060e120f8c63b03e100fe22e875b0b6a144c3ad803f0b26165422e85712526359c2368d2894ef24f44958b4881e303c411a964912430d6c189930c8a27144c3988a828e9f1d3c6b548d592423bd2433c16f0ef20d52198c33107051d6e01f8b708e9f11b469546fd9dd612d474f4513807e144c5b846f18b1e3862289c03f095600042c7859508ba1d6c9e5874f0dfa144c28d86f108da35bc347934d1c3217ec2b887068a2700fc000859508ba144c3a5846d269a2c5237ec03f000212aca39858f026e146c3a0874b0c2a52142e285d10d2e1bf4387474f80021bac3d881b903661eac2ca8d2f16d6144c3a68b0110ce34c42b8874e90cf08d41ad930c904b185ca42475b807e164c2ca8d691a52164c01f859508ba00043a5934d08da359a01fc0b3007d1bf63b687cc8d4f235422c444d9776219a01fc825089a12ac00094730dfa1d6c3a0874b16fa0fe41cb8001095651cc2c8868f08961c9430a8d3517761a9c01f475b800212aca3986fd104a11342c8851f025232543478b750eb60abc69a852b14ed325622686fd08ba116427b8b7d97762df201fcef50a560abc0988eeb1d3e12d420f8de5007e36ea412c5070956000464a870a846b15ac4128234992b113422e8f809777)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5024adb491b8856109426791650832458c4288089011a005472d844107a213e40e749178c1a182c857847322c122fe26b84c109aa3f448b3916d17be0e44aa048538c0607ea428c4cf0856442442990af0832458c21691690ea203ec2129165123656dc82682d121c619bc9448a09088a245a168c2270d520a2445f885110c20b4248dc0fb044e1aa430685e70856109426791651cb610b48b4841922c620c4419884f0fe61fdc45f863f21c61cc43379289291a282421a844522c201541e584e90b5a412c28e4917a4fa52b4132829706a9228611388bf055a214441f8df090a703ec2f384190856133c8b18397084a4594216916903c2442414486a900b6214c48b88a1209a00ecacb891b0186224a450d1092b6e08b4450491b83c249a4acb491788060894a8a48a1a21211cc8b0860b106a20cc43187f70c7e1cc42d689170186228248bc05b02a2147428f82d309820aaca7f821291431cc402d915b0e6a45b426a85150a3e4aa410988ad0a660892429d10908e64584305821d047a08e48ad904d2b6e20cc3fb863f0e621cd48b685ad09aa01c428f473f9412073a07dc4cf085610648b1842522ca03ec857916b0186186404991090512090439f8015011e085c16186bb161a246a39fc42b099e03ec857805b0e7d1d46335853108051cfe21584cf22d603ec857841922c610948b2910904820a242169169018618640498217043208942988533221207841cb8e5b039e04bc183803b12361f3435e928d020d11ce2208066844b3d0407e83fe81f7133c21580fb1fa200ac2129165085a45a420c916303b2089404484450d3e1004944852b0b9e438c5ef916700c201dc1c8916100aa1ff4429873e844b10ac267820108e60894871841922c610b48b4866f011e3d042988a0924fa52b4132836506a908962158425099e459420c916308e6110c21a891722c20154308838d03b203ec7e8802b22d6396c216916900ee089435e9109117e214c45087fd079603245ef84e90a5624ea112c0770856109426791650832458c2398443086a245c8b080550c220e340ec80fb1fa200ac8b58e5b085a45a488488bf055a214c42888a10ffa20fc1e580c917be4c54274852b043a0894254810722b61d4436f493b8dbe12a2239c42b084a133c8b2891722c224ec20c91632512438c03b827d00aa0e340ec80fb1fa200ac8b58e5b085a45a488488bf055a11cc4298851020e1ff441f8bdf262a14ac11289450d6e4bdc8ad493b899e10ac20c91632512438c03b8055071a076407d8fd1005645ac21291651cb610b48b486bb221222fc156885310a21ff441f8bdf262a14ac10e822507fa1adc8ad92f71e45245e267842b22d610948b28e5b085a45a420c916308824cdc00a80651fda0ffa07dc42b099e45ac48b80fa8d3f022422283fe81f71a7c07d473f917e442234fc4cf085610948b2842d0b5a45a207dc4cf085610948b28e5b085a45a420c916301f614c44f8928d0856133c21691690832458c85780fb0a5614c449d8191084a459472d873f1d4e1a7c21a8441088a0fdc1fc91610c22015450e83cb1146215441d8a23020e336c10e85ff18764132511c4cf085642bc21691690832458c9489109117e438ca56826506aa0dac1b6858c943b13a428a469f8856109426791650832458c944847d21c61a7c13e9109055a22fc428886105a6087410f86570bfe41324f8c6bb088611f239fc7bb0d7a287423e40fb927610ac21284cf22ca10b48b4841922c603ec39f87bb0d7a11f422089f122ce53cc2e885c90ca127c623f89ec8e7f03ec267842b0832458c2169169127616140ce8583084a45944a28e5b13e21cfc3e686b7143b11044f6473f92761f04652879e81f710b421584cf22d224ec2c2819d0b061f7407d87c10e7e1e7a07dc42b099e10648b1842d22d2396c49d842522ca25142c187dd0b0a0e5c3e6866b0d6e100c2228015003e03ec67149f18dbe53ca48bc42b099e245c8b541918a6606442c24917899e10ac20c9163085a45a472d89169237082ca6882a2922f186412089171236171c504493b8856133c21684d722d1246e01c93d12b2e02c40a049178072016cacd8241109a01cc9bb865688e701dc10e8241048e42bc8268055055a00b423944cf899e10b4359927b09a63f4a489d4fd088249bc005800d29420f4a267c42d083210943598913001a133c93784d3122e45ca267c6b309a61acc21684cf09b245e2267c42d122610648b8808f21ca0e34359945b0c0a17f482891772722182c41884cf0da2246a497c44107a5244eaba86b309a610b448986b31237130c8ba49138d6612ac23f80d1116e136493c8912922f45c4a7e916e92271064216917120a245e48ba84030da24e44290949a92231b6c473c52b094d21663918d0a903715b446a881b10b20a8246ac15906c2061a198c7e90661153e49792a88a4f074c2a78f8f143a149a387c5c70bae1c3a0f5c00d006e00ec0f548c995b223060388bae917f0ab48fd44d18a561342443c59d2799208e2e885c90cad14a6279872e887b055c0ac8889110e117441180c701264eb20d7c6e105dd05761f5876702ba4d1c29488e7035e230421e45a98da203449be45298b522874294489d86ca4c2a441c373267521763e98910905b37bc15148298fc60da41c2480d8b8a1744387418184c2) (ReplayFast.packedGroup 6 0x5d638b817486bb1a8c04a407f9a161a8c1d3875d1a160e9c3b4823700fe11dc32080c508ba02cc036956900ba0ec41ca87d906ba230446489b10f6a2cec2b185a311e2237451088ad039e33e45f048c9aad20ec446482c913361ed459748c18762265c5cd88c9165a1ed61b381630f691da63b48bc88c832fac5d382c917310d7668583a7046e01fc22080c508ba02cc036956900ba0e543ec88c113622f045cd803f1676057c2db88ad012219041ea403f82b2158c1ae8097007d23063ec956900ba0ec41ca863511920f9445588f30b46151c4608b2d05922cba460c8c103861ebc0c081df160a265a460c14103450e9e11b807f08ee031422e80b31a161a8c1d3806d2ad20ec40b088c117722cc404a8bb71193074c149c7db0c6a0a4a0b0c01f06e205843dac14114390e9e11b807f08ee031422e80b31a1601b409b86a300ba0ec41ca83a7115a169c3d78bb9176e232404a87db0c6a0a4c0e98b30874f08dc03f80c5016601b4ab4805d072a0f542ea92690247171403693c5039e4b0c151407f846e02cc036805d072a031c1d383d50b9e175430d807f108a048c44992d68ebb2ea45f882c917390e9e09482370166031c68588e10d462efcab4805d072a1d741d385c70b9a0cb444982330f7a2eea3b4cba317211d762848b2b016622b40a98129018e0cb4284809300da26bc44987af004e059c0a8850504660e043e787bd0fc60d6c42294ad0f6a1d743b489c08f6b2cec5f5942117cd1d762389609174d0e9e09482370166031c685806d11c21a8cab4805d072a0cb41d3940d004e26c44d389b3133618d497843a7915a054c28493c50252031c04981372672054428283a704660e043e787e306b6064c3da89c10ed2269c5e38b3311261d7401f47698ed218d459d8beb0abe00fa4e0cbed17ea2cf40e9843a8f6b42249138fff01ea475a11bcbbf0d462384685952b00ba0f4c2e28237018602fc1ca89c100da02bc3da81c50ba204a49e28509176e2bf499c815109e22fa41c080e905d20d941a18b0517362e745c88b8b0c6a43f257ed2f908e220462348bc2846f01741e988e1177e08dc2e287b5a78a344a11bc05d07a617442e2952b02522704685806d11c21a8c1d88395115a224c3d78509267205442788505074e08cc3e787e30e0e161c11b87b517da2f945f78c8317b11ed657e87b4846f4be411b86ad16391ed62d188ed11762e943da8b1d26aa1cd45d4881117a5345e23386b98d722042685c8e100ba0e546858479256a27041e985d10fda0ef2689c1511495342e65c88e1086134265418b68974b2f344088ba499f3045c87c4cdb8c760a4a5bcc54b0ac6156c5bc4a9d816611e406348e18d46041ca588cb908f22492351d4290eaa0174351803b101201ca351ca9d0d462384a14831319f220243f48cdb018a34245db8d0b05462e42685c80924220a8c5cd8aa32a462e3a684c4770a0e54aa67cc6a3018a20243f483f319b7500466d86a300ba2e04ab487cd14da0e1266dc61f0e425212536c66d069609a2470cbbf1496238466d8ab29497292c78d8a6c99c70a245854cdb8d46017422083d30b9e0544a00840091c32efc3518cdb11c22b9a66dc05d02a2501a470c0c511c12a76351805d170211e43f294b10d812a465738ab311c3104c43cc879043e2a4243ccf37045a3c6218fc31f05ed1a8e35187e519721b12351c05d0d4602cc4048a9c8a6f14dc27346a380ba2efca58952b0a1601cc01d87e90a16141c1c392110626336c62886a319b233342328cf68d470b2c35586ad0d4621e463788e118f1336e66d8bb717722a9cb078baa99b74be435586ad0d4621e45db88e1175d32e63478b28994b047418c9412992b038c0134b738bf22dca5efc7bb070d0c161829614858330741da82c09777100c4224b7d8b8e52e254fcf2506fe1f32545c71b023e4fcc9eb46ff8822464a160d289058101fe02e8395004e113403f45e795162a7c83a85e720e51bee37d86ff0bc52dd61b8838096e700d45b94b7196e21ab4adf4b73a7c60e925b8d1d70d5647a25b5cc1d25112cfe3de93c6962b1cb419941ff852e07fa128c79b1afd001613982ad0cc237c40028250961b090ca2a474f8e9e3e7c3a78b0d1f192c0620e8b00961b1d3c20e8f7496172c2c113822d20452c2e84d821f21a52c0620591cc95e7138ca994ae795ce406c113907295cf08b410f90bc95672acc116821f21892ace841822720392a461138f2c950702cc056840080ff01fc4224a6d94964064113905a949708b465c4a2b844e42c2511c7bb2a39287602e83950aa527c611589658bf238b2316c31b023e18b4a21493ba59a442a49ac0b10589246e059868f08f22112293c15b0a4d245e30c88a092233dcc37f92fa91fb18e43ed847119f122fe238940a8d634c1c35848a1824e23f2001d31100050a2e1ad828b04fe3c82145c93520920a2c7ac485184161b0239fc72d2c79133e29580e68997503429584c112ca239c27a85d70e7d076e265891081f710ac267841922c610948b280fb122e214404790e30cc2076c044808d00ea179c72d842d22d216b448d81cf0292500410e91090d5222848578239209a00b4adb88bf1066147c3fb94ba9237133c215891b22c210648b18851011e438c13e8089011a03ec72d8055215e073c0a49401043a08e4884904d0d52)) (q (ReplayFast.packedGroup 6 0xc8c0938bdf06192446191812719e523ce1cb8399147a2a2452848e182e6162246ecb05136d232651a94ff14f123061c9839703ed22fe45f8a8f0fb62a5245fc7d70fb22a32455c393072e066449848a986ea4cea432c393072e0e64588913d22a645342918a6a90c3261ca7f8990909b00842ec87c30ede099c16147b5872e0e64a8d47a98d0a1ea23b4c19909cd1d762b9862c8d730d84a2540bd8d360e541cb80bd08b51a8e34784528c8b1f044f64641804a0e4c009839707322924528855107d648548e584b509023fdc9f48a4e8c5b059463e45e78ace1544543447387260e5c498436b817a4972149d253070901fe2e285d10c8a0ef2014c07f005232e4149433b8fda0c8c1c342939e6224920b0c633183a54aa014c029020e01fca588c1d24222132014c07f00ba0dac3199265024601fc03380fd078a0784316816100ba0ec41ca86b9108e222c351930508ba00a4673829280530ec403f862d02c20e5402e956903c20f143198b8724ca019c07e81230d72211c44586a300524c1422e9401153e4c04149c293176d00a6033863324ca04cc6cf863324ca4aa4033805d072a55a403f81e1078a2e1c07e81230d72211c4458073007a00e40148017280213a4311862d02c20aac977834f067611ccaae82ed1b921b2c2eb86e504ce179c320851f09ce1e641c045e784d64bbc2f38b4506e205c4290853d2a120b3c255885f10ca2184466890d1066122c0f7908f21264f2482c46b980da22b40a8808b192a42e2316c05d007601cc05883e500ce03f49a482970c3f05441c043e5983a386c162433b860a4b1a0b0c3e500ce187c351816100ba211c039803d00fe0cec22093048677222c28f84d5126105861f280670c3e0174423888b0c5a1a8c28f863309e201cc01e803924ca0f1403f84e702c24c1431992a905b2019c445813301fa55a41d8845d08e6073c18281530a8e093419d809515c60c6c7b1433b9eba23c447688a9110222fc1c0835b067632d20b0c05d0c3e01cc01e803907ca019c423888b0c5a1a8c28f863309e2139c1668017280201fc07e92650266048c5c383c52ad20c4c0e780c708ba05841c293010f9e025431b82a92a72307c60c88f905ed04e61b0813882c30dfc1a4819702c11a8e90892648c5b0f9493292110c5919063ee89111e7518b61f2861f00ba211c03f809500ce222c1d8930508ba33dc3ec8ae5199a075466d461f80fe0f9403380fd0c6649940998123078a0784ab4839502a242e40e780e3011650fa2dbcfdd231212d48ce43e580fe01741b5cc1d1c3624d2119c7ed04650d7636f84a6863f0dac9c241eb86e20aa20b0c1710a6a1f32078c123061d01fe5df805d07621a8c470807f00e6211c01e803b01e2058467381eb01662a74063845d08822a44149c09517722ebc149863503aa0f9418f8ab483d7058402e807f00e6211c1e985cf00760aa41b281ea856b11e4361423786660e1a0b0c07f01e216843518161009a0174039803b2802211c47083b107ea1da411b8b0505160994130851d09f2173ca188d9f0692524c790423797362e74551847103aa0a4a0b0c6a3009a03c402e807f00e600ec42388e1177e0ec443c8ce316160fd40b08aa505961aac3ed81d5180e336c5fe4161876230d46338ac50c5a1f640ea8c5319b613e422e846525de367c62141238c3e1cb4a4240f180ba01fc039803b007a00e400c9401108e23843518bbf07620e54091816110f22b9c11b952b07a617142e785d104ca0ad407883f306ba2ffc6028bfd08ce31442d683a7880224c21aed30b14960ec41658c43186a319c31d86b908ba14042788b63189653ac50142b5809a0ad422e835d1806318c6208c330c761ae21aec2c7050209c464d8c8b0c7640c215ac2b5058e0b342188c98856b300c165843118c108de5df823682c31a8c091804d00ba01fc42388e102c2222c320847908610586091805d00fe01cc01d9401108e0f4c2e7826502c20fcc5cc416180fe01741e9861f0ba254ac351804d002e2efcab487ef26163e6c3e683330e7e0d1c17640f188f61fac0784123856a017403f88470d462efc1d88ce702c20d745f78bed178e1f4409180b3018e117423c8beb0c6a1a1c33a83e512321aba091cbc717da005cab4805d076254ac70d8bcf074e2fac3f68123070d0e9e31a8d1686bb2efc351807f02c20ad402e8073007600f400b884711c255a41d88ae714960b2c11b952b1c36048c6bd8d351aa218ec59186b882471fb49648365024508de43c80b3018e110411b42b580fe1a8c5df816118f108de2098ab282c3005c02e88472ad21fbc9858f9b11160d94a958e1b02470ccc6e4873e80ff048c03f82b518f101fe5df823700fe23840b042378246342c63d812318de339c11b835d0fb201fc059806d11c22efc02e83b1072a11c445f8d131156077c9e288f30b8a168ca428129115a224c3d78b82824701fc1658d0b056a33dc03f88e1177e048c0b0d3491a25048e03f82cb06ba08dc0598d0b142e048c67387d900da55a41d8809d02c2031c22e8ccd0c76336c1f281d311562e2447982f6824701fc16582370166342c036956900ba0e542db802724d2073c0718ccd046e02cc1ae807f0596342c4708bbf0c76048c062846b21fa0a6458741238fb22efcab4805d0762031c091845d290a336c39f81d316ce) (q (ReplayFast.packedGroup 6 0x23b449588bb2c2628cc5179353257e27721b1c7d912e225ac2a585a311da22ec9a9895c83771b0c05ec395073222a4a7f88191426056c1cb8e25017a193c1be87d9091206ecada85a30a9625c20ddc7d90b2212241cb839911e223b440985e1037625c44b1836312ea25ac1bd86350d0a489c907852511fd06ee2448397194a28cc51c81bb145d17864b3940f145902f605e8393072e031449840bd872a22a440c8a130fb2056c2f085cb2a1e271433e81172a1e02f422e80c50f7a17742e580210bb2174c0098ce7070e06149368313160a0bec4ac41bb88de56d447688bb28760fac8f784d5241e06eca4e92129153147440cc15b030609140ad857b0a02293c2448a7514f6389431a89cd07260e5c23b80c514c20fac90d88df23990df61be89cf14b10df6232847114cd09161be82450a1e284a1bec7d9048a1c540ad84890226339c191837d2606282c4c289ef13b623740aa43238bba00942ec8369128e4cec19182ea8ed31a1c63b475f872a0e5c4e046a38fb225ba1bec37906fa277a244c5750f69091612289850912409a2c0c7e3070d12260ad83970fc221942bd8a0b13ee060c2da8a1b1c4a11dc31a855713fa0fac90d424582b62584351848908ba234c5098395072e1e94122448982b616042448a1311a627dc0c1847714362bfc4fe4489823e0e4c1cc87d903aa1224a9786eb10311a8e18988a882b7056c513435f872a0e6438a86a282b702540ad899b0a1e284c35a87d10a0a281c2ca89f70ebe269c23582f711da237447f415b8ebe025435a87d106be17742e587090226276c3b48961134e00941c98013073214045038595023e3354085898509ce07442d6896d0ade27f4505815b13a525b61ca83970f491da64b0809514261da428e475f872e0e643b0875e8ed3164435a87d1134e0e541cb839929fe27ac3b488dd11fe51443afc75f13de2a2450548dd872a1a1c3448a1b25ea27f23b4c80f19491ad61ca83990e2a1c5c4c343638bba172c2ec85d3072a0e6438a871712da53fc4b1435f936e172c009835f24da00842ec811304ca004c0528b0486bf172c009926d0042176408982650bba1c241af88dd07260e640cf876886bf26dc5108a0b0226276c01085d904ca0d7c2e5801324da0e4c1cb85550cfe4b248df9067235e46dc8788a1b0afa101c13686870d6a284a1afc0210bb20d6c0898265136e0d7c1b189ef130a4e843dc9262946b1a246494a218aee18b2464c39507321c5438b88c88fd71fac23d86c4943b2d0c0fb4a0386c24dca4f1c395073228bca7f8a608d471c5c35149dd872a0e644ee94ff13c521861ca83990e2a1c5c43049d38d1253924e8ca7529fe28ca21fc43f11dd2576089895c939f0e541cb845d08d21e9452449c5872a0e5c4e1c47d138302cc22d49b9822627924d9c2a905460d9413449af8226278a4d3c37d1337044c4ed4999838e1f324c3c9eb124753fc50348718bf25742435c5f50da61eac438892329b51c8e391830a907f0bcc3d5886b107e2132249c5950b26124a4bdc7e90709256e01280131dfd24a63ea843a915717e40f7484d8c2224a2351ca3b29fe29f2110ca4b044111462a58bfa887b0e5c1cc8450846b0e541cb86a2832f0e541cb868f08ea114a089c197022602c44268341046a4c2c1c287bd278e09344c28a2713de284c1b0843c846b004c0a1801b046a50d40394235812a0d6c2ee85cb0e12004c0128143021621341a083930732261451389ef12c21d843e8815903a208d427388ab0126347c50d86750a8e2262455c9610036004c982845d0b5a01cc509820f281e27aa11ac1d1144e39c411a8a0482871774012884d06820bb4058801b0ba62464038821902860b12426c84d00e22134a1a820f017a256c42680b111564fe24add3291f36286c04a89fd144e26dc4f5896113ee284c342846912b5213645593c701620b14426801b0ba608644bd832312320d0c1c0497b816222ac16280132b2d22ae00d80130f7a0e1c1c288ab0576051c0398b43260a11743de838511560aec1c38147041e50d434886830bba172c51389b7196e27ac04a896113ee256e33b81aa91572d0c05882bf0f7a0e1c18986910b96004c93685d3160a08f4722897b138a26644e789d305e248443e9895b163e2742426c0210bb20ddc1338b3f0709044e0cb80b1004a172c01085d90726004c1cb83992602339c936884d06d2099c9e388ab0f6a15d42a2879b022655cc582899d12a6270a455d30106d200842ec8ce704ce4f1c3e580b127d61f8c1c380250ba605c40e7823d2b3121962b887b4857b0bac32d41978162177401285cb004217641c983992606065c31682bd2866261c175934f052650d41338709278e1ef40268385115621924c3c2bd032e18b498185dd0b9600842ec83930732083c9088709130e0d9c13393c711560134432c4e71ce221924c3c0b100420af4a19801b0bb2174c1c283810f7a540c9e3829304cd0af600d85d300262dd44c38323041e01ca0cbc5cb0026266c10781fd032e07ae05181ea832f266c10780b1003600842ec85d32866065c9e3826706ce0a4ca818380832f1f1c3de87cb0f860e1c1c28301032e0af24cdc0b10bba009401085d90ba60bac4c394330526099c9e387bd1c8a0e1a4c3c0b128722dd43de8e4505890a4e1b3829292b726e4191895a9233) (ReplayFast.packedGroup 6 0x56c38385e706e5056e12780bd0bba172c386876f07320e5c544837307421f840ad87a0831304341af818886e70e4c1cc9153229212cc892435f87320e5c544824f06be1204505436387260e5c2c28363223e44ec20e85ad25b90d8e1c983632252101c2d6914486c70e4c1cb898b082216b4890435f87260e5c1cc9123226e10448a5418993d60e641ca892282271bbc33a9158821b093c01f8095017a17742e58393072e0e6408687150e2e044c54483730bce1c1c1af86ef0cea0d8c91191ed0312160a1b9c10d07321c4c05e839506e627b2089c39507322904a7f8a28821b02543eb824f007e0e5c1cc8389021a0e8c23781130876156c2d18521151223c44dd892b087e00fc04a87d70e7618d4479443f8626220a122c03f048910ee0868389017a0e4c1cb930302ba161449841138592044c41489de874717742e585d90ba6339c4e482c913710e862ad8551150109164f7836d136d04361c480950fae093c05e85dd0b960e5c1cc8707021a2a242f3858306c62a4c23785a311e224ac12286a91ce21cda122c393073209121b1c6ef109504362ee85cb017a1c1c04a87d7049e00fc1c98397148a291c2b086ef0cea488c8f69245021a160c3ac836287130dcc460824f007e025401080130fde4c2c7cd835b06260e24523926306ca02921c4c67514ee3d0a1b9c03f05de044c4ef930b05920dcc4dd42ef82b64c2a16ac70d0f41056e1c9839706da0dbc50e403f807e093a0aac397244504362b08407082210fc17b403f85aa17742e580bd007e1c1c19a8095004a006c01085d907120e4c2e98395072e0e64377856702aa0bbc089826904360e8405e810d007e160c1b187b90b1a0b5404a86ef0bba172c3838393072e056c0dcd45f26ae474420c8f78821b025401f810d05aa05544c28335004a177417785670dde172c05e8707003600842ec83890726174c1ca83970732044c134821b03720e8690f923b23ce480c8bc910521a21b5406a83a1074618443328a2483731fbc1c983970b5a2da40adc19f0709055616a8567012a1bbc08685dd0b9602f401f8707072605540ad862d08c2479a0adc1b902aa0e541cc94ff05aa159c04a86ef0fa21d8408685dd0b9602f401f870706f210bc3ae89910b2a056c47f868307260e541cb85ad08a6263c23088b0885f0e541cc94ff017a14520dcc155072a0e64a7f8095021a02f4012839710c21d74a8389110a31062620884070d1905561ca839929fe0b5404a86ef0fa217742e580bd007e1c1c50381551415056e37787d10ec2249c49b941112421e220aac5670ec20e4c1cb8399090206e48f0921911c6104449b87848287151c31685e6821b04341b08761007e05cc05e81430b16127c2ee85cb0e0e02540aa842f021a0d8404a87d102b202f453781d30876024c23941558fa20e4c1cb83990dde487c91d91e70f12104c25a81891281043601f8173017a050c2c5849f06f202541af8a87021a2a4c3ec86a302aa23b434188e3268e1d7c534410d817a29cc0b980250726004c0ad810d12f2252c52e415b817a29cc543850902b629720a1c1430ec20b5224fc56d0ad229ca0a1c49f072e0e6429a81430f82149429e4535872e0e643dc85af0a79050e24f814318fa14962a395b905aa10be04a87d1007e02f47cd8e7106261e2449e892b0d6a1ce216ac03f144d050e1ca8399038613fc24f859b0a4a14d43e680bd0a36172c01f85d3028611ec16a86c2828705cc2d68143085d149624f85b5018a230224fc03f017a0e541cc837c88e702f401f81730b1a11ca01fc03f10ca122605e83950732147c4f6815117bd093e05e8a04807f093c505803f0912155c29285e1012a02f41c984771c4a29245338a5f0c6a0e7424f45e18a4a282c2448557049e00fc05e843507d638941c98395072e16b48e591f124360f6c3208a4c8a4b093c23d803e8913282c05e84890aa22812244c24f08ba282c01f8113260625f45fd8477131d056e04a80bd07260e641ce815b23ba1204530819714e2389431a91e288c30e744c6445189f61cba127c03f11a60e4c1cb8b6902bb00840098ce7014900fe04a815d049e2a0423087d9007e33944c9424f82ba025412787d919ce33944db803f1309093e0ae80bd14de154419a85dd0b9600842ec85d3072e044c13489e508a208d453283eb19ce33944e48585049e43ea228c11313ca15441cb845d17f6246c532415d891214949818113117e1144342815d1502264c01f846199ce271a228ca8d150a279c23084508a930e541cc87150e2e27420aec5490a9611840ae454986f2025405e88c911ca29ba292c8bf06f2025405e8a5f14ca299c531859111b611bc2a4876713c6168c38b88f512061a1c08989e0891302f41ca83990ebe1f1c4f6437d8c8a0d8a1bdc70d217d0d8e1cb83990a8a542429e4323897e3dfc0cd8ff4848b48e48f284b3248906ee0a6810c82b70e4c1cb855107d60e748e540bd812a06ec05e815b0bba00940898ce712320c8c17641bb848a206450980bd0a0a293c0dd8a3100e226b40ba89ae83770e5c232847114c2246c53d40bd82b6091440c8a13072a0e6445494ff017a06ec4b0848908ba503c51995b511da22ec1cb891b145e4d4c08989dc8377056c05e839511520e5c1cc864f0fbe53fc40c8a130fb20914244839f0376189c1b195b511e2)))) (q (q (ReplayFast.packedGroup 6 0x1fd621384291b791dbe2cc87e10ede1bea29bc5310a6d0ebe25a84b7235e0ebc8e147b581a212d424745558ac2155467747af8ada2d7a3d0c83113551e7e2169128867b07940f0833c8f13276452b478580ca385a3b8c66503451d9e38981a28ebf023c3378264817702ec013475d977e49fc03345a38b4605c23acc76d0f3d1d0612493288e73153c0338be88e6f1f1c3de87568df7186c66e401380261bea03fc01300fd1136009844c8e3f004c3b843bd80260ef20b6c01302d9154e00985528e2b004c667411b8026046a389c0130f5d1c46009884884b3004c12c4701802622e20d8c01303611ad60098b4e840f004c10346b18026224a351c0131c651a26009943e82bf004c0af40af802602ba081c013020503fe00980fe8cfb004c96946658026287a32dc01327b91966009932a8cab004c965464f80264a1a097c013025d191600992688263004c098464180261c42013c013004d178e00985e28c5b0454360461d85720a8c4ce45e785020a0c7bb45e183be07841108151043a00622eec0310da63a122ecc5cd0baa195a1cfc1d3073d174e0e989288b970c6468342ef88420bba2d7c1d511f9168e3b689388aff17b43804567806a3eb215dc2bb05f1152601a88aa8a5b1b8c29645358fda4afa292c5ed1f9d142611c8f848037020c00d40018002375a24fc0011c91126e0008e8e8913000476c448180023b52239c0011c3911860008e5e88a70004739443f800238d221ec0011bf910ee0008dac8867000476d442f80023af2206c0011da10fb60008ede8747000475443a1863220521cfc7d509350e664ea83ce85f319a417c4397a0d238421cac5611c990e4e2b4897e81a71874069438983be078c1bec9ff20810dee2e685d50ca90dce39f851c86db000474040118b9a00449374285a5920a144da8a1706be077c0f182c904e90d8e358925686bf1e2c4eb433d92aa4d7c4d24323a2160cdc86d42ef882a10b47be42d58bbe17346fd42bd988a221419e42a197be0c2a142c1df03c60a8213dc1d11286280a040c013016604cc39687f51b3e22f404080c6849f2dac9ca42458d360ed211ac61904824d120ddc67915c9065e3a087490f99062669b8b6d0ab234ca0c3c60d0bda088c321415d8e3e18920adc15b169a44e4203912482b744d48a0840f2241055630883ec828719ac201411382661cb4810410d9e9e447c215913a817b17d41d240978d12323a010cfb915ce089c58d401b85363c92009c021286a006c00980731012008201fd04127724482012c61101a20fb2010c03f072e0e64086802108ba08d40128521151228fc22f88f2804b093c08680210bba172c05e80970e0e12249de845d046a02541cb83990b16044c0a1841f02aa48640128f8682ab0e5c1cc84b30645050e1c9839723a21bbc534845f14b9044e04b80bd049e043401085dd0b961c1c22e8235012a0e4c203840b03761bbc8f64097821a008422e8235073e008422e88d307260e5c0ae840c8043093c05e81430226050c04b824f007e025405e85dd0b960e4c1cb839900421c1c0c385830b1a2a2452386ef02aa48648e89357004b12d40cd8ffa8043025c086824f007e02f42ee80250b960e4c1cb83990e1a061c01091c923a212dc7f289ef2496256c0c48f6f2352065c4db402199ce093c04b85cb0bba02f4386818702b60e74010419787260e5c142911e82b709ac1cb8399032e486425f8ff502b63dfc2159216832f09ac1c98397096612d47fd815b0371061e1c983970732472c90a84b3243d0086012801b0042004c4df415b83362d0a0a1c097049e02f42ee85cb0286061c386815a830f0e4c1cb8399030e16b48e584b32429061e1c983970732471c259920a82b70e5c90985ad243d025e086824f007e025405e85dd0b960e4c1cb8399012e056c2908a8910ca1c1c52386ef08f6061c8ed415b812e050c0868197049e025405e85dd0b960e4c0ad870703761bbc34684110d3906ee54383eb14d1056e01f810d012e065c0dd815b118215fc08680bd0bba172c0108013014a1c340c441bb94860fac51f415ba77a04320a1c10d0a8e4ef204bc24f017a025c089c54707421ed40894097849e00fc1cb8399028614845448a4502b6025c0c3c39d11e5025e1cc8397151200fc933898903a610f40a9876d012a1f642d188ef116a207404b85cb0bba02f4086826b048a0dea04bc399072e2a244c4801b0726004c4dd94171686025c79e843304f6061a0adc399028602f41ca837c828704340ad814283131dbc1b690be82b70e5497a414382b627f4086803f017a17742e583eb148610bc0a181890ede1f7c1b482d4831302542a487d90b4623c4495810d049e2a1c5a483132651050e01f8a43017a177401281430b09056e54083eb14c9050e15e8582821b043450d4113893e159c0a18994821b093c01f80bd0bba172c086815b022606243da8a430aa21c341b9411382b60434127803f012a02f42ee85cb0e0e044c5234189821a093c1c983990312254c98180bd004a004c0dd41898f2a1e6c1c2415b821a02f42e5839707322a240c4815b06be0bbc1b186590cb50bbe1af815b05e20e641cb8a89049e02f42ee839312a60bbc2c2925f0cb50d7e0ad8399072e2a2412780bd0bba172c1c987070b06162c4a9819b1181056e1cc83971512093c05e85dd0b96) (ReplayFast.packedGroup 6 0x132a196c0030b1d09de00186c884b7000c196425380061b7a0eec0031e7107660018f708283000c0a041cf80063a9a0e6c0030dc1072e00193f4831b000c33e417f800650320aec0030cc9055600193b081ef000c9a040cb8006254203cc00325ed01de001864e80eb000c942404f80061f32012c003039d001e001818d2a4d000e0038003083a107c6de84072afa3b32001c25300ee000c0278dd88007000c03b802504d6390c6ff88851cea08ac725404f8756013c03a84c100ee3b4c06884ab000e00cc001802504d6390c6ff88b11dc216fc3bd807880ef000c012826b1c86031403b80cb1b7a0a0c6c54075800600941358e43000e01d40628b052ac2032c6de84111b55032e03b8003004a09ac72182810512383203bc003018a00941358e431bda36541478e568007001c0018db92af256aa012c2530b3e1674001952b000e0e2c1d5804f0b32166c0128eab1bb222c40198ee10bea12fc03a84c11da61b4406880770a3a1cc474286f51bfe247401d85ff048e233445594010f6a124470f83b903b223ec1ff83ef1d7d01de01282531bb20eac027807509823b4c06888b11dc21b4400384bf0bea00cc1c5859b0b3e04dc288892d01ee37fc403803b0bfe091c46688ab1e46195c2488e1f07fa18240ec96051d7d01d600382531bb222144588ee1097e17d40198e75039616642ce87c90a2e4d9409b87310b523b4caa78e61061a103c97e823505e6387a012c59f000e0e2c3e581cd0b36031412988b10196057403a8ecd1b7a379c7829561005e17d471d82c32ab60ff403b80131dda197471486d1004901d600380c504a622c4065815d0856001c2f8838b0f9607342cd859f1b82361c6cc8dab006655846c882c32ab60ffc33080131b6201d46c686d102a905760038411018a001c2098dbc80f3001c2fc83ab009e16642cd88e10275000e003839b0756013c2cc859d000601e40ae85150a3a053425584d5098204dc1c6415d8756013c2cc859d0a2a147426a84c1026e05fc0ee807102b907760038e7715a239ea0aec00702fe16642ce851d0a2a0eac02784d5098204dc0298db90bd62abc0ae8eee82ff03142cc859d0a3a053428a84ab0756013c26a84c1026e05fc3c1824700a505fe0bf80071b62362c3e28d8682ff001c0bf8dcb1b8624cc4f8828f1f9905fe003817f1002383a0bfc0070bf224cc557939e80f3561c001c17f02a205fc09b8731000e09dc0a6800300f22abc2f885f51e0901e60038de91bb212cc12d400382fe1f243df8277029a14443ab81370e62167c2ce952b000e0e2c0e5859b0006553c25184a1061a032400e86cb0bae08d420283b31bd210246e88dd90f3637146ea80c503ba0bcc02a8d87090a00bc03c43b38b3e1674a958007071600cc4e58ebb1dc239ec7358e2b1d9e03140ee82f300aa3704170807980f21fe2001c0070756013c2cc859b1dde37742fa8a11006612fc3bd88b5000509de0bf8137000e1d2c6dc85eb029a1e0cabc84de82ff05fcaa3425b818a1b446c3802f26dd05fe1898731000e0eac02785990b3a145c3aa84ab09ae36e43c1817f0bd600cc1d288910fee18f42cc859d198e332cb158ad88197001c2cf94b1018a3ae46d3401380b6090445740078026001c1d5804f0f7e16642ce87c909a6145428b80cb2855094e1d595b3009d004e3e587bf0b32167c0098ccb1986094c74884690d8a3332129c2531bde004c062825b1d1a558413b82a3181d096e009859f1986166c1f58cc884a7094c12d95791d21096eab48e89086e3a34abe8ea1084a368a129c0130b3e330a009d5691d12096c0038ea510920eac02785990b3a167c129851d0a2e1cc425584d70982373c74a80d1079236e42f483dd0dea3a4448e80c5119a368c247801300560ecc1dd89f90fe10f26442954684a70544aa3415d8f7e1f24a5f8db8800f05740038da32afa3a3475080c508163a42003c3ab009e13540ae80130fea094c0158006802701e403b8860800f0eac027880502ba3a5406895691d121fd40038055079239bc6dc822903b208041c887f10ffa20c44218525109a37d417986031cb61b74009870c916b05cc2c3480195a2380a26fc3ab009e2abc76988052a9e3b8426f8e608f8b17e4557479b8b3a166c64b44df8bea3ef21c6cdd91dc23b4c56d8e9086af1b4c179941b25024f22194c5d10e190c9e19483270a39096e1c5838d1d11071e400884c82bb0eac26f804e80270eac02784d50c061f240e5830f03be1f2c3e281c70dba35fc17582e90f36003c1ab926d04b6004cab4815c91630eac02784d50fe922ae02d824126c61444039454d8f5e15942a68b5c915300e40854893982e30642a68c1e910b05442cc859d0eaa1472432c5f71d39218674695611c6120661ee8c5a902b00c451b47f58e964d92207c6cb0da21b4c9a18e628813372c3aa8782875710242cd859f07560ff2204c40f0b32167c23e8408881f1f2c3df86c1081e167c2cd881507fa1fd49d188191d99103e2cf859b102a0ff420a840f2a7e1fd49d18ea090971ebc67d48498da21b4c74a954f1cb520563df83ab0fea205440c8ecd081e3a8240cc427082a3a32204c4090842105475f44099d9a102476e48158b8e176c2eb93a307791fd63fa8dbd082e3b323fac42d082a36aa1d5c5c70b36167c97483ff07561fd4750842d1b45)) (q (ReplayFast.packedGroup 6 0x96c0b843af8b9e07721aac7930eda1adc49843018f261e6212fc0c10049032e065826b278e4e541d7804d0d324844722425d8e4e013a065c2ab06be09ac0658809009a103c13580cb1012013412f8187016201b412e82c5268a173c1aa82668197097c014818704d6032c908804d01620b1444783010a3a4aa41a1854e8197097c0c3826b01960d9ca0080b104ce50cc2e79344819709ac0c3825f269200a444880170162031c13b845d0b9650a406583132ab205540129407022e04d428188ab0a0e13b2455cce310f113b69da8bb90d5213b45548b33178e03b45e245cb84be09ac9a4827711224ed41998f9b0b952246135808329d113962728094911f0c047cd48878b1a16242608a88910b4a240fb4307a68a0c1c01240f781ee0862430c86120e212f483b4861897612fc84c47cb8f964912429c4bb0655212619584bf26a9210e44387290bc51ba62eb826684bf388c12f44978dd205fc24b8134904f146c27d8024875f4fec9e3425f84be09ac05883ae89cb13945b043af807608e41d7926c8f331e640274819904e3fe2408cf0b1e2a104478648079ebe09c48744805a1da09c47b3472b87de0f4a393c72b0e4e178a12ec2ab06be09741a488018c8a00923fec791009d150e0b685428e0b19ac027425f80d601c4037826b041e50d40268935042239147cd83870fc6097c9da85cb9962172cab78c9e84bf09ac02693c701620aac1af81871cf2147408d870504be0dda2f3c5e728b91fe65ab8cd1199a586466147cb897e12f48f2451989ce14623e2c72f009d172e04a8ccd15b2328c2e58cca8f7f007409a475782fe139a382c2ab06be099c0988437869200921e8c7470ea6013a1aac08b0f69061e0c3826b06aa4d221d7c0cd05890d561c08243030d0cb65f4851c8573070c3808180856f0f44a1884f925860092143c705164a46e41ed91b0850312644ab427f82361472137d28916d10776012812f03b909660b38024830f09bc0c380b128460b120c3c187006e4af41c041a58f821ee43ab418d832a00920c3cf2104de09ac13f826d05060a047b590f10106061c058818d26ea0b1479f80cd193a1f0c142803700d61c0412c8354831b061c141827f05023dac0c687cb018a09048dd802907b246d20c6c26f030e0a0c13f826d21e20a047b587cb0bf20ae40588083006e016c38a818d02fe3f8c8de8287096a08ac196917c830f0a0c13f82811ed609bc155826b238208b40d28c1d216a02c416280cd009a1cc41d7883d120a061c15b87be875f4c5459491b4856f0f7c06291ba834b0a0c13f826d21e209bc1408f6b04d60ae415b91c10bda08b40418285006e016c38a80c9031a05fc7f191bd014a05cc38981a5075e04ea143c4b512c909ce09a802484df4b2421b87c5070209ac790827304de0a1c3fc903284e71f147908437070209ac833827320521fe65ea8dc70b9e171c33680790ca110de3e28f2104d610dc13782872066426c3af8bd51b8e42142e783f5018a1c74ab5908b2862206483e44378f8a3c84135906520ce1aa413990290ebe2f546e385cf07ea031438e90632862417c21b83dd1a391fd611e93d0886f418421b905e8f9b13e41e847cba74646ba3e2c7c5018a53e23e4c4f92a551f1613f828304da4c2c96490f123760e143de826b0ebe1c7433e47bfa75246ba3dac14900491e6e1c686c08f0b57ec8a24783a45a1aa48a04695812a1a54564476995762adc55e8abf035a2b022a6d1512276105c7ac4363934626048a241bb83762a6c2a68319196506ee0dd831918d632b45a982c90ed106ee56481bb15d22b84164868706c51dd6795940520891dc609884fe8e8b05b42a04053a852014a386c7bb0f8e1b12381c17100491bee151834905511bd62fb93928dc35104a5646df81be00921bec64b06f907360e682ea8cfb2c8c33e453b8a76266236bcc571872311c6048c65012e30b2364c1d3146919f69278ccc8ccb031c97780e9015d19760b58167004d193e59489488c7b243c317c98b2276101c89445f1825603a2081c06902be009405680bf0206068a2f4c127004916a630b952c8b3f1acc8f1459d81620092233c59d08ce2f1c1e7881088cf11c423383cf179d16765e48beb08ca0f3c5e843e987ee1dd41f4845a8b37013c0018b8080c7018c02f80248b330714973925b0d2611622c7c6d10f690cb601983a5111e21a419682f105fa1eac8af44ad8076214a196c235238208f493291b51c8a182402d81510c5e46bc1ed8033065a419c25691bb108e2d147b5911b050208b45c844ada0ce35dc88d432d847a39142e293c486570cac196900909723fa2196c4ad095e3fc2195c95f201d0c16061812706564e9401286b1065a0c140af808b02e1032e40492110fd250040658f25070909de34893290162163c13b83f48b1f4cfc99492c90d221fb41a4808b0766099c9c387451e450c0618183010766137e04580248997058c1b381a089431244ac88c34892319e4aeb448588020ffc3358540800f02fc0038024881f049c48c80b1278e009404580e30d11102638384090dae1b6435d86bd009d102664887068007000c3c243ef80061bea1e4c0030ee1065e00181968777000c78f43b98006549a1aec00306b90ece0018a9e860b000c18243ab80061c0a1c6c003251906060018180835f000c0d7438b8006) (q (ReplayFast.packedGroup 6 0x2d6200ac015160a09aca5293288133033c04c4015802a4dd43489329047e0fd200ac26b26520c8400a8bd51b8e16a4a3a89250b9e175c1a4845104bd00569948321289a09ac3af827f00361d041fa86c30cd206140da82bb08f6013400a801d06ce0da409a93db0b12390411acb831095061e2f98aac819b1a744a78fe681833c8c41182f506b2013604595548037139405880c1003609ac72183f3060608d402682c7019a0b1430c9345030e0c140634187860608d400d826b009a03340608e4307e6061ca008f2507191396060801b04d6390c1f98303009a08d40c3827f2852033403c43af830a0eca181c01b009a08d408341f98116099a026c04d046a09ac13b404d809a202402687e5003619240608235030e09ac0fc86bb00a618b403c827f07e507e636281f9280206144ce404d818208d400d818704d601341818f2310460ebc35e8e4301860fcc13f82630692013c0e788ad0bd21cba1d7c0c1003609ac0638e43075d0c0e135804d018208d400d83030d7a3c8c31683f328020992181c26b009a2492060c01b046a0304404810704d60304404804d018a2492060c0c109ca09ac00d8235030e1d540268e790162013419982c5278e0c0c1d940c189ca006c3aa80c08b53020c5ea83b2818308d40608107003513b69b1943c8183139400d875509da139411a801b030e1764060809b0326027c12f812f0665030627682350036208c23d826b0a3a0304272818727ee22bc19981330e7e4a9c01244ed89ca09ac00d89250eaa0132272c01b046a014a066c0cd193910de2ff92ea87c31f5c39d42b98fb21f446be426d817e01d43204235846a09b47cd423587c209ac00d9435009a08d421b85b90de2390c1f9875f05ea0ae4063802508fa16a422d4437848224d21f0c741003508d60388234859317d42fc89a9213d09b6124801a846b006c124801b04da083c1359435009a08d449a426d803650d4994826b0b72371c00d8241286a3e6c13593291c8614745f4826d193e0b2434a43af85ea0fca1acc8ad0e5d0b366e3837c81971f041ac401b8196006c5ac82cc84b3191412c4271817e00dc0af809b100106ee21b8180819709ac138801b01960ebc404804d03764ed41f98029030e05441448cb11f36030c118846713450ebe0dd826b030e032c13883f30d86030c144c1490f6a0d240c042718036032c135940103760fcc13285cf27a222ac276826b0036500406581bb07e606141fa41bb803609ac9a4401b84d62244a1a801a823713d454440498136046a00dc071075e3e6c13584e52afe171411c83af003601bc55083870f7614745f485e7037609acabf8c9f0092032c144879904e24ad42208f628513327c13580490ebe3d8a0ddc09509ca08e41d7851d17d2006c0378aa1070e1eec135957f0b8a179c22e82c9051206ec31a83e08513032c2e58ace8377006c03783af15420e1c3dd826b09ca55fc2e285e70186117411c851d17d21ee43e785810196061c1ad875f111e0ae41b380252bb613d431a854503760a222f3c51d25de30340638d9f015e50c424c84fe89cb14741d7801b07e632c40c3860706864aa43388c9e875f01bc00d826b294a192c1908187019609ac1f9827f009a139406595db276a0fcc065818704d6303406389a303020bd41ef83430b8e179c93983ae8ce34ed4065956f2bb5192e1358187294a006c06583f304fe078c026851d06fe0ae402784fb004a367c061867d13450a267b382892345181e065826b07e6092ca4a8133030113963af85b303ee516c35985c50b9214043e243af87e6078c9da80cb04d630344d180c70cca0f7c17a85e70b8e559213fc66d1169006e038801b04fe16021acc6710e4d09fe00d826b030e5294026827f018a032c1ac86b70c9614743f1930304fe03141d7804f09ee0f3c33e43af81260d6c3b684e486b30da4a3a427f818a2dbc3f089cd04b616d428d84fb0601006e0c3826b00d602fc00d81df04863e6c1ac8377013609fa1acc26b003655fc2e48243070e1ee47cd83af0472077c05f870106b2009406f832d05d5172e06585cb1902503c64643af803609ac06588b9030d006e05f80c500d600dc065818704d6006c550824b075e1adc32583870ee61ee43c943af817e00dc15c8dc701060eba00dc0bf018a01ac135804d0196061c1bf832100361adc325877306ee1ddc30394eb16c51dce04d819f16c614743c4811a8c0f03141358187019601341bf832100361adc11e80bf006e0d9c3bb8b631f4a1c74ad78607142e1c043b9802501be07323bbc0bf030e031413580cb009a0dfc190801b0c961adc01b851d0eee285c380813100491dde062826b009a3f8433e401b817e00dc0f1801b0572371c041804f004a173c2eb81310e5d1dce380802506b21f043bb87730bc61f2431243978ef25762138c807100a0f6c7b0827121d50a0e1cb953b2bda41ea136c28321de09b482e428385063c9a166c0cb05990d7e12d80a4858f0d7c16482c7136122e66e385c726451efe00a87be916b0d2c13148b182621472448c3f5286a0132447c26104c600342e3926c859b13b4166962087c3223c1f08f9e911f09c414491068f33032caed4793aae602941bb825b18aa0d6235bc37d2ad61aac356826d220d1a665c18c708b97322c1648d348a9f1d34a1444ed97420b245dc440f84be) (ReplayFast.packedGroup 6 0xc12144d401002e01cc28e815517263db40b84283a33228ac888421fa22a0f7c8874097802a339c04b40d785062c3c116821f15ce0f64860409781ae2d6404b847b0d86035e0a8824906c1025e0a892c901ae025c00a8249048608f49ba82b50c9a0a8c9448371065e0d941fa87a301560ed44258e4081af0ccc3aa87e5270e035c1998755012e0a2433285030d86117415b8cca8ccb50043aa87e50d821a2c35984010b1a24c22a2c7010b950ade66b8cad18f206b46744097802a339c96480970a8a0ada324c16d004e16243ab454584922d6215bc0970492192404b85a1002a01c4121823d00d601bc9ba851d0b4e1b0c15a864d288a0a8c0619289056e192c045802509ea15141b883f50b122e0c0558e408c9701bc320813102fe13fa324c32f012f005467380968b97022c134449da6aa21249b8832a812f054404b8332876b569c2c4439f918a0a8a14ac17f06b9025e3aa87a72802031423c845d0fca0c4c00a80d7070a0d9436093870d060ed43b182a324f216842c889310a8e163428182950faa0bdc476809728a20e7c38c958b023e32a21cfc39f15de2bc45768a990d922b2a1cfc71b15bd025e3ea80970e32562c08f8d02812f2bec5758af9159a025c57b4295852a07542d288f1102604f408e811f1a1d0a565898b07162e2b4c04b8af481af035c00a42778822475200ac0152651081e0618024822b210c0274015840e045400a8294840f081c124827686c31d54199434786c20e7a103c207064209de08a80151719081e00a86c308ba11ec10382379572590460c4207a86a0c4c08a801515462e3c08e86c308ba11ec5cc81d50e32504c5cf8813260623c459685630b49018e45080630b3a085a0c1c34705d1045608a9328828f02341ff411582a204543ef8237040e08740a3847b1a72294c0c1827714b632e428d87b10e7d09de23d876a828f08740a3884702aa577c9644147846e081c964814704ee32e43244277840e087411b828928020fd448594b10939051e964811506d20874103823704ee30343b587c714b632e418892c713e904562e5868f0d161ef43e38207043a500400b801925920e1c0a38115100602bc01e8345880207da08ac21d040e172c3e392c90f7a0e1c0a382371972192408a4147817e211c0a395bb03260d141bb46498d22087452d80c30a3a04cc4de8764822b172c10e8019002e5004347868b018e02bc01e8114813f026c04f80268b9708741fa82371216081c492847908f60314a589401093b3c8c2008279126108de90882068407318c5618c2718ca30cc1018c02840f08741038236877b05d456392e318d10dd660487d50c91081e3f283870eaa1f9400a8851043a4d243f283870e9a192c332821d04ee4b2423d8479002a005c2e5836906ea0b9c1fa8897077a134c8488206877b1d343f286b30a2e42442c283bd093a1a8a2e5c21d002e3064189845d0cd2140c2e586d68cd31d34189845d0fca1acc779851721220ef43348add189e4b8c61146699622254c24e85828ccb1f943618755070d192e00a89b48c8b1b4406886448c93300c5fc958b156d0a2654e828925e91916a5588ea8c5b05fc253416782ce1a22309c5e9011a1a22303c51d0e5a25da2ffc5310b05179e0af87b48b971da43ea8c2505f5096601b884704b2009a05ac2f5016916a6039865d0f6914d614281a7035200e438944e582da14fa048c1c3012204ba228c01d011a09ca21bc12f004e0094071831087e71efc012435982da19ea1a6cc0d0cc906160c28bae84e70554139434b8ad22ce211bc7ed046d0c1e01e8e08860b1cac1a6800286071ca4312407f8d22296a00ac07f002a1b0a17cc4bb0f950b1e2058f82851717243b2427982261472133c5c50ba21c1a0e0c08d02da10120bbd1f923b20f6c91840b584ca022c3da9400802b005465c81c0802b05dc1358015016a10dc00d904925ea02d41338085076a0702133c17700fe099c6ab826b002a02d421b801b03822f5481f840b06f905de05a8177010a070434783b48383099c03f81c082ef0a2c13c82c725ea099c3f280b500fe006c48591290d8a101c0bb913a858f09e403f801b22890a2e48d94b084f309e413387e504d6005405a843700fe00dc3628d5717aa006c135837d04ea108420590dd21b2067c453414782aa00940a3884684cf08cc05a826704d6005421b801b04ea211caef81548513017442340c180360302133c0151e4609ac05a807f0a6a371a131c66d04c504562008b68816b01fc1358c0d1c862c1412f80b50fca355c17c86c4816b09ac03f8e43160a00549828f2305ea031a03fc0b52422031403f8115016a1f9400a826b095a1b04a528736822b0054135811500ff01fc582423f8c0249ba0c2cbb517562e845db80971761000e00187cd004901fe12f80b50fca078c03f801504d6030c9a2937504fe0a24a0081850f35073e131861304c1030611f9128816b005413593490186031400a826b04be2c1405a834b0692009406082770fda0fd41c38185028e5002060c0c3002a09ac35e86bb1e46073c027830726ea0994a0085e9018102d60628b0504be030c00a826b016a00541358277036a0fd205acf23009a098c13380b52802245c0124015802a4b2212fc01b051640e47a4828f22350056a1a801483132e0c0c4423f8036260a00ac0150e82))))) (q (q (q (ReplayFast.packedGroup 6 0x171c2e481550cd6129c23b8344822701e4089851d08ee0c4c00a80b50036025431d8171053f22141514171981e2ae460d8c1511b23042089c333016a00a4280872d026653fc089860f08fe01e410380172802030c05a802908ba005404a863b0a4e1bec3328171053e0e141a0834f0d391bee1b881a88a4f0c4c00d820b1832303c5c68ab91836305c2d781d517ee55349e387ad0766149c0d48b408dbf4a9c10346c9972230dc31b8c348d8b2edc553940f17551af64088819083210ac7f243c98416013a05ad40101690c1e4548381033a0f2205ac307016a50a229dc53b15b904666628ccb199a2b6408c8b56816b0c4c03c86bd007a565c9908307002a516c35985c70a06143423e8c1d136602d45828c0f1832305460d811f15711af618386bd28511b0683c85d711cd1af61838079002a043432987512a1e110c1e846bb88f64e5229dccdf194e583c67042958a760a52334c669040d19ae95382ed069e0a92183c3070d660c1c03c851f0b5a194a071c0e30dbd0c1e00a81070cd64c8401e9597060e0ccc11080950c762a9c5d5831922290c1e03c866b280e016418384d30c0e516c23b85c708021bea337cf9b07020e1c5ba83650f760a22335c015020e18ec8938f570856455231dc0950c762ebc31b8ccc8c7718ec65d44038e0a100a332c3650e05194e3298f4b0f3e4492329c653084e10a47ac4653a2a210ac7aa44bba512043215bcb050686097a086c6bb021901e603c803d056e007400f8664856f01e4977803d060e1ca43598019002e516cad784c3015e171c364848480f30adc39480150cf64c140638fc3015a1b1413785cf0b8e4f449e2866f0ca601e425d465380361d3c6288b9b17161aa436040798cce19ac03c86528c1f484430744bba852194c36243c991520f241c04499ab8212ec24c42b78e521af4a2d85c7056d1b2636484028d7b00541188fc30d7919be151866f13651af6394801525124c140638a830b9e171c33d874f27a24f1400d86ad0d7a0a8c5cd472b8ebe0d94a5647058cce1c121e4c18f079119661358658894714ac25147298032005c332803d16d11c6e62f82828e234f442e789b2868f2ef41a38b308463041c3aa8052845708c411590888e1b2b941658ac883b354aca4286970e3903de8909041228e31b47e2405b80b631d40ec80f68ce319c482b47078fd250e218bc31715a91bfe00e86648d934bbc36446fb9c82153436bc42d082a3d3a364d2d108b1062e343818a8977570470984bb24851b1668480c68d831e1487f46bd96162b9c21588788d771aec9f08f588d77104435d40cd819a474c25791da8d7710647a546798cf20e1a35bc0fd26620daa2eed39b2511119e027893514d90dd622e846681b3017406c422386ea088c7e591570bba4432351c6a30b0d1ad67e284bd228d0f768aa83dd22651a8e27a852f040d1a763de847d08b61a467a08867295919e63dd89768ccb02bc06342038cae006c1018b028cb31d7c582411f823e3cd21ded10f1f8212d488943759f6a42b42ee90a28407080c1ba83bd059630a232bc01b17fa4f7c5c845d99a1a504a2b3c5d10951154e5f08bf317d630bc55844ed8d6a1162253c0d90a3a1cb4add4499a3d612f48f1447b80b6514c058928e88f30a142a9443780362682218c6792a710e2600d838884eb006c13a440f8f161962167c01b059d0b5e00d82d685a7006c16941838dca060a15cc7d70571101e0e9932687d31a4c1f443f58036159a1b9c52b0992171c201801d0b92129a19fc7d711f1082e00d820a860b183440a428ba186089c90740a1a07644a41478f4a812f025c20e86fe812f4654203919a80e7021c0458140802b01cc23d86c300e600543aa8f9a802b01cc00a824911ed0056039847b1a72004c00a8def05160c1405f809d01421c342ec8097067756ec21b4305802a01cc3f58803015a34e4151889d0ec501ce34e8097067601cc96442fd8d761af44cc4233884e450203fd4e72a3e1eaa039c01500e60a6c99f80a3060a199404b8365046601fc3614233802a0d9404b807305364cfc04e80a101460c1433285d9025e0cfc2e2807f060a199404b870d103d01fe28e81330e7e2efc24c860f081d01ce039809704660c14a228151217101ce119807f00760c14332809700e65114add407f812e0c1403f8373002a147415192a902661cfc3fa82070b9e0bf203fc66504660c1404b8c0d14460c4403f843086e71a4411983f4867f13b432b42fd8df6172a119c233060a025c17e801306e50bf635186bd002a50e433286a3002a025ca00801725b611e4a5882fd012e0cfc10346a3860a303404b870d0cca0c4403f89248d3b484404b468b85460bfc1344305812e484418244b18962214c8f0467b8cf63d644528f508cf719ec890842b228919ee212841f22510c16182828b8516025c00a809d03ca02840978665017e009441192a725910c165ac828b85164ca217fc2a306860aa217ec60f02e10a2e04b801505fa0bfc9ba87ed070a0d94182828b0d7637ac103428b802a025c17e93750cca1fb41c28365060a0bfc36088c50546030c14593c4860b00543618305105919c611691988cdb26f428e46698dce58049634665812e0c8499444998a3a1264a7f464d97c61c421b0c64b0a39025e04b9328860b303446286c4856f2a0c06342b580ba) (ReplayFast.packedGroup 6 0x44e58586ab022311ac67b40f780360064423805d018a005401b959704160f3c0888c5116161aac63084651885035e1ad8153002a024c06b8ce701ed035eaac865680f300640628021002e03b4423805d12161cc40aa815300b202fc01b959701261fa4908838505ca0d6c0b1807904d6339c9e99449095603dc5eb82232b122edc59880d713f503de6688ccb0ba62d5a076c7e72b1216d206bc019108e01741ee84211641005e00a8231002e035c00c81bd2615035e01094290032211c0aa8017018a00843f385b5032a151c286815300ba00dcacb8093062603dc07680d7154e2cc409f8bb281db0c4c0a9809301da2aa4599813f178903de4a48ad916ae04fc66240b588aa0f3c3498a08802f0054118801900f2008405a8019018a211c02e80372b2e005c010807901ee035c051815502a6024c4bd8ce706b62ef45db85d3166103de00c80c5006e565c5d780ed98a22c2c20e8ae6802f006403c884702aa008400b80b5853a25ea00bc019108e016402e80bf018a005400b9401046250a44a480a304d60054189874d01ee25ec33e866508aa14cc29c84e7023101e600c884702aa00843f495df0709008600c80c5004201e4ac48b6280f30064423805900ba25dc5ef8019108e016402e80ec80430064423815500b2017405f80c5002e50040108b631f364c2c0ca82550042006401b80c516c6211c17181548043006401b80790cde01e467380190146056c00a8107108e055402c805d018a00dcacb851d0a3e2c54810828909fe05c41b2816f098a0e64010828719122c8c0bb877f18fe2ba467f8bbd0b5e33ea010c019108e0174062816f0732051c01b959719ce028c00a8189175e19f41458277004101e60ad801b002a041c00c884700ba031401b9597002e500410583cf0e2a01e432b851d022625cc5f480b5166d044e00c884702b60554089801927ee211a089c3130032031400a884700ba005ca00803704161c5428f851d079e006c02c80bf2b2e064c0ca81cb26060e1484687bb040656ec6cd811282b70064423815500ba031401b940102b619bc0cc415b8032211c0aa805900ba02fc0628017280208b4051815b16c64c2c12ac3330cca15bc29794ff0a35056e00c822d0146211c02e80c502aa016401b8255053a0e143dd87bd20420a241e7829502b5095600c8015018a211c02e8107045a147c28e826b04aa0cca14ac16f028d09564a480150c1e366c1cc867d01ed08b600c884700ba03140aa80372802066617180a50b32056a0b8c2552729008e14281990045058e0c9802482bb038c67640cb8f8e032a092c5c52715044e17692c7137a1462088c01b171902d6aa58315185501e600d8aa5158900868648227246100660108039016a00a403c80192802005cacb80c3060e0574454818f02c64c2c1c287bb0fd20ccc19d866d2b01015e03a81108043008408980570d65044e010940700b202d401494291f3619e202bc0790042501c02b8059280200f4acb80b512164c8408984772616516c2e385c9024a143419941258802006c3b2893513662e345598b0b083221e2089c0790042501c0aa805700b2005ca00803d2b2e02d4990845d024a1fa4281838528ca130c2698747068a044c1b88365054605c433287c30ec62dac29e41138626006c08941258042501c02c80b5005203b6303833280430054118802080b7127419584bd0961008603c802100b602d42d980ed1f364c2c3a6851b06661c2c3968ce70f220f22076c02100f216b4a00847701da4f142e383a681db008403c85ad280211dc02d80b5002a3e6c18982950666141c0768baf17622eac5da8bb909de2a9a076c02905960a7c116812501d90a7e00d829f181d0b2e23d928912610a5601080790b66016c06180b50052484428d872d29fe04cc18b820706220a5430e8a5a824b0b0454840ed98e60b2c6704021802a08c402d851f0a9e016c03c851f002e500400c95050a2e030ca1487e9070a008401d9349024a04c4a1c8b9302aa199429785391261008603c805b0a3e1fa4a148313242202d400a80ed28a60b3c67394390a2e00a422e853b023200845d58bb7177a4b8c5534021845a1a8c01042cf8036302c55c811d059d03b603c805b0a3e1fa41c2942906264844a009505016a117400a86bb049a0d1c6739439068214ec189802908ba0464076858d045903b65d58bb7154e0474076434784160eca18bc1330cd253fa116c499045a21847d483db1f4d0b3e00d865718322ae479a8c1a81db0c5c076871916c9044e60c8c15183e30bc55c405b8226143402d422590c60b3a02dc11300b650a20b8c2a308ce2d120a1c16502e1016e05a81130e9a1d4c03c9401002e140c061921104e60e141a28629062600a422e801508fa016c60e8143287219941128347023e151c498411f87a22ed42a98bb7023e2a9a1e8c70d07a233dc1658c7887a307542d288f1102617645a882cb18d50d1e6658ca3199a583c56c4345a60620a42d1431b975a0d1c5db42258e9a110c29b83d08287082cae383d10286116a02dd45301fa0dac02d853704490c5e5748a9711122b5a089c1131f36044c03c80b5005214741c0834500f20054083845d012a18ec18d831711850c6e3628094862f0c6c18b4345a55204cca7f86e70dbd05c62bb81a2822701e41999401002e044c9a493c5024a)) (q (ReplayFast.packedGroup 6 0x5ae0a883810b0200540388107005201b403481bd018d059e9388b050b8e0bd2029cfd7230612d48cb402980e24d24014404d80c61ac4316402982a201c4029880902a23e6c00a8071009a056c0318515018605240a880290442265c5ca8b910b020b24358839d0b0e167a014c207018601c403181e102ce1ac40b5858500420ca4014914e809b018c062814902a201b400d8207009a16042c6865286531ec4954404da4e22c1412f85c700990c6e5ec8bc5179a2f7459a8bdb03a61a1432342c98ab60d2a0bacc31172a05d4624415582aa157c2ae8b4a85331e543c7899884b30b24979415598ca15ac5a3401782aa2ccc5e48bc3178e074c00b4213890632720fdc08d080105d66008c2302ea31320a3cbe910b214520a1c5c50651049e045834f0dd2035a082c11509fd01ce071814680c701cc0318069020a01b4051837108f1018e0318073024e0a1413841278292018c05f816300e5018e039810500c6050c09392ef018e30346cf80ad07fe2da2093c071002a1444083812703c6077c1d941278186179c039c01500e6084c093825b00d201b403880bf0a22041c18d81df004e096407181fb02a20c341a8818483f70a640fd431b80e602fc03680690426049c12d81510636078401380e312310c6e03882f1026e0574110833d0d11084e109861e86132ee45de867506350c1e1a383848427054403980930a0a01a40368071017e03140298f9b070e1ef4183829d053611ec11087b5002a054c1098375074d0c1e039806d060d06f60de837701fe16a2183c14906bd084ea4281d90b9e17541ac41cd818a52140ec85d5089906de817901f055a4102039c0730c3d051e0a38c85039901ce2878072830b0c24186862127a101ce183807100e605440a4859d030a17a405683870f7606dc2848710830b01cc0a4859d002a01c428881070a0a01a40a880630426081c6cf867b0cfa1c6c0c2430780e201cc03180150a22052410381070cf6006c0ad874e80e7143c039415b82b651ba039c1c3038a01cc0ef86b100e201b4034815100c64f149a485c706b2220c2c4893082b71b24410815a80e701c40368069038a070c0a88063002a014c97788090b020e1c23e83070f7a169c15186b100e6022c7a0864908b614140929484860f01c41bb816706920eca111c2352281085e1118419239907e60e78f751f3e109c7cc41cf839e47a42149240839f10b421591e2835b303c6088c15181606b45fb4063839e018c9d485cd04e1073e03180c5017e085a07fc1e10442267a031d45b0b9a171c2e29279002a01c4485806d00d2054426c8137039e031c97780ad016202cc030806301fe0884282850f0a22130c33e834d06c61a2c0fc4217a8b617342e385c5002a01c4485806d00d2134c282850f0a220edc3da9485060e19f431d83112455073e93c81cf0546030ca2d85cd0b8a01c40368069002a141428781490b520edca42847d1e8209dc17141cf8186516c2e685c524f20054038890b00da01a40a885050a1e14442d4948508fa1adc10b81cf04420e4a1dbc1490d61029e33e80a687672c142f08996870b2d942b18cfa86570cac62c431186220e121d3c35b176e27ec59842ff85fe535c34541f9a8de554c0fc43938c7610dc5c641f9a40e47f47f9892d20f505ae0389453268a11ec2ce85cf03f1059e0b58166870b2d7c2ab8cee86a7155c6b84269883644a20c7c01b09762c1201fd143007e44b2085c18f0215095e134825684570d4c115867086a7450c820822f22210d463e382c285131eec14442698aaa152c67a408784d2172c04383f2868f15843d7407380e603fa1a2c78d1709089e47485ed294d028600d80a0800b089c00242878d2e0a1a05dc5a101750c7e051831e81b3054406c433b8392125a0eec1e103b90cce2fd8408834f1c4c0d3432b8aae2d1a191c32322310c5e3eb86ae862b038c17343118a96158c5ae4307838a0d6422a43038d6a4502176d1470f024502175c2eb005600c479442eb9f5600b478742e984920b3a171c8c508b50b3e0a88006859700a45948c1d01550ae6103828b89f2147207ec7e10b6902e6a4b80fd0516019c2e280b8853f1404660405b8b5a016a14accd10ada2d5a13bc0fd1e820daa010cb7904ee0082145c0fd00ce103c64382be834307140d040bb85721f543ed8d80816f02dc05d405f80be1162144c7bd0c490a1e1e68302833328240cc402196f2008208ac7bb022909f6a9480e706a60d44371960084ef15442b48b7e84af155467d42558c6e0cfa118c1a926665602116c2e9190a0eea08ac7c10f8e0452111c413085648820fdc00f003a55c40fd42038cfe1bda0e5c08709bd06662228024832b0f3428b417780363f347df827d1e0d02460e4809082e305c40bb8429085646820bbcf69084e3d920b8d18b230e10b47af416f8d0207ba04bc09723162d6c8c1415b8c72319a0aacbc90cee2f2a0a3c0e305d5047e12b845a82331c9c185411380ea0eda07bc6f90b761bca076c6012901035e07182ec80f313542c6405989ae16d2010c39316f500660b68146802f11a43d440078032211c02c8037000e005c93c8021285201e400c80c50042005c07688471216055402c80bf002a00dcacb83130fd248441c2816301ae03dc673829b27a64e542818113161e2edc5988563023d044e089846b164d) (q (ReplayFast.packedGroup 6 0x8740ba426389e2532a05bc0b708a908b627884c10946007469341b5897e17d406786d329e106063af818104c606d408f804e81bf005417382e5045a037c6cf4217a0265592007c00f084a10b408386b3042e244cafe421789a648aa007c21724f23cb2006c373099249c4006800f0d8107ce2f988d7119a20ec48e833303e5085e19886b3042e13647d088eb058e130c7ca42c7906e2434368894d09a63e6210bc1e71e8d041e10b841108320b1c7ba88b7020d0cc693d8f12858f085c2088331058d020e041819f05360292199c67f14190cc6ac4810784e217cc0eb82170832104420a865f071e478c7cc804306624f4c93d84ab09861364aff900b246e490c01888eb04061b4441883f111f623343f8848f009613a41e0810723fd0cc600d914e84e3085c208841504e2478c93c909484e309c410b841108323dd4163c40b018a475a138c21708321044ac4926b2acd085e1388f83085a486c45b821684e309c4062920e857301e42c685850a3e54143ee83010eb101e626a80790f2a1e3ca82804e84e31174580827127a62c0421084d32435080e2f786d1096e144c46b88cd1076247410188ea84e309c421282c684e30ae47c641c5838a09c2195c7e10655047e3e3811e85ab4c0c16a432d8cce4bfa066c05b0199069e14281a6816b071405a432b8eda0f9a194c46f002a333218dc365073d0c262698b62859b092c0ba42c98592400c18482cd1fe10b261848ff105924052187c44102910c2e220943086130c2478b80c520060c2478b90152b1210848074309a02a22dc216900e85eb08e40ba42cd883a4052164c42b018a3c5a102c2052a0e116c3e0844e8573106490742278c1a089a159c6c70d1e193a0b5c51b0ade1472036c06d1681053e26e814f02d6043a082c131020908863dd87c10f8e0882141c01b0eea3d541479150822702fc089416182c24e6a13cc367066109c60e181ba84cf1efc0e540cb8da23972048c09101960c3a130c23d000d048e091830a84930a6c16140b98c664aa405c42418a563d02114c243059d089611e82ce8443013c0cb84eb0ca9086626e8ef2842708e4154416f8be605ba0e4c24b000d047e0e4811e841b004c01c83b8839f18d467041bd8d3649fc7a082c2807f08ac01f41a1802a11f2085c01300d6001a03ac07502160eaa00fc5db003e10120c9c013286a001a0c1c7210ee104d60098007286a04d20afd62f158504d60098007048200540c1815f08fa307406281350de216e41238249168a0a8c2a2872b05724fec4e0415f8026001c124815f0166064c9fd8458832704d40af80b30026001c1208c1d002a1bc42dc806b048e09244128155070e196c3de812d0e3a21b496b415f826a005437885b90306004c0038241048e0924a58815f0026001c0c982a3017e02741c387bb06c1064e0aa818585360e020afd3fb126904d648580150306004c003824100d6091c10e815f026a0aac60e80b1126a0f9433e820b225a451482090a722424c5401a883d0f4104d60af80150b721bc40c18013000e0904123806f049206140c9867d016604d458282752ae6009428e813127f63f8209ac1351f85064e1668362830b0054009818301d2061411b415f802a242c0c18013000e0904035824708ba031423e8c1d03260434329865902be09e411b41938306006c22e8185002608da0c2c013000e09240c18241065904ce30880550265060e00995f9000d05d6009800682bf185c4974149802a543a07fc74b0665019627c806480bf525c02f821a81d303a407f4135816630740814133aa7a0ab41128840824f11b422f8c42822311b408841078d4e49ba081c083056503fe61a846f186503a6235846d18c101960328134815f1cfc09981270049029e35482d280e30d143c6835280db158c1954063802a19f2026c5ad1621005e306820c8027005c0538017002a01c4026837b02be018c036810702a205240a687b50a161d0c081859d1b3e068400980ad015e1934109838d0a5a060c074404d802e0134053c0bf04e20a140c987b4809b053403881752692005c07f8151181a031c05980b1015a018c00a84cb10123e6c1308515014e01341108b8c81ff005c061815100e205d49a480ff0bcd05d600b815116e905ae3a695e082cf334433a8ccc82b70d0c18a4155818e02b44d941478b8e13b2034c3ef07a9008652a906c802f20240a88f9b00d2052400b807102a2008400a8107028e018c28a804d04420a741c0406982a23e6c0a38149002a01c4083802102a2018c28a804d1f8619f4034414782a23e6c00a807102a2005c673838106ca0c22034c28318be450c11490a680432024010402985e621aa010c1511f36018c35980c3018a01b4034801500e2041c00b8ce70f6a169ca84816d004218ec0e78f98802f20240a88f9b002a01c40838029029a05240a880630a2a01340a3801702b616041c387bd126a059c0aa8221095a4c3c2c6849882ab05545ce8b2d17322e3c5cf81d30e2e4d720b3c175186231242388c4a809b01c403681e1009a02c405783c528a6215c0c2404d80e2078403486b102ce086493285d10c42013427f416780e2078403192a90652038c309875c802f01c49a4801b00c6145400a8071020e00a40a6815100da08842c083870f7a24d40b580b3017e0c6c00b816712920184278826712a5) (ReplayFast.packedGroup 6 0xbe0228da100fa00bc26a800c808b00bc26c800c805f00340178db31b76109c022404ba8ca0032022d4651b4100be006802f01da3682017c02f096a36bc21d85ad001a1b6c6dd84111b52076c29594c1003a160c020c4f30f2a100a017c02f1b4236ec2088da9087600342c985910b5a05246ad84450a6614c43da94cf0886065a017c0ed001b00bc359800d008a00bc1b3800d008a01046c282711b76164c02582031b11012e93c802e808349ec017c041005e012c062800d00fb36ec2138db2809700bc00680c51b4101060208045818a00ba020c00d1b4201046c2800d1b7600cc13884bf082236a4017830f1b4a02f409a8db6808300346dd802f008236240228daf0b5a012c2088da88097133429595b10095011601a800d1b7609c42598128808300340208daf001a01146ce819d029a4dfa022c271096641bc466891d001a36ec2f792aa808300342668045009601046d4404b801a3674266802f0b2616442958241099e42844a28d8f04fa365c12983370b623452020c00d082236ea017c00d04e210ec025804100fa1034017849b097e4014000407d8966562424d40418096003421d843304e2010424d804301ba103483788d711a2233441d88b3123a4f4c270800118ba0db4041819f087e01f4217923304d60a74475843c81bb012c006843b0082126c02184c90751010602582710866003421d8041087a03742068411085e14ac974822d0731037601a81288083003421d804b04e210cc06e8001008210340ef8411085e021405f817502fe1902020c04120de2334208891d085e3174042836d053a4aea06ec00d08760104025819b017e004c1dc404b886612040178427093500be2198271001a10ec021927b00020ea42c993a90c0a10f41018360801b00340178432808b0374780402f8856126c21688b709010036017842b01ce232c07380fb008a00bc138800d1d8241bc46b883b085a3b0ca4892791ba64e446fc400d81ce03ec022802f04e2164c4899279001a060c35981af03420fe4025842d022a3b8c70282031a5904562ca85910aea0a42025c1a107d21acc93c804b20de235c41d842d09a6136c70293911bbd012e2818ead06f638840f0804b1dce17f430c81150e3e194426982fd0a81012e1bd8e2103c2165c2ca860b0796012c01e816d0262081a0d7c501065649e401780930b2e165423b92891a9219fc1518c3c8307165c2c985950b22060c6b284771a81060e48981830a021aca006d2791146227c41d87fb20de10b40068ee3272252446ed4183a9fe49e42c985911ab634cc688842d0a0635cc2828b1903e206bc0c188a3113e20ec3fd8c3b20de38020d7c4d31d61060e18c81b3037e0dec729941e81cf03ec0228271005e17bc2c985950b223a2c07381831d260e44368906f11ae233c3fd8855113606bc0d084411d0e0dec70a828f1e8229fc6b28e2f29fe19848fd85c305561824305821504763a6a147c0fb1d1606bc01781830342110c222842d1d2e039c29983f9051e15d4933801305710a3e2ca8591051e0a466b68675002a35aa147c1df004a00ec09841af805e10b42d68e96830700bc0c1842d1d2d060e07d8e8b008a164c2c8852b0b5a13046ad40e781f63a2c022802f04e237cc2168e9703063a4c29581af01ce39620d7c2711be600bc02280fb1d16060c749842d1d2e4ac441b890d0a560a3c04985930b2a16444328675035e35c46ae85011acd06be295824105460daa0c1c02d025307cc83740fb883200ba022c4ab04e200bc6bc812906e616b40d08385071a3a4c25b8dcd005e16b40d0838d0b220dd41878445088606440a09483123e541415c84ff025a01146af8cfa808b067473e8291050a53fc1ba80930b26164471780fb1aea31941fc82a7008a060a07dc5930b221f742bc9335035e03ec68a438d86ea11141c54385885600ba1bdc5970b2a0f8a1b9cd7906e60dec01741299af20dcc017812906f710ac74b41298b5a1dec25585950b2205242c1837b0a56110c29883f719d21dec2d6858d0b060524094851f2a0a1fa4027437b9af200bc1bac41908563a2a1b9c4ab04e212e425784bd06e63a4c93d8dda86e71acc8038dcc805f09c40178e9f06e622dc77a84bd24f637921b9c02f1d3e09c445b8ef524f63794015817d06e6232c7754373a08641ba017c02f1d6e104c765830f028b10a477a402f805e04d477e402f805e09c42c9859107b602f4209814509723b2c7758ef50b5a14ac699400d9bf238140068e0086d7165c2c98591187e11d462c4367898636ba1b0c4c3081902f61ed80bd256e3f621a9c3db1fb109c678182711b7e0d4c2158ea286a709c46df842d116e3be2138c0c507d908162188c1b0cfe33fa07dc33701f50666138959c8253059409488ad033211241024107820e48c21a8c735296e15fa1a7c7c30ea22112171c36b05c50d2e2b282ba80af004c01c8056869350dc43b8817279d0aee477881d11da220415d88d4868f030c162c5bd0fde4f2a15dc6cd02ad06ee15d82c503750b8ea5682e281cf13040734345a17a10ac79b4343843a0b3a118c231090d0016427883d00090cf636884b701a25402140c7bb05010cce8a19111297a451a198d1430c1644b2172c4bf06ad0a662d684d505ca052422385ad09aa13e427b8d9f05325422173c5ad09aa0b960098516858f)))) (q (q (ReplayFast.packedGroup 6 0x8c035816c801b002c06288b70d66130c9d485cd02ea06c40118399017e026c32080e300860874051930302e61794255927924f608fc015806300f2003400d88928057031416240238a8214fc3e18085079e1212007c09b025e058a006d0871ffa5094912400b801a002c9d485c52a5a17342e393d32b12010ca32805d034650c405f80490a06367c1af81af02da09ac0cb800f112e08d2006c00b27a614040d1400b916e085c006802300163e5c21184172452244c90b400b83461acc28084e90016136c2558023001a49e4a32945b007a01740ba85cd043a1d9c036802f1e5e3ecc0158423082e422c489814080db3e8c2118417246a244c911402f843a04a436890111e2a00b40178831119a123c24580c90a42148c0138141011e05dc151806c805f56dc7e64023842e003493c9465212e491491c86b30da212ac26d800b201a490406881a309d2123c46b883b0a4a1bd41a191a0801f0034a32924524f2425c359927b042e068c255900d247213a4322400da4f251941d8819d28b61acc93d88b7007a01744858217034617142e385cd09560f4c27484f90a02140c00a8023035e1d9c0cf891309ca06cc00786a900e200bc20c81a9243e00347fb803103e506ce359819f122651940ce88b70346516c2e385cd0b8a01741e984f90a02140c0d786d71c81067e93d88b70d660174a2d85cd28ca067410b81a30b8e17141e984f90a02140c0d7802309d205d410e84ab24f20bac0d99087245e3e2c20c86d103e6067a0d9c42d1e523e440948f0e835f02cc0ba805d007a03146cf804906b205b493f871d112e02ac11140238d66085c45b819d035e031401141af835e10542168f7f12263e220d7cf93244a106448992148353421c4899080833f0034247891301a23ff20cec19f033a069a017cf2b1e223e740688031005d069e22e80408347516c2e29484833f1acc22e8308833b1acc22e83090d6610849d485c50b9a171c02184d302ea102c031952d00ba52140cb8d9f06b2140c34d80ab2271065ea96845d00ba50c46cf83590e39008e9d485c52a5a17342e3804309a6130ca32805d02ea5214a1885010a0602fc6cf8081009205b41ac81bd0e3a525c44b82cb046a4522005c5fd0c2e49dc011800b0a0651aa0c8c34b080d061e7ef81871fae06440628f088323065c0c88fd4832f3f7c2158f09030e03147eb4187832e3f5422e8186832f10747ef4191916e10b47ed41879fbe3f5c21084251fb6562478440e181c256920c1c01b183505be2388f7a82cb08740a4c809000d04268ac873522a9027e9f78285013e06a408481a6828b1df40b74129806204a20a0d0851ff204a637a8839101620c446685bf0a2615649524115957a30dc61092e5186503fe7f58fef085a3c2a07dc321000d03b600980ed0f2e2e5c00340ed86d251e2000c00128a1039e000890081cb000441540e180021ffa06ec7970ff9035600d828c8107020c8a2826922a1020e041912108424492041c41d046501f634f838a80f341048858fc50606061c6fb404584160c02020c0c70166018a017c6d103e6123a006d21f242a527c7fb4001800200bc00685fb0c2e1d2c011c0150ca1000603e808300460034000802f00f210343a68151098a13c428d402f805e01040224001808200bc0008045818a0e8a000c02f001a017403c843d02a2211c0a7823d0002127c239804529320fd2011c02f00460314229402381aa020c03e8041001a01e41d1843d004600042928831119a011420684c509e2098ca9580e101ca367a011c02f02ea003426e814d0046044c04d826c810700bc0069465018a126a03ec07d005e0034aa8838080fb2c34006404b8f6a209a020c0790096020c017849b081a01042e38433082210bc213948909010106025849b00820f6c09a8488808301f43f9890501061034025849b026a122430582c7265a1cc400684c528fe10cc00684c50db600bc208804080fb012c24d800d06f60d4c03e4041885e109c04284810a560104a604083805e020c021823f0019020e04180790935020e07384b5095603b406e808281db00bc076802f006e053403c88c708c1039e2c9859501ba3f1c24680c9005e039c076c0c50001039e10c800c81bb233c44d8353026a035601780c5091101f62398ec9091101e6062802f81aa00bc2d680e6808b12d47e3402f81aa068400980e7005e035400680dd088601e2017c0e701da03ec2bb857900fa0354022839b005e00342c8841308563b2c6f284410a563adc37e8d2507b603fc77e40fb808a00342c985911a660e7424a40ed8342035203ec07d01bb00bc022841308563b2a03ec0e701aa16b400680d501da1114271819102822bcc220844309a20374022802f0b2210ac75b8eeb1cce020c467889b06f6389c0038239042601f412f839d189103b606a81a10b5a0352073c045005e10ac0a240dd801a137400680d501ba00e4ac186dd090e08c4463836f04f21c2a06ec90709a20a64a7f82e681ab00bc022842b086501160069465005e011474f80d50292126a06ac02f06ea126c23b8013001a110c26a94cf032e1e3c2ff40bd8ae605940d140459d2e10b474f402f801a00bc6c28045075a3682041c6d501aa124a03ec00d0b261644699891f0a62065a022c00d087636ec2138db30b5a00bc6c2814d029e247c57987490705) (q (ReplayFast.packedGroup 6 0xae8a19111224241042fc8735019600fca43913e8047450c8889041224221c441b890d0bf200cc3048023228e1cd41a884bf077e03da011c0230c460b32011d143208244844388839112a00fc896873103da12ac0a14017a2160bcc1008313019e087400b824b208200c4a76914728ca0bcc8908871106220f4434884d0f5644b4a71913e802f091c8a1862706260804125910b002e451c17292792241005e31383130402092c00b802322160bcc10e946509aa44840e3912d0246329a00bc603004608e485382432222091c10e84ab28ca448425a913f0db60944a579119224200cc8a185eb22160bcc067860d1c8e005c09b802b120a190c4a4948709e2186ca60952b08ae145a015d10b0c1a20f4434884d04120b7c89682ab066a0c8c27894ad03b1005e17980cf0c1a0c7443d887f10fa20f4434880b1212005c10482df01e618fc02880a90d0e056419b817901ca216c1584023a21608e485382472286090c88880eb004600aca328caa8057090c8888247228608e4853910b0046180c8a082f303be55fc441802b0e46329c659850d0ac232b2015d0a72222442c17980cf16fa1c2408c86cb0db632cc170913f28ca21bc03f912110161564a70402381d6451c1818356803f091c121943506660ce4076933a802300540078581040a003c1c387b92852004c0038581003e006c09a8aa1002201ac0379117012a042428f9313098a45443a28256803f004c0039435002230640088013000e003c55c8581002a004c07481d5046e303c10780951836307c0c58bf6801f004c008809b001e00540748007064208da007c01304c25294008800f003e068406280c3183a097c582865906fe07140ad827f0376012c0c0811f05260ebc13393db046a1624141401fa94a004400f80b3017e018c1b1401f8136006c0118011018e004c003806b026a01bc28f800d12920a2c1af818d02c6027a007c02300260984a528011026a001c0378015001e00b400f806313b202cc60e802b07be01140508043075100b604d801304c25294008802c801f026c0098261294a0044007802d818a030c0268b04801f006c009800700de00b4031836301aa0e2405f800f223100b6009800701021472011c015002200b4074801304c2018c60e80b308ba026ca52800700de3f0c081851d04ea2c24ab980250a3e0a2cac284f5073202942bb8022805b303c0098261294a0044003821d026a01bc00a8049034203140618c1d04be4ed458286590376047c025802c809b02bc28e404b8fc60da40c0402d8342307412f8b05038a09fc21a801b09420dfc82490ab1eb2166c0169133078e535445140498036451400f9303092101160528a0f0206021405b800b018100ae21b81032769007e1b1942706f9004600980071f360cbc02487e10022004c015810f0d663e6ca52800700de4c2c19080451116063c1aa873d0d7a007c07e86530f3a030c10584eb01ba07ec025401f911615c42d683ff003e1bfa022d30b0026001c03780c506be015c5b1804f09f60112024c02b0d6600447cd94a50026001c03780490b1650d4985832106ee01341af8fa50236015a026c70b0b16004c08780151116063c39e82c90d7a304c734852b073a049c066404980263e6c003832f1f3600ac00980110d6601ec08794a516c611dc062818f0e7a0b2407f8c13073a39a2015c501009215bc985801100560ddc00980071f360c843f7826100de015c445804d2b5e07da02bc0a50f7e0d7a026c6150099013e33d8fa50c7901260098f9b04c21fbc003832126160044015837716c611dc06185010092013600980152512093c2288073072e0ffa024d30b002200ac1bb8b6308ee1fbc06182b50a020314009800700de3e6c1909435126249bc2e285c90e5e0134027820b009215342168e40809b004c0038f9b064214045b180c300de4c2c008802b06ee01ac93785cd0cba00943df80c508ee117413094a50f863c9449a804c8057004c003806f0fde3e6c190930b04c25294035857b139a140422e8477018a030c01595170f3a24d413f804d960a06b2015c57b047e13143c881f708a20ffc20085db0e8900460158f9b294a004c003888b068e031c00880570d6602f498194350fde1c2c0c78c1300b601340bf820b06b900461a38f9b0026001c035806f0afa036c04f83210a0201d43b380bd0bbe004416a829e81b715f408040598026043c1dc80c300b1026e009832f000d01e632080bf01c501c681b910f077a2592036c38707021ef41244049859e3d344858f5719a63c747ac821d047a3ccc0a894651eb622dc7aa80491e8a1b4c036927b1e0d01b6a5486f480933d643be8f1d06260b640248f070dea20c441b883d121a2134178806d097a01c431a80f680e33c7437a8837121a00c47ac84bd129a04a42e08f53028a0adca3e406d8dea20c441e884d106e24343f980311b26089c18286a50d421cc439992c509d2048473f851b10ea134c0738f550d9e2532024c0db2a91010e184800d008100be89f9147208204a47e2400d916e4ea42e686b30986010c00585c7001a00bc0ba806b09ca03143d2801527460124083807100da18d404a850d06221e0a036ccc9198601b45ab407199b22d84678806d87d6155c90640498016010c35984c32752173406288b70b8e00bc3d2830900c500be96b8175018a) (ReplayFast.packedGroup 6 0xe04000c229001e000422e817500de0cbc19081eb0026002415485a70082031c6069305054605541bf826100b202b418d82ff08ce173c2eb852906990026004930b00450026004800f000205d422e80bf00d6027419781eb19ce0dfc0118b63004a0d3c00f85010b15008e0008023002a04446654025801e00040ba832106fe0d94015800908ba02fc03581eb041a0274197813500de008c0098015004a2d8c392957b1eda196c0988168804b0034035801304c211741a7801f08ba2c2460e8029004a54b409883cf13e602ac4a4402988ba02d4299871d059618ba004c00f000205d422e80bf00d607ac04e8093065e01bc1908ce700260054189806308c64c2c5b1835b0a8e00240128153005215bc0b68969027e2802004c015001200a63fc846d08be3362004c1170a8e00542318063002615bc0b5813112d23404b1a962d08da0f5c04a4001804600049858ccb001e000415480932616064c004802f005207ac0118013012a2d7c0e88675103632f41a08c790d0e06ac07d8cac800300240178675005e003c1b28023005200240c98135000200b465e81eb16be025431a87d319ce0c4c01983070d7100b604a86350026001c04a837f06ca0d6c3e981eb064200b4015803f0cea1f4c1898033007100fe6508b5503a20e8201cc21d0ec2512c3c385470dda1bbc5b180c51f3e40448bd8099213500ce49e893f125624541f087b3062d00060c9800f012a0d941ad8009005e1f4c01481eb0046339c00a8b57196a332c0e881750642328c38b829502ce217444c8937012600044458685198500be0c980090052003c0f58ce716ca334404a81d10fae18d40ba8321074232ca016c37f00720162015c0df01620c52004c00f19ce005467f80290046005467b8193001e07ac00a8313113a333450c8a1516c2025465f81d10fa20de40ac82c717720c84657811d0e2e0af41d082db05ba18ac318856d027a038413d880f01de21cc4408001283e055c3318009105d00a6009801515ca004c014943502ca2a9a014c023001e339c009817506422b8c9858cd5113a0d6c014801315d100a604a86750fa6004c56b8a9715aa15b438b813910ba093449b80010d061a1c9e38ac88047003c6738013002a0c4c0118029012a2b645728ae908e218d40154029801e008c0148ce7002a0c4c04a816719a2333419482f704aa2ebc190940f194500a60118095005a0c4c23582f7005e18d4014402f802a05d41909624805b003c6738015004602ec189846b05f6003c6738013023a03ec659402b85ee00a633a833e8047008ca1a8165175d008e007897b06ca1c1c192943519ce004c00a802315ca2ba454b8ad708e210e42b281d30575008e0ea802302de23c4409802900560d2c5de8b51196500ae5a98b51166100a65d68b511941008e5b08cbf032233fa00fc01302d601a41cc401d8d32062431a85aa802f00a400b815106860ba400391430486410400f9121004600743a6808309aa1b0c4b281cf0129007689091431f8a451c00e894912c9008e00f9121002e05440148fc5095612fc8a3874d0a36005c1a18151000e090c82080291f8a00c41749143003e448447488310fe612d489f8225214e13a4278912d12924b1200fc03d1f9200f4af78017068600a47e28151000e090c8209465228e1bd441b890d1072202c41888cd05d2450c2f68031227e00bc19e84d32281005e00b890b002e51948a3801f208217dc0148fc5222200f48a185250e6a20dc48680cb2bde44fa00fd279002f44440148fc5224204d40119143003e442c00b914705ca0bd48534017a22200a47e2801f026a44840118603007607f47578016803f04d489080230056451c00f94548057448409a9143005a008a014c039029a001c09a9143007e451c02184c709b644fc890802b2222008c39a82f5214e00a4019402b8086136c0154043808649ec0154043808604d401180472241010e01c814d000e04d401f9147228651ec003824322221cd489082f5214e00e40169467221600a489f403f802a053c11f84dd1542448401195450c06043c110930303d219ccaf0870f101a1d2403b4033805a442a011c39b004600cc01f819b010500fe019839b0046020c0a684d7022500ce1cd867a804708ac0118fc4805b4444a5e801f0291005e00b90a68057052c33d902d010500761129121097e00cc2fa82c7005a007401580d9208100ae4748837121a5164065803e803b00b431382c7224212fc01983b10bea1bac39880d902a2410400388e9005625944188839106e0a1488c863510d2202c48681b52216010c0bd8f5100f20074032825a808744640759425027644fc06494870dce13c4a3e84a50a3a54ac25484c11a0a1dbc15782ed171100ae890803511d220e440584bf0bea00aca12888d007f24ec89f402b8106448425f89650c6a00d44748831119a189c0b98151062644841bf82b315ca58d465781d109822a2c015402d8c4e0b1c016802302a203ea016c2c7214e448425f82f1038e44b406c805d17d203c409581cd181900ae2c7913e8047008c820912110e220dc486802b228e20c43f980eb005a12ac65584b5227e521c36d912d12920cc431e867b298214ac04284e907fe10d41e1402da24221c441888cd0bf225944a49487290a44fc27480d1284a12340b985570a42450426a8f9b0b09))) (q (ReplayFast.packedGroup 6 0xc006800580260e6c0168037000e02fc08580a3013a003c00281e1047208f4013801782fe0092002c39b058e00b4007809d003e000c00b8013000e04d416080230042092c18980452112407c0db902f211600140534021804200b2007c0030146004c00381350052003c010c29d0011003e010800f049500a6051810b0026001c00181e1047200a4010402d800600b41cd8fc3008d00b600181df00761bfc0ef80130736001c320800316d200b400180c71f862a0c2e78060805b000c6068013005a00ac0c98280801b003400c402fa4f6006200ec01924f20064485834304550016002885e801f0c4c00740198026001c00c8017286a00041c08f9b06ca04d45b891830026005464f851d01021ce200cc13523b2005c8eb86c30079000e0c98011005e031400182f50545000e000803f018a04d400981c924f204340088175018a169c035806f018600742208019000500760098135018605d4037806b003a031400885a70082072493c802f03ea0a940188f9b00560d943de8315006a147a018c0750062009c0bf851b0a3a16b42734041818a00442d3802f02ea0104151824303ea0d94062802f02ea01bc04882a102ea030c0ae8641011a2fa4009801501ae17442eb86e5065a097428e84770b6233f41fe4041818a00bc152403f802200bc00e8175018a04d400982a303ce090c17a9279007e00b40d0851d0a3e0a1c021830b0081010e0ba80c3005e031415182f5057e02ac0fa82a50b4e00ac1b28315006900fe5f48013005a147201ac7b90f76068400e817500d6030c09a8013002a270c144864b011a0fec103833b0bc500be01681e302ea01ac03780c3002600bc0478f41004e21b409694350a3900be0d0802f03c605d4035806f018a030c01a81c303621c040b682e30b12002c4984035802a00d402489c2806b081c01a81a1005e00740ba806b00de031406181350026002ca96828b09f217142e786230096065401f84d70086021c1338887063e0992021c3270e4606940e483b508f20a5cb23403f89ce0eac193872303924acca9b82970a6900d60f1801d02ea01ac03780c3026a004c00a817f0c82022c0e5803509ea09cc28e83270e6e06944e1854316ee13f42b34035898200fa00ec04f28ca03144988013003a09840628175005e519402781e1006a00445ba819305ea05c41c0835b1f360804375872b041e013201ac01d05ea03141518010803b004c09a801d0002072200ec00902ea090c7cd80c302ea01bc0ff82bf00d600bc0c9931f0db6077c02786d90e8a180c121833916fa04640929465043a031409a8015271e1d9c0288053006a062400e8043068a015487690f7220220fc8734055802604cc15686952321010e90295250266434a01ac60302ea090c0ef8193005e0ce45be8119009e519410e80c5026a004c02191e52402490488190cf07b600d2021c013002a01547cc80431ec9015621590f321760b448f14053818a013ca32865280a30c2c498404f805e064c989404d834205d4035806f002601341fc816d1162081a026c1a10882031422e81350026005413b8f410cb20a8c08a8c1b1682057c0fc83950c6a31a201cc5dd0071012e1088c1c805302fc32d817f005101263de802a808f09bc15140458146003a021c6a9193d00f63548182806b0154306953d055a20f4a30890509d251b43988cea803704d400d800d00863e8c00d803d02ea0874ad7924524f60b24359817d0089006e8f6801b1f4600d409b814d0592012407a923f00960134923841f07b648d490484f12a561104023404b9f4647b420f8965246a06e402582f8809b00d40a682c9026e47b402480f5247e538c904801b1f460f6491a842903724914025c52b00f9012601a8151009100d601a8343009304d48d2822f248d011e2099222806b006c7d191ed021604d49238047000e030c03791592b6e20e441988950fee00d41ed920903720c2c22085cf0baa0704001403588ba3e8c8f6803503ce09641d284ab085206e4922868d061e147cad09208808f1d6c00dd1ed02ea087409a80c5246a45643db801b05ae592c2a440458956130ca12923e808717cc555404183723d8ca5e8198807f004c10384f5290500e63708f408047008c3af4033895e04a200fc01f02e900c60448450805f00042c0402d8fde00ae0008386805305d40078029062604d4550806b017e038c32d8010805300a404e80108053003c1898037014a06140ba800f062604d45508037005204bc18687bb172d00a60f38175001e0c4c09a824b017200a401b8aa100d6086c2e285cf020a004c189942919d500a60078313006e029405f806c804b00dc04280a5026a02fc03580c5003e2a84125802704da00947a09289004621b40968160804b02e401282450585009601285cf0bae07740a38018804b009c2008359079e17c4069401f83ca01e2007c037001e0214052817504d6000400f402385361a4200fc0c500d602fc09a8085043a079c01b8aa10496009c03c826d040203240bf801f001a008c8c18053232e45740c386bf2b1a20c446694691072202c434803101ea03e43d581d10691008e0c386bf2b1a20d4431802312e611b4319862300ce112c16992a90556017a011c1870d7e563441a886305ae1ab48c485b716e5007e10e8017001a087c038400f818a003400080968013) (q (ReplayFast.packedGroup 2 0x1600180050032001c35984c300060064a2d86010bca1acc255890b24f20074017800d0016003c009801b200248a4019922c8027000c00e802f003249e4175826b001e07bc41881d700264894915922f23ea0e442df86d10c1652ca009c00305de00e4151400f9e52422c2169086801b000c45b8018800f) (ReplayFast.packedGroup 1 0x44004802b0f7a00047cd8003002a00140ba8371034e0a7404e806313d21c7405980170c81)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36954 : (runProg 6 (evenMask 217) (s36954,get4 s36954 0) p36954).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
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
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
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
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h68 h72 h88 h90 h96 h100 h102 h108 h118
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u72 Z792 72) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s36954 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3328,(R Z7156 u118 118),(R u1 Z3 1)⟩,⟨Z917,(R (R Z4394 u26 26) u90 90),(R Z7792 u118 118),Z917⟩,⟨(R Z1920 u102 102),Z5320,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2575 113),Z6211,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3589,Z7268,(R u65 Z225 65)⟩,⟨Z1088,Z4696,Z1088,Z1088⟩,⟨Z2084,(R Z5433 u100 100),Z2084,Z2084⟩,⟨Z2775,Z6507,Z2775,Z2775⟩⟩,⟨⟨Z492,Z3773,Z7476,Z492⟩,⟨Z1375,(R Z5015 u100 100),Z1375,Z1375⟩,⟨(R u108 Z2269 108),(R (R Z5586 u26 26) u90 90),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3003,Z6708,Z3003,Z3003⟩⟩,⟨⟨Z692,(R (R Z4134 u26 26) u90 90),Z7644,Z692⟩,⟨(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),Z5184,(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96)⟩,⟨Z2393,Z5872,Z2393,Z2393⟩,⟨Z3196,Z7012,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3455,Z7185,(R u65 Z30 65)⟩,⟨Z972,(R (R Z4415 u26 26) u90 90),(R Z7815 u118 118),Z972⟩,⟨(R u38 Z1938 38),(R Z5342 u100 100),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u113 Z2635 113),Z6271,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3649,(R Z7305 u118 118),(R u72 Z285 72)⟩,⟨(R (R Z1124 u88 88) u118 118),Z4920,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2130,(R (R Z5509 u26 26) u90 90),Z2130,Z2130⟩,⟨Z2860,(R Z6564 u118 118),Z2860,Z2860⟩⟩,⟨⟨(R u15 Z531 15),Z3848,(R Z7524 u88 88),(R u15 Z531 15)⟩,⟨(R u96 Z1425 96),Z5051,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2295,(R Z5768 u100 100),Z2295,Z2295⟩,⟨(R u127 Z3050 127),Z6906,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4199 u26 26) u90 90),(R Z7683 u118 118),(R Z718 u80 80)⟩,⟨(R u38 Z1729 38),(R (R Z5208 u26 26) u90 90),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2454,Z6063,Z2454,Z2454⟩,⟨Z3226,Z7035,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3501,(R Z7208 u88 88),(R u65 Z67 65)⟩,⟨(R u68 Z1006 68),Z4492,(R Z7849 u118 118),(R u68 Z1006 68)⟩,⟨Z2004,Z5393,Z2004,Z2004⟩,⟨Z2670,(R Z6364 u88 88),Z2670,Z2670⟩⟩,⟨⟨(R u72 Z383 72),Z3684,Z7367,(R u72 Z383 72)⟩,⟨(R (R Z1177 u88 88) u95 95),Z4946,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u108 Z2163 108),(R (R Z5530 u26 26) u90 90),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R (R Z2907 u88 88) u118 118),Z6607,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u68 Z593 68),Z3878,(R Z7548 u88 88),(R u68 Z593 68)⟩,⟨Z1473,(R (R Z5074 u26 26) u90 90),Z1473,Z1473⟩,⟨Z2344,Z5823,Z2344,Z2344⟩,⟨(R u108 Z3100 108),Z6943,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4276 u100 100),(R Z7730 u118 118),(R u15 Z741 15)⟩,⟨Z1785,Z5255,Z1785,Z1785⟩,⟨(R u49 Z2518 49),Z6100,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3253 127),(R Z7083 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3546,Z7240,(R u65 Z127 65)⟩,⟨Z1070,Z4628,Z1070,Z1070⟩,⟨(R u38 Z2032 38),Z5412,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u49 Z2707 49),Z6424,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3724,(R (R Z7409 u88 88) u118 118),(R u65 Z447 65)⟩,⟨(R Z1259 u26 26),(R (R Z4974 u26 26) u90 90),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2180,(R (R Z5569 u26 26) u90 90),Z2180,Z2180⟩,⟨(R u113 Z2953 113),Z6652,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4068 u26 26) u90 90),Z7588,(R u79 Z646 79)⟩,⟨Z1510,(R (R Z5112 u26 26) u90 90),Z1510,Z1510⟩,⟨(R u38 Z2362 38),Z5847,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3128 63),Z6973,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4340,Z7758,(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1839 u44 44),Z5300,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2539 113),Z6156,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3293 127),Z7117,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3417,Z7162,(R u1 Z18 1)⟩,⟨Z939,(R (R Z4401 u26 26) u90 90),(R Z7796 u118 118),Z939⟩,⟨(R u38 Z1926 38),Z5326,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2594,Z6223,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z233 65),Z3596,Z7275,(R u65 Z233 65)⟩,⟨Z1092,Z4709,Z1092,Z1092⟩,⟨Z2096,(R Z5466 u100 100),Z2096,Z2096⟩,⟨(R u63 Z2826 63),Z6536,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z503,Z3797,(R Z7491 u88 88),Z503⟩,⟨(R Z1388 u95 95),Z5030,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u108 Z2275 108),Z5628,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R Z3013 u90 90),Z6889,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z696,Z4144,Z7649,Z696⟩,⟨Z1659,Z5191,Z1659,Z1659⟩,⟨(R Z2398 u102 102),Z6035,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3200,Z7016,Z3200,Z3200⟩⟩⟩,⟨⟨⟨Z35,Z3462,Z7191,Z35⟩,⟨Z979,Z4424,(R Z7821 u118 118),Z979⟩,⟨(R u38 Z1942 38),Z5349,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2653,(R Z6288 u118 118),Z2653,Z2653⟩⟩,⟨⟨(R u15 Z317 15),Z3654,(R Z7317 u88 88),(R u15 Z317 15)⟩,⟨(R (R Z1128 u88 88) u118 118),(R Z4927 u100 100),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2135,(R (R Z5515 u26 26) u90 90),Z2135,Z2135⟩,⟨Z2872,Z6575,Z2872,Z2872⟩⟩,⟨⟨(R u79 Z545 79),Z3859,(R (R Z7529 u88 88) u118 118),(R u79 Z545 79)⟩,⟨Z1429,Z5055,Z1429,Z1429⟩,⟨Z2319,(R Z5774 u100 100),Z2319,Z2319⟩,⟨(R u127 Z3061 127),Z6910,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z723 u80 80),(R Z4216 u100 100),Z7689,(R Z723 u80 80)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5220,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2478,Z6071,Z2478,Z2478⟩,⟨(R u63 Z3234 63),Z7044,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3512,(R (R Z7213 u88 88) u118 118),(R u65 Z71 65)⟩,⟨(R u68 Z1016 68),(R Z4560 u100 100),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2010,Z5399,Z2010,Z2010⟩,⟨Z2684,(R Z6375 u88 88),Z2684,Z2684⟩⟩,⟨⟨Z406,Z3691,(R Z7381 u118 118),Z406⟩,⟨Z1186,(R (R Z4952 u26 26) u90 90),Z1186,Z1186⟩,⟨Z2167,(R (R (R Z5546 u26 26) u90 90) u100 100),Z2167,Z2167⟩,⟨(R (R Z2911 u88 88) u118 118),Z6620,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z3882,(R Z7553 u88 88),(R u108 (R u68 Z600 68) 108)⟩,⟨Z1481,Z5086,Z1481,Z1481⟩,⟨Z2349,Z5827,Z2349,Z2349⟩,⟨(R u108 Z3109 108),(R Z6948 u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z751 79),Z4298,Z7742,(R u79 Z751 79)⟩,⟨Z1789,(R Z5274 u100 100),Z1789,Z1789⟩,⟨(R u113 Z2527 113),Z6120,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3258 127),(R Z7091 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z172 68) 72),Z3553,Z7248,(R u72 (R u68 Z172 68) 72)⟩,⟨Z1075,Z4648,Z1075,Z1075⟩,⟨Z2038,Z5417,Z2038,Z2038⟩,⟨(R u113 Z2739 113),(R Z6444 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z455,Z3739,Z7424,Z455⟩,⟨(R Z1283 u90 90),(R (R Z4978 u26 26) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2189,(R (R Z5573 u26 26) u90 90),Z2189,Z2189⟩,⟨Z2961,Z6664,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z657 79),Z4090,Z7593,(R u79 Z657 79)⟩,⟨(R u96 Z1530 96),(R Z5149 u100 100),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u38 Z2366 38),Z5855,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3151 127),(R Z6980 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z876,(R (R Z4370 u26 26) u90 90),(R Z7766 u118 118),Z876⟩,⟨Z1871,Z5306,Z1871,Z1871⟩,⟨(R u49 Z2543 49),Z6168,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 (R u96 Z3297 96) 127),Z7131,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3433,(R Z7170 u118 118),(R u65 Z22 65)⟩,⟨Z950,(R (R Z4407 u26 26) u90 90),(R Z7801 u118 118),Z950⟩,⟨(R u38 Z1930 38),(R (R Z5332 u26 26) u90 90),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u49 Z2610 49),Z6244,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z244,Z3633,(R Z7281 u118 118),Z244⟩,⟨Z1096,Z4718,Z1096,Z1096⟩,⟨Z2108,Z5487,Z2108,Z2108⟩,⟨(R u127 Z2841 127),Z6544,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z509 u90 90),Z3827,(R Z7505 u88 88),(R Z509 u90 90)⟩,⟨(R Z1393 u95 95),Z5034,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u108 Z2284 108),Z5643,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R Z3017 u90 90),Z6897,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z704,Z4168,Z7657,Z704⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5198 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6044,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3210,Z7021,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3488,Z7199,(R u1 Z43 1)⟩,⟨Z988,Z4448,(R Z7830 u118 118),Z988⟩,⟨(R u38 Z1948 38),(R Z5375 u100 100),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2661,Z6312,Z2661,Z2661⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z3661,Z7336,(R u79 (R u72 Z334 72) 79)⟩,⟨Z1153,Z4934,Z1153,Z1153⟩,⟨Z2143,(R (R Z5519 u26 26) u90 90),Z2143,Z2143⟩,⟨Z2881,Z6587,Z2881,Z2881⟩⟩,⟨⟨(R u79 Z556 79),Z3863,(R Z7536 u88 88),(R u79 Z556 79)⟩,⟨(R u96 Z1439 96),(R (R Z5059 u26 26) u90 90),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2329,(R Z5778 u100 100),Z2329,Z2329⟩,⟨Z3071,Z6916,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z729 15),Z4242,Z7698,(R u15 Z729 15)⟩,⟨Z1765,(R (R Z5227 u26 26) u90 90),Z1765,Z1765⟩,⟨Z2494,Z6080,Z2494,Z2494⟩,⟨(R u63 Z3239 63),Z7050,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3519,Z7223,(R u1 Z102 1)⟩,⟨Z1046,(R Z4572 u100 100),Z1046,Z1046⟩,⟨Z2022,Z5404,Z2022,Z2022⟩,⟨(R Z2694 u100 100),(R Z6391 u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u1 Z415 1),Z3701,Z7394,(R u1 Z415 1)⟩,⟨(R Z1204 u32 32),Z4962,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2172,(R (R (R Z5550 u26 26) u90 90) u100 100),Z2172,Z2172⟩,⟨(R u49 Z2920 49),Z6631,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z3886,(R (R Z7562 u88 88) u118 118),(R u108 (R u68 Z611 68) 108)⟩,⟨(R Z1494 u95 95),(R Z5092 u100 100),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u38 Z2353 38),Z5832,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3115,(R Z6952 u88 88),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z759 15),Z4308,Z7747,(R u15 Z759 15)⟩,⟨(R Z1813 u100 100),Z5289,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2531 113),Z6136,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3265 63),Z7097,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z184 68) 72),Z3561,Z7253,(R u72 (R u68 Z184 68) 72)⟩,⟨Z1079,Z4664,Z1079,Z1079⟩,⟨Z2047,(R (R Z5423 u26 26) u90 90),Z2047,Z2047⟩,⟨(R Z2750 u118 118),Z6460,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z472,Z3760,(R Z7442 u118 118),Z472⟩,⟨Z1341,Z4985,Z1341,Z1341⟩,⟨(R u108 Z2217 108),(R (R Z5578 u26 26) u90 90),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2986,Z6691,Z2986,Z2986⟩⟩,⟨⟨Z669,Z4104,Z7608,Z669⟩,⟨(R u96 Z1540 96),Z5166,(R u96 Z1540 96),(R u96 Z1540 96)⟩,⟨Z2377,Z5863,Z2377,Z2377⟩,⟨(R u127 Z3162 127),Z6994,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z888 u26 26),(R (R (R Z4381 u26 26) u90 90) u100 100),Z7772,(R Z888 u26 26)⟩,⟨(R u38 Z1880 38),Z5310,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u49 Z2547 49),Z6192,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3317,Z7136,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3439,Z7176,(R u65 Z26 65)⟩,⟨Z967,(R (R Z4411 u26 26) u90 90),Z7807,Z967⟩,⟨(R u38 Z1934 38),(R (R Z5336 u26 26) u90 90),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2624 113),Z6260,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3642,Z7289,(R Z268 u8 8)⟩,⟨Z1108,Z4908,Z1108,Z1108⟩,⟨Z2113,Z5503,Z2113,Z2113⟩,⟨(R u127 Z2850 127),Z6556,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z513 15),Z3831,(R Z7515 u88 88),(R u15 Z513 15)⟩,⟨Z1404,Z5047,Z1404,Z1404⟩,⟨(R u108 Z2291 108),(R Z5762 u100 100),(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u63 Z3031 63),Z6901,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z714,Z4192,Z7670,Z714⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5204,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6052,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3219,Z7031,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3495,(R Z7204 u88 88),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z999 68),Z4460,(R Z7838 u118 118),(R u68 Z999 68)⟩,⟨Z1990,(R Z5381 u100 100),Z1990,Z1990⟩,⟨Z2666,(R Z6343 u118 118),Z2666,Z2666⟩⟩,⟨⟨(R u79 Z343 79),Z3677,Z7356,(R u79 Z343 79)⟩,⟨Z1168,(R (R Z4938 u26 26) u90 90),Z1168,Z1168⟩,⟨Z2153,(R (R Z5525 u26 26) u90 90),Z2153,Z2153⟩,⟨Z2885,(R Z6596 u118 118),Z2885,Z2885⟩⟩,⟨⟨(R Z588 u44 44),Z3874,(R Z7542 u88 88),(R Z588 u44 44)⟩,⟨Z1464,Z5069,Z1464,Z1464⟩,⟨Z2339,(R Z5787 u100 100),Z2339,Z2339⟩,⟨(R Z3094 u44 44),(R Z6930 u118 118),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z734 15),Z4264,Z7715,(R u15 Z734 15)⟩,⟨Z1773,(R (R Z5232 u26 26) u90 90),Z1773,Z1773⟩,⟨(R u49 Z2510 49),Z6092,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3248 127),Z7062,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3536,Z7232,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1053,(R Z4580 u100 100),Z1053,Z1053⟩,⟨Z2028,Z5408,Z2028,Z2028⟩,⟨(R Z2698 u100 100),Z6411,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u65 Z437 65),Z3716,(R Z7403 u88 88),(R u65 Z437 65)⟩,⟨Z1235,(R (R (R Z4969 u26 26) u90 90) u100 100),Z1235,Z1235⟩,⟨(R u108 Z2176 108),(R (R Z5563 u26 26) u90 90),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u113 Z2943 113),Z6643,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z621 15),Z4058,(R (R Z7566 u88 88) u118 118),(R u15 Z621 15)⟩,⟨(R Z1499 u95 95),(R (R Z5107 u26 26) u90 90),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2358,Z5840,Z2358,Z2358⟩,⟨Z3124,(R (R Z6957 u88 88) u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4315 u26 26) u90 90),(R Z7752 u118 118),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1819,Z5294,Z1819,Z1819⟩,⟨(R u113 Z2535 113),Z6144,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3270 63),Z7112,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3579,Z7258,(R u1 Z201 1)⟩,⟨Z1083,Z4680,Z1083,Z1083⟩,⟨(R u72 Z2066 72),(R (R Z5427 u26 26) u90 90),(R u72 Z2066 72),(R u72 Z2066 72)⟩,⟨(R u38 Z2769 38),(R Z6488 u118 118),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R Z484 u26 26),Z3764,(R Z7459 u118 118),(R Z484 u26 26)⟩,⟨Z1366,Z4994,Z1366,Z1366⟩,⟨(R u108 Z2224 108),(R (R Z5582 u26 26) u90 90),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z2991 u26 26),Z6699,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z683,Z4120,Z7629,Z683⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5173,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2384,Z5868,Z2384,Z2384⟩,⟨(R u127 Z3166 127),Z7000,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z912 u90 90),(R (R Z4389 u26 26) u90 90),(R Z7780 u118 118),(R Z912 u90 90)⟩,⟨Z1912,Z5314,Z1912,Z1912⟩,⟨(R u49 Z2551 49),Z6203,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3323,(R Z7150 u118 118),Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3372,Z7157,(R u1 Z5 1)⟩,⟨Z922,(R (R Z4395 u26 26) u90 90),Z7793,Z922⟩,⟨(R Z1922 u102 102),Z5323,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2576 113),Z6212,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3591,Z7269,(R u65 Z226 65)⟩,⟨Z1089,Z4698,Z1089,Z1089⟩,⟨Z2086,Z5441,Z2086,Z2086⟩,⟨Z2806,Z6520,Z2806,Z2806⟩⟩,⟨⟨Z496,Z3774,(R Z7484 u118 118),Z496⟩,⟨Z1376,(R Z5017 u100 100),Z1376,Z1376⟩,⟨(R u108 Z2271 108),Z5592,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3005,(R Z6711 u118 118),Z3005,Z3005⟩⟩,⟨⟨Z693,(R (R Z4135 u26 26) u90 90),Z7645,Z693⟩,⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),Z5186,(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩,⟨(R Z2395 u102 102),Z5938,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3197,Z7013,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3456,(R Z7186 u118 118),(R u65 Z31 65)⟩,⟨Z974,(R (R Z4416 u26 26) u90 90),(R Z7817 u118 118),Z974⟩,⟨(R u38 Z1939 38),Z5345,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u113 Z2636 113),Z6272,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u72 Z287 72),Z3651,(R Z7307 u88 88),(R u72 Z287 72)⟩,⟨(R (R Z1125 u88 88) u118 118),Z4921,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2131,(R (R (R Z5511 u26 26) u90 90) u100 100),Z2131,Z2131⟩,⟨Z2869,Z6567,Z2869,Z2869⟩⟩,⟨⟨(R u79 Z539 79),Z3849,(R Z7525 u88 88),(R u79 Z539 79)⟩,⟨(R u96 Z1426 96),Z5052,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2300,(R Z5769 u100 100),Z2300,Z2300⟩,⟨(R u127 Z3051 127),Z6907,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4200 u26 26) u90 90),(R Z7685 u118 118),(R Z719 u80 80)⟩,⟨(R u38 Z1730 38),(R Z5212 u100 100),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R Z2475 u44 44),Z6064,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R Z3227 u118 118),(R Z7036 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3505,(R Z7209 u88 88),(R u65 Z68 65)⟩,⟨(R u68 Z1010 68),Z4496,Z7850,(R u68 Z1010 68)⟩,⟨Z2006,Z5394,Z2006,Z2006⟩,⟨Z2671,(R Z6368 u88 88),Z2671,Z2671⟩⟩,⟨⟨(R u72 (R u68 Z386 68) 72),Z3686,Z7370,(R u72 (R u68 Z386 68) 72)⟩,⟨(R (R Z1179 u88 88) u95 95),Z4948,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u108 Z2164 108),(R (R (R Z5543 u26 26) u90 90) u100 100),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R Z2908 u88 88) u118 118),Z6615,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨Z594,Z3879,(R Z7549 u88 88),Z594⟩,⟨Z1478,Z5075,Z1478,Z1478⟩,⟨Z2345,Z5824,Z2345,Z2345⟩,⟨(R u108 Z3105 108),(R Z6944 u118 118),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z747 79),Z4288,(R Z7732 u118 118),(R u79 Z747 79)⟩,⟨Z1786,(R Z5269 u100 100),Z1786,Z1786⟩,⟨(R u49 Z2524 49),Z6104,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3254 127),(R Z7085 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3547,Z7241,(R u65 Z128 65)⟩,⟨Z1071,Z4632,Z1071,Z1071⟩,⟨(R u38 Z2033 38),Z5413,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u49 Z2713 49),Z6428,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3733,Z7413,(R u65 Z449 65)⟩,⟨(R Z1260 u26 26),(R (R Z4975 u26 26) u90 90),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2181,(R (R Z5570 u26 26) u90 90),Z2181,Z2181⟩,⟨(R u113 Z2955 113),Z6659,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z647 79),Z4072,Z7589,(R u79 Z647 79)⟩,⟨Z1520,(R (R Z5113 u26 26) u90 90),Z1520,Z1520⟩,⟨(R u38 Z2363 38),Z5848,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3137 63),Z6974,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4348,Z7763,(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1840 u4 4) u44 44),Z5302,(R (R Z1840 u4 4) u44 44),(R (R Z1840 u4 4) u44 44)⟩,⟨(R u113 Z2540 113),Z6159,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z7126 u118 118),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3418,Z7167,(R u65 Z19 65)⟩,⟨Z940,(R (R Z4404 u26 26) u90 90),Z7797,Z940⟩,⟨(R u38 Z1927 38),(R (R Z5327 u26 26) u90 90),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u49 Z2597 49),(R Z6227 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3613,(R Z7276 u118 118),(R u65 Z237 65)⟩,⟨Z1093,Z4710,Z1093,Z1093⟩,⟨Z2104,(R Z5469 u100 100),Z2104,Z2104⟩,⟨(R u127 Z2834 127),Z6539,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z506 u90 90),Z3813,(R Z7494 u88 88),(R Z506 u90 90)⟩,⟨(R Z1389 u95 95),Z5031,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u108 Z2278 108),Z5639,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R Z3014 u90 90),Z6891,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z697,(R Z4150 u100 100),(R Z7650 u118 118),Z697⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5193,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2399 u102 102),Z6036,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3201,Z7018,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3464,Z7192,(R u1 Z40 1)⟩,⟨Z981,(R Z4430 u100 100),Z7827,Z981⟩,⟨(R u38 Z1943 38),Z5350,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2655,Z6292,Z2655,Z2655⟩⟩,⟨⟨(R u15 Z320 15),Z3656,(R (R Z7318 u88 88) u118 118),(R u15 Z320 15)⟩,⟨Z1129,Z4929,Z1129,Z1129⟩,⟨Z2136,(R (R Z5516 u26 26) u90 90),Z2136,Z2136⟩,⟨Z2875,Z6576,Z2875,Z2875⟩⟩,⟨⟨(R u79 Z550 79),Z3860,(R Z7530 u88 88),(R u79 Z550 79)⟩,⟨Z1430,Z5056,Z1430,Z1430⟩,⟨Z2326,(R Z5775 u100 100),Z2326,Z2326⟩,⟨(R u127 Z3062 127),Z6913,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4224,Z7690,(R u15 Z726 15)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5222 u26 26) u90 90),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2479 u44 44),Z6072,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3235 63),Z7046,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨Z88,Z3514,(R Z7214 u88 88),Z88⟩,⟨(R Z1018 u88 88),(R Z4562 u100 100),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2015,Z5400,Z2015,Z2015⟩,⟨Z2686,(R Z6376 u88 88),Z2686,Z2686⟩⟩,⟨⟨(R u1 Z408 1),Z3696,Z7382,(R u1 Z408 1)⟩,⟨Z1189,Z4953,Z1189,Z1189⟩,⟨Z2168,(R (R (R Z5547 u26 26) u90 90) u100 100),Z2168,Z2168⟩,⟨Z2912,(R Z6623 u118 118),Z2912,Z2912⟩⟩,⟨⟨(R u68 Z605 68),Z3883,(R (R Z7555 u88 88) u118 118),(R u68 Z605 68)⟩,⟨Z1482,Z5087,Z1482,Z1482⟩,⟨(R u38 Z2350 38),Z5828,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u108 Z3111 108),(R Z6949 u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z753 79),Z4300,Z7744,(R u79 Z753 79)⟩,⟨Z1791,(R Z5276 u100 100),Z1791,Z1791⟩,⟨(R u113 Z2528 113),Z6124,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3260 127),(R Z7092 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z173 68) 72),Z3555,Z7249,(R u72 (R u68 Z173 68) 72)⟩,⟨Z1076,Z4656,Z1076,Z1076⟩,⟨(R u38 Z2041 38),(R (R Z5418 u26 26) u90 90),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u113 Z2743 113),Z6448,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z459,Z3756,Z7425,Z459⟩,⟨(R Z1285 u90 90),Z4979,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2211 u44 44),(R (R Z5574 u26 26) u90 90),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2965,(R Z6667 u118 118),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z658 79),Z4092,Z7594,(R u79 Z658 79)⟩,⟨Z1534,(R Z5151 u100 100),Z1534,Z1534⟩,⟨Z2367,Z5857,Z2367,Z2367⟩,⟨(R u127 Z3152 127),(R Z6990 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z877,(R (R Z4372 u26 26) u90 90),Z7767,Z877⟩,⟨(R u38 Z1873 38),Z5307,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2544 49),Z6172,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3298 127),Z7133,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3434,Z7171,(R u65 Z23 65)⟩,⟨Z964,(R (R Z4408 u26 26) u90 90),Z7802,Z964⟩,⟨(R u38 Z1931 38),(R (R Z5333 u26 26) u90 90),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2621 113),Z6248,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z247,Z3637,Z7282,Z247⟩,⟨Z1100,Z4720,Z1100,Z1100⟩,⟨Z2109,Z5498,Z2109,Z2109⟩,⟨(R u127 Z2846 127),Z6547,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z510 u90 90),Z3828,(R Z7506 u88 88),(R Z510 u90 90)⟩,⟨Z1394,Z5035,Z1394,Z1394⟩,⟨(R u108 Z2287 108),Z5683,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3018,Z6898,Z3018,Z3018⟩⟩,⟨⟨Z705,Z4172,Z7660,Z705⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5200,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6045 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3213,Z7023,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3489,(R Z7200 u118 118),(R u1 Z44 1)⟩,⟨(R Z991 u4 4),Z4452,Z7831,(R Z991 u4 4)⟩,⟨(R u38 Z1950 38),(R Z5378 u100 100),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨Z2663,Z6316,Z2663,Z2663⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),Z3665,Z7340,(R u79 (R u72 Z335 72) 79)⟩,⟨Z1154,Z4935,Z1154,Z1154⟩,⟨Z2144,(R (R Z5520 u26 26) u90 90),Z2144,Z2144⟩,⟨Z2882,Z6588,Z2882,Z2882⟩⟩,⟨⟨(R u79 Z557 79),Z3866,(R (R Z7537 u88 88) u118 118),(R u79 Z557 79)⟩,⟨(R Z1444 u90 90),(R Z5063 u100 100),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2330,(R Z5779 u100 100),Z2330,Z2330⟩,⟨Z3073,(R Z6918 u88 88),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z730 15),Z4246,Z7702,(R u15 Z730 15)⟩,⟨Z1770,(R (R Z5228 u26 26) u90 90),Z1770,Z1770⟩,⟨(R u108 Z2497 108),Z6087,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u63 Z3241 63),(R Z7051 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3524,Z7224,(R u1 Z103 1)⟩,⟨Z1048,(R Z4574 u100 100),Z1048,Z1048⟩,⟨Z2024,Z5405,Z2024,Z2024⟩,⟨Z2695,(R (R Z6393 u88 88) u118 118),Z2695,Z2695⟩⟩,⟨⟨(R u1 Z423 1),Z3703,(R Z7395 u118 118),(R u1 Z423 1)⟩,⟨(R Z1205 u8 8),Z4965,(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨(R u108 Z2173 108),(R (R Z5559 u26 26) u90 90),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u49 Z2921 49),Z6632,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z618,Z4052,(R Z7563 u88 88),Z618⟩,⟨(R Z1495 u95 95),(R (R Z5102 u26 26) u90 90),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2354,Z5833,Z2354,Z2354⟩,⟨(R u108 Z3116 108),(R Z6953 u88 88),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u15 Z762 15),Z4312,Z7748,(R u15 Z762 15)⟩,⟨(R Z1814 u100 100),Z5290,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2532 113),Z6139,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3266 63),Z7103,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u100 100),Z3572,Z7254,(R (R u68 Z191 68) u100 100)⟩,⟨Z1080,Z4672,Z1080,Z1080⟩,⟨(R Z2055 u8 8),(R (R Z5424 u26 26) u90 90),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u38 Z2761 38),Z6467,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R Z480 u26 26),Z3761,Z7449,(R Z480 u26 26)⟩,⟨Z1343,Z4987,Z1343,Z1343⟩,⟨(R u108 Z2218 108),(R (R Z5579 u26 26) u90 90),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z2988 u26 26),Z6692,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z671,Z4110,Z7614,Z671⟩,⟨(R u96 Z1541 96),Z5167,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2378,Z5864,Z2378,Z2378⟩,⟨(R u127 Z3163 127),Z6997,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z889 u26 26),(R (R (R Z4382 u26 26) u90 90) u100 100),(R Z7774 u118 118),(R Z889 u26 26)⟩,⟨Z1885,Z5311,Z1885,Z1885⟩,⟨(R u49 Z2548 49),Z6195,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3318,Z7142,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3451,Z7178,(R u65 Z27 65)⟩,⟨Z969,(R (R Z4412 u26 26) u90 90),Z7812,Z969⟩,⟨(R u38 Z1935 38),(R (R Z5337 u26 26) u90 90),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2632 113),Z6264,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3644,(R Z7290 u118 118),(R u72 Z275 72)⟩,⟨Z1110,Z4916,Z1110,Z1110⟩,⟨Z2115,Z5504,Z2115,Z2115⟩,⟨(R u127 Z2852 127),Z6559,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z517 15),Z3832,(R (R Z7520 u88 88) u118 118),(R u15 Z517 15)⟩,⟨Z1414,Z5048,Z1414,Z1414⟩,⟨(R u108 (R Z2292 u100 100) 108),(R Z5764 u100 100),(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R u63 Z3037 63),Z6902,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z715,Z4194,(R Z7671 u118 118),Z715⟩,⟨Z1712,Z5205,Z1712,Z1712⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6056,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3222,(R Z7032 u118 118),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3496,(R Z7205 u88 88),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1000,Z4468,Z7839,Z1000⟩,⟨Z1998,Z5390,Z1998,Z1998⟩,⟨Z2667,(R Z6344 u118 118),Z2667,Z2667⟩⟩,⟨⟨(R u79 Z344 79),Z3680,Z7358,(R u79 Z344 79)⟩,⟨Z1171,Z4939,Z1171,Z1171⟩,⟨Z2154,(R (R Z5527 u26 26) u90 90),Z2154,Z2154⟩,⟨Z2891,Z6600,Z2891,Z2891⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3875,(R (R Z7544 u88 88) u118 118),(R (R Z589 u4 4) u44 44)⟩,⟨Z1468,Z5070,Z1468,Z1468⟩,⟨Z2340,Z5817,Z2340,Z2340⟩,⟨(R Z3096 u44 44),(R Z6932 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z735 15),Z4268,(R Z7716 u118 118),(R u15 Z735 15)⟩,⟨Z1774,(R (R Z5233 u26 26) u90 90),Z1774,Z1774⟩,⟨(R u49 Z2511 49),(R Z6095 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3249 127),Z7065,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3540,Z7235,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1058,(R Z4586 u100 100),Z1058,Z1058⟩,⟨Z2029,Z5409,Z2029,Z2029⟩,⟨(R Z2699 u100 100),Z6412,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u65 Z440 65),Z3718,(R Z7404 u88 88),(R u65 Z440 65)⟩,⟨Z1247,(R (R Z4971 u26 26) u90 90),Z1247,Z1247⟩,⟨(R u108 Z2177 108),(R (R Z5564 u26 26) u90 90),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u113 Z2946 113),(R Z6647 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z622 15),Z4060,Z7568,(R u15 Z622 15)⟩,⟨Z1500,(R (R Z5108 u26 26) u90 90),Z1500,Z1500⟩,⟨(R u38 Z2359 38),Z5843,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3125 63),(R Z6958 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4316 u26 26) u90 90),Z7753,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1821,Z5295,Z1821,Z1821⟩,⟨(R u113 Z2536 113),Z6147,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3272 63),Z7114,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3581,Z7262,(R u1 Z206 1)⟩,⟨Z1085,Z4684,Z1085,Z1085⟩,⟨(R u72 Z2076 72),(R (R Z5428 u26 26) u90 90),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u38 Z2770 38),Z6492,(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨(R Z485 u26 26),Z3765,Z7464,(R Z485 u26 26)⟩,⟨Z1367,Z4996,Z1367,Z1367⟩,⟨(R u108 Z2225 108),(R (R Z5583 u26 26) u90 90),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z2992,Z6700,Z2992,Z2992⟩⟩,⟨⟨Z688,Z4128,(R Z7630 u118 118),Z688⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5174,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2386,Z5869,Z2386,Z2386⟩,⟨Z3177,(R Z7007 u118 118),Z3177,Z3177⟩⟩,⟨⟨Z913,(R (R Z4390 u26 26) u90 90),Z7781,Z913⟩,⟨Z1913,Z5315,Z1913,Z1913⟩,⟨(R u113 Z2569 113),Z6204,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3324,Z7151,Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3378,Z7159,(R u1 Z8 1)⟩,⟨Z934,(R (R Z4396 u26 26) u90 90),(R Z7794 u118 118),Z934⟩,⟨Z1923,Z5324,Z1923,Z1923⟩,⟨(R u113 Z2577 113),Z6219,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3593,(R Z7270 u118 118),(R u65 Z227 65)⟩,⟨Z1090,Z4700,Z1090,Z1090⟩,⟨Z2089,Z5442,Z2089,Z2089⟩,⟨(R u63 Z2814 63),(R Z6528 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z498,Z3793,Z7485,Z498⟩,⟨Z1381,(R Z5018 u100 100),Z1381,Z1381⟩,⟨(R u108 Z2272 108),(R Z5609 u100 100),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3008,(R Z6712 u118 118),Z3008,Z3008⟩⟩,⟨⟨Z694,(R (R Z4136 u26 26) u90 90),Z7646,Z694⟩,⟨(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),Z5187,(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96)⟩,⟨(R Z2396 u102 102),Z6031,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3198,(R Z7014 u118 118),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3458,(R Z7188 u88 88),(R u65 Z32 65)⟩,⟨Z975,(R (R Z4418 u26 26) u90 90),Z7819,Z975⟩,⟨(R u38 Z1940 38),Z5346,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2645,Z6280,Z2645,Z2645⟩⟩,⟨⟨(R Z298 u102 102),Z3652,(R Z7308 u88 88),(R Z298 u102 102)⟩,⟨(R (R Z1126 u88 88) u118 118),Z4922,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2133,(R (R Z5513 u26 26) u90 90),Z2133,Z2133⟩,⟨Z2870,Z6568,Z2870,Z2870⟩⟩,⟨⟨(R u79 Z543 79),Z3854,(R Z7527 u88 88),(R u79 Z543 79)⟩,⟨(R u96 Z1427 96),Z5053,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2312,(R Z5770 u100 100),Z2312,Z2312⟩,⟨(R u127 Z3056 127),Z6908,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z720 u80 80),Z4202,(R Z7687 u118 118),(R Z720 u80 80)⟩,⟨Z1736,Z5215,Z1736,Z1736⟩,⟨(R Z2476 u44 44),Z6067,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3232 63),(R Z7039 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3506,(R Z7211 u88 88),(R u65 Z69 65)⟩,⟨Z1011,Z4500,(R Z7851 u118 118),Z1011⟩,⟨Z2007,Z5395,Z2007,Z2007⟩,⟨Z2678,(R Z6372 u88 88),Z2678,Z2678⟩⟩,⟨⟨(R u72 (R u68 Z392 68) 72),Z3688,Z7374,(R u72 (R u68 Z392 68) 72)⟩,⟨(R (R Z1180 u88 88) u95 95),Z4949,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u108 Z2165 108),(R (R (R Z5544 u26 26) u90 90) u100 100),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R (R Z2909 u88 88) u118 118),Z6616,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u108 Z595 108),Z3880,(R (R Z7550 u88 88) u118 118),(R u108 Z595 108)⟩,⟨Z1479,Z5080,Z1479,Z1479⟩,⟨Z2347,Z5825,Z2347,Z2347⟩,⟨Z3106,(R Z6946 u88 88),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z748 79),Z4292,Z7740,(R u79 Z748 79)⟩,⟨Z1787,(R Z5270 u100 100),Z1787,Z1787⟩,⟨(R u113 Z2525 113),Z6108,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3255 127),(R Z7088 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3548,Z7245,(R u65 Z129 65)⟩,⟨Z1072,Z4636,Z1072,Z1072⟩,⟨Z2035,Z5414,Z2035,Z2035⟩,⟨(R u49 Z2719 49),Z6436,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3735,Z7419,(R u65 Z450 65)⟩,⟨Z1274,(R (R Z4976 u26 26) u90 90),Z1274,Z1274⟩,⟨Z2182,(R (R Z5571 u26 26) u90 90),Z2182,Z2182⟩,⟨(R u113 Z2956 113),Z6660,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4082 u100 100),Z7590,(R u79 Z648 79)⟩,⟨(R u96 Z1528 96),(R (R Z5114 u26 26) u90 90),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2364,Z5853,Z2364,Z2364⟩,⟨(R u63 Z3139 63),Z6978,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4356,(R Z7764 u118 118),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1843 u4 4) u44 44),Z5303,(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,⟨Z2541,(R Z6163 u118 118),Z2541,Z2541⟩,⟨(R u127 Z3295 127),Z7129,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3420,(R Z7168 u118 118),(R u65 Z20 65)⟩,⟨Z941,(R (R Z4405 u26 26) u90 90),Z7799,Z941⟩,⟨(R u38 Z1928 38),(R (R Z5328 u26 26) u90 90),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u49 Z2598 49),(R Z6228 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3620,Z7277,(R u65 Z238 65)⟩,⟨Z1094,Z4712,Z1094,Z1094⟩,⟨Z2105,(R Z5471 u100 100),Z2105,Z2105⟩,⟨(R u127 Z2837 127),Z6540,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z507,Z3823,(R Z7498 u88 88),Z507⟩,⟨(R Z1390 u95 95),Z5032,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u108 Z2280 108),Z5640,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R Z3015 u90 90),Z6893,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z702,(R Z4152 u100 100),Z7651,Z702⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5194 u26 26) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2400 u102 102),Z6040,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3203,Z7019,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3465,Z7193,(R u1 Z41 1)⟩,⟨Z983,(R Z4432 u100 100),(R Z7828 u118 118),Z983⟩,⟨(R u38 Z1944 38),Z5351,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2656,(R Z6296 u88 88),Z2656,Z2656⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z3658,(R Z7319 u88 88),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1130,Z4931,Z1130,Z1130⟩,⟨Z2141,(R (R Z5517 u26 26) u90 90),Z2141,Z2141⟩,⟨Z2878,Z6579,Z2878,Z2878⟩⟩,⟨⟨(R u79 Z551 79),Z3861,(R Z7532 u88 88),(R u79 Z551 79)⟩,⟨(R u96 Z1437 96),Z5057,(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨Z2327,(R Z5776 u100 100),Z2327,Z2327⟩,⟨(R u127 Z3063 127),Z6914,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4232,Z7694,(R u15 Z727 15)⟩,⟨(R Z1762 u100 100),(R (R Z5223 u26 26) u90 90),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u108 Z2491 108),Z6075,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u63 Z3237 63),Z7047,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3515,Z7217,(R u1 Z100 1)⟩,⟨Z1023,(R Z4564 u100 100),Z1023,Z1023⟩,⟨Z2016,Z5401,Z2016,Z2016⟩,⟨Z2688,(R Z6380 u88 88),Z2688,Z2688⟩⟩,⟨⟨(R u1 Z411 1),Z3697,Z7387,(R u1 Z411 1)⟩,⟨Z1195,Z4954,Z1195,Z1195⟩,⟨Z2169,(R (R (R Z5548 u26 26) u90 90) u100 100),Z2169,Z2169⟩,⟨(R u49 Z2914 49),(R Z6624 u118 118),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z3884,(R Z7556 u88 88),(R u108 (R u68 Z606 68) 108)⟩,⟨Z1483,(R (R Z5088 u26 26) u90 90),Z1483,Z1483⟩,⟨Z2351,Z5830,Z2351,Z2351⟩,⟨(R u108 Z3113 108),(R Z6950 u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z755 79),Z4303,Z7745,(R u79 Z755 79)⟩,⟨Z1808,Z5285,Z1808,Z1808⟩,⟨(R u113 Z2529 113),Z6131,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R Z7093 u88 88) u118 118),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z178 68) 72),Z3559,Z7250,(R u72 (R u68 Z178 68) 72)⟩,⟨Z1077,Z4658,Z1077,Z1077⟩,⟨(R u38 Z2042 38),(R (R Z5419 u26 26) u90 90),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u113 Z2744 113),Z6455,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z460,Z3758,Z7431,Z460⟩,⟨(R Z1286 u90 90),(R Z4981 u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2212 u44 44),(R (R Z5575 u26 26) u90 90),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2976,(R Z6668 u118 118),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z659 79),Z4098,Z7596,(R u79 Z659 79)⟩,⟨Z1535,(R Z5153 u100 100),Z1535,Z1535⟩,⟨(R u38 Z2368 38),Z5859,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3153 127),Z6992,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z886 u26 26),(R (R Z4374 u26 26) u90 90),(R Z7768 u118 118),(R Z886 u26 26)⟩,⟨(R u38 Z1874 38),Z5308,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u49 Z2545 49),(R Z6180 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 (R u96 Z3299 96) 127),Z7134,(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3436,(R Z7172 u118 118),(R u65 Z24 65)⟩,⟨Z965,(R (R Z4409 u26 26) u90 90),Z7804,Z965⟩,⟨(R u38 Z1932 38),(R (R Z5334 u26 26) u90 90),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2622 113),Z6255,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u38 Z256 38),Z3639,Z7287,(R u38 Z256 38)⟩,⟨Z1101,Z4724,Z1101,Z1101⟩,⟨Z2110,Z5499,Z2110,Z2110⟩,⟨(R u127 Z2847 127),Z6548,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z511 u90 90),Z3829,(R Z7509 u88 88),(R Z511 u90 90)⟩,⟨Z1402,Z5044,Z1402,Z1402⟩,⟨(R u108 (R Z2289 u100 100) 108),Z5698,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u63 Z3024 63),(R Z6899 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z706,Z4188,(R Z7665 u118 118),Z706⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5201,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6048 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3215,Z7024,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3491,Z7201,(R u1 Z45 1)⟩,⟨(R Z996 u4 4),Z4456,(R Z7832 u118 118),(R Z996 u4 4)⟩,⟨Z1977,(R Z5379 u100 100),Z1977,Z1977⟩,⟨Z2664,Z6323,Z2664,Z2664⟩⟩,⟨⟨(R u79 Z340 79),Z3672,(R Z7351 u118 118),(R u79 Z340 79)⟩,⟨Z1155,Z4936,Z1155,Z1155⟩,⟨Z2145,(R (R (R Z5522 u26 26) u90 90) u100 100),Z2145,Z2145⟩,⟨Z2883,Z6591,Z2883,Z2883⟩⟩,⟨⟨Z562,Z3868,(R Z7539 u88 88),Z562⟩,⟨Z1447,Z5066,Z1447,Z1447⟩,⟨Z2331,(R Z5783 u100 100),Z2331,Z2331⟩,⟨Z3086,Z6922,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4258 u26 26) u90 90),(R Z7703 u118 118),(R u15 Z731 15)⟩,⟨Z1771,(R (R Z5229 u26 26) u90 90),Z1771,Z1771⟩,⟨(R Z2504 u80 80),Z6088,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨(R u63 Z3242 63),(R Z7054 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3525,(R Z7225 u118 118),(R u1 Z104 1)⟩,⟨Z1051,(R Z4576 u100 100),Z1051,Z1051⟩,⟨Z2025,Z5406,Z2025,Z2025⟩,⟨(R Z2696 u100 100),(R (R Z6395 u88 88) u118 118),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u1 Z426 1),Z3704,(R Z7400 u88 88),(R u1 Z426 1)⟩,⟨(R (R Z1207 u8 8) u32 32),(R (R Z4966 u26 26) u90 90),(R (R Z1207 u8 8) u32 32),(R (R Z1207 u8 8) u32 32)⟩,⟨(R u108 Z2174 108),(R (R Z5561 u26 26) u90 90),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u49 Z2932 49),Z6639,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z619 15),Z4054,(R (R Z7564 u88 88) u118 118),(R u15 Z619 15)⟩,⟨(R Z1496 u95 95),(R (R Z5103 u26 26) u90 90),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u38 Z2356 38),Z5834,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u108 Z3117 108),(R Z6955 u88 88),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4313 u26 26) u90 90),Z7750,(R u15 Z765 15)⟩,⟨(R Z1815 u100 100),Z5291,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2533 113),Z6140,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3267 63),Z7108,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z194,Z3575,(R Z7255 u118 118),Z194⟩,⟨Z1081,Z4676,Z1081,Z1081⟩,⟨Z2064,(R (R Z5425 u26 26) u90 90),Z2064,Z2064⟩,⟨(R u38 Z2767 38),Z6468,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R Z482 u26 26),Z3762,(R Z7451 u118 118),(R Z482 u26 26)⟩,⟨Z1362,Z4990,Z1362,Z1362⟩,⟨(R u108 Z2219 108),(R (R Z5580 u26 26) u90 90),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z2989 u26 26),(R Z6695 u118 118),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z676,Z4112,Z7619,Z676⟩,⟨(R u96 Z1542 96),Z5168,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨Z2380,Z5865,Z2380,Z2380⟩,⟨(R u127 Z3164 127),Z6998,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z903,(R (R (R Z4383 u26 26) u90 90) u100 100),Z7778,Z903⟩,⟨Z1897,Z5312,Z1897,Z1897⟩,⟨(R u49 Z2549 49),Z6196,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3319,Z7146,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3452,Z7180,(R u65 Z28 65)⟩,⟨Z970,(R (R Z4413 u26 26) u90 90),(R Z7813 u118 118),Z970⟩,⟨(R u38 Z1936 38),(R (R Z5338 u26 26) u90 90),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u113 Z2633 113),Z6267,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3645,Z7291,(R u72 Z276 72)⟩,⟨Z1119,Z4917,Z1119,Z1119⟩,⟨Z2121,Z5505,Z2121,Z2121⟩,⟨Z2855,Z6560,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z518 15),Z3842,(R Z7522 u88 88),(R u15 Z518 15)⟩,⟨(R Z1418 u26 26),Z5049,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u108 (R Z2293 u100 100) 108),(R Z5765 u100 100),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u127 Z3045 127),(R Z6903 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z716,(R (R Z4197 u26 26) u90 90),Z7675,Z716⟩,⟨(R u38 Z1723 38),Z5206,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6059,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3224 u118 118),Z7033,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3498,(R Z7206 u88 88),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4476 u100 100),Z7841,(R u68 Z1004 68)⟩,⟨Z2001,Z5391,Z2001,Z2001⟩,⟨Z2668,(R Z6356 u88 88),Z2668,Z2668⟩⟩,⟨⟨(R u79 Z346 79),Z3682,Z7359,(R u79 Z346 79)⟩,⟨Z1174,(R Z4942 u100 100),Z1174,Z1174⟩,⟨Z2155,(R (R Z5528 u26 26) u90 90),Z2155,Z2155⟩,⟨Z2902,Z6603,Z2902,Z2902⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z3876,(R Z7545 u88 88),(R (R Z590 u4 4) u44 44)⟩,⟨Z1470,Z5071,Z1470,Z1470⟩,⟨Z2342,Z5818,Z2342,Z2342⟩,⟨(R Z3097 u44 44),Z6936,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z736 15),(R Z4273 u100 100),(R Z7721 u118 118),(R u15 Z736 15)⟩,⟨Z1783,(R (R Z5234 u26 26) u90 90),Z1783,Z1783⟩,⟨(R u49 Z2514 49),(R Z6096 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3250 127),Z7067,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3542,(R Z7236 u118 118),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1063,(R Z4588 u100 100),Z1063,Z1063⟩,⟨Z2030,Z5410,Z2030,Z2030⟩,⟨Z2700,Z6416,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z441 65),Z3719,(R Z7407 u88 88),(R u65 Z441 65)⟩,⟨Z1248,(R (R Z4972 u26 26) u90 90),Z1248,Z1248⟩,⟨(R u108 Z2178 108),(R (R Z5565 u26 26) u90 90),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u113 Z2947 113),(R Z6648 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z634 15),Z4064,Z7571,(R u15 Z634 15)⟩,⟨Z1508,(R (R Z5110 u26 26) u90 90),Z1508,Z1508⟩,⟨Z2360,Z5844,Z2360,Z2360⟩,⟨(R u63 Z3126 63),(R Z6969 u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4320,Z7755,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1824,Z5296,Z1824,Z1824⟩,⟨(R u113 Z2537 113),Z6148,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3291 127),Z7115,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3585,(R Z7263 u118 118),(R u1 Z213 1)⟩,⟨Z1086,Z4692,Z1086,Z1086⟩,⟨(R (R Z2077 u100 100) u102 102),(R (R Z5429 u26 26) u90 90),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2771,Z6495,Z2771,Z2771⟩⟩,⟨⟨Z486,Z3767,Z7471,Z486⟩,⟨Z1369,Z4998,Z1369,Z1369⟩,⟨Z2230,(R (R Z5584 u26 26) u90 90),Z2230,Z2230⟩,⟨Z2997,(R Z6703 u118 118),Z2997,Z2997⟩⟩,⟨⟨Z689,Z4132,(R Z7641 u118 118),Z689⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5180,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2387,Z5870,Z2387,Z2387⟩,⟨Z3194,Z7009,Z3194,Z3194⟩⟩,⟨⟨(R Z914 u90 90),(R (R Z4392 u26 26) u90 90),Z7784,(R Z914 u90 90)⟩,⟨(R Z1918 u102 102),(R Z5317 u100 100),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2570 113),Z6207,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3325,Z7154,Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3412,Z7160,(R u1 Z10 1)⟩,⟨Z935,(R (R Z4400 u26 26) u90 90),Z7795,Z935⟩,⟨(R u38 Z1925 38),Z5325,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R Z2593 u118 118),Z6220,(R Z2593 u118 118),(R Z2593 u118 118)⟩⟩,⟨⟨(R u65 Z232 65),Z3595,Z7274,(R u65 Z232 65)⟩,⟨Z1091,Z4708,Z1091,Z1091⟩,⟨Z2095,(R Z5444 u100 100),Z2095,Z2095⟩,⟨(R u63 Z2815 63),Z6535,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z500,Z3794,(R Z7486 u118 118),Z500⟩,⟨Z1387,(R Z5020 u100 100),Z1387,Z1387⟩,⟨(R u108 Z2274 108),(R Z5613 u100 100),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3012,(R Z6887 u88 88),Z3012,Z3012⟩⟩,⟨⟨Z695,Z4140,Z7648,Z695⟩,⟨(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),Z5188,(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96)⟩,⟨Z2397,Z6032,Z2397,Z2397⟩,⟨Z3199,Z7015,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3460,Z7190,(R u65 Z34 65)⟩,⟨Z977,(R (R Z4420 u26 26) u90 90),Z7820,Z977⟩,⟨(R u38 Z1941 38),Z5348,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2647,(R Z6287 u118 118),Z2647,Z2647⟩⟩,⟨⟨Z300,Z3653,(R Z7313 u88 88),Z300⟩,⟨(R Z1127 u118 118),(R (R Z4923 u26 26) u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2134,(R (R Z5514 u26 26) u90 90),Z2134,Z2134⟩,⟨Z2871,Z6572,Z2871,Z2871⟩⟩,⟨⟨(R u79 Z544 79),Z3858,(R Z7528 u88 88),(R u79 Z544 79)⟩,⟨Z1428,Z5054,Z1428,Z1428⟩,⟨Z2318,(R Z5771 u100 100),Z2318,Z2318⟩,⟨(R u127 Z3057 127),Z6909,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4214 u100 100),Z7688,(R Z721 u80 80)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5218,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R Z2477 u44 44),Z6068,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3233 63),Z7043,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3510,(R Z7212 u88 88),(R u65 Z70 65)⟩,⟨(R u68 Z1012 68),Z4512,(R Z7852 u118 118),(R u68 Z1012 68)⟩,⟨Z2009,Z5396,Z2009,Z2009⟩,⟨Z2682,(R Z6373 u88 88),Z2682,Z2682⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z3690,Z7380,(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1183,Z4950,Z1183,Z1183⟩,⟨(R u108 Z2166 108),(R (R (R Z5545 u26 26) u90 90) u100 100),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z2910 u88 88),Z6619,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u68 Z599 68),Z3881,(R Z7551 u88 88),(R u68 Z599 68)⟩,⟨Z1480,Z5084,Z1480,Z1480⟩,⟨Z2348,Z5826,Z2348,Z2348⟩,⟨(R u108 Z3107 108),(R Z6947 u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z750 79),Z4296,Z7741,(R u79 Z750 79)⟩,⟨Z1788,(R Z5273 u100 100),Z1788,Z1788⟩,⟨(R u113 Z2526 113),(R Z6116 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3257 127),(R Z7089 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3551,(R Z7246 u118 118),(R u65 Z130 65)⟩,⟨Z1074,Z4640,Z1074,Z1074⟩,⟨Z2036,Z5415,Z2036,Z2036⟩,⟨(R u113 Z2738 113),(R Z6443 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3738,Z7420,(R u65 Z452 65)⟩,⟨(R Z1282 u90 90),(R (R Z4977 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2187,(R (R Z5572 u26 26) u90 90),Z2187,Z2187⟩,⟨(R u113 Z2958 113),Z6663,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4084 u100 100),Z7591,(R u79 Z656 79)⟩,⟨(R u96 Z1529 96),Z5124,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u38 Z2365 38),Z5854,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3140 63),Z6979,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z864,Z4360,Z7765,Z864⟩,⟨(R (R Z1844 u4 4) u44 44),Z5304,(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨(R u49 Z2542 49),(R Z6164 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3296 127),Z7130,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3432,Z7169,(R u65 Z21 65)⟩,⟨Z948,(R (R Z4406 u26 26) u90 90),Z7800,Z948⟩,⟨(R u38 Z1929 38),(R (R (R Z5330 u26 26) u90 90) u100 100),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u49 Z2608 49),Z6232,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3632,Z7280,(R u65 Z239 65)⟩,⟨Z1095,Z4716,Z1095,Z1095⟩,⟨Z2107,(R Z5472 u100 100),Z2107,Z2107⟩,⟨(R u127 Z2840 127),Z6543,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z508 u90 90),Z3826,(R Z7502 u88 88),(R Z508 u90 90)⟩,⟨(R Z1392 u95 95),Z5033,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u108 Z2281 108),Z5642,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R Z3016 u90 90),Z6894,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z703,Z4160,Z7653,Z703⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5195,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2401,Z6043,Z2401,Z2401⟩,⟨Z3209,(R Z7020 u118 118),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3467,Z7195,(R u1 Z42 1)⟩,⟨Z985,Z4440,Z7829,Z985⟩,⟨(R u38 Z1946 38),(R Z5374 u100 100),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨Z2657,Z6311,Z2657,Z2657⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z3660,Z7322,(R u79 (R u72 Z331 72) 79)⟩,⟨Z1135,Z4933,Z1135,Z1135⟩,⟨Z2142,(R (R Z5518 u26 26) u90 90),Z2142,Z2142⟩,⟨Z2880,Z6580,Z2880,Z2880⟩⟩,⟨⟨(R u79 Z555 79),Z3862,(R Z7535 u88 88),(R u79 Z555 79)⟩,⟨(R u96 Z1438 96),Z5058,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2328,(R Z5777 u100 100),Z2328,Z2328⟩,⟨Z3068,(R Z6915 u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z728 15),Z4238,(R Z7695 u118 118),(R u15 Z728 15)⟩,⟨(R Z1763 u102 102),(R (R (R Z5225 u26 26) u90 90) u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u108 Z2492 108),Z6079,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u63 Z3238 63),Z7049,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3517,Z7221,(R u1 Z101 1)⟩,⟨Z1025,(R Z4568 u100 100),Z1025,Z1025⟩,⟨Z2019,Z5402,Z2019,Z2019⟩,⟨Z2691,(R Z6388 u88 88),Z2691,Z2691⟩⟩,⟨⟨(R u1 Z414 1),Z3699,(R Z7393 u118 118),(R u1 Z414 1)⟩,⟨(R (R Z1203 u8 8) u32 32),(R Z4956 u100 100),(R (R Z1203 u8 8) u32 32),(R (R Z1203 u8 8) u32 32)⟩,⟨Z2171,(R (R (R Z5549 u26 26) u90 90) u100 100),Z2171,Z2171⟩,⟨(R u49 Z2917 49),Z6628,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u108 Z607 108),Z3885,(R Z7561 u88 88),(R u108 Z607 108)⟩,⟨Z1490,Z5089,Z1490,Z1490⟩,⟨Z2352,Z5831,Z2352,Z2352⟩,⟨(R u108 Z3114 108),(R Z6951 u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),Z4304,(R Z7746 u118 118),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨(R Z1812 u100 100),Z5288,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2530 113),Z6132,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3264,(R Z7094 u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z179 68) 72),Z3560,Z7251,(R u72 (R u68 Z179 68) 72)⟩,⟨Z1078,Z4660,Z1078,Z1078⟩,⟨(R u38 Z2044 38),(R (R (R Z5421 u26 26) u90 90) u100 100),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u113 Z2745 113),Z6456,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z470,Z3759,(R Z7432 u118 118),Z470⟩,⟨Z1287,Z4983,Z1287,Z1287⟩,⟨(R Z2214 u44 44),(R (R Z5577 u26 26) u90 90),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2977,Z6672,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z660 79),Z4100,Z7601,(R u79 Z660 79)⟩,⟨Z1536,(R Z5154 u100 100),Z1536,Z1536⟩,⟨Z2375,Z5860,Z2375,Z2375⟩,⟨(R u127 Z3154 127),Z6993,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z887,(R (R Z4376 u26 26) u90 90),Z7769,Z887⟩,⟨(R u38 Z1879 38),Z5309,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u49 Z2546 49),Z6188,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7135 u118 118),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3437,(R Z7174 u88 88),(R u65 Z25 65)⟩,⟨Z966,(R (R Z4410 u26 26) u90 90),(R Z7806 u118 118),Z966⟩,⟨(R u38 Z1933 38),(R (R Z5335 u26 26) u90 90),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2623 113),Z6256,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u38 Z267 38),Z3641,(R Z7288 u118 118),(R u38 Z267 38)⟩,⟨Z1107,(R (R Z4907 u26 26) u90 90),Z1107,Z1107⟩,⟨Z2112,Z5500,Z2112,Z2112⟩,⟨(R u127 Z2849 127),Z6555,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z512,Z3830,(R (R Z7510 u88 88) u118 118),Z512⟩,⟨Z1403,Z5046,Z1403,Z1403⟩,⟨(R u108 (R Z2290 u100 100) 108),(R Z5761 u100 100),(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨(R u63 Z3025 63),Z6900,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z707,Z4190,Z7667,Z707⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5202,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6051,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3216,(R Z7025 u118 118),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3493,(R Z7203 u88 88),(R u68 (R u65 Z62 65) 68)⟩,⟨Z998,Z4458,Z7837,Z998⟩,⟨Z1978,(R Z5380 u100 100),Z1978,Z1978⟩,⟨Z2665,Z6336,Z2665,Z2665⟩⟩,⟨⟨(R u79 Z341 79),Z3675,Z7355,(R u79 Z341 79)⟩,⟨Z1167,Z4937,Z1167,Z1167⟩,⟨Z2146,(R (R Z5524 u26 26) u90 90),Z2146,Z2146⟩,⟨Z2884,(R Z6595 u118 118),Z2884,Z2884⟩⟩,⟨⟨Z565,Z3873,(R Z7540 u88 88),Z565⟩,⟨Z1452,Z5068,Z1452,Z1452⟩,⟨Z2338,(R Z5785 u100 100),Z2338,Z2338⟩,⟨(R Z3092 u44 44),Z6929,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4260 u26 26) u90 90),(R Z7710 u118 118),(R u15 Z732 15)⟩,⟨Z1772,(R (R Z5231 u26 26) u90 90),Z1772,Z1772⟩,⟨(R u49 Z2509 49),Z6091,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3247 63),Z7058,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3528,Z7231,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1052,(R Z4578 u100 100),Z1052,Z1052⟩,⟨Z2027,Z5407,Z2027,Z2027⟩,⟨(R Z2697 u100 100),(R (R Z6396 u88 88) u118 118),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u65 Z434 65),Z3706,(R Z7401 u88 88),(R u65 Z434 65)⟩,⟨(R (R Z1208 u8 8) u32 32),(R (R Z4967 u26 26) u90 90),(R (R Z1208 u8 8) u32 32),(R (R Z1208 u8 8) u32 32)⟩,⟨(R u108 Z2175 108),(R (R Z5562 u26 26) u90 90),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u113 Z2940 113),Z6640,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z620 15),Z4056,(R Z7565 u88 88),(R u15 Z620 15)⟩,⟨(R Z1497 u95 95),(R (R (R Z5105 u26 26) u90 90) u100 100),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u38 Z2357 38),Z5836,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3119,(R Z6956 u88 88),Z3119,Z3119⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4314 u26 26) u90 90),Z7751,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1817,Z5293,Z1817,Z1817⟩,⟨(R u113 Z2534 113),Z6143,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3269 63),Z7111,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3578,Z7256,(R u1 Z200 1)⟩,⟨Z1082,Z4678,Z1082,Z1082⟩,⟨(R u72 Z2065 72),(R (R Z5426 u26 26) u90 90),(R u72 Z2065 72),(R u72 Z2065 72)⟩,⟨Z2768,Z6472,Z2768,Z2768⟩⟩,⟨⟨(R Z483 u26 26),Z3763,Z7458,(R Z483 u26 26)⟩,⟨Z1364,(R Z4992 u100 100),Z1364,Z1364⟩,⟨(R u108 Z2223 108),(R (R Z5581 u26 26) u90 90),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z2990 u26 26),(R Z6696 u118 118),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z678,Z4116,Z7627,Z678⟩,⟨(R Z1551 u90 90),Z5169,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨Z2381,Z5867,Z2381,Z2381⟩,⟨(R u127 Z3165 127),(R Z6999 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z911 u90 90),(R (R (R Z4384 u26 26) u90 90) u100 100),Z7779,(R Z911 u90 90)⟩,⟨Z1911,(R (R Z5313 u26 26) u90 90),Z1911,Z1911⟩,⟨(R u49 Z2550 49),Z6200,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3320,Z7148,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3454,Z7181,(R u65 Z29 65)⟩,⟨Z971,(R (R Z4414 u26 26) u90 90),Z7814,Z971⟩,⟨(R u38 Z1937 38),(R (R Z5339 u26 26) u90 90),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2634 113),Z6268,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u72 Z284 72),Z3647,(R Z7292 u118 118),(R u72 Z284 72)⟩,⟨(R Z1123 u88 88),Z4919,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2125,Z5507,Z2125,Z2125⟩,⟨Z2859,(R Z6563 u118 118),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z519 15),Z3847,(R Z7523 u88 88),(R u15 Z519 15)⟩,⟨(R (R Z1420 u26 26) u32 32),Z5050,(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R u108 (R Z2294 u100 100) 108),(R Z5767 u100 100),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨(R u127 Z3049 127),Z6905,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z717,(R (R Z4198 u26 26) u90 90),Z7677,Z717⟩,⟨(R u38 Z1725 38),Z5207,(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6060,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3225 u118 118),(R Z7034 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3500,(R Z7207 u88 88),(R u65 Z66 65)⟩,⟨Z1005,Z4484,(R Z7842 u118 118),Z1005⟩,⟨Z2002,Z5392,Z2002,Z2002⟩,⟨Z2669,(R Z6363 u88 88),Z2669,Z2669⟩⟩,⟨⟨(R u72 (R u68 Z380 68) 72),Z3683,Z7361,(R u72 (R u68 Z380 68) 72)⟩,⟨(R (R Z1176 u88 88) u95 95),Z4944,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2156,(R (R Z5529 u26 26) u90 90),Z2156,Z2156⟩,⟨(R Z2906 u118 118),Z6604,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z3877,(R Z7546 u88 88),(R (R Z591 u4 4) u44 44)⟩,⟨Z1471,Z5073,Z1471,Z1471⟩,⟨Z2343,Z5819,Z2343,Z2343⟩,⟨Z3099,Z6939,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z737 15),(R Z4274 u100 100),(R Z7728 u118 118),(R u15 Z737 15)⟩,⟨Z1784,Z5246,Z1784,Z1784⟩,⟨(R u49 Z2515 49),Z6099,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3251 127),(R Z7068 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3545,Z7239,(R u65 Z126 65)⟩,⟨Z1064,Z4624,Z1064,Z1064⟩,⟨(R u38 Z2031 38),Z5411,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u49 Z2706 49),Z6423,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3721,(R Z7408 u88 88),(R u65 Z446 65)⟩,⟨(R Z1256 u26 26),(R (R Z4973 u26 26) u90 90),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2179,(R (R Z5568 u26 26) u90 90),Z2179,Z2179⟩,⟨(R u113 Z2952 113),Z6651,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4066 u26 26) u90 90),(R Z7586 u118 118),(R u79 Z645 79)⟩,⟨Z1509,(R (R Z5111 u26 26) u90 90),Z1509,Z1509⟩,⟨Z2361,Z5846,Z2361,Z2361⟩,⟨(R u63 Z3127 63),Z6972,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4324,Z7756,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1830,Z5297,Z1830,Z1830⟩,⟨(R u113 Z2538 113),Z6155,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3292 127),(R Z7116 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3586,Z7265,(R u65 Z221 65)⟩,⟨Z1087,Z4693,Z1087,Z1087⟩,⟨Z2083,(R (R Z5430 u26 26) u90 90),Z2083,Z2083⟩,⟨(R u38 Z2773 38),Z6500,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨Z489,Z3771,(R Z7472 u118 118),Z489⟩,⟨Z1370,(R Z5013 u100 100),Z1370,Z1370⟩,⟨Z2241,(R (R Z5585 u26 26) u90 90),Z2241,Z2241⟩,⟨Z3002,(R Z6704 u118 118),Z3002,Z3002⟩⟩,⟨⟨Z690,(R (R Z4133 u26 26) u90 90),Z7643,Z690⟩,⟨(R u96 Z1645 96),Z5183,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2390,Z5871,Z2390,Z2390⟩,⟨Z3195,Z7010,Z3195,Z3195⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z4393 u26 26) u90 90),Z7791,(R Z915 u90 90)⟩,⟨(R Z1919 u102 102),Z5319,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2571 113),Z6208,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3327,Z7155,Z3327,Z3327⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36954 ok36954)
