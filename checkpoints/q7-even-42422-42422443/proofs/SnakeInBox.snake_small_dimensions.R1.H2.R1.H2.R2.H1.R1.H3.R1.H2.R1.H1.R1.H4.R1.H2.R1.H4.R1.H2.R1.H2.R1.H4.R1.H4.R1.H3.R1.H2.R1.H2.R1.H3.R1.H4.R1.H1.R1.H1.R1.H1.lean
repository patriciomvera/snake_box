import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s28260 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375413) (lf 90117) (lf 90117)) (node (lf 2214797329) (lf 774698303697911824) (lf 2214797329) (lf 2214797329)) (node (lf 864795044787617948) (lf 1004392886789505044) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 139104396091621) (lf 134151425392676) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1006739467) (lf 3195235) (lf 1006739467) (lf 1006739467)) (node (lf 129204361732267) (lf 864791188308672536) (lf 129204361732267) (lf 129204361732267)) (node (lf 15772278987) (lf 12617244732) (lf 15772278987) (lf 15772278987)) (node (lf 68727597867061) (lf 134151828045866) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10035389081661512728588) (lf 1080953530431176720) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 133602945163411) (lf 7600923344060025405484) (lf 133602945163411) (lf 133602945163411)) (node (lf 66526426882073) (lf 1099000917913403462) (lf 66526426882073) (lf 66526426882073)) (node (lf 9298289549712696230074) (lf 9002857882564526833714) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3959644179) (lf 119857706909748) (lf 3959644179) (lf 3959644179)) (node (lf 66524816023605) (lf 8043744292016778559552) (lf 66524816023605) (lf 66524816023605)) (node (lf 6778560549) (lf 9395798028) (lf 6778560549) (lf 6778560549)) (lf 17249018049))) (node (node (node (lf 1335435) (lf 3375425) (lf 1335435) (lf 1335435)) (node (lf 1368227) (lf 9297861653864642740240) (lf 1368227) (lf 1368227)) (node (lf 11806492703664705601592) (lf 1062930883168428052) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7449731119) (lf 8707709969688055742500) (lf 7449731119) (lf 7449731119))) (node (node (lf 1155085) (lf 3506545) (lf 1155085) (lf 1155085)) (node (lf 59926403964941) (lf 131956428636184) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535523139655) (lf 778332) (lf 44535523139655) (lf 44535523139655)) (node (lf 8121147495) (lf 115461069619256) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659219) (lf 878296495806578716) (lf 10134659219) (lf 10134659219)) (node (lf 64324987412501) (lf 1008926174976098350) (lf 64324987412501) (lf 64324987412501)) (node (lf 9224371956382669815962) (lf 630578719186059272) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719085) (lf 111056580591684) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 33537050976269) (lf 1080963977066709046) (lf 33537050976269) (lf 33537050976269)) (node (lf 32439015923739) (lf 9150548944137946316878) (lf 32439015923739) (lf 32439015923739)) (node (lf 15638257863) (lf 8560027921910960783380) (lf 15638257863) (lf 15638257863)) (lf 3358987))) (node (node (node (lf 9463472261) (lf 3260743) (lf 9463472261) (lf 9463472261)) (node (lf 6912663591) (lf 7896071233846752313360) (lf 6912663591) (lf 6912663591)) (node (lf 1663171) (lf 122606553104420) (lf 1663171) (lf 1663171)) (node (lf 13577312605488510992464) (lf 97867675353126) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 86321394720901) (lf 3391869) (lf 86321394720901) (lf 86321394720901)) (node (lf 846771849111306380) (lf 927827290380206108) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12470404365078690807826) (lf 105015306387506) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 66528306077753) (lf 13556596804) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10182836931263069331474) (lf 94568939159596) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 31339772796967) (lf 963883575726948404) (lf 31339772796967) (lf 31339772796967)) (node (lf 140752589668512) (lf 6789167505832317108232) (lf 140752589668512) (lf 140752589668512)) (lf 974959)) (node (node (lf 720662262378037388) (lf 123158188548160) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 9224227823600260169882) (lf 1135039062526099568) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16712016101) (lf 8560090972305744085012) (lf 16712016101) (lf 16712016101)) (lf 3424537))) (node (node (node (lf 13355786375) (lf 3342675) (lf 13355786375) (lf 13355786375)) (node (lf 7046897701) (lf 819749693805658136) (lf 7046897701) (lf 7046897701)) (node (lf 14430036103) (lf 12819185706) (lf 14430036103) (lf 14430036103)) (node (lf 7986896947) (lf 8707691956389057855526) (lf 7986896947) (lf 7986896947))) (node (node (lf 9731956871) (lf 15033720899) (lf 9731956871) (lf 9731956871)) (node (lf 131403384938639) (lf 1008919576698273820) (lf 131403384938639) (lf 131403384938639)) (node (lf 1998996) (lf 1062952873400983612) (lf 1998996) (lf 1998996)) (node (lf 1121531563521933496) (lf 15570108496) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 963870385950048390) (lf 819750800632234030) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653869361651925142) (lf 1135039055815114804) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990891) (lf 8560117987306438590472) (lf 1990891) (lf 1990891)) (lf 1958079)) (node (node (lf 1319063) (lf 123159664943190) (lf 1319063) (lf 1319063)) (node (lf 68723839311917) (lf 1062924286098661384) (lf 68723839311917) (lf 68723839311917)) (node (lf 15772246187) (lf 8707610890496253411364) (lf 15772246187) (lf 15772246187)) (lf 3162407)))) (node (node (node (node (lf 155659) (lf 3408183) (lf 155659) (lf 155659)) (node (lf 12953329821) (lf 864770297587499024) (lf 12953329821) (lf 12953329821)) (node (lf 1135011022429847708) (lf 9932890132) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 139104396091565) (lf 801730899799851044) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 2885804043) (lf 3342691) (lf 2885804043) (lf 2885804043)) (node (lf 129205167055019) (lf 927847081589604376) (lf 129205167055019) (lf 129205167055019)) (node (lf 15772246155) (lf 1826884) (lf 15772246155) (lf 15772246155)) (node (lf 13724936101522781798452) (lf 103366038880306) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 720655664502898824) (lf 94568939094040) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1089971177395601554) (lf 1008919577772015660) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 189124053770264) (lf 122609640079442) (lf 189124053770264) (lf 189124053770264)) (node (lf 70926889492573) (lf 9003056040948131495986) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10537361555) (lf 131952334995508) (lf 10537361555) (lf 10537361555)) (node (lf 4362543129) (lf 1008926176184057920) (lf 4362543129) (lf 4362543129)) (node (lf 16443613413) (lf 127552744914956) (lf 16443613413) (lf 16443613413)) (lf 3162371))) (node (node (node (lf 7158066364012550996100) (lf 3506497) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3557138469) (lf 8855220860888101011472) (lf 3557138469) (lf 3557138469)) (node (lf 106115557171361) (lf 1004396186398179364) (lf 106115557171361) (lf 106115557171361)) (node (lf 16175194319) (lf 1044925280483311652) (lf 16175194319) (lf 16175194319))) (node (node (lf 24740957921293) (lf 3277173) (lf 24740957921293) (lf 24740957921293)) (node (lf 59927477723149) (lf 774704901304713244) (lf 59927477723149) (lf 59927477723149)) (node (lf 131405532717255) (lf 15570108511) (lf 131405532717255) (lf 131405532717255)) (node (lf 113038991888536552793096246) (lf 129754720993336) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 12013723795) (lf 819744752848519196) (lf 12013723795) (lf 12013723795)) (node (lf 31339638464533) (lf 864791188308672564) (lf 31339638464533) (lf 31339638464533)) (node (lf 1567320846287716380) (lf 6789140484234552836104) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 1153060609606975724) (lf 1099008059235991620) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 85835946946058649289785356) (lf 927843788759089210) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 94905178124558541550600218) (lf 9150566958536455831630) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16577781959) (lf 97866467393556) (lf 16577781959) (lf 16577781959)) (lf 3408145))) (node (node (node (lf 11074117765) (lf 3293515) (lf 11074117765) (lf 11074117765)) (node (lf 819750800901554310) (lf 9150449830861283524624) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1459221259480481796) (lf 1099000915631702052) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 132507192107241) (lf 11140726822) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10537279629) (lf 3359103) (lf 10537279629) (lf 10537279629)) (node (lf 8707709974640019669132) (lf 1116978477548339228) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16309215443) (lf 122607492595762) (lf 16309215443) (lf 16309215443)) (node (lf 113643749955258445950812216) (lf 15838576708) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10537312403) (lf 864785697394393132) (lf 10537312403) (lf 10537312403)) (node (lf 93696104730989123407855654) (lf 1135020364117164084) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 942183) (lf 9127362568) (lf 942183) (lf 942183)) (lf 2105595)) (node (node (lf 846764701413179532) (lf 1080969471201927232) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 35738222026781) (lf 738665112055087112) (lf 35738222026781) (lf 35738222026781)) (node (lf 7449976939) (lf 9002839851673342902292) (lf 7449976939) (lf 7449976939)) (lf 3391773))) (node (node (node (lf 13355901063) (lf 3211609) (lf 13355901063) (lf 13355901063)) (node (lf 1333122668064718856) (lf 1135001672419213336) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 1622152) (lf 1004418177033715754) (lf 1622152) (lf 1622152)) (node (lf 16846332147) (lf 8707709970787567370278) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892706443) (lf 774708755769425936) (lf 13892706443) (lf 13892706443)) (node (lf 1071961176664227982) (lf 783720896652492844) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48934106587159) (lf 122609640030276) (lf 48934106587159) (lf 48934106587159)) (node (lf 8389615707) (lf 129756465823826) (lf 8389615707) (lf 8389615707))) (node (node (lf 31337759285257) (lf 981880387217866798) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953558581) (lf 1008919578443104310) (lf 35737953558581) (lf 35737953558581)) (node (lf 1990819) (lf 8560136001704948105224) (lf 1990819) (lf 1990819)) (lf 8658067577)) (node (node (lf 1269911) (lf 123159933378650) (lf 1269911) (lf 1269911)) (node (lf 68723570810909) (lf 860280996711710732) (lf 68723570810909) (lf 68723570810909)) (node (lf 68727060930605) (lf 97867541135396) (lf 68727060930605) (lf 68727060930605)) (lf 3244331)))) (node (node (node (node (lf 1204357) (lf 3522871) (lf 1204357) (lf 1204357)) (node (lf 15101075617) (lf 1080943082922508304) (lf 15101075617) (lf 15101075617)) (node (lf 516151) (lf 860288693830090772) (lf 516151) (lf 516151)) (node (lf 16980484269) (lf 828752495953510436) (lf 16980484269) (lf 16980484269))) (node (node (lf 9597722763) (lf 3309933) (lf 9597722763) (lf 9597722763)) (node (lf 8633913990596238000266) (lf 1135012667535654936) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15906463885) (lf 1564752) (lf 15906463885) (lf 15906463885)) (node (lf 16980549875) (lf 127555295051826) (lf 16980549875) (lf 16980549875))) (node (node (lf 87970662154376) (lf 100066497314840) (lf 87970662154376) (lf 87970662154376)) (node (lf 31339638579237) (lf 1117015864433901612) (lf 31339638579237) (lf 31339638579237)) (node (lf 104576584825608357357961242) (lf 129757338239064) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68726792364093) (lf 9002857885863061717048) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12550627475) (lf 138549404860468) (lf 12550627475) (lf 12550627475)) (node (lf 136902151184567) (lf 1117015865776078912) (lf 136902151184567) (lf 136902151184567)) (node (lf 7449944167) (lf 846753701934104588) (lf 7449944167) (lf 7449944167)) (lf 3252619))) (node (node (node (lf 2483101701) (lf 3195205) (lf 2483101701) (lf 2483101701)) (node (lf 94569074278532) (lf 123154966413328) (lf 94569074278532) (lf 94569074278532)) (node (lf 9445602264933595545760) (lf 1004400584444756004) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040911055) (lf 945846087607533604) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887652997286160605194) (lf 3375481) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 130303739125925) (lf 7895981168451274506268) (lf 130303739125925) (lf 130303739125925)) (node (lf 1071978770998050958) (lf 15838576735) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16712130743) (lf 111063291478076) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161436819) (lf 878307490923020316) (lf 14161436819) (lf 14161436819)) (node (lf 64325524299813) (lf 1116994970222805044) (lf 64325524299813) (lf 64325524299813)) (node (lf 778319) (lf 8707601867903835865096) (lf 778319) (lf 778319)) (lf 1139548161054703804)) (node (node (lf 86322065875085) (lf 1080966176089964602) (lf 86322065875085) (lf 86322065875085)) (node (lf 103916399583387) (lf 1135030265225117774) (lf 103916399583387) (lf 103916399583387)) (node (lf 1908841) (lf 9932767252) (lf 1908841) (lf 1908841)) (lf 3522833))) (node (node (node (lf 1543577607) (lf 3490127) (lf 1543577607) (lf 1543577607)) (node (lf 8486322024707295297670) (lf 1080987065535823888) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736550504854511682) (lf 1004406082137194534) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 140753663541484) (lf 127554489745446) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11611119757) (lf 3473791) (lf 11611119757) (lf 11611119757)) (node (lf 61026049810471) (lf 9297996768450533867548) (lf 61026049810471) (lf 61026049810471)) (node (lf 120410953375891) (lf 1062947375842844722) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905775456441) (lf 129755660517446) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3691192343) (lf 123156846370860) (lf 3691192343) (lf 3691192343)) (node (lf 101717107957911) (lf 1135024762163740724) (lf 101717107957911) (lf 101717107957911)) (node (lf 1925349) (lf 115457848393736) (lf 1925349) (lf 1925349)) (lf 2105535)) (node (node (lf 221207) (lf 981897979403911246) (lf 221207) (lf 221207)) (node (lf 68723570860085) (lf 12818907144) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040960235) (lf 81370035191828) (lf 16040960235) (lf 16040960235)) (lf 3408159))) (node (node (node (lf 1140924423) (lf 3440987) (lf 1140924423) (lf 1140924423)) (node (lf 25841543503883) (lf 100059182432280) (lf 25841543503883) (lf 25841543503883)) (node (lf 1663051) (lf 1062942977796333610) (lf 1663051) (lf 1663051)) (node (lf 16577880243) (lf 103365502009386) (lf 16577880243) (lf 16577880243))) (node (node (lf 7600842263877932630150) (lf 837759150552727568) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 32439150206995) (lf 864785690750517292) (lf 32439150206995) (lf 32439150206995)) (node (lf 103367511432038939215052822) (lf 134153237332036) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980599019) (lf 15838576732) (lf 16980599019) (lf 16980599019))) (node (node (lf 48932092846089) (lf 1080971124630487086) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362543159) (lf 9298023806540972556346) (lf 4362543159) (lf 4362543159)) (node (lf 7852597349) (lf 90169349013516) (lf 7852597349) (lf 7852597349)) (lf 8658034753)) (node (node (lf 1826967) (lf 131956429316208) (lf 1826967) (lf 1826967)) (node (lf 139101174472891) (lf 1004400582834143244) (lf 139101174472891) (lf 139101174472891)) (node (lf 13429788193594314407980) (lf 108862657576996) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3359023)))) (node (node (node (node (lf 1204359) (lf 3473723) (lf 1204359) (lf 1204359)) (node (lf 319523) (lf 702640710196887568) (lf 319523) (lf 319523)) (node (lf 1564855) (lf 122605479329812) (lf 1564855) (lf 1564855)) (node (lf 7584211047) (lf 8707691955289546227748) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476787339) (lf 3375473) (lf 11476787339) (lf 11476787339)) (node (lf 24741897609229) (lf 1117005965339246616) (lf 24741897609229) (lf 24741897609229)) (node (lf 15839346828) (lf 14966997074) (lf 15839346828) (lf 15839346828)) (node (lf 16980549861) (lf 12348588088) (lf 16980549861) (lf 16980549861))) (node (node (lf 3422724115) (lf 131952334995480) (lf 3422724115) (lf 3422724115)) (node (lf 33538661834773) (lf 1008906383766503470) (lf 33538661834773) (lf 33538661834773)) (node (lf 1126021967331868874) (lf 1099008066416705644) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 114852675792889672121417788) (lf 909830484996472892) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698373275) (lf 927841589735833654) (lf 14698373275) (lf 14698373275)) (node (lf 136352328261814) (lf 9298276011418640646208) (lf 136352328261814) (lf 136352328261814)) (node (lf 7986798631) (lf 9003074034455920082956) (lf 7986798631) (lf 7986798631)) (lf 3326211))) (node (node (node (lf 4630618117) (lf 3342661) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 7084369458605781860368) (lf 1368103) (lf 1368103)) (node (lf 581699) (lf 1004413778584485924) (lf 581699) (lf 581699)) (node (lf 1974385) (lf 8707908128071660404772) (lf 1974385) (lf 1974385))) (node (node (lf 95117487743115) (lf 3539321) (lf 95117487743115) (lf 95117487743115)) (node (lf 103915460010125) (lf 9297933718055750565916) (lf 103915460010125) (lf 103915460010125)) (node (lf 184723389923344) (lf 16376389748) (lf 184723389923344) (lf 184723389923344)) (node (lf 16577781943) (lf 127555966140476) (lf 16577781943) (lf 16577781943))) (node (node (lf 29139004497941) (lf 123158389817372) (lf 29139004497941) (lf 29139004497941)) (node (lf 93091568025198314593337380) (lf 123158187737140) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1827023) (lf 8560036922513145774088) (lf 1827023) (lf 1827023)) (lf 1056879)) (node (node (lf 103914654638229) (lf 927847087293972544) (lf 103914654638229) (lf 103914654638229)) (node (lf 7010609527555859234970) (lf 9298140915524447191126) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16175145191) (lf 129752305074196) (lf 16175145191) (lf 16175145191)) (lf 3293461))) (node (node (node (lf 79187223900077411688054791) (lf 3244369) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 3825524745) (lf 85765396856856) (lf 3825524745) (lf 3825524745)) (node (lf 14430101703) (lf 122606687289382) (lf 14430101703) (lf 14430101703)) (node (lf 7986913395) (lf 9002812839971183280166) (lf 7986913395) (lf 7986913395))) (node (node (lf 5301723147) (lf 10939293748) (lf 5301723147) (lf 5301723147)) (node (lf 11142328850567594819598) (lf 9150449837458353291292) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1999058) (lf 1004411581171810364) (lf 1999058) (lf 1999058)) (node (lf 141303956185273) (lf 134153975529546) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14429642899) (lf 1116987276527599660) (lf 14429642899) (lf 14429642899)) (node (lf 135802102669463) (lf 131956428636212) (lf 135802102669463) (lf 135802102669463)) (node (lf 1925351) (lf 129751499767816) (lf 1925351) (lf 1925351)) (lf 2023663)) (node (node (lf 516111) (lf 1117005968225271886) (lf 516111) (lf 516111)) (node (lf 35738221977645) (lf 122604673859592) (lf 35738221977645) (lf 35738221977645)) (node (lf 16040943819) (lf 6789149506826970382372) (lf 16040943819) (lf 16040943819)) (lf 3227941))) (node (node (node (lf 9731907719) (lf 3277149) (lf 9731907719) (lf 9731907719)) (node (lf 90068884478223274941366282) (lf 15032811544) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12175256455500754599946) (lf 14966734898) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 9224480056519836713138) (lf 11409227818) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 18143082815497) (lf 927831143100301328) (lf 18143082815497) (lf 18143082815497)) (node (lf 92487031319405306755432466) (lf 1008906383632285740) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 999917328870719638) (lf 122608834805830) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846315707) (lf 134156257230956) (lf 16846315707) (lf 16846315707))) (node (node (lf 1269787) (lf 107214866432052) (lf 1269787) (lf 1269787)) (node (lf 8120639543) (lf 8043708263219759530048) (lf 8120639543) (lf 8120639543)) (node (lf 7315693637) (lf 93467883945996) (lf 7315693637) (lf 7315693637)) (lf 17249050849)) (node (node (lf 1318945) (lf 138553499082876) (lf 1318945) (lf 1318945)) (node (lf 106115557073053) (lf 122604942491660) (lf 106115557073053) (lf 106115557073053)) (node (lf 16175177963) (lf 11006574628) (lf 16175177963) (lf 16175177963)) (lf 3522863))))) (node (node (node (node (node (lf 155653) (lf 3391797) (lf 155653) (lf 155653)) (node (lf 4362346521) (lf 783705503086870544) (lf 4362346521) (lf 4362346521)) (node (lf 1135012671898730668) (lf 1004393986301149204) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 16175177957) (lf 6789203550022498926628) (lf 16175177957) (lf 16175177957))) (node (node (lf 1812045835) (lf 3228003) (lf 1812045835) (lf 1812045835)) (node (lf 102815948431499) (lf 123157516566552) (lf 102815948431499) (lf 102815948431499)) (node (lf 13893197963) (lf 14966816828) (lf 13893197963) (lf 13893197963)) (node (lf 66528306044981) (lf 6936804527508742930474) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 10035389081661512728584) (lf 1116982327450206224) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 133603213598867) (lf 1008911881190506540) (lf 133603213598867) (lf 133603213598867)) (node (lf 189124053770326) (lf 122609103208522) (lf 189124053770326) (lf 189124053770326)) (node (lf 2072701) (lf 909824987169898546) (lf 2072701) (lf 2072701))) (node (node (lf 3959644171) (lf 15033720884) (lf 3959644171) (lf 3959644171)) (node (lf 3825639449) (lf 1008923977160769600) (lf 3825639449) (lf 3825639449)) (node (lf 15906709733) (lf 9395896332) (lf 15906709733) (lf 15906709733)) (lf 17248952545))) (node (node (node (lf 1597579) (lf 3408193) (lf 1597579) (lf 1597579)) (node (lf 1400995) (lf 1008900884195016720) (lf 1400995) (lf 1400995)) (node (lf 96718788228421268288241696) (lf 1062972117538930708) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 110620845065368920025317422) (lf 9002857874867945439268) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 15944059559947) (lf 3539313) (lf 15944059559947) (lf 15944059559947)) (node (lf 33538124849165) (lf 136354475212824) (lf 33538124849165) (lf 33538124849165)) (node (lf 100949364644900102929465358) (lf 1826908) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8121147479) (lf 12348751928) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 783715955829489692) (lf 10403094675) (lf 10403094675)) (node (lf 33538930286629) (lf 1080987067549089838) (lf 33538930286629) (lf 33538930286629)) (node (lf 68725718605853) (lf 81372987424776) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224719037) (lf 115454627168324) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 51129237020685) (lf 1080971125167358006) (lf 51129237020685) (lf 51129237020685)) (node (lf 67623924949035) (lf 9298122896727891165262) (lf 67623924949035) (lf 67623924949035)) (node (lf 15638257831) (lf 9002749779680795328532) (lf 15638257831) (lf 15638257831)) (lf 3244301))) (node (node (node (lf 10000343173) (lf 3162443) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 8043645186436697161744) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1728707) (lf 1044925280483532836) (lf 1728707) (lf 1728707)) (node (lf 13577380161132323242064) (lf 101166210285606) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 95117487743109) (lf 3416479) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062952877763674276) (lf 963856087936040988) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12470512451469747699730) (lf 122607492431922) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 66528305946681) (lf 655428) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10182836929063844724740) (lf 107213926858796) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 30239992635415) (lf 981897974504865844) (lf 30239992635415) (lf 30239992635415)) (node (lf 876645) (lf 97865662087176) (lf 876645) (lf 876645)) (lf 974943)) (node (node (lf 846764701413228692) (lf 123158187761728) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1548349) (lf 105015709261880) (lf 1548349) (lf 1548349)) (node (lf 16712081641) (lf 9002812830075578630164) (lf 16712081641) (lf 16712081641)) (lf 3490073))) (node (node (node (lf 11208351879) (lf 3359063) (lf 11208351879) (lf 11208351879)) (node (lf 7046733833) (lf 864785690750451736) (lf 7046733833) (lf 7046733833)) (node (lf 8486466157489704943750) (lf 14966669354) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7718199347) (lf 846767993974652966) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745239183) (lf 131952334995523) (lf 11745239183) (lf 11745239183)) (node (lf 855780147877691534) (lf 8043744272225569259548) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1761367) (lf 1062972120223285308) (lf 1761367) (lf 1761367)) (node (lf 1153058410315186360) (lf 15838576720) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 13745439023113) (lf 837765199141748782) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651826838) (lf 1135043453861691444) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925315) (lf 8707691939896383438856) (lf 1925315) (lf 1925315)) (lf 1827007)) (node (node (lf 1319055) (lf 123159665205334) (lf 1319055) (lf 1319055)) (node (lf 68723839311901) (lf 1062972116733624328) (lf 68723839311901) (lf 68723839311901)) (node (lf 1941613) (lf 9002758795676143108132) (lf 1941613) (lf 1941613)) (lf 3424553)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15100813469) (lf 963849490866044944) (lf 15100813469) (lf 15100813469)) (node (lf 1135012671898615964) (lf 14966489108) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 16175177901) (lf 8560090981101837107236) (lf 16175177901) (lf 16175177901))) (node (node (lf 5033385995) (lf 3211625) (lf 5033385995) (lf 5033385995)) (node (lf 6862972516324592599178) (lf 123158187737112) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 129207314800843) (lf 14966898758) (lf 129207314800843) (lf 129207314800843)) (node (lf 13724936103172250566708) (lf 11945934898) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 79724123619464) (lf 107213926793240) (lf 79724123619464) (lf 79724123619464)) (node (lf 1089973376418857106) (lf 1008923975818592300) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1794139) (lf 122609640112210) (lf 1794139) (lf 1794139)) (node (lf 68727329366109) (lf 846777889579302968) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537361547) (lf 131954482479156) (lf 10537361547) (lf 10537361547)) (node (lf 8120705081) (lf 8855419045659984740416) (lf 8120705081) (lf 8120705081)) (node (lf 15906676901) (lf 129751768203276) (lf 15906676901) (lf 15906676901)) (lf 3187075))) (node (node (node (lf 1089541) (lf 3522881) (lf 1089541) (lf 1089541)) (node (lf 6778363941) (lf 864770297587728400) (lf 6778363941) (lf 6778363941)) (node (lf 141300197728441) (lf 12819136548) (lf 141300197728441) (lf 141300197728441)) (node (lf 16175194287) (lf 1062939679261229092) (lf 16175194287) (lf 16175194287))) (node (node (lf 80999653353768227677749252) (lf 3309941) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068532865973856010252) (lf 6862963500321660567580) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 113813078204559) (lf 15571083368) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712130803) (lf 134152767569976) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161207443) (lf 837759151358033948) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864357) (lf 123157516566580) (lf 64325255864357) (lf 64325255864357)) (node (lf 1826911) (lf 6936714436824497684488) (lf 1826911) (lf 1826911)) (lf 9445872513900345131196)) (node (node (lf 85837127537679366701088780) (lf 981886984287633466) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 103916399648939) (lf 9298140911126400680014) (lf 103916399648939) (lf 103916399648939)) (node (lf 16577781927) (lf 101165002326036) (lf 16577781927) (lf 16577781927)) (lf 3440913))) (node (node (node (lf 11074183301) (lf 3359055) (lf 11074183301) (lf 11074183301)) (node (lf 1035927981531652258) (lf 9298023783451228373008) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1459221259480481796) (lf 12819152934) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 141303419347177) (lf 115459861659686) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11611021453) (lf 3383707) (lf 11611021453) (lf 11611021453)) (node (lf 1062952877763625100) (lf 1134992876326256668) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14430134419) (lf 1044940128856637490) (lf 14430134419) (lf 14430134419)) (node (lf 113643749955258445145505848) (lf 16375513156) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10537312389) (lf 927836092177694764) (lf 10537312389) (lf 10537312389)) (node (lf 93696104730989123407855638) (lf 981902372551442484) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942187) (lf 108860778528776) (lf 942187) (lf 942187)) (lf 2105591)) (node (node (lf 270363) (lf 1116998271643877440) (lf 270363) (lf 270363)) (node (lf 68723839311931) (lf 1004392885984198664) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315742795) (lf 9002857866071852417044) (lf 7315742795) (lf 7315742795)) (lf 3490077))) (node (node (node (lf 13356032135) (lf 3277145) (lf 13356032135) (lf 13356032135)) (node (lf 1333122668064702472) (lf 123156979630104) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 15570878600) (lf 122606955724842) (lf 15570878600) (lf 15570878600)) (node (lf 16443662547) (lf 9003056034351061729318) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745222791) (lf 783715955024183312) (lf 11745222791) (lf 11745222791)) (node (lf 8781505959233624260750) (lf 1008901985585709100) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426781003799) (lf 14965997636) (lf 65426781003799) (lf 65426781003799)) (node (lf 8389615675) (lf 15570108504) (lf 8389615675) (lf 8389615675))) (node (node (lf 48929945329673) (lf 123156980588590) (lf 48929945329673) (lf 48929945329673)) (node (lf 3825655861) (lf 9150512902146787754038) (lf 3825655861) (lf 3825655861)) (node (lf 8929278100447367282850) (lf 74772965261320) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 8658067569)) (node (node (lf 1269903) (lf 123159933640794) (lf 1269903) (lf 1269903)) (node (lf 68723570745373) (lf 12818939916) (lf 68723570745373) (lf 68723570745373)) (node (lf 13429788193594314408036) (lf 101166076067876) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3309867)))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 1335429) (lf 1335429)) (node (lf 1008911880453062800) (lf 1116971880478343184) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 516143) (lf 860290892853379092) (lf 516143) (lf 516143)) (node (lf 9298240007368016167084) (lf 828752497295687716) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10403029131) (lf 3342701) (lf 10403029131) (lf 10403029131)) (node (lf 8633913991695749628042) (lf 963883575726948376) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1933514) (lf 778320) (lf 1933514) (lf 1933514)) (node (lf 139104933028069) (lf 129754318340146) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1204243) (lf 105564055535640) (lf 1204243) (lf 1204243)) (node (lf 31339638579221) (lf 1135030262943416364) (lf 31339638579221) (lf 31339638579221)) (node (lf 104576584825608357357895706) (lf 129757338239068) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658419804) (lf 101160975892536) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698111123) (lf 138551552344116) (lf 14698111123) (lf 14698111123)) (node (lf 12886417590) (lf 1135030264285593664) (lf 12886417590) (lf 12886417590)) (node (lf 7047274567) (lf 8707709956493916209164) (lf 7047274567) (lf 7047274567)) (lf 3285391))) (node (node (node (lf 4630585349) (lf 3227973) (lf 4630585349) (lf 4630585349)) (node (lf 125355869642914) (lf 1080943082922737680) (lf 125355869642914) (lf 125355869642914)) (node (lf 1153027620231151776) (lf 860288694903832612) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040911023) (lf 90166128214052) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887652997285959254020) (lf 3424633) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 103915460059277) (lf 1008900885000323100) (lf 103915460059277) (lf 103915460059277)) (node (lf 1071978770998018190) (lf 15839518828) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577880279) (lf 12617121852) (lf 16577880279) (lf 16577880279))) (node (node (lf 1220629) (lf 927831143905607708) (lf 1220629) (lf 1220629)) (node (lf 64325524299797) (lf 1135009369000722484) (lf 64325524299797) (lf 64325524299797)) (node (lf 1843423) (lf 91268592222216) (lf 1843423) (lf 1843423)) (lf 1153060609204256956)) (node (node (lf 103914386186389) (lf 1116994973108994106) (lf 103914386186389) (lf 103914386186389)) (node (lf 138001394393259) (lf 1008926177660452950) (lf 138001394393259) (lf 138001394393259)) (node (lf 8121098345) (lf 9932832788) (lf 8121098345) (lf 8121098345)) (lf 3178773))) (node (node (node (lf 2617319431) (lf 3539279) (lf 2617319431) (lf 2617319431)) (node (lf 3825524773) (lf 1117015862554853392) (lf 3825524773) (lf 3825524773)) (node (lf 12027664488512300269574) (lf 122606687125542) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 140753663541480) (lf 129753513033766) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 6346382602072256233604) (lf 3506559) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 61026049777679) (lf 7600923335263932383260) (lf 61026049777679) (lf 61026049777679)) (node (lf 133605361344659) (lf 1098983324385181746) (lf 133605361344659) (lf 133605361344659)) (node (lf 141303956283625) (lf 134153707094086) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5838675991) (lf 123156845584428) (lf 5838675991) (lf 5838675991)) (node (lf 135802102669491) (lf 123159932780596) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990885) (lf 9127526408) (lf 1990885) (lf 1990885)) (lf 2056439)) (node (node (lf 221199) (lf 123159128072270) (lf 221199) (lf 221199)) (node (lf 33539064438813) (lf 9127583752) (lf 33539064438813) (lf 33539064438813)) (node (lf 16846266603) (lf 9003056024455457079316) (lf 16846266603) (lf 16846266603)) (lf 3473695))) (node (node (node (lf 1677795335) (lf 3473755) (lf 1677795335) (lf 1677795335)) (node (lf 58827026571307) (lf 105557411659800) (lf 58827026571307) (lf 58827026571307)) (node (lf 58829979639883) (lf 1062972119015325738) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846315731) (lf 11409063978) (lf 16846315731) (lf 16846315731))) (node (node (lf 1187857) (lf 864770297587589136) (lf 1187857) (lf 1187857)) (node (lf 63225878454323) (lf 123156845461548) (lf 63225878454323) (lf 63225878454323)) (node (lf 103367511432038389123694614) (lf 134155384815684) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980599003) (lf 16375513180) (lf 16980599003) (lf 16980599003))) (node (node (lf 84626873552489231146975240) (lf 1135002774548742190) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 35737953558553) (lf 1008919578711539770) (lf 35737953558553) (lf 35737953558553)) (node (lf 7047258181) (lf 738667309266403340) (lf 7047258181) (lf 7047258181)) (lf 8657969217)) (node (node (lf 1564815) (lf 136354475565176) (lf 1564815) (lf 1564815)) (node (lf 103916399599773) (lf 860290892316508172) (lf 103916399599773) (lf 103916399599773)) (node (lf 13429788191944845590572) (lf 111061680865316) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3408175)))) (node (node (node (node (lf 1335431) (lf 3506491) (lf 1335431) (lf 1335431)) (node (lf 352291) (lf 7084252365015470014480) (lf 352291) (lf 352291)) (node (lf 1564847) (lf 1044940126843371540) (lf 1564847) (lf 1564847)) (node (lf 7584211023) (lf 9002839860469435924516) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476885643) (lf 3408241) (lf 11476885643) (lf 11476885643)) (node (lf 59926403964965) (lf 981902372551442456) (lf 59926403964965) (lf 59926403964965)) (node (lf 15839346828) (lf 1564760) (lf 15839346828) (lf 15839346828)) (node (lf 1135043461982863588) (lf 108863999754296) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5570207763) (lf 131954482479128) (lf 5570207763) (lf 5570207763)) (node (lf 64325524299827) (lf 1008908582789791790) (lf 64325524299827) (lf 64325524299827)) (node (lf 999919527894007962) (lf 6051162634893771505672) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 139105067245805) (lf 945859281747066940) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1286173) (lf 981884785264377910) (lf 1286173) (lf 1286173)) (node (lf 16644571321) (lf 8043744299713359953998) (lf 16644571321) (lf 16644571321)) (node (lf 6912794663) (lf 90169885884436) (lf 6912794663) (lf 6912794663)) (lf 3457287))) (node (node (node (lf 2483200005) (lf 3162439) (lf 2483200005) (lf 2483200005)) (node (lf 3691372583) (lf 1008906381753237520) (lf 3691372583) (lf 3691372583)) (node (lf 614467) (lf 122606553006116) (lf 614467) (lf 614467)) (node (lf 62129856946281) (lf 9003056033251550101540) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731940491) (lf 3187075) (lf 9731940491) (lf 9731940491)) (node (lf 130304812884133) (lf 1008901984511967260) (lf 130304812884133) (lf 130304812884133)) (node (lf 1513271052884099088) (lf 860288695843356722) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16577650871) (lf 129754989428796) (lf 16577650871) (lf 16577650871))) (node (node (lf 29138736029701) (lf 1080953531236483100) (lf 29138736029701) (lf 29138736029701)) (node (lf 93091568025198314593337364) (lf 1080969471201902644) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 17181712606) (lf 8707610875103090622472) (lf 17181712606) (lf 17181712606)) (lf 1056863)) (node (node (lf 103914654638221) (lf 927847081589628992) (lf 103914654638221) (lf 103914654638221)) (node (lf 9224227824150620029098) (lf 1080987070233444438) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16712016103) (lf 134150351650836) (lf 16712016103) (lf 16712016103)) (lf 3326229))) (node (node (node (lf 9597689991) (lf 3162451) (lf 9597689991) (lf 9597689991)) (node (lf 7046897703) (lf 864776894657298456) (lf 7046897703) (lf 7046897703)) (node (lf 15503843527) (lf 122606687322150) (lf 15503843527) (lf 15503843527)) (node (lf 7852679251) (lf 6936804525309719674918) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301723143) (lf 102265520676922) (lf 5301723143) (lf 5301723143)) (node (lf 96218744414351) (lf 9298023790048298139676) (lf 96218744414351) (lf 96218744414351)) (node (lf 1720468) (lf 122608163684412) (lf 1720468) (lf 1720468)) (node (lf 1153058410315284712) (lf 14093533264) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12282159239) (lf 1116999921515298860) (lf 12282159239) (lf 12282159239)) (node (lf 100617327796375) (lf 136354475212852) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990887) (lf 134149546344456) (lf 1990887) (lf 1990887)) (lf 2023647)) (node (node (lf 778255) (lf 1135020366734786638) (lf 778255) (lf 778255)) (node (lf 35738221977629) (lf 1004411577682149384) (lf 35738221977629) (lf 35738221977629)) (node (lf 16040943787) (lf 6936723459416915230756) (lf 16040943787) (lf 16040943787)) (lf 3260709))) (node (node (node (lf 9731907717) (lf 3318163) (lf 9731907717) (lf 9731907717)) (node (lf 90068884532266470469812234) (lf 131948911951896) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12175328513094792527882) (lf 12819300408) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2007157) (lf 11409260586) (lf 2007157) (lf 2007157))) (node (node (lf 44531361882121) (lf 963859940119330832) (lf 44531361882121) (lf 44531361882121)) (node (lf 92487031319406406267060242) (lf 7084387488397454164012) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1108007568553951382) (lf 1044943972181205062) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846250203) (lf 6936804531906789441586) (lf 16846250203) (lf 16846250203))) (node (node (lf 1946378259) (lf 105564055535668) (lf 1946378259) (lf 1946378259)) (node (lf 66524279136281) (lf 1008919579114192960) (lf 66524279136281) (lf 66524279136281)) (node (lf 7315693605) (lf 97865930522636) (lf 7315693605) (lf 7315693605)) (lf 17249050817)) (node (node (lf 2214830105) (lf 1135039058432458864) (lf 2214830105) (lf 2214830105)) (node (lf 139101174472877) (lf 1062954524816015372) (lf 139101174472877) (lf 139101174472877)) (node (lf 132507057873069) (lf 11006607396) (lf 132507057873069) (lf 132507057873069)) (lf 3162419))))) (node (node (node (node (node (lf 90119) (lf 3424565) (lf 90119) (lf 90119)) (node (lf 4362346513) (lf 79168327057424) (lf 4362346513) (lf 4362346513)) (node (lf 1135012671898730652) (lf 860280997248581652) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 132507057823917) (lf 6936777502612443775012) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 2885787659) (lf 3260771) (lf 2885787659) (lf 2885787659)) (node (lf 129205167038635) (lf 1116992771199516696) (lf 129205167038635) (lf 129205167038635)) (node (lf 15772377291) (lf 1564740) (lf 15772377291) (lf 15772377291)) (node (lf 13724936103172250681444) (lf 93464662933546) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 79724190736521) (lf 1134996725959720976) (lf 79724190736521) (lf 79724190736521)) (node (lf 837769598262853778) (lf 9150449846254446313516) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 189121973370904) (lf 1044946171204460618) (lf 189121973370904) (lf 189121973370904)) (node (lf 68727732084845) (lf 945853784188928050) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 6107389979) (lf 15032934452) (lf 6107389979) (lf 6107389979)) (node (lf 8120639541) (lf 8855401031261475225664) (lf 8120639541) (lf 8120639541)) (node (lf 16443580645) (lf 9395961868) (lf 16443580645) (lf 16443580645)) (lf 17248952513))) (node (node (node (lf 1335443) (lf 3440961) (lf 1335443) (lf 1335443)) (node (lf 1466531) (lf 9297933711458680799248) (lf 1466531) (lf 1466531)) (node (lf 11806492703664705601568) (lf 1098983322371915796) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16175194347) (lf 945846087204765732) (lf 16175194347) (lf 16175194347))) (node (node (lf 24740152582155) (lf 3539315) (lf 24740152582155) (lf 24740152582155)) (node (lf 59927477723173) (lf 138553498501144) (lf 59927477723173) (lf 59927477723173)) (node (lf 100949364644900102929432590) (lf 15570108479) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8121147447) (lf 12348784696) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 89620667072540) (lf 12013707411) (lf 12013707411)) (node (lf 33538930286613) (lf 1117015864568119342) (lf 33538930286613) (lf 33538930286613)) (node (lf 191323345494106) (lf 6125057697579801018376) (lf 191323345494106) (lf 191323345494106)) (node (lf 141304224653501) (lf 6174736452) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 51131384569877) (lf 1135007172595253302) (lf 51131384569877) (lf 51131384569877)) (node (lf 94905178124558541550665770) (lf 1008926177123582030) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16040911047) (lf 91269397528596) (lf 16040911047) (lf 16040911047)) (lf 3326221))) (node (node (node (lf 11074084997) (lf 3195211) (lf 11074084997) (lf 11074084997)) (node (lf 100617059360903) (lf 1008911879311458320) (lf 100617059360903) (lf 100617059360903)) (node (lf 178127595151426) (lf 1062939679261450276) (lf 178127595151426) (lf 178127595151426)) (node (lf 13577380161132323209296) (lf 103365233573926) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 9731940485) (lf 3506557) (lf 9731940485) (lf 9731940485)) (node (lf 1062944631225090188) (lf 123155771719708) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12470512453668770955282) (lf 1004411580500721714) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 66527500640313) (lf 720964) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10182836931262867980292) (lf 819749701120606252) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 65424633258023) (lf 123159127375924) (lf 65424633258023) (lf 65424633258023)) (node (lf 942181) (lf 101164197019656) (lf 942181) (lf 942181)) (lf 909407)) (node (node (lf 846764701413228684) (lf 123158390112320) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 35738222026805) (lf 1004384089891045384) (lf 35738222026805) (lf 35738222026805)) (node (lf 1117024664621465828) (lf 6936804515414115024916) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3244315))) (node (node (node (lf 13355835527) (lf 3424599) (lf 13355835527) (lf 13355835527)) (node (lf 7046897673) (lf 123156845395992) (lf 7046897673) (lf 7046897673)) (node (lf 15637995657) (lf 860285396771553322) (lf 15637995657) (lf 15637995657)) (node (lf 111830139851395719213236274) (lf 846767995316830246) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 13892722831) (lf 89619861536784) (lf 13892722831) (lf 13892722831)) (node (lf 1071961176664260774) (lf 1080987066341130268) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48934106587207) (lf 1099000917242314812) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153058410180968632) (lf 16375513168) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 48929945346069) (lf 864786796906020910) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076653868811560468630) (lf 7600923349557583544374) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925283) (lf 9002839845076273135624) (lf 1925283) (lf 1925283)) (lf 9445859000902036996286)) (node (node (lf 1564833) (lf 1080981569252753494) (lf 1564833) (lf 1564833)) (node (lf 33538661785629) (lf 1099000913752653832) (lf 33538661785629) (lf 33538661785629)) (node (lf 68727060930667) (lf 93469494558756) (lf 68727060930667) (lf 68727060930667)) (lf 3457321)))) (node (node (node (node (lf 1106053) (lf 3473719) (lf 1106053) (lf 1106053)) (node (lf 12953329809) (lf 981863889643962384) (lf 12953329809) (lf 12953329809)) (node (lf 532543) (lf 860285395295158292) (lf 532543) (lf 532543)) (node (lf 16980484325) (lf 9002812838871671652388) (lf 16980484325) (lf 16980484325))) (node (node (lf 5033517067) (lf 3178861) (lf 5033517067) (lf 5033517067)) (node (lf 8633913991695816810658) (lf 1080969471201902616) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 120410416439435) (lf 13557555274) (lf 120410416439435) (lf 120410416439435)) (node (lf 139104933028083) (lf 11946033202) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 87970662170764) (lf 95668450738200) (lf 87970662170764) (lf 87970662170764)) (node (lf 8929061901273685835922) (lf 1008926174841880620) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398278219) (lf 1062972121699680338) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366077) (lf 7453331383668640809016) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12550643867) (lf 136350381572148) (lf 12550643867) (lf 12550643867)) (node (lf 66524816023577) (lf 9150566950839874437184) (lf 66524816023577) (lf 66524816023577)) (node (lf 16443547813) (lf 134149814779916) (lf 16443547813) (lf 16443547813)) (lf 3219847))) (node (node (node (lf 872488965) (lf 3547567) (lf 872488965) (lf 872488965)) (node (lf 3557072901) (lf 963849490866274320) (lf 3557072901) (lf 3557072901)) (node (lf 869299194305118368) (lf 11006631972) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040943823) (lf 1098968476817063972) (lf 16040943823) (lf 16040943823))) (node (node (lf 9887580933094851559428) (lf 3252619) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 103915460059301) (lf 7084324429206577840156) (lf 103915460059301) (lf 103915460059301)) (node (lf 1071978770998051014) (lf 15838576703) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16712130791) (lf 12617023548) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 864780749122306076) (lf 12013756563) (lf 12013756563)) (node (lf 64325255864341) (lf 1116992771199516724) (lf 64325255864341) (lf 64325255864341)) (node (lf 778331) (lf 738665110243147784) (lf 778331) (lf 778331)) (lf 1153060609606975676)) (node (node (lf 85837127663781805736280084) (lf 123157785894970) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 103916399648923) (lf 1080987069696573518) (lf 103916399648923) (lf 103916399648923)) (node (lf 15503777959) (lf 103364025614356) (lf 15503777959) (lf 15503777959)) (lf 3457297))) (node (node (node (lf 1105927) (lf 3408207) (lf 1105927) (lf 1105927)) (node (lf 1035923583015338118) (lf 1008923973939544080) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1459221259480481796) (lf 14966636582) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1153054011731837160) (lf 11140792358) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10537246853) (lf 3408255) (lf 10537246853) (lf 10537246853)) (node (lf 1433647) (lf 7084387479601361141788) (lf 1433647) (lf 1433647)) (node (lf 16309248211) (lf 1044932977064927282) (lf 16309248211) (lf 16309248211)) (node (lf 136905775554793) (lf 13288210502) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 85771907383428) (lf 963864889196724268) (lf 85771907383428) (lf 85771907383428)) (node (lf 93696104730989123407757334) (lf 123159664312372) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 106994141370981130044981282) (lf 111059801817096) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 2105583)) (node (node (lf 270359) (lf 1135012670153392192) (lf 270359) (lf 270359)) (node (lf 33539064504365) (lf 1004393985495842824) (lf 33539064504365) (lf 33539064504365)) (node (lf 7315742763) (lf 909808494495481876) (lf 7315742763) (lf 7315742763)) (lf 3522845))) (node (node (node (lf 1122313) (lf 3359067) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 1080959575597105176) (lf 1400875) (lf 1400875)) (node (lf 15570878600) (lf 122606955757610) (lf 15570878600) (lf 15570878600)) (node (lf 16443662515) (lf 97867943788586) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892706439) (lf 89619861766160) (lf 13892706439) (lf 13892706439)) (node (lf 1466419) (lf 819749693805723692) (lf 1466419) (lf 1466419)) (node (lf 65426780905495) (lf 14966030404) (lf 65426780905495) (lf 65426780905495)) (node (lf 8255135803) (lf 15838576728) (lf 8255135803) (lf 8255135803))) (node (node (lf 48932092846101) (lf 123158389964846) (lf 48932092846101) (lf 48932092846101)) (node (lf 31339772813337) (lf 1008923976489680950) (lf 31339772813337) (lf 31339772813337)) (node (lf 1876069) (lf 9003056017858387312648) (lf 1876069) (lf 1876069)) (lf 8658067521)) (node (node (lf 1826971) (lf 1080983768276009050) (lf 1826971) (lf 1826971)) (node (lf 106115557187757) (lf 14966423564) (lf 106115557187757) (lf 106115557187757)) (node (lf 110016824881924623630630956) (lf 103365099356196) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3326251)))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 1597573) (lf 1597573)) (node (lf 1335331) (lf 1134986279256260624) (lf 1335331) (lf 1335331)) (node (lf 1581247) (lf 122605479165972) (lf 1581247) (lf 1581247)) (node (lf 1957999) (lf 828752497564123172) (lf 1957999) (lf 1957999))) (node (node (lf 11476770955) (lf 3211631) (lf 11476770955) (lf 11476770955)) (node (lf 1417261) (lf 981897974504865816) (lf 1417261) (lf 1417261)) (node (lf 1654924) (lf 1826896) (lf 1654924) (lf 1654924)) (node (lf 16980582645) (lf 134152364916786) (lf 16980582645) (lf 16980582645))) (node (node (lf 1543675923) (lf 15033720856) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864371) (lf 123156979679278) (lf 64325255864371) (lf 64325255864371)) (node (lf 138003407855819) (lf 134155384815708) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658419772) (lf 103359999148092) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12550627467) (lf 837769597188259894) (lf 12550627467) (lf 12550627467)) (node (lf 136352328261814) (lf 9150666030031676768320) (lf 136352328261814) (lf 136352328261814)) (node (lf 7047274535) (lf 1062926485121859596) (lf 7047274535) (lf 7047274535)) (lf 3293443))) (node (node (node (lf 1409392645) (lf 3260741) (lf 1409392645) (lf 1409392645)) (node (lf 125355399856260) (lf 1116971880478572560) (lf 125355399856260) (lf 125355399856260)) (node (lf 1153027620231119008) (lf 122606552907812) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040714415) (lf 1062939679261392932) (lf 16040714415) (lf 16040714415))) (node (node (lf 9887652997286160605188) (lf 3449251) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 130304812884139) (lf 8855211860285916020764) (lf 130304812884139) (lf 130304812884139)) (node (lf 62127843434513) (lf 16376127604) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880247) (lf 12617187388) (lf 16577880247) (lf 16577880247))) (node (node (lf 15944596496403) (lf 123156242333724) (lf 15944596496403) (lf 15944596496403)) (node (lf 64324987297813) (lf 927847081589604404) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827035) (lf 6789149491433807593480) (lf 1827035) (lf 1827035)) (lf 1056891)) (node (node (lf 103914386186381) (lf 1135009371618508858) (lf 103914386186381) (lf 103914386186381)) (node (lf 102816351084699) (lf 8855419057754612645974) (lf 102816351084699) (lf 102816351084699)) (node (lf 13282196226605860044900) (lf 9932865556) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3227925))) (node (node (node (lf 2617434119) (lf 3178833) (lf 2617434119) (lf 2617434119)) (node (lf 2617548809) (lf 1135030261064368144) (lf 2617548809) (lf 2617548809)) (node (lf 12027736546106338197510) (lf 1004411579695415334) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 140753663525096) (lf 134151559610406) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 3154255887) (lf 3539327) (lf 3154255887) (lf 3154255887)) (node (lf 11142112669538808283150) (lf 1008911880116764700) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8929206034056095482002) (lf 105015709204536) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141303956283577) (lf 13556645962) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5838921751) (lf 123158389948460) (lf 5838921751) (lf 5838921751)) (node (lf 101717107859607) (lf 1080983764853276724) (lf 101717107859607) (lf 101717107859607)) (node (lf 1876163) (lf 9127559176) (lf 1876163) (lf 1876163)) (lf 2056431)) (node (node (lf 778267) (lf 123159128334414) (lf 778267) (lf 778267)) (node (lf 68723570860077) (lf 1004400582565707784) (lf 68723570860077) (lf 68723570860077)) (node (lf 15906726091) (lf 91270471270436) (lf 15906726091) (lf 15906726091)) (lf 3490079))) (node (node (node (lf 1677860873) (lf 3490139) (lf 1677860873) (lf 1677860873)) (node (lf 32438747488267) (lf 113254932578328) (lf 32438747488267) (lf 32438747488267)) (node (lf 50033081278475) (lf 1099000916034355242) (lf 50033081278475) (lf 50033081278475)) (node (lf 16846315699) (lf 11409162282) (lf 16846315699) (lf 16846315699))) (node (node (lf 9346855575561) (lf 864780748316999696) (lf 9346855575561) (lf 9346855575561)) (node (lf 92487031319406406334308386) (lf 1116987273641361452) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 118211661586583) (lf 122608834773062) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980598971) (lf 129757942218856) (lf 16980598971) (lf 16980598971))) (node (node (lf 84628054252200188107210772) (lf 100066497314868) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 66524816023607) (lf 1135030263882940474) (lf 66524816023607) (lf 66524816023607)) (node (lf 7047258149) (lf 8560027917512914272268) (lf 7047258149) (lf 7047258149)) (lf 17249050873)) (node (node (lf 1826959) (lf 136354475827320) (lf 1826959) (lf 1826959)) (node (lf 139100906021037) (lf 122604942458892) (lf 139100906021037) (lf 139100906021037)) (node (lf 13429788193594314358828) (lf 11006509092) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3457327)))) (node (node (node (node (lf 1597575) (lf 3522875) (lf 1597575) (lf 1597575)) (node (lf 417827) (lf 1008892088101863440) (lf 417827) (lf 417827)) (node (lf 1581121) (lf 1044916484390510612) (lf 1581121) (lf 1581121)) (node (lf 7584210991) (lf 846766895805202468) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624369291) (lf 3457393) (lf 13624369291) (lf 13624369291)) (node (lf 33538124898317) (lf 123159664312344) (lf 33538124898317) (lf 33538124898317)) (node (lf 1933452) (lf 778328) (lf 1933452) (lf 1933452)) (node (lf 2023543) (lf 111063023042616) (lf 2023543) (lf 2023543))) (node (node (lf 3422740499) (lf 138549404860440) (lf 3422740499) (lf 3422740499)) (node (lf 29140480991253) (lf 1008919577906233390) (lf 29140480991253) (lf 29140480991253)) (node (lf 1126021967331868826) (lf 76974940848136) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 139105067245757) (lf 103360267747388) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 15944730714125) (lf 123157517459510) (lf 15944730714125) (lf 15944730714125)) (node (lf 1531963) (lf 1008923978100293710) (lf 1531963) (lf 1531963)) (node (lf 16040927463) (lf 6567779561946705330196) (lf 16040927463) (lf 16040927463)) (lf 3211529))) (node (node (node (lf 4630683653) (lf 3211591) (lf 4630683653) (lf 4630683653)) (node (lf 3154436103) (lf 1008908580776525840) (lf 3154436103) (lf 3154436103)) (node (lf 680003) (lf 1004418176631062564) (lf 680003) (lf 680003)) (node (lf 62129722695761) (lf 9003074047650059616292) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10537246859) (lf 3219847) (lf 10537246859) (lf 10537246859)) (node (lf 130303739076749) (lf 837755296490618908) (lf 130303739076749) (lf 130303739076749)) (node (lf 184725470322704) (lf 860290894866645042) (lf 184725470322704) (lf 184725470322704)) (node (lf 2039929) (lf 134153036005436) (lf 2039929) (lf 2039929))) (node (node (lf 29139004465157) (lf 1134996726765027356) (lf 29139004465157) (lf 29139004465157)) (node (lf 93091568025198314593222676) (lf 1116998268757737524) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 15101313184) (lf 9002758780282980319240) (lf 15101313184) (lf 15101313184)) (lf 1007727)) (node (node (lf 103914386137229) (lf 963875884313002048) (lf 103914386137229) (lf 103914386137229)) (node (lf 9224227824150620029082) (lf 1080987070501879898) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136905372803301) (lf 6789203541226405904404) (lf 136905372803301) (lf 136905372803301)) (lf 3375385))) (node (node (node (lf 10134560903) (lf 3227987) (lf 10134560903) (lf 10134560903)) (node (lf 7046750217) (lf 123155771523096) (lf 7046750217) (lf 7046750217)) (node (lf 13893165191) (lf 1062972118746890278) (lf 13893165191) (lf 13893165191)) (node (lf 7852679219) (lf 828753595465138214) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301985295) (lf 105564055560256) (lf 5301985295) (lf 5301985295)) (node (lf 131403384971431) (lf 7896134290838605381660) (lf 131403384971431) (lf 131403384971431)) (node (lf 16376283284) (lf 122608163717180) (lf 16376283284) (lf 16376283284)) (node (lf 9445854497302812360888) (lf 720976) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14429642887) (lf 1135001675037114412) (lf 14429642887) (lf 14429642887)) (node (lf 135801968418983) (lf 138553498501172) (lf 135801968418983) (lf 135801968418983)) (node (lf 1892547) (lf 6936804508817045258248) (lf 1892547) (lf 1892547)) (lf 2023615)) (node (node (lf 86441664369572614215221262) (lf 981902377450422358) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 68723839311925) (lf 1004418174752014344) (lf 68723839311925) (lf 68723839311925)) (node (lf 16846250187) (lf 747687702660694052) (lf 16846250187) (lf 16846250187)) (lf 3309861))) (node (node (node (lf 79174032212100) (lf 3514795) (lf 79174032212100) (lf 79174032212100)) (node (lf 102816082665643) (lf 136347495333912) (lf 102816082665643) (lf 102816082665643)) (node (lf 12175328519691862294538) (lf 14966784056) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 68727597867123) (lf 127554758180906) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 44532435656717) (lf 981874338628845584) (lf 44532435656717) (lf 44532435656717)) (node (lf 102816619585683) (lf 1008908582655574060) (lf 102816619585683) (lf 102816619585683)) (node (lf 1108007568553853078) (lf 1062958370959122502) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846250171) (lf 9002839868166017318962) (lf 16846250171) (lf 16846250171))) (node (node (lf 3959660571) (lf 113260637044788) (lf 3959660571) (lf 3959660571)) (node (lf 4362543157) (lf 9150512907644345892928) (lf 4362543157) (lf 4362543157)) (node (lf 7852564549) (lf 101164465455116) (lf 7852564549) (lf 7852564549)) (lf 17249018097)) (node (node (lf 2214830097) (lf 1135043453861691459) (lf 2214830097) (lf 2214830097)) (node (lf 139101174472861) (lf 1062972117002059788) (lf 139101174472861) (lf 139101174472861)) (node (lf 16980484331) (lf 127554355527716) (lf 16980484331) (lf 16980484331)) (lf 3309875))))) (node (node (node (node (node (lf 155655) (lf 3359031) (lf 155655) (lf 155655)) (node (lf 10805813393) (lf 837748699420622864) (lf 10805813393) (lf 10805813393)) (node (lf 9298023808194401632412) (lf 12819005460) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16980517101) (lf 801730898189238308) (lf 16980517101) (lf 16980517101))) (node (node (lf 5033271307) (lf 3309923) (lf 5033271307) (lf 5033271307)) (node (lf 102816082649227) (lf 123157785034776) (lf 102816082649227) (lf 102816082649227)) (node (lf 14698504331) (lf 778308) (lf 14698504331) (lf 14698504331)) (node (lf 13724918087124272316468) (lf 101167015591986) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 88520417976457) (lf 89620666875928) (lf 88520417976457) (lf 88520417976457)) (node (lf 1089973376620322978) (lf 9298023798844391161900) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1549304248486510616) (lf 1062960569982378058) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 70926889558125) (lf 97862709608498) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 85232590957988797898440714) (lf 15033983028) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 66524279119897) (lf 9298122889031309770816) (lf 66524279119897) (lf 66524279119897)) (node (lf 15638241445) (lf 9395994636) (lf 15638241445) (lf 15638241445)) (lf 17248821441))) (node (node (node (lf 1597587) (lf 3473729) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 1008901983706660880) (lf 1351717) (lf 1351717)) (node (lf 11806492703664705568800) (lf 1004393987374891044) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16175194343) (lf 90165859614756) (lf 16175194343) (lf 16175194343))) (node (node (lf 15944059559941) (lf 3178869) (lf 15944059559941) (lf 15944059559941)) (node (lf 59926403915789) (lf 1117024657037197336) (lf 59926403915789) (lf 59926403915789)) (node (lf 100949364644899552838074382) (lf 15570821224) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7986667575) (lf 127555697705016) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161191059) (lf 107212853116956) (lf 14161191059) (lf 14161191059)) (node (lf 64325524332597) (lf 1135030263077634094) (lf 64325524332597) (lf 64325524332597)) (node (lf 191321265094684) (lf 90169080578056) (lf 191321265094684) (lf 191321265094684)) (node (lf 139104664527037) (lf 1062977062656868420) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 51131384569869) (lf 864793393975787578) (lf 51131384569869) (lf 51131384569869)) (node (lf 94905178124558541550665754) (lf 8855419053356566134862) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16040911015) (lf 6936723450620822208532) (lf 16040911015) (lf 16040911015)) (lf 3375377))) (node (node (node (lf 10000375941) (lf 3244363) (lf 10000375941) (lf 10000375941)) (node (lf 127005875364007) (lf 8855301925681393827856) (lf 127005875364007) (lf 127005875364007)) (node (lf 178125514752004) (lf 1062972118612672548) (lf 178125514752004) (lf 178125514752004)) (node (lf 13577380161132188991568) (lf 11140628518) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 95118293082253) (lf 3539325) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062952877763674252) (lf 1080949679992504348) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14698602707) (lf 1004418177570586674) (lf 14698602707) (lf 14698602707)) (node (lf 113643749955258445950943288) (lf 15570108484) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10182836931263069331460) (lf 837764099630121004) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 65424633159703) (lf 1117005965339246644) (lf 65424633159703) (lf 65424633159703)) (node (lf 876647) (lf 103363220307976) (lf 876647) (lf 876647)) (lf 115457138689183988937637950)) (node (node (lf 846763051944411276) (lf 1080969474624847936) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 35738222026797) (lf 860277697908342792) (lf 35738222026797) (lf 35738222026797)) (node (lf 1925227) (lf 8560117993903508357140) (lf 1925227) (lf 1925227)) (lf 3375389))) (node (node (node (lf 11208417415) (lf 3490135) (lf 11208417415) (lf 11208417415)) (node (lf 1333096278577676296) (lf 1116987273641295896) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 1900742) (lf 122606955561002) (lf 1900742) (lf 1900742)) (node (lf 16577896691) (lf 8560136018197622521894) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222795) (lf 734172510832263184) (lf 11745222795) (lf 11745222795)) (node (lf 1071961176664260750) (lf 1135030261869674524) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426915254355) (lf 122608834625604) (lf 65426915254355) (lf 65426915254355)) (node (lf 2056315) (lf 127557442535506) (lf 2056315) (lf 2056315))) (node (node (lf 48929945346057) (lf 927837191689322542) (lf 48929945346057) (lf 48929945346057)) (node (lf 1515577) (lf 9150449851752004452406) (lf 1515577) (lf 1515577)) (node (lf 1990851) (lf 846751502642413576) (lf 1990851) (lf 1990851)) (lf 2105473)) (node (node (lf 1826977) (lf 1080981571400237142) (lf 1826977) (lf 1826977)) (node (lf 68723570810925) (lf 860268902083624972) (lf 68723570810925) (lf 68723570810925)) (node (lf 68727060930661) (lf 765702102512386084) (lf 68727060930661) (lf 68727060930661)) (lf 3162411)))) (node (node (node (node (lf 1138821) (lf 3506487) (lf 1138821) (lf 1138821)) (node (lf 15100813457) (lf 123154966183952) (lf 15100813457) (lf 15100813457)) (node (lf 516155) (lf 1004400583371014164) (lf 516155) (lf 516155)) (node (lf 15906676909) (lf 6936804524210208047140) (lf 15906676909) (lf 15906676909))) (node (node (lf 80396297311661228071944203) (lf 3244397) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 8633859947400709554314) (lf 1116998268757737496) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8634058124478159274122) (lf 655423) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712114419) (lf 11946098738) (lf 16712114419) (lf 16712114419))) (node (node (lf 87970662170760) (lf 10939170840) (lf 87970662170760) (lf 87970662170760)) (node (lf 33538930286643) (lf 1080987067414872108) (lf 33538930286643) (lf 33538930286643)) (node (lf 67626206978131) (lf 14966030424) (lf 67626206978131) (lf 67626206978131)) (node (lf 68727329235005) (lf 846777890921480248) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698127515) (lf 136352529055796) (lf 14698127515) (lf 14698127515)) (node (lf 8120639513) (lf 1080987068757049408) (lf 8120639513) (lf 8120639513)) (node (lf 1892455) (lf 8707664920497642422284) (lf 1892455) (lf 1892455)) (lf 3227907))) (node (node (node (lf 1409359877) (lf 3178821) (lf 1409359877) (lf 1409359877)) (node (lf 88255274414894044026257412) (lf 981863889644191760) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1153027620231151800) (lf 14966620196) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040943791) (lf 909817290588504100) (lf 16040943791) (lf 16040943791))) (node (node (lf 9887652990688889487364) (lf 3309943) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 95119232770189) (lf 7600833263271384809500) (lf 95119232770189) (lf 95119232770189)) (node (lf 999912930287337614) (lf 15839256684) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16712130775) (lf 108864268189756) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161240211) (lf 864776894858919964) (lf 14161240211) (lf 14161240211)) (node (lf 33538661720085) (lf 864793387331960884) (lf 33538661720085) (lf 33538661720085)) (node (lf 778327) (lf 8560027915313891016712) (lf 778327) (lf 778327)) (lf 1153060609606910140)) (node (node (lf 85837127663781805736280076) (lf 123158390063162) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 138001394393267) (lf 1117015866715603022) (lf 138001394393267) (lf 138001394393267)) (node (lf 9076870068535266164902) (lf 9932668948) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490065))) (node (node (node (lf 1006706695) (lf 3457359) (lf 1006706695) (lf 1006706695)) (node (lf 1035927981061849222) (lf 1008926172962832400) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1630279) (lf 1004400584578973734) (lf 1630279) (lf 1630279)) (node (lf 132507124990184) (lf 11140825126) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 11610988677) (lf 3441023) (lf 11610988677) (lf 11610988677)) (node (lf 25841409253391) (lf 1008908581581832220) (lf 25841409253391) (lf 25841409253391)) (node (lf 14698569875) (lf 1062954527366152242) (lf 14698569875) (lf 14698569875)) (node (lf 136905775554745) (lf 13288276038) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1237015) (lf 981891932693938220) (lf 1237015) (lf 1237015)) (node (lf 101717107957927) (lf 1080981565829988404) (lf 101717107957927) (lf 101717107957927)) (node (lf 1892581) (lf 9127460872) (lf 1892581) (lf 1892581)) (lf 2105567)) (node (node (lf 778273) (lf 963883580894396494) (lf 778273) (lf 778273)) (node (lf 33539064504349) (lf 9127321608) (lf 33539064504349) (lf 33539064504349)) (node (lf 7181262891) (lf 945837291514511380) (lf 7181262891) (lf 7181262891)) (lf 3359007))) (node (node (node (lf 13745036271623) (lf 3391835) (lf 13745036271623) (lf 13745036271623)) (node (lf 32438747504683) (lf 1116988373152940056) (lf 32438747504683) (lf 32438747504683)) (node (lf 1900680) (lf 1044928579018416170) (lf 1900680) (lf 1900680)) (node (lf 16577880275) (lf 101166478721066) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892968591) (lf 819744752043212816) (lf 13892968591) (lf 13892968591)) (node (lf 32439284441139) (lf 837764092583641132) (lf 32439284441139) (lf 32439284441139)) (node (lf 103367511432038939215151126) (lf 129757338239044) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980599027) (lf 16375513176) (lf 16980599027) (lf 16980599027))) (node (node (lf 48930482233353) (lf 1080959579020197934) (lf 48930482233353) (lf 48930482233353)) (node (lf 66524279136309) (lf 1008911882130030650) (lf 66524279136309) (lf 66524279136309)) (node (lf 7315726437) (lf 81373255860236) (lf 7315726437) (lf 7315726437)) (lf 8658034801)) (node (node (lf 1237135) (lf 131956429054064) (lf 1237135) (lf 1237135)) (node (lf 106115557187741) (lf 860285394758287372) (lf 106115557187741) (lf 106115557187741)) (node (lf 13429734148749317144620) (lf 11006410788) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3391789)))) (node (node (node (node (lf 1138823) (lf 3440955) (lf 1138823) (lf 1138823)) (node (lf 303139) (lf 6346382602065745772560) (lf 303139) (lf 303139)) (node (lf 1564859) (lf 1004411578487455764) (lf 1564859) (lf 1564859)) (node (lf 7584211051) (lf 8560118002699601379364) (lf 7584211051) (lf 7584211051))) (node (node (lf 13624254603) (lf 3285391) (lf 13624254603) (lf 13624254603)) (node (lf 33538124898341) (lf 123159127375896) (lf 33538124898341) (lf 33538124898341)) (node (lf 15839346828) (lf 14094426194) (lf 15839346828) (lf 15839346828)) (node (lf 16712114405) (lf 103366441533496) (lf 16712114405) (lf 16712114405))) (node (node (lf 1812111379) (lf 15033983000) (lf 1812111379) (lf 1812111379)) (node (lf 33538661834789) (lf 1116988373152989230) (lf 33538661834789) (lf 33538661834789)) (node (lf 120410684874907) (lf 1062977062656868447) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658288700) (lf 909830484728037436) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698111115) (lf 864791194952532022) (lf 14698111115) (lf 14698111115)) (node (lf 16644513974) (lf 9298239982621621616704) (lf 16644513974) (lf 16644513974)) (node (lf 7986798663) (lf 1062926485121892364) (lf 7986798663) (lf 7986798663)) (lf 3318163))) (node (node (node (lf 2483134469) (lf 3293509) (lf 2483134469) (lf 2483134469)) (node (lf 1026915284114751620) (lf 1134986279256490000) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 565315) (lf 1004411579561197604) (lf 565315) (lf 565315)) (node (lf 8855513644349823500462) (lf 1098968476817260580) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 86321394720907) (lf 3506553) (lf 86321394720907) (lf 86321394720907)) (node (lf 130303739125901) (lf 9150359765465805717532) (lf 130303739125901) (lf 130303739125901)) (node (lf 184725470322766) (lf 16375513183) (lf 184725470322766) (lf 184725470322766)) (node (lf 16577781975) (lf 12617220156) (lf 16577781975) (lf 16577781975))) (node (node (lf 29139004465171) (lf 123155771842588) (lf 29139004465171) (lf 29139004465171)) (node (lf 93089501971846011145191444) (lf 963875879145439284) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1827031) (lf 6936723444023752441864) (lf 1827031) (lf 1827031)) (lf 1056887)) (node (node (lf 88521223348365) (lf 927847081589604387) (lf 88521223348365) (lf 88521223348365)) (node (lf 138001260109995) (lf 9150566962934502342742) (lf 138001260109995) (lf 138001260109995)) (node (lf 136905372803303) (lf 127553281785876) (lf 136905372803303) (lf 136905372803303)) (lf 3277077))) (node (node (node (lf 4765048839) (lf 3211601) (lf 4765048839) (lf 4765048839)) (node (lf 7046750245) (lf 774704900767711256) (lf 7046750245) (lf 7046750245)) (node (lf 12027736550504384708614) (lf 1004418176765280294) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990771) (lf 6936777503711955402790) (lf 1990771) (lf 1990771))) (node (node (lf 5301739535) (lf 89619861889040) (lf 5301739535) (lf 5301739535)) (node (lf 11142328850567594852366) (lf 8855301932278463594524) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16443400341) (lf 122607895248952) (lf 16443400341) (lf 16443400341)) (node (lf 136905641238713) (lf 13556711498) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12282159251) (lf 1080958479508570156) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669479) (lf 1117012562409111604) (lf 135802102669479) (lf 135802102669479)) (node (lf 1876131) (lf 127552476479496) (lf 1876131) (lf 1876131)) (lf 2056415)) (node (node (lf 778263) (lf 1080977171206242382) (lf 778263) (lf 778263)) (node (lf 68723570860061) (lf 860288693024784392) (lf 68723570860061) (lf 68723570860061)) (node (lf 15906726059) (lf 6567788577942053109796) (lf 15906726059) (lf 15906726059)) (lf 3522847))) (node (node (node (lf 9739988966106397196292) (lf 3244381) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 58827831894059) (lf 119852807651352) (lf 58827831894059) (lf 58827831894059)) (node (lf 12175328519692063694914) (lf 12819251250) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16309182643) (lf 115460130095146) (lf 16309182643) (lf 16309182643))) (node (node (lf 44531361898509) (lf 864770297789153296) (lf 44531361898509) (lf 44531361898509)) (node (lf 92487031301390908245950482) (lf 1135001672419278892) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1108007568553951430) (lf 108858027245638) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846315739) (lf 134155988795496) (lf 16846315739) (lf 16846315739))) (node (node (lf 84628054252200188107210760) (lf 102265520603188) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 3825655833) (lf 7896134310629814681664) (lf 3825655833) (lf 3825655833)) (node (lf 7852630117) (lf 91268860657676) (lf 7852630117) (lf 7852630117)) (lf 17249050865)) (node (node (lf 8191210140627507527822) (lf 138553498820732) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 139100906021021) (lf 105012756447244) (lf 139100906021021) (lf 139100906021021)) (node (lf 139104396091627) (lf 115459727441956) (lf 139104396091627) (lf 139104396091627)) (lf 3506479)))) (node (node (node (node (lf 1204363) (lf 3350935) (lf 1204363) (lf 1204363)) (node (lf 1351843) (lf 8855139796094808195088) (lf 1351843) (lf 1351843)) (node (lf 11806208975238779568160) (lf 1062954525352886292) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7449927727) (lf 8560136017098110894116) (lf 7449927727) (lf 7449927727))) (node (node (lf 13624500363) (lf 3482023) (lf 13624500363) (lf 13624500363)) (node (lf 59927477723179) (lf 123159932780568) (lf 59927477723179) (lf 59927477723179)) (node (lf 1695823) (lf 1826904) (lf 1695823) (lf 1695823)) (node (lf 8121147507) (lf 12348686392) (lf 8121147507) (lf 8121147507))) (node (node (lf 5570453523) (lf 774708756574732316) (lf 5570453523) (lf 5570453523)) (node (lf 64324987412517) (lf 1008923975952810030) (lf 64324987412517) (lf 64324987412517)) (node (lf 1126021967331803290) (lf 6789032397843495747592) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 139105067180221) (lf 1062952873400959036) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 18143888187405) (lf 123158390030390) (lf 18143888187405) (lf 18143888187405)) (node (lf 33539064487979) (lf 8855401038958056620110) (lf 33539064487979) (lf 33539064487979)) (node (lf 16577798375) (lf 6936714443421567451156) (lf 16577798375) (lf 16577798375)) (lf 3326217))) (node (node (node (lf 4630814725) (lf 3227975) (lf 4630814725) (lf 4630814725)) (node (lf 6912598055) (lf 7600923328666862616592) (lf 6912598055) (lf 6912598055)) (node (lf 1630403) (lf 122606553071652) (lf 1630403) (lf 1630403)) (node (lf 13577380161132323242088) (lf 93469628776486) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11610988683) (lf 3375485) (lf 11610988683) (lf 11610988683)) (node (lf 130304812884109) (lf 864776894657495068) (lf 130304812884109) (lf 130304812884109)) (node (lf 1728595) (lf 1004406082942500914) (lf 1728595) (lf 1728595)) (node (lf 66528306077785) (lf 13288128580) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10182728842672787832836) (lf 783720904101576748) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1499191) (lf 1135012667535654964) (lf 1499191) (lf 1499191)) (node (lf 140752589668512) (lf 93467615510536) (lf 140752589668512) (lf 140752589668512)) (lf 1007711)) (node (node (lf 6936696433977169445004) (lf 981890282822516800) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9224227824150619963546) (lf 1117024664016584816) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16175145189) (lf 6936777493816350752788) (lf 16175145189) (lf 16175145189)) (lf 3408153))) (node (node (node (lf 11208302727) (lf 3277139) (lf 11208302727) (lf 11208302727)) (node (lf 3825508361) (lf 94561490010136) (lf 3825508361) (lf 3825508361)) (node (lf 15503909063) (lf 1099000915765919782) (lf 15503909063) (lf 15503909063)) (node (lf 7986896979) (lf 8560118003799113007142) (lf 7986896979) (lf 7986896979))) (node (node (lf 9731956875) (lf 113260637044803) (lf 9731956875) (lf 9731956875)) (node (lf 131403384971407) (lf 8043708243428550230044) (lf 131403384971407) (lf 131403384971407)) (node (lf 16376283284) (lf 1044938474623066172) (lf 16376283284) (lf 16376283284)) (node (lf 1153058410315284664) (lf 753744) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14429905047) (lf 95668450787374) (lf 14429905047) (lf 14429905047)) (node (lf 9076653869361651925158) (lf 1117024657037197364) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892515) (lf 828737102790721544) (lf 1892515) (lf 1892515)) (lf 1958111)) (node (node (lf 1319067) (lf 981902379597906006) (lf 1319067) (lf 1319067)) (node (lf 35738221912093) (lf 122604674023432) (lf 35738221912093) (lf 35738221912093)) (node (lf 16846250155) (lf 8560036937906308562980) (lf 16846250155) (lf 16846250155)) (lf 3326245))) (node (node (node (lf 1138699) (lf 3162467) (lf 1138699) (lf 1138699)) (node (lf 96218878664843) (lf 138546787024920) (lf 96218878664843) (lf 96218878664843)) (node (lf 14698537163) (lf 12819333180) (lf 14698537163) (lf 14698537163)) (node (lf 68727597867109) (lf 129753781469226) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10035172900632860393480) (lf 123156242235408) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 133603213631667) (lf 9297996777246626889772) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798001593970114710) (lf 1062972120894373958) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846119099) (lf 846774592386596914) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107144219) (lf 117658683621428) (lf 6107144219) (lf 6107144219)) (node (lf 35737953542169) (lf 9298086860234290741312) (lf 35737953542169) (lf 35737953542169)) (node (lf 7852564517) (lf 103363488743436) (lf 7852564517) (lf 7852564517)) (lf 17249018081)) (node (node (lf 4362346525) (lf 702640708586242064) (lf 4362346525) (lf 4362346525)) (node (lf 139100905906333) (lf 1099000914021089292) (lf 139100905906333) (lf 139100905906333)) (node (lf 15906726061) (lf 129753378816036) (lf 15906726061) (lf 15906726061)) (lf 3326259))))))
set_option maxRecDepth 524288 in
private def p28260 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x93c2d382e6a0bf3cdc12785a308d94176700870b1bf5416e03a8d32a0b30b8c07580e300f91f463e881dca0af049c26c5055807a1132829c14520a33f9c226504f8236112a826c5850b8a412e2ad869a8fc722d43f15049873637aa433c87d10cd202e45a880aa08f1bfc5ab4f4f9e9e0bda822c0751a89410e124824b001a153c11a50418d0e1134455c837115540fe08c844aa07b0824219503b80c640d412650398bee18042b546e580be1b92170c76505c207da81bc06b0b5a118a81ac0eb01ce00a2819c0150aaa08da6dac55d003a09326c3cdb51d6e06846c350318836038c7ae47cd905a1f32817c6f5077540b631386250ad522ce45a88b2a057168c2e2502980be409e021807ca04b044441750238e961d4c394444b886e00f40a18fe70895408629b86b708be13f280fc7771db240442b5501d888217842b5501b80920af411b43bd882e0ef280cc04500be01f23f6c81f0fd9405e00a801d00f9405600c807ca027017c12750118b56169c3b242f7843a0bda807c2a91ae13e4e37a83bc9db31ddc7c94ed39da63b642508ee49e9308842d1824a8fe319147a487f0a01b035416c500b840e0fdc80343bf882e0efa804c4170dea0efa803c18d038940162f0809f0521400e3b486810e2d400610380c702190ba620d82e89fff1054104842c9ffb0b947fdc6330c5e15aa5b3c4e50a0d2cb610d808504f51e2e150878a886b1e1c21a43759b5635140b58ea286e72d9c1ba837316520e34596437386e60dec59e437596ce29f4538837514e53fe6025814c9fef1d4c3a486e29feb1dac38b4ff39c8e097476347978876173c3cb8fee889300e42244ff1882e19a433683ba9fdf086c046827a9fdb19ac26d478b8af2173421b821b010a00e43c5483790f620da3dcc87b0f7108c602482309fd71624393869a9fd310dc0d18f6b1f163f9e41c87bb903e1eea79bc5ad1e6d10c620a8787042210c229fc7870a7d3f963bd872e9fc71e1c10884329fc3187420980d505ad226e46088c311353f7e071810c9fbb0ff47edc77b08653f6630e85e90c853f5e3b684229fab08342194fd3886e11262bc8448911f02144474f418aee3d023d9c1110f653f4637787750ec93f3e21f85390a6e118a7d6c20f1f593ca63c385409cbb1b4436c87648ff705ac0a1411191761fea085c11103c6042a708c21f009608d22a0c533042215026eece1104be09646ee4e119cba09547084e2d9c5a15fc2bd8f289c5b38ac2bb8e2c9f9b37bc12a8e469f9704c426a434b88220d2a7e4c033089201dc3cec79d10613f1e2c382369f8b00cc2244fc3887e019407784629f830d3c79b4fbf80523cf418083609f7b012411b4fbb91961fc27dcc1e503e604227dbc16b1f6b366c12a8da48f93230c3e44fb38c8a3ec67a4884a8ddf1bc4377856a9f5f08347d6c0e3021d3eae6fa8fa99c9209546a74fa78bb218da126c22104993cde1108f369f4b10543c0839108693e8e20a84349f43161436b85c49f3f05fc2894f9d8c3a08ec16c44b18a7203bc2584f9b8dee133428e4f99841a043a7cbc6ed030a0e9a7cac4170dfa3e4e31287649f2314d420b86ff0ec93e3e11a804b09c13e362dd86da839319dc0988308838f071c0ef81c89ef715347bd85f29f170c8408c81449f13166c02b84568f3b22f43ce4f878c5619427c2c331054a08ba7c1c4bf09b11b96035846c8dc31b943a586e09f03218c46587bc9eff1c2c2f9488f805a03ec05747918f22223c2f74f7d907620ba222c43708893dee44688bb10fd3de62e585ee889b10dc2264f778b9a0a842f74f7581a606c40db81f69ee711242f98f7190663dbe456888e8fcf06ec08380d28f271e4c45486888f1709ec3f3878b105e11327b6c6bb02be0d82421c843117620ba7b5c57d007a11327b4c57f066a08ba7b3c6bb02be13ea7b2c1031182230c3d447b7912e1eda7b1c6cd0da61d927b0c1530d4605dc36587c310fa22da7afc6290ca13d7631582e89eb7161c1194f59812a034a2fac5330a8117c62d1835500ce093a2a1c5f50a8617c232acf530299193e327874d0ca93d5e2e585f29eab15ac31b86690ec93d4e091812103ed3d4610f82309e9f1fec45d88a6896318d4258473388360b9a398c7310e921cca702c2251c093d3629c84b09e971d1c32288c91e93232c44c4f479176210a41dc78b10753d1645d87e69e8720f44224f418e1a17ca79fc50d09ca2e6a42fc79310bd222e2c984548f1b1e34445483d8f1a20f23cbc47b0f2e1faa6b9c02d1ae521266bf82bb1b150b8e20d82e28f2f1e5c42447e191761f823f4c8ad0fd108de10f82368f5b227c3d6415d82b205740144f3d82b6055c0144433882a10ca79dc0d502053ce632885830ca53cde035824e9e6b0fbc10484329e67204c46588be884b10342124f31824a0c22797c0a901fd2d9e7978b67070e0dbc5404b679e5e2d9c1b68a8e9e5f0e041b4837f1509386e6bc82a71cfd383e6b88dff05423792702c1250cda0c22701c1e103d20712193c18d0316386a187c30f1c1e381471183111e010c3e7018327061e0c8c7064f2b9e560c9c1918e009c0b0c541958e049e5b37b418f8e889c1f380c7074e1b824a00a42b3830a9c07386c18d83311c05386e70d83171df93cae6f583311d55383e7078efb063e3c42223c437088d0a7e14f82a51bc9) (q (ReplayFast.packedGroup 6 0xa6c71f4a7d94fa2d6a86dc1cb075143662d1824c94fb29f486bc7830a7543562c58232a1a7063c28f4a7d94fa2d6a868c61b094529f653e90cd841614f2857c1eb021129f65af90af0f0e1de45b1874d078629f45648b3d218220a440f90cf146a12d45a3853d03c643347a650cf841e14f2866c47108fe2d5c289c17f0a461ba428950cb8c22124a864c47f0a3d431e1378e7494fb2cf453e839b07123a7a862c0c9040e42f2861c44f08d1425e37588cb0c3a09bc44c8fbb1026425c16b473981920432323c1990dfe147a320c6470e721902860c1ff217f1dcc21250bd81ca043285dc0a108e242e62f1849aa16f181c24e50b58f5e20a2859c0e30e6542c60228234a15f14ec5ad50ad814242ae238849aa153183434c8728a14f038c84950a581ae128a851c8970c894286455868aa13f032c24e48a39056228a84ec04520ed426e10785f4a1331f0c414509783a60ea284ac84b0f4d424e3158732a12318d4399508f8c420b62846c5a32025422e15c82308f63040c3d88644a113217c41a50878dd21442842c89b0e31420e12e8dfca1033d6c7a8804508dd084620a8210a0ff03240e0507d906e1f1283dc7ed0f9d41e602590778b0e08d283ac045046a01f42c3907380c2119a832c05b00ba07da82fc149005141063ca87c4a077160c2e2502f83ba220a80fc1010c861ec63d888a2a01f18a4259500d802e01f27fec57d20813fa6444854c9fb3160c8154fd78cf613827e4c45909f93f16374889e9f7f035c0814f9f808a3d427c7cdef0afa38027c6cd891dea0a8473e4f8b9eb611ba7bfc62b05c93dd6098867706153dce38b85770e313da6110901e85c3106c1704f61808e3dd279dc4191f7d3cbe21b8f7285cf08841734ed98442417a46ac41b1ff9234e21b8fc891a3087c7c748cf8a023d82466c22120751fee01787fa91971dac7ec48c98aee3dfa193c225064d230e0fe8f2e9183082483248bd8de23b623cbc08d0f2d22ee152900e916b104c806453f8a6614fa457c40d1fad22b621b8fc4915300f47f4488f8542223a452c7850ca1227e2968f9e911710e4445489d80763da23f3c0410fcd21f601e8f8a90f71ab47c64427881a109a16bc41305ad09ee10d827a84f3086c13c4875840a3cea228c43908a1115e21c8456869b10441a642438432090a16cc41305b10b5620982d488f710ec23d434988220d221d2c40f074908be10b822e85f7087417d42f9843a0be217ac21d05e9108e206842288431034210441f881a107a416c03d088d130e21e84c288a710e4229445588721152260c43d0981144e2968512894714c4251479b905a1e6a415c82d10552076416881c902320b440847f9905a1fe23d8c82d0f61077643e81dc8f9721f43e5485190fa214240fc87d10e91ebe43e87ae8f8721f43e1400b903e002a3efc81f0fbd1e9640f87a48f3f207c3cf47ff903e1ffa3cac87b0f29016644f8058912f227c44e484f913e213a3fac89f0fe91f9644f87e4900b22d44024865916a219244ac8c3118121be461886e902b230c40a48039186200a3f7c8c30fdd21fe465887e8f33232c3cc408f9196023a436c8cb10d9218e46588629097232c42548139196204a403c8cb100d222644b88a890f3225c43c486b912e21aa0c3c8ad030d21de456887690b322b442c4847915a211a3d1c8ad0f45188e45e862290d322f44344857917a215a3e9c8bb0fa51e2645d878890b722ec42d474791a21d1a443c8d50e8d221646687469107234c3a34881919e1d1a43fc8c90e8d1aa645786a88ccb22943324623912a188a2a6c8850a991f5e441854c8fab22042a647d390fe15323e7c8890a991f16443854c83bb1f540ee47a18fa607723cdc7d703b91e663e781dc830f1f140c3408f8f42023a02cc79b00b1002e3cc800a8f2b1e54005478f8f1e002a3c4c78900153e1610b85771f090e9e20783a68753103c1d445118a5a1442277c52f09dd13ce29784f289e314bc27844a78a62129a252c531094911e621d847888fb10ec23e4477887611da262c43d098910d620b902e8423084421a50138442404a80ec22320393e4e20b8f92a01703248054fc18b5a3f02118c21f04613fbe2e78feea0e308347ef4fcb8cee3f2a7b5c4371ed541be10585f49f2f103c7cb4f5b843e3d6a7c4c4391f113e6e29a8f9a9ebb106c7ae506d80963d42172c41b05c90bae20d82ea846b087c11a4233843e08ca145c22305150a3e111828e851b088c14645198a6a1462247c441091d3cc61128f30895f14e425744ad8a7212b2259c53909650d7e20c835e86c710641b1436588320d921e0c41707810eee20b83ba8773105c1dc424f8442093a125c2210495094611082508523088c1484305844a0c12184c2250611135622184d48493088412444ff8a6e13fa27ec53709f913ee29b84fa86c310641b04f35882e3cd2186c22506190c1e112830686170894185429384460a4a231c43f08c513de29b84f689f314dc27c442f882a10ba216c4150859148629a85208a3b14d428e451b8a6a146a28fc5350a3d14f6299853c8a7714cc29d5037887e40da80dc58b203540161119004a0d716347084fdd84123f727b3c5371ecd072611281c89edb10647b645f1844217c2834c5850d35419e3158652a0cb03247ef5063821e4186031824c8f8322d43e042e78492) (ReplayFast.packedGroup 6 0x3d3289fc0dd227d472e3ac864ca393032410381c48f3b1e7422351c783321bfc28e51c58efe1b7a8e1c0df01c200a28e0c77f20dd42d685a8426a37f05f437583a6a0130fd480451bd8d720d928ddc3f9086546e63538155069913be0a986a309dd46de4058816a36b097c6fe51b38b0211328d8c7811f45231e1eb88c6a35f351475382631bd546b6352837b0d8d46ae1bd81510d4a0d328d4cd7d054e37aa8d3cdf91dda0a9c6c251a582be13fa8d1c6a30d9104ae097812b03ed468626384f6a33f080c1ee876d06fe108a8cec417031a07da8b1c0ed0c52458a8cdc18d077d46660c79197890a147a066c0cd093946563a486f90dfa3ce42b5510da21a06240144797851e18b43cb51938192042a8c8cbbf14a612d45d7518f8c6a03bc25948ab8afa11344558684a31b0a64615518b9bda35fc14c8e70a2a305548a85189878e1bb613786eca30f02548c2c5d7051d460e0c68f92a25f02a46b850e7a25e066487383be81d703ac12282e88f431e8408051818082034a8bfc4c709f545f63e08172a2f7162434d5179899e136a8acc63522b145de2ef8290a2eb04e40fd81aca2e71ba438c5001a00206b28b8c31f1ab506260c48149038145be0a981dca2db0bbc7cb516b824a0c128b4c15f09f9121e24384c70ea6147228dc4430882146a8acc0ef05d14546353834a890f131c28d84fb090e057289ec4b1200a2d1a897c487032e147a896c0190299417e23f905ea03f1dac0fe85e90152407a892c19303ed44463e581aca12b42540815091863e0e9a82fc7490e9a411e28f900783d63d323e6c7cd035d40063e5881a918f05f437588c7035d3f162b9844c9e33028424b4d91808e3d625b1c04701a52d7e13f873296b707ac28f4b5784760dac7214b4781de424259ec0af16631e9441c417b9072113209bc13702f52c5e3058af581a212720dfc1bf219a2d6a564c417227929f60219065005128d6021898fa0ca01f20dfcb5b219e06fa4c6c1eb021d1e5e2f08f4c837f06fc87d8b5a89d3182432841bf96c628d45ad81bf21ae2d7a0dfcb5b159244bc59e81ff225620a43e5881f037e12d45a384e901421e5c2918b57118311fc29e853b03be1d2428f479787c607fc7e281af225a05fc8889047166113a60df84b5168e2b24274852316ae11fc24a44e9837e12d45a38ac9225e2cf40ff912b10423eec414881f0eda0f8c53e8fc51b2212c478c849901522c5c2f18fe1222a1bac3cb4473903e05fc37481dd09d214420dfc473224a081c53e898f131a32546488eb3037e2bd44608b3d07c20f1c5b18b31031a1bd41de9009200202dc0609159051e038c08781f720ca04a40145001840e401a460c1bf15ea29f47598473224a081c7ed8fd508662d8c5af874907aa17a45988ee3031a0efc2eb80c911820a3c06f810c837f29f48928473018e081c80081eb037e263c4c680e101be042c021905ea24b45448928af4a2ab163411950e7851e0a2c2f090e6a24b4494564847314fa3f6c75983df1679454623980cb22a944968928b6285070a0c8a85125a24a2d6a8b3c5871f794596022858b046d44965648a7d22ca0f8c892516594fa3aca8b1c45d0965458603a8102a2bf10948aec1af22b71f2c414447388e644bc8ad8b3ca20b4414226515b94fa2bd475983df15920f845b1910f16b545662a885d71f7a455e77182a51be911ce897847301a22cf45ad910f041629f47598b630796401c59851318eee182432891298eaa1cba30ac7770c123e1a239cac9052a44bc59e8a35226229f475983e307922d8c5989155014244a458b827d1cea40240f58199032a1ccc5ab86150c5618bc31a8b5f091e2d1c3b98ed501ae11cc7f78101203e3d143d7888d114217cc2b78644a25328d4564912f167a29f475983e316c60f24598915501421bd45ad877922522d7c304872ea2ab29f47598ac91b06069c76f512f94fa44ba8a9c24522a30bf40144fd58f0a3f52890c17d2241062e0c4818b0051453e0c881f6a2430f5c890511182f205fc8884fdb841a3f6a8a6c18f0389452e0fb835b05d51e863d687a0a29321bc42651478e961d4c39751458be6224e3d28892a28709bc73851418d661d9289fc621094544f637c83bd0ce319c43b2513b841244e63c28432a26f188416b513381a244ca89ac04b046d44ce30881c7059641ac398513194fa081459e912f9fc62d6a896c17d079206ba895c3e30eda1092894ca7d1fc62cf43b981fd01aa187487a901f07920f8c2f18b3116c61bd43bc872ea24f035408051259fc62cf2891c755077d448637583a8a23f1e0c2fa511d8bae0a3288dc78320dd44663b69114a22f1e143295115884a1c64889c8951045444628f8b56a21f1de483750c98de6063c864510d819a052c0e0510b88e2128a884c7792135441e17182e90c5e0a422a0c7790a8144163ef8838a2073f84880cfbb0f4d43fe84c8176a1fb037425250fb8ef214ea87cc6ff0a4143de11c834c82f705ec0d640c3818602e401450a58c36429287ac0d521e7109485a8100a1df1be487750f181c2043a877c19106060f02875c61d21d543b613e8732a1d743044518642a1d321b43e350e78332147a463c7190f9b1f3446346ed830a1bb41d450e58d221ca2871c29305893f16238847f1f8a2d5a870c05f0499437e31480e51ebe04342488f4ca1bb))) (q (q (ReplayFast.packedGroup 6 0x33fc22b84e51a21318e0258cf90aa608d25f1d255195649bc6318c9917c6308a62ec5370a7216542c9926097c731741318be298bb490c93880370aea095c62e902901e6483c3d2883924d5326664c8c0a84930d3c1244c9998c6173492a924324de49c401b8cab0aea49d464c8c8909ae328c90c8cb8a4eb085c2ba80370a6e14e493a8c8b206e095c6265275887a17342c98c8919463cbc226870b105e1e2c65c87d3073a48fc3318c78a4e720e43d2920e98c749549218c62a4e30a9c14c8c72a4df4954921926f0532318a937c037195615d49378839089a3222937c53524aa14e42ea848f003e01fc00780370f4a02cc0cd814d181549b6303840aa4d711346775269824a0532933c03919114996641829d18c5498e25084548b6b16d4418526199fe40dc62e525f8bae0a428e5cc27206e30da22bc54b0a8e115a7e5c0750159340629b85390b2a164c66ccc53206e339a628c44f08cd1a1e2b985490b2a164c68084d9007214dc29a853908863f2c226883511121a14343870b0e1e314481b8cd919fe3314857831f186d314662e8c51189e42bc18f8c269a0314dc29c8c5f206e340267cc5370a6a472a62dc5370a7216542c98c5b206e33e20bdc03901661e940bd525d8bae184a92dd06b18791e3628684c48b6b1e342da5259824a0c2a92bc34f1c094956050849497d316045f45253854247ac5988fd2a477217c91d445580ae166c22a525188660e6a927c38f119d11f62e5885d10be211c41a847d00023f4a91bc2b9246d493641784448f271e4c41a524b8f6e050a464c2a1119149262b084d4a48f1c0c34d52458af23cba448c891106e1122921c5350a72490604f85e1091d48fe092923d8cda0c2a3dbc7b7247720d42235239802e034a06dc0d901b61e22889d1130e2948de2c68fbca46b14dc29a915ea467184439452318d2a0e6a917d06b0e5144de06e9136a45b3f9c09f486990d220c2914c7730c36081425a9205a146109a469c05311a5476e3b98420a147428c41351cb824e13528d2c5011699301632e8119089a20bc41c883502221eec602515f88863f2a88ac58b2161441615d90d4a15f0aec844c58b2269410e37f8199077d34863b686e92229334e2bc9222999f1df43714ccb83be42ba65ec77f2135294e9028a52995f168c6064ca7854e227264bc815074d31fe1d5900498cb0eac1a78304984b1df48e586da88af130c0038456983f0cc4151822e9837156c1274c13851e15641264c118b9a0a845964c0d869e093a5fdc34f06112fde04e809f077d2fce35d91a497df118c030846e97d300fc1174be7806e00c469047dda11211323dccc2b192e321401f858117f630345f78be717e62fa418e8119045e1f743dc8bf7028930366068c11062e0c746094c1198fe160401f8c10981b160401f8c0d197a0cbc608d1052451301644482f910fa0f5c3444bfb9856410c5f58c2b190a325c5fd82bf199613825fdcbfb180a32bc6128581007e4414653822e980b306c606833519a52fee612915f17f6307c18e8cce97f7160401f844d10721f7c5fd8c0d180a0a6c6084bfb863a2fec632515f8b0200fc882915e97f70a6c5fd515f882e106420a822f052a100c34a83949997105c20a91da997707fc8af4c25856647ca60dc31f063a3092262c11f098930462c0803f1896106420a822f0622095c60883950dae306a5fdc581007e312c20c8415089a20e43ef822f0652095c65d83950dae332a262c66309892fde0d28bf697d30a5414b82a517d244745fd522b8b0200fc2265229845e0a5414b91f318c1489e2e685f2a4431dc43648427243b20ac45c51f585f21ffe3ff87cea3e31dc421351e18bc60b0a3d9c119007a050c3d982f6992f325c8f08c2a9983487444885f2992f0bb464b85810afe330264bcc852436301c91086bd23ea47c419a8f6b106a2224343865b192d47c68f88cb4a44b17342f75221a442410e8218c4aa44711347b885eea443106490fc4150729487641b8f6aa3e3105c20c91f0a437105c20c916aa087094c63d48c98b9a2322653c29b18c1312e8218ca704c6312c8e98bd0994f486c6534f439e8611ea821cc2b2086312a90dcc4b0832106c7a452198e163cba90bc66b0ad541ee16582c10bae0a4a7f7c5cf20f63fba821c2210832106c82151d9906a19748ec52158d8206fa909c55b049533c62b0869a9983105c20c8cf123e23302908c0950525483e04280aea41b178404f8292a41717343e952098b9e11ea8fdc571064247ea903c85f108148162808a4ca407106420a8392a40314c406e81dca3f719748fd51ff8b861b6a8fcc581007e47e28fec08d0b9e11f28fdc6bf0d0d47e6882822ea3ef01fc05951f5882e10640988677061947ce20b841b23cd447620b841b223947c6336830696670f2459951ef8cba1a228f6c893016547ae04280b28fb31e8c3ec51e9957e2af41e58acaa3cf025414551e58d8606fa8f1c663023e130a3edc7db045d478620b8419060e0c142a991df802208d28eec65d0d0d476e39384028fb71f6c8ecc8890d0d475e02291d58b1a08d28e9c4190836474602f824889df140427746a7881e1bac43f41558796055435382ef06d20d2c4578807104143ce3b98675840a43ca172c22304420b92338c6750ce1473e375871896bf00a481a8b5ea23f083c88f51cd83c6) (ReplayFast.packedGroup 6 0x232610e88c8a5eb07a41e044ef897e13ba28cc4cd08fe1462979c04702994bc6110822506bd4bbe2ed8bfea5db16742e25001a37e0f5c0be9000a5d711649674d0d8c623432974c3e91559469626691a4a5cf1d3429d52e580da233a971c4cd0cf14b862d8846ea5bf132427d52dd888610fc27b52db8d1e15aa96cc225088619dc2b5490b9212242c2b5495b92b2256c2b5495592a225542b552d7a59e132423284fb03c2043a96ac31d23f14b4e111822125014b460ae84fca59f132427b52cd89923d9a965c0f103ed4b2604c828ea58f1bac1d252c5a58a0e341c08a5ea58b298c1c38af0a58716fc88352c18b7e193a831d0e120c54afe1d5828ca57b1a9435352bb8ed21a9a883c6030c9d382e0af8364822f045c8834dc18e9a1d6436d4da19b82368471d8321066a382a95cc1df0a393e067c08176a56f07a41b252b582a246d2959c3df158d4ac635184f09b4337046d041619ea60582957c0c51e794ab61da81f6a5571a941bd86caa55304b40fb52a782be0d8a948c1e109f92c469488b10a54b07fc1f188aea54721bc41152a182fe1f348b9529f827205ca94ec33523f14a1e81b8fc305c53f7e7ef9286a51f0e3c546528980ce093a812d02518d94a1e943810c836b024c0da46c99eea0d92251c4cb00510b860cc83c0830f01ac126417580ce4a3a09dc7550ebe1d343ac85f105c1045e07392888117108c90e86ca80df1a043b480d70a62080436488b711621f0c42881dd0d4e21fc0ba81770946045c04586e9027204ec03781870f1d4a6e1b28396875b0eb41855299898e136294bc7690d021b2294ac6a502a240ba949c05f00ba0d9291cc00d24714a462808b0a9baf0c846eb41b5836a034a941c04725054a3e1aa824ea51b0ec4148528b8b9a4912944c09505c54a1e0728636a50b08347d15283837a053400f80d2816b032420540b18f4a20e42244001816a0004058528181c60b8a57fd28107ba0f1457f528195f60f44583527f81c6081c087527d82220be293dc65d24f3046417c5277801202ca7f7c11918d9316e1a78c5b1819232621e88c8887710ec7f74b5f85ca2d7a8cac7552329454e11291529e77159c79d50e78dfe439a875c77321d5425e1ea9096a1eb081487a50af8b3a42ba641c3211905329e10b8ca6a4eb00e42265201882648027cec4131f3948be150922e97cf00fc5f351bf87ae46fa895c1ff225549c63bc85f4889310dc224453f841a14fa44ec217113949be0228fc6a30f0adc8c344578266115a935c0e5201d499e0ef81eb021949969329267136a0f2449e526787960f8c4955265934e27341eb892ca4c308941118403081606341e052558ae622b2917c0850b9a09e290cc57d08994856883828aa417120c07484aea2d31aec8b451cb8b3a167c3b251bb841246ea8dac6a5069546ae04a80910e6546960c7851ca24b176424750af8ba2160c2b5406580ca07da83ec26523693f1606e8621094d3c266a980fb1b09374e10380e103ed37066e98f09066a37026e9c31f063a374a7a7cc4b04aa2f42797c6710615346629c80e503ed345610181749a2707fc102820313fd343e286878d0a5221dc42e433b85de0cea686c62d0ad5129606b84b50c361292685c095052134063a687550e5133fe3ba86da99e714d48924c6d8cba0bda628cc5118d933be27291e299db046418e844a99d319ac26a4ce58266136a671c66d17f53376336869a99b33f9c0a24cb390c622c264cc58d192b012411a4c83823219747a791fa98eb14dc29c91ca98e714dc29c8cd898db322c29c8537206e3132634c1bd16c5319e1a78f3098c70cb490a4c5d86c2093a62dc0190611302e29b85391815310601e844d105e044408c82f72356112a611c6950815302e6629037189d2f3629b853917b640dc5e64bff812a0a3a5fed1a514f12fe629a8539012e123a5f6c3fd01a52f8e5f784668d0f086c2b7920a88af1d5c3a78687181648bc605868708ae1d3c0f38be317f2422c2198bed20d6308a5fccbf917fa1c2c8358bfe9847346468a871119c92fb6611870b0e1e2ff45f68ce298472fe4689870d19ba2fb615c81bd08152f8e3438cab0ebe1d3c32685331966325431e8bc08d0f115c34348c9823e198c8fa4687a0362fb222bd25517c6115c60592670a6a14e42ea848f00fe490c6558c891f8a20e43d28c2f215e49940598c83034e328a22bcc0b08ae2f8c92a924319561a1c6148c41186a224462480390b9a0a84042856f1e5e11343c5882f10720e7442d87a5247e02cc6188523098a135c61e468788ae4954655924311921a1c633803918da15bc22688351112308c62d906b18e9316e38586849847195c67c8c6920d6196c65c468799561a1c32b8cf918ba308a4fec39d0f151a1e4648cab0ade1d5c3a7875b20d61ca436d89fd18c61a1c62d49fd8b9a0a8410d856f1a0233b4679870b13fa3dea631c4370b9a086c6314c5d8b9a086c2b78c5d086e224462d8d0b0cb6318e83e844898bb1734150821b0ade33a46808ced087a1c2c32d8f7a9193490c6558c230d7e31ac6758d0f112310dc44888c8984741ac65c44579956115c2b98cee88af115c01c8cee88af32ac92a8be324d6308c623845720d6346222bc82f18c6343421e924318e6086c62e85350a72196c3e985c7091e005c417885b1076012c11a854f1f9e)) (q (ReplayFast.packedGroup 6 0x1d485a8102a7b31e0c32952b182a6140495853d78f024a1284cd09926cd4f562dd85c10ddd4f4e3ba8728a7a311648c742ab84520aaa9e7c6af09f94f363bf853aa73f4e549cf826104b637529e5c5d5091d4f262d48764a78f0b94014903500be0ba29e2c22105d54f0e1028e1699d3138467484daa783081421253bf8a9e156430953bd87fe1844398481d83fa0fac05492a0839b174c30941cb839a072c40e535f904a2084405881326be0d2a9ddc7550e9219329dcc26f045237929dbc5b90b7e1bba364c15f22d23d9c0c386c8a76b0e6c7b653b3847639129d8c6d70e614ebe3a487530db54eb634a8cfea7571d543a48650a7530e6c1b053a7a26e44fc42887f6828f1dfc2fa4141828e000c0a053a58b0615642e98e5d0b894e760d181a71b592dbe21f939c959f2b3c5b753a385ba4e2271cc5811c714dce2f19372a6ab08049aa52df8d664b7a95ac37b25694b3e35992cea1fb188487e53a1806648628d2c6f72349434e37990d2a54f1aec95341878b5a061a8ccc6fb2331460e1fb918288e714b423951f5843a47d2243c51b090d452e20d914aa73f39441298dfc96232c44532539d8b4a15aa9cdc5eb1ee33dc4222539980724e5e939844ca72b3a9c6f582571c851b1636086c30d8a3bda70dc9f3122a14044f04e0f9c1e428470d82991b154c7e98f8f66a72737d48fc8ec2a72311648b4538f8a022eba775cdf91dd6095c726538d82ee426420f538980be4e229c5c1e90a3921de2928877106534e62be803d1a714d966c482571aed48267308eb89ccb37d477082571c9139866f682571c8938ee1c58aa28497169c1254e199c764d9a6b3ce651ace095470e4b6d82a2054c5b64de19a8a3a9c12e8e429a77161c9764d319a7638646f08d309a7739846f082531a7539866b182551cc1378612f82591bc14286707829b1c35410677a8e5f9ab2098c6ff4e3b91464d8a70bd0bf11464d926efc08d2411376601c8ffc9a734284226405780ae410269ac223043e0b0a697c57d1c7534a612f8d329a4b376469a8d2f1a4a096c6944d359a6a09841298d389a6b34d46b04dd99bb2099412c825f1bbd376672f8dd904ba385a72fc26304aa397a71cc5790ae638e2793c5750af6160479353898b4e093269ac2571a693e3e7c7857f0b023b2a9c3c03f2489420e1b183729ccf39e414d8eec9ad3399c6ab8d691a4d399e73390831ba9399e13182551ca1387e6ab82611a4d35a613182571a65210e4218d691a56095c69b48439086387c12e8dda908709541318e6688f7210c23d53859ab2349c14d8d3ea707390c6a282551bd54e066a98e4d04aa37e29bfcee3053639d29becd531dd60974726537b9d8e47e46fe4f698ec21d543af87591b6a3da29bcc2dd265d4aa611292a8a6ef00f47fe53758a2e124a8a2c5cd054202148a280aea6e715e4716536b9bea0a9c6c1429f853e4daa9b8cdfd1cfa0a6c77a536f9ce60a6c6f7429f853e39fc14b8dfea6db176c31b536b9ce23aec14d8deca1471dcc85190c0a6d3080c48a53678ee6109a9b2c7730c851b067518eeb0d823bba9b1c7730c7d4c1e3b9863f114642fa957c0bb255d325e21a93071f252dd60f081ef02112b9e21f8468959f2b9c1e583e3159d2b9e5ba83c915cd221e09884dc8a231ba40bf85230a21207664b91b4881f103c352836f05de221c408881d26c346d49afc1d1074d4d763059338a6b7088c10f82c0a6b3292c1f48a2a80df0e1c28086a302a601ba8bec06d22f9325e64b88089e673ccc8905357879e0f4456d53438ee24d0a8d1d21d23454d5610181fb14354aa69548028a6a70fec3088fe4a6a30344979534fa69e4d44524838714114d461bf838114254d3e0df8a2b071a2812948d2910be94d361fd8fe4944328841ee83e31431288651083db146d4bae3ac92eb1a194d2e7ba923f09b54d260a684e0a68f0d441e053459f4607841b150e58eaa1d3487253438ed22e4a1d6c7610ebe1d641b281f7075a4aa63b0875f02524aa285ec20f21794bde3b88422977f10fc97b4b6f95aa2dbc1eb8b9297772efc550850117754d062d28462a67f19b418452f788824bdc07284ae81171dc4045533d8eaa0acc1de8f118bb60a4a77ec01f06153bee18c8efc9b8b3c446e283211df54b4696e92d0a6770f141ed83dd15a14c160f09304a64719b499153398446087c16253378196042a99ac2c7077a0a4a999c6991a014c3e0ff83db261e456c0d4515d83fe0f6c8ae930ea5ef157497b5331812602440fb40f1801a003c078532f8bb60a3a996c2ef22a14cae04d81f6a65307ac28e532786160d924c6c1df13194c9626d84e10cd61a6a991d2d909b94c86013802521de40b2251c44309454c7e0af92d906c94c760f583c085c3088c11289bf05c2269a980c1e126013cce79991cea637053c1b2531983323e6a433c86710514c5e20583bca62b1d543a6872ca62708ec8dc53118e9a1d648ff530f83fe0f6c211530d8ab6158431b50b7819242da985c66d1f253ef67de8237008a042a555caab15520f245774aab87b60f14555530986c20d7c0ad824ca60f065414752ff8d221d543a692fea60b07bc0875303872e4a120c4c0c90216043493381890382010c8e1530183de043297fc6070e514bf63aa875905fe4bd697a8364a5f7077c21952f98c0e193a97bc5630c6d) (ReplayFast.packedGroup 6 0x1bec28e45198082500a0ebc48b0a6214b45d2846708d201b42978b9d22d22da42d8804d0cf6073c0eb873b152e0ddc28c86af175e46b445b87c302e6131c67245198a6214bc5ce852d23422e9228bc04d0b1232c402685850e8a122c02685890b0a14c43278bac895f1f3438b448b895e417c24544ff8a2e444c97b44af8916146425784ff0f0e12345f045bd841a10b227fc48b0a5a14bc27f44af891614b429784af09ff12345d944af8a3214bc24587830a5a13fc5da87871702145c02684af0b1232c2257c52f0a5a27744ef848b095e1d3429e8b5b118616f228bc04d0cf61d0c0e7873b0c7a145a28cc48b09fe14b42978bb30efe2eda27fc48d091512be24585190f0e1de43bf84ff095e14bc2968bb717022ee4026867b0e861cec54d8be1113a16c436388b91056467c5a5489d8a5e14b45dc81cf03ae43345a58ae3233e11bc09c917d104912be245804d0cd61d343a584ae8a3313fc026866b09161d343a5852d0a5e2ecc257c459095d13fe026866b09161d343a4847f095a2f247a644af89fe12ca245c48b08b2122c967853b091622742968519095e27a44f58d0d096607bc24086b70ad51466026858508cd12be29d852d113a27a44f5848b009a146460e84af095a19ac6864c1d88b2122a28cc51900992276245847f08b2227228cc5890925122e29d852f13c2278c2968bb3009a307428c847f09261624686900709153076296852f176611fc296852f1766116c44e448b8df615ac245851e97c314b42978b81071a2a6a5d0c47f09251d1631e8ca88a4b1abc7e44517884e487436344778882230a047c4410b121492026c04d0a76023c02684770e9645fc0f0853c891b1d343a593dc811f013423b85310a5e023c246877f11822e82246c53b009906b62e18652811f0134794808f196e1d1429881d5039e1cec297848d16ee43ec29d90cd17462a4c3c18add071a2e7c1f1842310524c1c3e5870b035a04cc270448d809a230423b404d89b22f8423b804d0a5614bc2218c1d08d2131c4f084cf099a343425684b3091a145c0f181f314fa138260ec44317c211dc026852f08b2116c4f086fb099a34342b5848b208d30260c9802897c314c42978b9d253211da5e4c1eb0956148223bc4d90a5a14bc23b8bc917c243ec5dc4be188ee3ca4297852d17922e040478cb70e8a073c29d8783176a433457183e319421c2c9834bc988ee2f2422c85310a5a2f8487d8baa97c314c465b808f08ee2f2422c852d152a433456f8f2916f21d140ea81cf07c614ec3bf878309c22ea45d38133071a4bdc98388290e1644425e4c53d03c213f45cdc74b0a752d6e298852d0a5e07840f19021173618c622d8631096511de29689e90a622e942978bb30886013423b92eb096607bc35b8fc90eb21acc25688c3890215aa257c4ad095e1d6427fc1ef09fd227625684af0eaa2d6a42cc19921f11bee37b86fb0ad5211607284b2907f167c359856a8adb1ddc328408f993a32dc2b8808f190d1526298852f17424f345ce45258baa15aa25bc859107d11e619891f888ef14c4296852f176611645d2445390ae2112052c45908d101366438cb7009a15b464e808f8a5e1afc22288690a05013665b804d1952160c2c3808f01490bd619a814083b7197418f82f4814b15b44568be1179200fc7e9408f906a21e465894011941013665b8ca9014a15b4298852f011e01340308445105e20d441d887908a6500467b408f8ada4934a0290270b0e30b40528f4708ee01b40ea81cf03b64fec91584b710721f7c23c80ff113a1e9c14d808f007e48ac41c87df1f0a20d443c88890f761f847a2806d0ada1d1429681d5039e076c23c80ff0f561e9c3d487e310163eec40987c911860b5c44e85e9183a302469c85250d1206bc2a4865d028a050495a8007071e090c1344c1d866a302244ed22b10721f7c44e8c08918700fc7c2873f03aa173414d827b21222fa223ccca718110296a02806d0e8a14c429681cf03b61cec62193fb245612dc41788391e8e1eec3ef883b183a160c62290271842227414a863f11421ebc07f88c3014a0a64151887d08f231c46708cd118fe341a622c5310a5e0134030845319f93076621922b105e20ec41c87df0f763d1c03685310a5e311460e9027009a01842298cfa988b1d14298852d039e076c39d889d052a18fc45087af01fe230c14c80a5054621f4637847919be33341d590051a09310e6228d170b16310aa02c0f30ada5012622c5830b0e3112a02c53109724fb422254018a5a5002a01c0970051500638585248123024404b8f4c88ef14c429685cb08ed4ffe0d18526a7fb049c01453fb8a6248ac9f684b8896f14c425b42f78cc60bda9fcc77b085d17b638685770bd94fde25a8b44a49f10643588764a39b080403a924e8b7b473429e45b78b7a16dc2b553f58e9a12ca35bc6b709f945de1d991768fb715fc3ed46738ce619bc3b253f38d661d9433984fe896f48ac9f684b6a7e30ab47ad53ef8b46093a25ec4bd27db216441953eb8cd2199c3b251a3840a1dc48d18426a7d307f41f580a9035d146637b8518a7cf1bd41e0508f8292052c81a4cd781ba423a66accd719aa07da9f2c621047622d2356c6ad0d5615aa321c61b096a190a9f1c6a30a021b2a9f0c6af0db54f7e35793dd88b23f240f784b2a7b7170c66750b5840a)))) (q (q (q (ReplayFast.packedGroup 6 0x66c829511181960b02885d10b20a524e649c89f8a217227482849dd93ba275202bc5cb00ad43e60698e0ea1c708048b047b18ede035c25a861b0b661ec286fc357049d42562b3855508861a6c26c5053804e005422190529c6f1d242194e158ede16cc8e64e099c6e382418a8e14a1231dec1f892fb1f2524e649c852313d5227e8689149113d417e35792dca0a7053426d5051a02e2b9a498d0cd1261146e0c7851aa08f3cdc8ac4e0d87c624ba599c92f26762cca6d1cda3066227526d1ce0d1b460c6c6ce4e0d86320ccc7065007856a102a799c3d71e653ffe9f684ba9fdb02742474fc98bbe0ecc1494fc7a2fe14627cbc43f08be485c59e4f818ba2174c3b24f27a6624b2a604cc09086538e622f8e2b8d764c7a694cd291ecd2f863158be09c53183c2ff856a9c2f0b6c8a7925e9c1710141604dc39ff615ac2eb87329a5f13845e184da9a534b649da4d1786b64ab2683c3010cf134160c5820703ee043405b8f3c99fb17442eb90b299e315446784cfba2ee10ac3b24cf7a27a1142672ca9b19c304c47b34cdf8a7a14ec668c1e30e9a1cca666c0bf058932de2588186996310141654ca78eb21d343714ca19e4e38e4715856f1c511a4e34686930ad532761fc8ffe990f132c59e4c7f87d22dc2638c4ab092d31be1568f9e988b16a43578462988706f49794c2d8d620d920c9c77d032530863be93110ca5307e15a9184983b10fc22f92cd0ad530260f182e897c31ddc3294bc9897a11125e1c66b011d2ee6165809505852ede01e811902da492a5dac74b0eb2194a5d9c60905852ebe8d593c6975b175c15b86129757061c79b8b471eda40da5d4c03d20a52e9e28081531f024ac25d1ccbd00f92e7e314934097031c349454b6981c60ba25adc0e50c523d3259ec6af09f52b8e303865095bf175c15b8d0a95bb1df42e19066954f075c9f0489b913618fa0a0d051028122ee45d8dff0546362a54dc6bb1c152a5674a831d1b752a4e1e882ef22da46dc8a8445188a240da4efc24f1e92018c39949dd863e0cc419a8dbe93ab275418e832f1e0127566e583171b851fc63f88fe0939f0f2486049c982fa0f5c0d749c38a464a824a9c00f0082011487149379fda1a6a497d1e926764d5c56648c3854647e245bc82910a212d430d80d72216035c25a8829104e1ebc44b81010c86028485c48af8a6e450244ec0e30e73081c39c48618ce20c32354c7950d5120f625a8e16905715fc60f48119cde3a1c1cf8e96900f160493a480180864ff23f6c41102a21e6a389c67f0bce1c4a3ecc76d02fe148c65d47d581ae425425247cf8d6a1f361cd83628f871e1421747b58dea3f923c8c3fb27f11e1e1908e008e8b4efc81d4743841a437a125c24b1e92194a005c3d100151cfe145809926551cee12982551a8919966948e428a930e4435886e28a5b15642b0830b26110bde08f82f68a571d649c4836282c305840fb4521966202b228fc223043e0b2228cc49527961272117c5731a5d02ae01b822f0fb202aa28bc38b251d13fe5538389172913f62ac85510b8913462508058898315742aa85c48917157c2ab85c488f7088c9e244519ece3cda207d169030e4a9a1d2c62b0ec90dbe3588360869300d40d080b28673007c007814c83ab0dc411d8e4283a34e746b781a51afd072e01c84468387012c7e34183843602143c440578432015a0c0cb3d1159016623d922a80170dbc17786a50dd61da4340935f0916072c40088b1117e22bc19d8339252e1b1c38a81330076085c2b78349102e46fc7cb83a7074a074c0e881d502f206040c185cd053646d4207880d102218ec2c8826304ae002c09f87910f69002e28081c30016210441e885f00b21f520e1c451126e270c4a9820907f2070a228cf2909a1002e00588610f9e0166260866480171fb4005827900b2188422844d1925e446c4e443498d021bac3b482ef06de122c35288b10d8e200419c880b04ae0d220e5c36f05de072a245c80710264d820ebc69725b5073e20d86330ec9064e8168652809b075c298848b0a5a064c7948b79009a19ec39f81cf0e76433429d8a9515be1dfc3c1877917522e9c5d5838d07c613fa0ebc193009a145c2aa85570b121614295854903be078429d81d70e961d2428f852109a213f424e846f08c214622a4c53d032514ae0c9853d0326077c0eb852f03264334245853115ba134402685170b0a064c233846f00c216242ab85550a761d2428f85190939145e0c990cd091614c429785170a7a0784295902115b914ae8108521832643ec794848b009a19ec39f8531039e1cec2978b7717462a4c1f1853b0a921e0c1c684ff173d145e0c9804d0a2e19a433592b90a79145e0c9848b0a6214bc28b8521098e273a290c1930a2e110c29e81df0df6465c2b545178a7a077c0ebc51d0e9214ea0c9c48b009a14c42978b9d0a2e075c22f81930a6214b45d2852f173a2a5c29092df03d23e6a290c53113a627542b5852f173a14b45d284c71ece2da42d886fb0cf61cec1bb8521175e46b44588807256a14ac0cc8b7305de2d12295c9d513a61d0a290c4c70a561abc36b917f178607a47b185d90a41065e0cb8c08832714bc298848b173a14b45d284c703ae11844ea89d308de1d140cb81930052010c26d47458a5e14c42458b9d0a5a2e94263851713aa274c0eb845f0e87) (ReplayFast.packedGroup 6 0xe9c9de8922874f27544b2895f07b607fc4b787731a1e108c4108813177e361c4b1817d12c20e9c3738d1512d5361e112822307ea10d24b0c95f177e089411082ef12c225ac3bc8d150ea60d940f085f49a2b2efc4c9877924652efe4c989d512ca25cc67f892307c6257c5df882910421f2c409890d12d20c9c4b18405237e34544cfc1330642267a486c9d512ca05fc2918dd1121934564ea896507c607fc0be81a901424d6a687c9d512ca0dfc4864cffa19a25aa659c0d126b5264e4c989730cf627544b28569044a155c110895f0d360f744b5877f2382248c5df88211046204c44a8cb312d20c9c4b185f5237e0bbc0f08c2d12c132ce2918d0e977f27544b2919f12192ece112822307e6250a4c9c96f177e248c4fc83f50e4e258c0be89d512ca2ecc3b9890d1326327e050933897e71844164499393aa25940ff899303521f24411842306fe257a5dfc3ff13f12ece4ea8965044a088c1e1843512c60f144af4ae787f6087c1118bb293f3087c1118611058527d61108e4493e31dac2f4871493d7087c111911093cf0cac70449d59e5225aa4d7c3b903be38dc1dd49a3827224324cfc225043e2754711432783320c9a4c9c13912bd0bae31782ea9317246c37086b10725261e17e83c092f3005434a875327aa33fa4b8c3bf0eae4672498c3bd0772249e2ef8bfe90b34f8c65992b08dff29ec2f48a7e8a5718ac29545678b0215cc6fe45639c8e3b1c12b8dee8aab00f42aa455d9ca6095c6ff4555a45a1132260cf2d1d79110e00a86f90dfa16da21fc31f0fb507460e88d86874b0f5c59f433b83fe07f45224327844a088c37f83c084d307fc0fe88f4846f18a40d6c77d035906160b4816d1aa5009e689841e80471dcc9024015830a0054193401d8406426468a401595ce405c01180270dea09a411b801d030a267c751855d09821af41d28e8f181a0054940900b07563ad41ef892684d3061464f899f1d4609a431c8ae71936130421f9017177e39742334237804e2b9c49883f11fb6405a013c4c10d7a06141d28567004e25e2011c4c10d7a06141d28993052a09a431c85550046158c3098237052237e47768e8f054a0eac75a4237830a0cea00ac555002a110c14a8237030a08a46fc4443830a0c9a134c01d08861574127898b13460074221855d049e0614260898b135e16c44c389e70d7a0e9442c899f22a220343f282690476442c4b849af830a264c775498b830a13044c985c31dd521660368ae6888713044d7885909821ac4221891b8efa47fa221c4c1135e0e44498843f08862fcc4cf81851236279c4c5820302a62b9c193806d07b24e324f1c60b058526be4cf81851d45267e0c28db4930f417c260473b815209bc6bc46658e7619924b6c6b106c5130626091412129130621f84c108cd245e3bd9284907b0fbc4a148099cde37ac14d8ea890070e0c1c781be8f0739bc6f582991af915263c186508a3716cc9f1437b8bd239fa19dc99310b9061621f8443030a13e40f092dd0e9617d40a7905f17e6009c00a891713ea267c1bd84d909b619ec0998e050a3627e40a68987230626bc17791b51012200c19d83c51fba24c228dc443030a417c26c85670aaa491a239c36b2625110630d883c830b06144f19053221e470484a4185a0a60614706910f2129061628d85670aaa158c2ae84432382245c4f584d909b6387433d8695130e442c49889f912da1e0410486e908e60f0c1fc83ef037a25544d7826f030a0ea440988bf08821dac4f885c30a92267c1b68a92888327ac4fc86e9088242e438a4e1d8a36110422184d9238219ec34a891713d6261c4fc8e1d233e1ba41ee8823112a1c542f184929c3b1db44fc486990d2111a706c9f50a02245a6f3c2cb058a0fb41494dd187c645d48ad919e88e71e04219440d881a11cc414912a9b9f1ac436f4d858eda1082687c6e90eda1c5a225c16d08951f763ee8df890bb399c6fc47dd9cf20a646c2447d807e160423e43a5874a06fc82991c1130d0e961938229074911f63ee878c874b264c1938441088638bc71883a51c3a0f941f38d0f1c650e964c98db51c26264c2218e31088238bc61f8e27064e0a542b385550046158c64d8e3322da1e3442e847d09b2211c71a91fd1fd61c9c6f386cf0daa184c60f9177074936d64c98db51b9b37e41298e4c9b6b442c6da4b338d620d7a4c9c327052a40ca4bcc30b1d1d253e3c98444928706341dc4327864e155400a823492730c8c5f449219c1a2cca193c32720a6110422184db037a125242cc43f0dae119a193cdf910b23c54915882f10b6414c2218f1b08823c5c573801d002a3c7426d878d064e3bfa42cc94f1bf2110422189211286249c6e6899307ae0f8c4bc893110b23ca449c91f91e49373622090ca9243253c2b385550ac615746e6892107b624c479489549b9b110482880cb0929253e6fc8ae7003a00542208dcf129e3c8491588390fbe2fa418b832f1e060c9c6e64dcf95ce007400a84431e4648ac41c87df17d20c5c1978f05064e373a4a7cdf90882146c6e8850d129e034424a4dd195ce007400a8f25245620e43ef8be9062e0cbc7838dd1064f0c9c8e49016a2db11042218e2f0a1a38c28b0c781085d453e18f8ffca2931d4c3a486dea14302844e2c5e3214124c649889c4a283181c2208492a227170c23349319262)) (q (ReplayFast.packedGroup 6 0x242610f8223044239146f68e71241209542e7808d1a8e11947598ead09a23aba44dd36913810f2e49f894883f325ac0fc88811212087c111935b0586124475841f9913607e44b5888103760894110894912ba247c4a3876d079627d411d894515362534297897311d2081449593c092e7088410f85570abe446c4e192089137226c4a8492b90522084167c1bb0826089411082231c8a39c4744823b05a20b3c1d089450d4e077434e931a921332cc932489b83f24d6c06889348c874da421244ed81a224aa0fcc881134607e42768813104244ac4e044ed910225ac0cd9265134607e44e08951135a44ac4118895237e1bac3b684ed13361c52276c19b004a087c009867b13060c7c4cf814d1b3d07e64d1888112d6066c93281f91292251c0ff912b02fa20a441088132242088472281bb08260894110823b059e251454d894d121214bc8b741f9934622044b5819b24ca06ec86b8d350bc63adc29181f91356269c4d888c103fe187498389a9088216cc4788cbd136507e60be85e30376089411085231136271c4df876b118226e406e864311323eec0fc8f9d12e507e60dd80dd0ed6187420984ed03f214f2321c1bb0c3a18fc32185b311ea32f44e544ed8a62212c353879909da129a44dc52302fa1bac2f181bb0eda07fc89588291042208c4138813112a225c8df91210e2a226c16889e5173623044f6489b843e08846ed831f11352796428876d03760894110823b05a20b3c5cd89a113ae2a6c2989201094e279427686a697371db410f82211cc218fa4e1ccbd0b89268e440896b033649944cbc997134a27dc11282210a7a07845cd8364932f06ec11093b292d725ac68a89a5044a088c1dc818d127a06ec11d8881139a088472283db132125ae112822307720634440896b132e24b41ee8924932f06ec440822504460ee40c6896b1a2a265c11d832707c626fc29182211c9d266e111821f23c1265e4cb83e3125125ae44081bb133608ec4b5499b844a088c1dc818d07761b9c68a8327043e265c4a2899b125207fc29189a292d7088468a888112d60dac1c98e5a93471f645df911892d7088410f8ddb113747e473148818376089401282210446004c4d189eb110234dc4ae823b113620f448f89c312820fa409c814d1b4d226e4d189eb1a6e06ec440823b044a08844a3896b12820bbc72b4881837634ac30e85570aca268c7ea89eb0c26089410f822104462204193883d1a2a266c49489a5128a148c1f5876b0bd239a47108257113522062ab856513463f544f5861319fe06ec695861d134627ac209822504422a6c69b895d1212251c4a6876b0dd614bc4f189590d46220445985b3071e4f8a4f1c2250442278a69bc5570aca268c7ea89eb0c26343a695c5570aca268c7ea89eb0c26087c111829f12ad3456112822104460eec1dc8753256d343e10f8223053d33fe10f8223053e25124d1cfe31345226e44d9172992f08248a64bbf8bc6028416449e387222cca4e1c5690aae15942af890a934727dc4d18983044a088c1e883e9135a20f449a49a391fe006c1108013134625444e18b1713c601f469b49e391fe2c5c00d821f0026278c03e8d2a962f01d448a49e38376006c009823b04a609544ce807d0aae157c4b38d5d072217124eac2551a8d270e10f822313c5268e4fb89a313de0a540108013227626f6069895e93470a542ab85650c7217a43098eba932702844c94973932e2a6c4de496f92de25cc4a383e5125525ce1e683cf123d25be4a0897707a624924b5c96b128225dc1ea899092d725ac1e883e7128d25ae4ae83cd136925a6112822115362ccc70d4967843e08846b4496580fa35a21a2c295043e0084111801321f10d0e3098e0e85cb0e8c1a18345205d06ee0dd822104463dfc172447b8d3a0d92172c1bb25a60b9410f82210446004c4f7847b20b23eaa23dc2e511fe0b940dd847b12c312d44e948a3a6c6228c8ed493f8796251a1e4c93f123e0f244a3493f878e0f7c4954923929227341ea89a680470e2c2d98022921b47041cd48eb840a110231ac389216911ee077863508f50b960dd82e50442088c17181e30e9a17d20ddc1bb21f625aa1d3cd83053237d20ddccff074e27544b28923134625cc4868407064e25a429189610376178c69041bb874e24fc0dd821f0446383a0ddc961121a0e9c4ea88eb12ce06ec193840692cf0e9c009802111d6034c884896a91d72c5c06488eb12c225cc0dd896b12c2268c1d3893f13aa259488d88c112de259c2f4844092c327544b281ff12d6433449141bb92e625a44ea89650142268c1d3893f037617a44b789610fb2248a0ddc9d512ca1db4050890d1346270c49181bb0a7a25aa4b1c31d035124364d183a7127e087c111895f121a0a7a4afc21f0446462a486c9a3074e27544b28225043e155c2b28223014224344b786130ee6325c7388e891bda258c1d08b171246257c687831d261d2c5e887896a93470e9c49f89d512ca0f644af490d921a248c4b0d11b12d524361d380210026066c069911f12d50e9e10f8223074e278c486897312be343c4b089231b0e258c0be83a70c160f0c4ea896503fe4ce4050841f10521f2c4d181a8921b2584381890c9327178c99c490d92e6248c4ea895f080a243419389688a3f0344305851e92c32c5c1d34423818e4d721d3c993177e) (ReplayFast.packedGroup 6 0x35a402c811f0e46089400d801300fa08f41cb8a9b2136386c77543438376087c1118959037e4ee44d9423d8d2a047e02c867b0ad2009400d821f0aae088411180130d360f2c6b4807d01e6047c71f8dd5047a36940a681bd1c8e35dc403803f053249ca11ec21f044237541128e410aae15a434d8d690026006c03e8cbd063a260a08fc1bb0476087c1108d690026006c03e8059004a08f40a681b9037a047c1a183932602265a1a1c059043e155c2b282231f4a0fe41a18944847b06ec11d821f044235a4009801b00fa32f402c85570aca088c48a823d08523e944ba89a50dce04e449483f907de047c4a28613132a2684137837a8dcf366c12b8db6847b087c1108d690026006c03e8cbd06ce01641e183931136265c4e0841f104622544fb9301019601641e1896b047a102c37389f1023e27ba4d5c03b087f197421f49a3844a087c11089a31bc60c7472c49a3844a087c11083351bad0fce1f9814c90ab046432e91f48e870dc44ce4435886a24441c18974886b0ddc1b5890e867b063419e82952236032402c8021218a1464193843508050e9e1cc83730f05047e06485c3040e0084933811f0e86445c3aa85c31842070426b82fb8a3a146208fc18d067a464c00d8013074e2e8c4d185c3052a18e407980590ad2089401280210442100c1c9839d064e0cfc54d84d50a32127c25d885510ae0444418811f0452260a08fc21f023e11140e585731ae9047e112821f1c4a381c08f866305f5268e2e1821f133f08849cf46af8b861abc667499b8eaa194a4cbc225044230b2321c5530c85261e1f08d849243107449049738786368a3ecc3e30fb11d0e3c2874292df1bcc394443b812a10ea4b5d26100b111ee2b4847a92bf06444c349479e9e30aa415c037105508be2c0822e92471e147c348db840a4d9a446c04d192520f600a82cd037640d239ac41125291b1635992d68c87156c991451f8c563da224cc3670d8910ee99e92ee8437086c21d447b8d6a3cea1e2c3c526ad11065a39286886b0cf40dd8225043e088c41e89ad2772260a155c05907860aac4c143a781920e9a211c6651baa37ac12c8d26879715a42ab86d70d350f269bf8df4874f0cf410f822307470e9c73a433d884625ca0c6d0b7031908f62b485570aca157c4aa418d831a08f2138c87500da3eaa11ec05907fe443c4a8418d80b20ffc0dd83fd044a460c0c682cf0c720f0c10f822104de08a4139827111b6269c4788dd5040a0df411f823d083e20944028def044a087c6f48059078608541d18d9b067a06f432e857d1ae21f4c41792748747089410f8de90e06016410a8321023200f470087890e4e22346ff82e58af217aa167c1bb12ee09bc4a0418d8036087c1108223002606346f28e3f0593095403e8d3e831b08948c1805907fa447c862898300b20f0c0dd89ad1382274c1be91370fe63eec40a88210c86107c39a90da80b306ec111896b00b2450c28f818c83f3181c24c418d831a07e406481f9031a081c8a68495031a07e40108565218a123a0c6c1f9031a3f7410f8223124625ac16782c900b206ec20982250442088c47489571292035430e82050ee642fc7388e45190220841d083a30f320b9443f814f08f62512164c05912d606ec111914280b325ac1128223031a10d40dd821f132e23c41e48947059226c44b789a707960a7c4af8e71040a178c248827304e2110475680591d610b261128223031a10d4164499783f20894111818d086a087c064899717e6251a4cbc1f9019225ac4af451f83f2147c4b9d11b12a10b2610f82c9128e181c14f44ed9af20a5c6b842c983f2066c1128223031a10d410f860909da0b224b5c1f9031a3f744b5496f831a3f740fc496b83f2063488782250446063421a89ad12d60f144c1496b83f20894111818d086a269c4bd83cd196625224a1c0250026053249fc13911c907e60c690fb03f1248e161861103190ee620f877106ce2ccc4f941f983f206343088d3503f325440fc82250446063421a81bb04de26b20fcc18d0042004c1dc81f91fb60f24069891f044639c46bc81a71cf522062d891cc83f30ee41128223031a10d41e481f912910f264fc818c87730a541128223031a10d44b7893e83f30f24738418d8042004c0fc829512460ee44de90cf031a07e40dd8881135924fe1118e70877306ec0fc83b9110309bc11189231ce10ee60fc818d052a155c2b2896b0c26446c4d6418d932e089411183bb0e920ee40c68327127e220484d890792e624d2440c22504460ee40c681f912860284440893f0eda05e41dd86e71246087c65d89070bc60a7a483d1190406241a4cbc1f9044a088c1dc818d12460a540108013137925ce29189e892d7343c0fc4881844a088c1dc888103be0eec3a485f51381250e491895f03f1248e49f81f9052a2204112822307c20fac4918943125924fe0fc8881044a088c4e68997078e0f7c4da8943127924ae291917485c31b9c37486eb05c124269e088fe88431db49e0912b11cd0f462f287d28797087c6f642cf844a3a220fcc88112d607e416789cd134e24241e8897a859f24ac4f5896b110215a410f85570aca08842af895d128e0f2c3b68e45190237b41298421105220841678203121524ae0fc896b110224fc4ae894711d20f2c3b6820527823204495493f91024d6c48480d124c9))) (q (q (ReplayFast.packedGroup 6 0x1641e181bb043e00841118013120a0fd41f880d311d223d44e290ea80ab015447680550e06066c0dd80270c3a035480f894100b20fb4695897c80ab009c3818327033606ec30e805900aa102c03780d5203e3ca44a8406f8ed601641e181bb11fa23a437485230bd242144654055804e1dac193839d0376187402c83c308260a541f6826900aa23e447e88f50a6203740bf86e90a463484212889f0bce20a4410881f10a23eec43f908721fa44dc2cb806e80ab1dac19380590786015429189bf13a2015e45b93c080ab06ec06a876b064e0e7430e80590786015c46e89b9137e0b84298817f113e11d402a84a5014e45d448940a78ed606ec30e80590786104c3e387cb1f7621b443f88c51fc2421c2cb8f7300df197c10d405582fe06ec06a80590786104c10a884d10a6213c3e4886f112a1fe43cd8747026e06bc843900305b201542cc8347014e197c27586a880af06ec06a876b0c3a01641e18215278643cc9e085e50146029c41488210f961ebc4288fbb026e21d47f082d900a62cb43f587950872129446f402780b2009c09e82f100ae26b41f68d8704e227da02bc2f1027a01bc02b802704ea06ec06a8059078625444d68935138219d43b3876d0ee227dc4f986f50c0e1a54394427585e204f4037802700b206ec4a889ad126a02a419383f103fa449c4f489f70f5205fc48387c927d104f601388ff04ea01bc02b802700b20f0c112822113a624d40fe817d027a27041bf89f70c12260c1b4899d0cb20ee44844659844208940dd81fd06d2267454d89e1105248040a9891486d306ec06a805907860da420f88290f5e327c080437f804e015c13a89d300de24d4138813d91c22b9c4fb89831a6a04f213ac27505e3009c47f427580de009c0dd89d312a224d413781fd015244dc880912680df01640dd822304ea0fe41f783fd00de257486389b480df016413a83ef07f2009c0dd83c30826089410a822111fe274c4708951135a260c310826f226e1fcc40a92c705de267454d89e313c2245403789f284eb009c47f8059037609c413a89f713a60fdc1ff89ad12a209bc9d3913708e21fcc8698815231227a213ac059078606ec4dc89cd07ee0ffc4d3894904de4e9c89b84710fe6434c40a86ed137d09c602c83c30376087c11089c10eda4f0441487af04e1015e4f78027a19a435c4eb80271e52015a09ec17d03fa14c40dd80d500b20f0c209821502021e843d387a91f76204c42587c9226e335c8df913f139206a413a805505e2148c09e878f108e47f202bc98913f6240449d81fd0376188429888e300b20f0c2098405138e0c9c3b6842113da43d4414882110461ba429180a3014e1f2c40f88511f76225443f87170e3204dc7b9851321fa335c2cc865900ad009e86b8901219a24ec0fe89d700b20f0c0dd821f0042004c01380d312ae02a489387a70f5a3eec413913704de26c41f889c71286262420f8d71065235ba013d0d7219a01641fd8989138e24040dd8059078624641bf802710521ebc03a887492c735c44b18d7a9a6b02849ae4d2b83761884298892503fa264402c83c30826102c202897b052a0e74193876d22562604414882110461ba42918d21103e21447dd887f112a1c5c2bb851321fa44dc2cb8659043534567dd82a1226d25864b088fe9a1f425c4d64cb3831e32ca686c5830c25019603480649a0b17042dd856a903b148c40e44cd899a136267fc6f30d2a1dd44b7887b09b242a42fe84cd0ad519d60548674999f268c0e04cbb813e17841474cb3840e41fa4c5c5c31315324e11c90110b463142076c0ed0051320e1e081f705b64182640c17f210e4a8c9524c3b8bea07848bf45a58b46088437341938b4a4f2200ac015032530b600a8dc297e700546824693802a1a4a5dfc0151c512a9e00a8aa69003005440041d7802a075a37dc0150df520fe00a883e832f00540cb4baf802a4f1a5d1c015211d062e00a818a973700549ea46ad802a1ab25afc015276d16de00a85b694fb005495449f9802a4aba141c015050527d600a92ea93e300546864189802a06224f5c015215d279600a8b5e939700548e149c3802a44324dec0151ff526ce00a9194934b00548a949a3802a29f2061c0150185233600a88cc9343005481c4995802a40b246ac01511a9256600a8fd08ddf00543774945802a3d52494c0151e79057600a815c80530054014456b802a15aa453cb110452201e5fe81be8ffb14d463a8c3f187230ec61e84a11e7d1e1e00a807b175e0432373c0151ec6177c0eb40ab847a087c1108d6900b2009400d822300261e1c0558dfd1bca366c700857100fa0534079819b037a35c40428def06f700e4290844c815708f410f82211ad2016411280250036004c1bd87fd0dce095c7488ef700fa053418f857f01e6066c0de80ab1b111ff61bd823d043e08846b48059044a009400d80131ca239046d28e550aea0c7c03e814d01e6066c0de8d770157021414c80aa8f0f087c1108eeb0f0e08f40dd8225100e08ec453803b04ae3a4477b8fef0afe1ff441b844d1d8d229e112821f1bfa37a46418e00900f06ec112821f0442088c6ea8e511c8238fc72a803b0cba04648fd86bf087e229c137927c8f0f04cc11e8225043e268c6d0825707971e1c6f4423d843e088411e939e86f708841118e7d04ae38fa11ec21f0442) (ReplayFast.packedGroup 6 0x1ffc0ed4057883a01641e1822504464f04410881300ae10049f381df24e2260a02bc941037601641fb8977231243244c0404d80b20fec4bd83ff124a18441e190c110521ebc3e583f512ee05f410281bb01aa104c02b9339009a02840ee81a901fe058c48741618eee18247af414780aa23b2037c7030815015603780550036004c03e82ab028e058402c8225004a087c11082230026096412a81f91c0237946f4839b0642366c0a6819b07de0fe40de834304e21a0c07d808506f63f32037c027046e01ba16cc77715c504de0bf892a80df006c10f8221002601bc245896480df01bc02a82250442239409b8b3311de0db40fc413780de239402a81bb004a006c10f8221002601f40a3816104aa08ec6fc88ef1f6e278c0a6890d11fd01be03781368557089410f82759d1a3b9418f8df484e3089410f82699ae235ec18f8d8c84373b2c18f8e8a82c3089410f822104d101be0b080550036004c03e814700ea01ba0a3c225043e09aa037c91300de0e4c4cb81e1028e24520b0c01b002601f44f1841500aa016421a81f9085201540138059004a006c009853908d21164270814d037a06cc0b084ab092907e6112821f035b3aac6f5831f1d0d029e2918c8080ab15a42ab8055279a43ec34d4055844a088402a823d09161b5c366835f133a06ec1108b5680ab009c31481ad00a901be10f82210cca0df46f5405580b215a42ab8feb0ada1a6a013c0590ad2155c02a802703f2435c4e0806f047a170c053406f80de006c10d802700aa07e486b8915044a087c009807d00ea09ae69391711a8509a67208dd5063e3952053cfeb0d36029c24e41f9938e3ca44f7402780aa15a401285570026009c4f790cd0a764f343bc869b2691009e0378205083a086c0138059078607e4134911b06fa063420f896b104a208c3a487550fc61fbc32986510b62178c2b485570aca157c4aa82ab045203ec13541f983f209a603790d70c1606ec102821b01aa01641e1837d2672107c05088290f5e2c5c07f41f98042004c069841d00b2102c20080210aca0c9c24781f8843701544c490d7130504f6291805907861f644c98d2080df23b4037813d120a06ec47c8621004e013402c82250036087c01085650442157c10d88f1064e0fb424788e9045237cc6ea84a1047637c44778a9b08c5086e1128221043623bc54d89e305b223ec48188b10d464aea10dc1bb044a088411d82ef1c8101be03780551202446c47f406f91ea04f448288f900b20f0c0dd88e704d201bc4748407064e108447e88210a461f6468a8d2080df239c13488f5027a241402a890100421594305806f064e123c47e88ed0dd2148c0bf8f190eda01641e18225043e457425783670cf6279a09ed0fb11fd029e02c802100262b9c5f64055804e258402a88f9014e43ec48240a7837618743b58f29044a088c866853b0a7a239c3a481df04e20f0447840558376187402684b521f6276c3b580551e5226e202ac05907864f0441090fb13b601549e689d880ab089411082230a7614f43a5874903be07841b283c113324af44d440278376009c30e80590786029c06a813d043601544e089f7278643cc2f185e901424ce44a84055843604f40dd80a701aa009c02a861d00b20f0c866892d127a4f0c87985e30bd2028499c891e843704f402a80271e5201640dd89f7126a0fe41f78d0f12a104f602a8059027a0ff42a08934827b06ec05380d5004e015430e80590786087c111821b027a24cc4dc83ff278643cc850894a843706ec06a861d00b20f0c10f8223138224d49e190f307fe178c0508e0f12a104f60dd80a701aa009c02a861d00b20f0c887892d0ee64f0c87993c10bc60284414885121564292053c05511ce433447f40558376009c30e8055014e23e447f88f10a62037409e821b120a1dac138876b03761874476827511620b6447782ef237e20643fa8f9c85b308941108a9b13c623ec47289030a021a8c1c3929684eb089411088130d4e46fc17788ef1536278c47d86a3120509c60be81bb01ba14c402c83c3044a088413488f5084a20a441092011f761a9c0a782d90d3a0d1c1b288ee843723a40be88d7033606ec30e80590786089410f82150e060fec13488f511da250c851877321d6109449f856f105220843e588511f7606a489f90fd226e173c2c991451ef600dc1798d9c827b06ec13791371f7620844e78f2911e9029e053802700aa04f410d81fd0376035413881010f4e3eec7f08275129209bc4d34275837609d413790fb135909d62a0895084e302a44a885411291086e0fe81bb01aa01641e18773278219d445b894a827b016405383fb004e066c02b897b128636c409c891280af06ec06a861d00b20f0c02b40a7804e029c09e8f2913a504f60cd8025002604f44fb89910422047c0a6891d044a087c09c81799b7636a418f8d9a827b06ec3b580d50c3a18e400d8013026e278c03e89670b62191445088990f5e3eec87193e5122104de24580aa814f01540cd806f880a016202bd3c3132643ca02ac02700b20f0c02a806f03fa029c1f68d87139a276c3b98056814f01541128223014e25444ae93e703be49c2053c02700aa01bc0fe81bb01aa01641e180a9224e43cc3d487c9014e27dc79489cc814f00840cd801301a601641e18225043e088c1f893e702f2258c4bd406f8336)) (q (ReplayFast.packedGroup 6 0x33ac11085a3245620bc41c8f470fbe07540ed856b091e19b400b8c5c83b7490c63582210baa1224688829b23f20c4412f8cc917be049402f8043005107566758c3f09b2136c0ea8d0303b648fc33691fd0ad631ac2eb83ab1a22336c152893883eb136c26c82e500060854835839503e21d6c2128361247e049422784690b4608843af81f500be010c014824d050e1cca212c4db09b20b94001906b072a38148468425187a30d46188bcb19de00cc91d4425884a097c5ee4425884a115e12f8bd8884b48ac417885b19de097c5ea4395842a07c43ad836318ae309c6298e052456313c417885b19dd07e67d183728007136426d800303f210841ca41f989b61364129906b187d000e26c84db107620bc0018ceb088a48ac0e58579187e2fd480d8d10800720ec417884110be08543ad81f104720d8c702844f084a07e46618cc7088a111c2a2800309851096420885f19de0e56129925a86f7457c70284d8868f168423142e5842a31f213bc4e50842481c8f1426f8a6e14d4835827683db07d40f881e703da09ba155c58505c9085615582270a6e14e410a9037047208843b1875f0eae07d43a7837b192631442c286d7205611a402f90e1181a0e6c4918c2d0e66182c3359243068e07521bdc1f503ce0e54086837a8773010c0a6437b842a14dc29c903708ce0dec1cac2150a6e14e481b84e1070e03248148468870f138426c812725e50b962a9818c85570b941558c3485cb0b94270818d0aa6384461742e5870e085411c82210ec61d5c3a78c9318a20aac26b866b0b0a1b5c600856b0d3640ac41685c70bf21c0c31c8833188e3dbc17243878a6e14e410a903704721d8c3ab874f09b2136c6498c510556161436b902b0ffa11a49219029214e4382155c21504720aac628434583462ea2167c5370a6a14e400b801904e749242474271869e0e5a0a0c03d0281085610a8270828b00f43db8144842b1d6c0f8827309b648d41b282150dae0e5a139c21504e61d5c0f684d7068a0e1c02382cf092230bc1ca8ceb03b60754915923f003620d438187270c2221e429483bf03363d621cac273042a1b5c1a282cf070e30bc0238395077211a21cac2150dae16841a382150c163e82167c387008e0d1410a84d70dae09cc3ab874f072a309c6238c35187a30fc1678579088a20bc419883b1ede108461b85a11f9e124c00b8bf919e21c0c39785f3037a0a540694395868a0e1c21290c30729109602382150dae07d40f881e703da1d6c03e83970032124c1b292f3248648fc0128970884313947c44395870e0d1410a86d70eae07c43a781ed0eb610842d08fcf0926005c00c924317f21584678872f037a2d8c9a69009264e0e52210c04719ea315412a8bdb077301f41a383a180324d421c3c34506f50dfe2eb8727056a184a1bdc3690a6a14e428c846906db003c80643698a6a14e42d08fcf002e14621a3c5330a6e229a1a2c1f503ce043410a834509262fe42ac875f0e9e19447d04345842a1b5c3a781e7068a3fac92843458dae07c43ad866d25350d0e01b87da85c303ec0c04215868609c4170858304e613640c692350ab6195c2e286bd197230bc6448215197230bc18f8c78868709c42e181f10eb6136491a929a85e30bc462c825517bd0bc61788bd504aa302a178c5330a6e0bc2179cc5f05e63122170c2e109250c9e2bf831f23dd0bce12a8be485e300fc18f8bfd1ff90b8624e818d0ac22fe2167c5cb0b9a30e49218c2885931a242a58f4084e309cc6268271195509ce13982aba0f2161c29b853504ef08d40088ce884e7115c29b853509c233a42c691de84e3095c617426f99aa2f7c0b48c18846f3ec43204215807e3ff20fcccc709ca33120edc4d71a06143468441d5987e33ac6648d0908fa340a0c6c4e119f213620b0c6790ad5053e34a9022828f1ddc274413d8bf2180c2b5411d8bfa183435640578082263a02ac4150f0a19ca026ce2b030e45a2013cb9d152e170c9c74025824a310a00dc5850dae3372009c013044608842b280210aae087c0dd8055009a009c4a0801b12ea08ec71f8dd505360a647298d770c26034c88d8982803708941108a9b00aa009c4a081bb028e15a411280250036087c1108223002601f448780751a86349c69f8d3304560b3c1378273047e232419384d51aa1009e02a804d1322051c112801b043e0884009802700ae25d454d89e312fe06fc03e890f0ed222046b440578376051c02a801b0442004c11d807d20b6243a013c055009a26440dd814701aa009c02c83c3044225ec102876d278220a44108fbb00ae25dc08e833f03aa3e741ca82371311047602a804d132206ec0a380d50826089400d8221002625d454d897f0a5e047409e82d10d4e1a741b2814f03ba01f448783a100ea350a09ec01b043e088c00982c91bc90476110822512ea2a6c4bf852f1f76264446c81bb01aa104c2b48557042a088c71f8e41116a09dc1d0861f0f32053c08e8997037e1a6c72a865d18da19fc3ff4057864e2ecc4c0813d1249013602a804d02c2015c476416180b20ffc4924057809a01540138059124a0ff40c6897b13121dcc02b404d80aa009c47681db009a05844c441db8376015447688d903360164112821f0042085411082230026034c4a08345225e02a439d8727045635e46bb8d7b1b1a09cc11d823f0cba) (ReplayFast.packedGroup 6 0x105408289f9017603243b381f69207461c05d8902923318940eb9310922b07dc1acc35908f9244e1d9828c9223120c7a6490f8812083488380bb018a26344849117021e0f0499080e1044a00a2486c29524d924263a4899a8e0332cc38049079eea137a3b3c7670811070610381c0920b1d4c1d783649207257c01449018d7211f247fc247059a06ec20d83ab050e0ec4494800290bf005c42f48618182218247ec393194d23ee3ba856c91f30a5420548f5859a06ec20d847d05d21ae42d5824e91e318ac16681bb08361df4356847c91df324c12748ed8df215aa42fc00d10bd16be2b0829088bf117c2d748e9a27a40da473d0ef0782239637e856a91c7401424d46b98d721ad42b548e194a6283a319c2cd037618cc31781d71b8117762ee847c91bf1a642b548dd8d9e1b5423e48db818a00a246cc5d70ad5235e16681bb0836175c16e887e919718342b548c98762026c92f48bd8e3e1c9423e48b19976125a069c09301a522662d590de90ff209c309435d8472312c2a0835d0ce215aa395c7750e5521f60c881f690ef0a5411848758b163ef2430c24f031624a40fb485f80322eba429c5791ffe22b2428c05901c630b431590a7131a14c456f484da5662cea33ac62b235601045d7841b00b22b7c33a8191125204a484683bd0e92194a425c0950bc240148e3848e896f12dc25d44b989724fb42234847860615aa420c0c5134a3cdc23548278d5a13a240cc77b18111ffe39085988ffb01643fe47f9983a40da145c58300b216e43c286490ff10436106810c84a3010402f8bff012a1564128828a8ffb26cc1df47f98a6215aa128c059005209440c882fd12611e9e09280288b6f3ef42c39106802b180c2fc85b700291c4638587111d7912be0bf86e9095d0f2e3d383ca8fe7032c0648c228fdf0ca41968e008df71bec3ca47eb865237d23f1d36b1dc51f1e38f85648f6f37d46c182a31d651eb60f281f302191ea63a587590ca11e9e19a8a948f430a5493791850f051e6e8d48ea88ebb02ec01447518eba1d4436f445783ae115a155c62505551e667cd848e8f2f150418447958bba123a221c417088611f23c7c31d1d1d191e7ba864722bd1de619783311b750c8e1918e97065e36aa191c32306223a223b3c19100511d9610385388ec727746cf475f80ea08041c490ff11b51d6e41f92d08eaf40742eb8496832b0a1c0ca91230e651d3e1d58f7480c7019c03181f68e7f04c433b8bfa85c300cc170452980ba01e402d85288e771604676471986423fba38bc87d1fce4862376c0430ca91b9e37a83f10e5903be077900e8d53380477b82631ab51a9e15a92be8d13182c84f46838d76057c3648ce50052272c0ca81f68007000c641405580060152032c00300c919fe001898e80af000c02b45a5800616920c9c003032519e60018cce8cab000c32a46758006385a339c0031e4d19c60018f808cdf000c67d46658006345a32fc00317e51966001873e8c83000c43041cf8006073a310c00327e5187e0018f2e8c13000c99845f3800619ca2ccc00327d5165e00193a48adb000c92745698006374a2b2c0032395150600186708a73000c8ce412b800604aa29bc003134514d60018a348a67000c8a5453180062b22297c00320c914a60018f608a1b000c45e44eb80063972274c00312b113960018f628987000c7ca44a580062512244c0031ea511f6001876483ef000c0fb4475a0fa387a0c4c2070311115e35686de8897000c0d88654884b12c43cb43958006176c373437f8ab619bc870836486f721dc22240038006328a1b4c6c31ff90d0666c91b2864b18f47bb42f380be4362178c4690b421712172c5530b890b3e32d868683ab15f40ea42ab8bf21942137c3f9073508562c4837e83f3017c65741f5855e08c20f8c01f052107b6006912c83b7161c64a400385ca000c655825b18a10756190903e831b01d400041438536489a001c21503e214dc3ad853905ca000c0ea81db206e11941b181ed0286135c83581f503f248ac417811104be2f745ea818d179907e61298c72831b0d0418882f68287076c0a1836908ca000c17284d9059e124c0c6901b03eb31d412c8bca831b076c0c6865703aa08543ad81f10a6e14e481b836303da119400182e5044e0bcc178845683db14dc29a837a83b7000c64541d580060b9429b853519d2136c0898019246a050c6738c17198a0c4c0f68cf4828714dc29c834680070b9410a81f10a6e1d6c29a8003246a0d840ea8ce90032050c0ed8c15198605b41898a7106824fbc62941db828614dc29a81d519d2044c2708003246a0b940ed8c0f02da00f441681ed06520c9441c8c31197e1eec91b813f03462fc20edc1d509c20b9415581db06260c441378c0083b7050c29b853503aa33a400c8113042a07c43ad8003246a0d8417281db03da30049f78c03068229c40b8909d178907b60b681e7807a492a0edc1430a6e14d40ea8ce9022607c410a875b000648d41b082e50b02094c12f844b180642345e241438a6e14d40ea8ce9022608540f884e10eb6000c91a836105ca33ac6648c19062600f40a284470346069441c8bf519b61eec91b814303da42346e641d5800648d426b875b042a1d3c36f81f106c20b9410a874f03ce07e2001c2e5055608540f8875b0a6a14e426d84d9000641ac0fa8c3f18b2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x461c38091170f0a4a1403c8a7d072e4bd4204470180de12f4064890c8d4f445c80344bda6020f045da910700f612f4353862b27121f341b2810d044a272c18089948d4f12f403d930107822ed448491170f9a0e6c110806f0bf2181c14a83610e02091c353840b080624c439c44bd878212f431593890f5b0e5c9cf44bda60201bc30383c1222e0e9c25e90068e0301bc303829521c222742054675a6ca35c21e0c5c30781174e6fa8e4904a63a7a10dc21b1bdd0f061e080c900de174c4b083c08bd735546fd82551c9d174e1e0850d819214322a4cfcd1a9112de25b8edc894739bc74f8e431d3a1b2474d43c180de1924325829502164c043d68453094641c4942820d05e623241e08f350a921d4c2e9929b0b37187c2a081250e011526037864b0c921eb42b2847d072e447c3ee86bb0d6a386c09e43c1878201bc08584a320e20bcc325928508a64c0414a8409120a0e5a1e0c29500de4c042519071041a2324325928508a61eb4933864908fa10241e083968947114c980810b0946429c179850d0a921d4c3e683a68a9301bc32586490f5a11f41d3911f0fba1aec70d81888a1b114c47c44c39b0237bc14c8e7289474c0425184bd80de0a54103889d1191128e803806e88a7181c037c06f0c9d101e244812b09b90f2686e8dd4832f12f493a409d813a065c247406f8b8601ba1d8cfff1fa501be14a83b122ce01bc6ff806f1d923b8c31c80f313650a9625084bb08a6377a037c3c900de061c7c3877708ca26349d5927f214e3ebc79b85bf0b720a541529005203a0bfc98b42a5879201bc0c383b10c5646ac03582210b722d6c2318451018a128a037c3c9080e0a9485382f30b72245414a83b122ce18e46f293851bde0a7c06485cd0af222b44198f6f00de17aa203c29524d616fc2dc84c3052a0f241d8809526f219443bb82a522ce37d44528239189608842dc863901e626e46938107020a0bcc42f89b1080e21841ea42a5854a0f2485385b9122a0bcc14a83b122ce4e1412f839b10110a9614a926b0b7e16e415284c3a482401498c901c854b03cc31c82a509860f24203850d0a920a541d880c9012a4de43288777114a102a2a4ceaf1d62214c756450d9a9a352c33a8d48880f0a541d8809526f222949358239189608842dc8107020a0bcc846885f13621ea42a4916910c2342c28684071d6a3abc2cd8eb089870a541e483b1012a4de445285b90986353c12f839b1d3d130e14a83b1012a4de44528239189608848b38041020e0414179908d10be4eac32884c311fe21843bb8406896f393476784b71dad0f2648982950762459c4d183c90af218e40798bc8933721744cd87cd22d2386c4944913936a0f2411183b1052a47cc04a903123ce4bbc65d89b1137e244a4e2c461005126fe1d8829520624bbc45291671baa096482449b99bde37c44298df292270a5448944b7a4c6128425b49b5879226d431c82550af603cc72384bd115926d61d883c9052a40c4977822323e602548f38cbb136218e40798d49136712f491549b196b622941d88041020e041423280790f5215249688029032207dc494839906e63a8c74e8e9b0b37128401343c9852a0ec48b383c9052a0ec48b38df507620a548b3903123ce2ffc2e3859b1f51264e12a8e488b37025411180a10082041c082846500f237d47618e491d9a130c0148217245615ec21b859b0756250441787d31d1a198c76d4915841a418a489d1671a4d1b262e7808d09423d0c931467589423ffc91544c39bea3acc1528ee287ab19d44c98acd07aa2b6a026c6bb009a130c36448b1883215ac35c85412611214e25088528cb338ec54543b18b860a54085926f1c1e088c45d87ad26020ec403c807b0cb21d2c3c287770f9a0bcc071865f081519667c3865105e61d6431292bf06c90ec614a810b24de383c846903111610d6674b8deb054a3aa2146c28d0832244c1d88914851b106414686590bbe0d624d6d08b1fa926a675c8d4704ba39124d3d2fd0759268e9b78ec8933b37b475c82631a8d266e1b983991011266604d8291051e06443158bae93270f1c1f08ad08ceb0f7c1f583d316e113b66d683351d79094633a825087cf318414b8c2a85470f641f283e715b50a768c584ed05460a746f2498f852a44744c749919d2e35f41518dea8c0317dc30086ef120122ee45d8ded1afe0a9c75d44d18b9e1342005c00b1505263e630918d17d526262b9856f1d91260601e8d9a92fb0d844be874b0eb23ce24bfc6d709c125f635c836092f7105402a859909bd1f9e020900d0fcd25de0f785f105d124ae04d928c8fcf1f9c495497585120eac35c83648f8f1f1c3a249718dfa1be4682466f882a025433749678b0624b2337d2ef0cdd1f1e3e3903a92cb15947d0496380f243c24b0c4150c92192c3038957070d0f061a983c092bf22941cd495d9f0e1ddc20546cb8ede1b2a4acc57d0b024dcc71e48e587821be447249578b0a166434d494b8b3217cc26e494981be270a4a2d0ef0051250e3ac874d0dbd250640087b9025524fe6708f6c927b3404274493b8b421ada476c41708fa130c47648c9a30a232488e80df03ed24e663487b8926b1ab436d4933a642272a498c95f139524b633886129227177c489492b808206d402b49258c1a17f435c491f832207dc09483c0923b16648bd4767841a) (ReplayFast.packedGroup 6 0x18ac9c487550e9a1d6412582451faa4a141068287020a4bbc19e840925fa0eb40f49346867b0cf42b44287848a0304125807b00f218ac9c486270c4a1d64980810d06ca037c112802906024b0c2b5424584960054122930112a227e2122c0c10c564e243ac811f04961f3c1b2822525862652060c11f08be0a1c88f80c102161a9c45240c186ba4eac125811f08be0a1c08580bb018a00544a880c1019226341b082450052257443a8469206e132c228436186ba1ea4125811f08be0a1c2db810b002a254406085bf01924c1486c80190736102c9798af306c233743b2445388a63aea25bc7990ad50d76125811f08be0a1c00a8951018216e42df93050c9617e41ae8840818316e498287cf027a1ea43e640b7816e0304014428788be12dc08f824b0b360bcc44e88a527561ea407190a70442106403d8287020e27e43c381f7025a4ea2143d267092e401420582868b37117c25b82f301c6429c2d18221023e092c2c1864b19fa0d7435c88ed15be4c040868840896f117c937811f04960054232911f22d22c446e68ea312be047c22f84b70b361a9e06489608b37092c20c845f0c96005488f84b71faa16e42df930105561a9c23e8365120a166c20446a78d6a255225bc45f002a047c88f824b08ca45a4588863901e61a9c24884b68d4f117c325926f002a047c88f824b08ca45a45888dcd0b7216fc03685b126021f3c155813d12b6242c44d894d2686233a22fc45f0c9e042c80d811f222e0054128839b235d0ebe1d7861e88bf193c353801527b245945da811f0ff2117a420c39b12f91fe62d6846688bf117c42946a78156092c42086a721c2429c327824b121201ec67e899910ea02ac88387f908cd0f761ee8a6290eb2d6c89e8bf7134a0ef2353c07b00f2106487080e30cbe193c35390a69083047c88b839b1081214e5888eea90a3373475147659e563a5c3f78dac897b102c3b28402823f170c32786070496170c327877d0b86194c31386b1083219c448d84bd023e075a3fecdf923f23b12125c68310a6092c00a911f16051b1611d8aec8d07170c3be8bb50ca61b6c3128627047a075a125c24b083a21d41cc80150ffa3a8a125c683083a21d41cc89030eee0054037911f049616e43bb92d301c63e1c36289a0849710741cc87fd04962142481c77717c2092c42046838d06107400a887507321ff400a8903002a16dc486cdeb23f23a62481c41d07b623e62058e9690eb1df420e85c315ba092c1c9884090a3390c57c823b15d521063278875273d12f62e184bc8ffb0e241b88a608e73170c6104683867a06222f7c3e3155114c6379847c87bb29a41f18a5687b70f741ed8ab88a1b19b41b244539aba3c2c01985791fa620cc7b792251ef23a0c65d8f0c87cf106434142a598960a9412c8253178d0f562bc8f710bdd0a966258bd704aa30ca14ecddd1abd09469628b050712299a05ad3330169065e6258c92816b43944ca406f802a447c5884015852a16dc037860700de065c128898d0c96160c00a80b51faa16e442891870ffa0a940378015016a065c2c182510c9616e442891870c7203cc7388eb3053a351c6f6818704aa3912128c19704a2429c179801500de010405a8fd500b201e42dc846509220f9c06480bb027a25141ea43e79ce23acc7228eaf0d923ac20cbc197002a02d40378295121226341f385d7230e342c04a903110820ef21f3c197131a242400a80b51faa0efc4ce82a581920f520cbc19704a3005408380b500de0a548c382512061065e03c80151212041402080b51faa016403790a7032e0f9c15282e71206197c1ea42a5832e429c03c80151212010405a8fd500de032402c83d5273e240c1c94197816a429c00a806f0c7203cc7388eb3032e061c14ec4911d5e0a947584197816a482200ac10b08a6065c03780b5053a175c7ea8059052a499c00a85830c9619242dc856b0e7214c41ea4015a4ce4c040cb806f016a0a742eb8fd5052a24245da873907aa0a8c1de80152746194c3be850d07320dcc4c8450d869e14344c84015816a3f5402c806f273e23e400a87cd073123e617f8392850f0ef414389a4832f499c98080b51d6601bc301829d0bae263c02c8295032e192c32485b908ca15ac88f8eb524d63abc2988621004e40142508eb0832f02d46bf81971d711ce644e92c90e71065e05a8ded0aea3acc31c80f3032e3ab23fcc5ad0ff2404a290c0390a42072a464c2a3157e0f8456543d387a62afa2b4c0b701820f021e3c3c707be2af21e0c419125200a40fb812d06c902d61e080b50ad2232488b823d262123262b480b5078201bc00a855b1232445a2b4c8f91191042606482071f722dd466581090ad22522464c06f0c0e0a5446448f9878202d447c877d20ce01bc2fc8607052a4b2439c840a91f302d403783c10c0e01ec301877d052a102c20189090ca61ce44b58932897b1df45da86e2816b0f040378295097a181c05a91171f5e042c97788f8816b01bc3038295016a12f408548ff88ea46ba47cc0c9121d232605a810a90c3005c23148538f0a4c0a35bc6210d6e15aa2dac5730b6a1112380c8030a1a0df41c28a8e8d67057496886b70d6604f2286c1bf071e0e2c539422f845e253a25ec4bd07821c0428691170fbb18ac9c4470180de12f405d80c9020a041c02083c1176a242430382952062)) (q (ReplayFast.packedGroup 6 0x61c2d68440868b36dc6fe831d1d21092e367867103ad066642981b30a69013675f8ec11ce63ab47458ecb0872173c1cf400b8332009c5da8909001621548b285f90c0600541b6804d230a18ac4788f5d222e07bc3e68344809b009c00a801304960664005885522ca009c02687ac868b0e649cf404d83323dfc013800b0c060d143c29117009a119a1b4caa915ee0f5c577404d8c52189c030804d26810d16013819910aa002c8b2839b273d06660058855002a0db4009902906d2461416d83a70332403c22d8d2e8333002c1d38015004e24248e98bb50fba11f43be836d10aa0da48c2925f222e40a48b293cb033212dc123839906e63a946f58d7d1d323a9c6d5857508a60eac7438119063a0d1225bc5f90c06005400984b68a530acc337444392e61d8a1ecc77d08850f1e00b8528864b15bc19242d9878e2aaa151c2a305b10f1e1ec83c68e2f00f438b437f8cee0dfa0a1c57b02851c4e01c92528c871584321445f8d6623520cac45f18f5039e07381948dcf1dec373413d875a04f235bc4b5214905660ac8c86875b0eb400946b3a5a6004a332c3ab0aa60ab42a88efd0521065e11c8196881b148c20646219f2e4f3a0c0c0330301174600a8fde8b2f106433244d19c7245a2261c76f0e2512b62e88596850708941414369804e0da45a3818708cd106e6d58e991bd64a7475543a78fba0da465b84ac86d3009c3ee86530efa445c00585f92586119c2d690371a523cda077d169114d009e00a80130b72002c09e86490c96170c013839b082a166402a84d8804f005423285b90b86002c32485830c9621548b2836d0026009c02088472302124403e86b30f8641bc155805d00be217c5ff824506e621d44538dea804f005423285b90b86002c32485830c9621548b2836d002603bc20a8f291f46077c0f081e3201e04f4155865700aa18842cc854112fa42347ae828f074e214458880270f420e8c2618ed306c600fc1958368874f1bec17d40ef8016192c29d801508ca16e42e1800b0c92160c325885522ca0db4009813d055603bc1d3828f11620dcc26843a78836217c03e8043129503be8b2864b0b06192400a80130b7204f407785c306da4f2c37d86b710820a3c45883a706e62c4463d88ae9083106c42f88f50be64ca235bc6490c96326c2f9859909b103be00a84650b72170c0099163201e03bc03e81ef03e64b2445880430d6e16641d38b1110812156305800a873f15c41cf885490eb3b3c73c8edd1dae1b2472648538772048c29a43639be237541b18df286c30cd41b08db689a337ac6be8e991d363a7c7378e9d010a1342229ce971bd635f474c8dab065e230a005c4530eee193c005926f2756005424e88470e5d1ea66cd8db9054e35ba229c64f001649bc23285c30f524eac00a8013093a010403e801700b6017c96891811eba446c423913b10a6466c4cd845290a732ec2494847808201f400b80a112721f9a229cb1104a20e6c7878e131e262bfc8fc41478322114a005c64f002a004c00585bf028e4bfc4ca400b8c9e427400543db9be237cc6ea8df506c71b246f2400b8c9e170c1b1839707b6229431287850c9e3ca48dd8363108e0a542e180150f860fb44a9807d003207b4182800b10061d5e74c8deb1b564b5474343dba1ae193c1b185c307320dcc00a849d008201f402d864f0b7e170c00a8c7b01a2084c376932486c7193c42382f30b7e1ea400a801308320d8c3c288a50c4a26549a283db05860b14214804100ae01f40f5844b0c864a4a1edc625083200541ed91390596077c21d82ff24210f6e1f6842912a60f6c33f43638c9e211c2e1839b0c9e106417985bf0b721ea400a835f06c607a40f080570cfe0b1434489530ac21d5a423c0150c56217c03e8041093921067518db31dde0cb43fe48279d9637bc19a8dae8ff33b2c7458def135636ba3e7d29307811e663cc8a8b07062ce23ccc37d071229e2353c2c505261a2616283ab059519661c5838914dd18e61c58389153117be32c8389071e2e422dbc3f51eea136a2cdd20d1c1515a62f984fa801729e45518a8700162a92295c8270d261d4228fc6930dbd114e02c8453077d04b609681f688bf312c1298c2a802b1a2400a4453850a211c1de43a5874a2cba1e2c3c518fd05760ae84fa87b7026c14943cb89b604ac67443ad802a032c9ae435d95ee17bc578433d82660f2a16cc3db25d22c1a125c77d0ca6189c48c42458832192c2fc813d0d7215041b2411f9bda03064ea8e4480df1ab449a871b08f900561d685bf01820b6400a92ff0a3d00561d685bf0496047c060801502164c1416c86270c4a1d6420c833d06ca083411289630c1215ac18088da802b03041ae8f9f048a18ac97780150e06047c12583ad0c9211948b4806f1cf23bb47628df90b9a4e1a1d6d2f901810d8612b8da486bb0b6406042458182092c08f807b26020914838810d05b21d64312862727120d9411289cb06022684960856a848b0b641cd852a818303043158627023e092c122930506c20cf41ae820f20c50d86315810b25de4c1431387591faa083448a89ad12c60d946b482250b7e265497e8301016e10221aec0c10c56091408592ef260a263400a8755023e092c31c8251067a03240c3840b077e11ac324839b15e62bfc229433d8eb21f32143c5bf0ad5091688f80790182) (ReplayFast.packedGroup 6 0x7ac0f185370fdd129674c8deb1d36390c3a1922a826312541f3847f074e119c030845902610f9e1f3849c88a337ac6d5831d1d0d0f9e1f3800b08a222c429d877f1185114624a836d2796142c2ea9075002601bc0058451094a134e2dd81d6894b1c041728e991bd63a9483485810e060dea228c00b032a142c2c180131f1e11444a185bb099a21fa228c9090e02464474c8ea51d561a041bd43e7a0ea01bc24a800b08ce018403e8043093a066429d90cd21f61dfc38088fd0b1224da0ccc01310be4e7c2d68bc30dc2214a0c9c2c50bc2379a07ec77b0a6101be24a806f032641c407e8781041a10cc08680df082a0e440058198850732ec1f6920c83334c049338d1900f203cc0cc86d70da216ec0e785d1091e13ac28a84d8833347440cc90b123ae153c9f08be28333119c62293ad0db61a5c34781cf091e12742858c1f0c26066414a8f3109ae19d42b180390ace1114417883910b61e949078e77098a39b20e7c5d90bb9066662293cb09b645fc25b934111b9064e0378f2900de03f40c981cf0dae11940cc84e0839f064c07e81cf0929064e005890900de03f41c88781082a125483a83a706da004c0c986d70da217042dd86fb09d617648928d050506190c9714193874e0db400986bd08ce01846228f3700fa1b6c2b18043267e0d1444e8dd50b2a233c12593cb0326145426d43618c224c9207ec39700de105424a800b01fa122c23284fd06c2499c980807b20e20834086876305e6346406f848f22f204948de903b09390d86037839722d212541d3836103320dfe23f8ce886c30e9c1b6806f001613f42458415092a123c1b083b90412325c0d9867886c30b9420a84e1093a41a47d0877b0e361592180c0e5021906661d3841500860ee403e820900b60664259874d207903f6233849501fa11fc037806108b212ac08683a7026301f40218ce881fb01bc2338f29072e018407e930100f641c4106818707ce2fbc2af91bd0ec604c409284da81fb01841cb8367001601b41b69075121201f402180fd1dd637e46d98fc10f1d03f607e8f670d7613d47e340fda322113c81b88e1177619d425a80fd173a2e9c54b41cf8902004c0e7846708b6075a0e7c46700c201f402184e080df0e6c03785c108ca0e4c3588361260201e403d8997039e21148c7920b13e20bcc014830106c9073e24a839b07264c044cb807b00f21b5c36c8419039e007c06f865f077213820e7c5bb0b821ac401481cf0df6121468284d31a0d0d86037846507361b5c1c9849500260db41b0918f09023414270804312520dfc26c4361892a0e6c1c9806f06da0e9c00986d70db2073c2428d0509c20a0e8d283b8839f1e54892856c80df0e6c9e6806f222a1272037c1cf00f64c04233806107360e4c24a800b00de0a0c36a849d132e1ac420c85d50b12188419e8365031249a2141c39307364c044cb807b08ce01849d792670832023c862865f01be070640082fa811f23d426c406f87260e6c980926708ce138436a849d132e1ac420c85d50b1218840e0833d06ca1434336808f16de064c03781cd0506166c48282c0867b16b481b808f095216620e7c46700c21254005836d074e41d403e802b00861274233839b07260cf42b18567089a20d443c81cf08a219d42ea801308ce1ac420c89092796142c1b085890daa12943d6819286c321541b08d9b27fe37ea0e7c5d50d6245649e584e10b121b542688be3039e1eb625b84da867b1af47e0833d08a311fc25493df19d10cf62d68013121211445e1833d0f5a08a46cd491584c237d480c825b1c911fbe3f78d9b065636ea489d029069e36c418e8e8c921f10542e79393052a1edc732842b22ee017c29a490b86663802484cb5927ee28c23f5c7eb1b61215642a8dfc88870cf42214903868a4dea47ece991bd636ac755929d052a102c4c8450d81c633f45b4856f0d5a1432477c56d11dd14366e0850d11f9226e0dd889b0d9227044f789018c3a3862276c4e9117a0162141c2b505063bf483d43eb89da37b21efc3eb07be2cfa47ac127077123c645e8fda910f049444343e787ce089454d48db8f0246ea344c68906150d8612b83611ca923560dc8538919f22742da863d1bfd18b634b868f05021b3c34b868f06ca2a6c0f7856f1f9223749a0862d16dd0a06140818691870b9427090fb22f522c61d390cd077122be1bc8a70914f190c3d6489d84ae22666d2831d1c8121d60c3939e90bf11449cf48559b6e0cd477b485389324642428c4190d6219c2194d3931bea36c4194831d1cca3a7c7e08e8c84971b5412547ad9f1e1eb40bcc33d02f121062ac8cfd21c11fe620c89008fbb411c8c7453591324e8c23e4281850210e228bc03f0a6913fe28b84fe8f9b119442247c3a0e601f23d6c7f923f2113470091d91bd11e8631e855c8efb1f8c9c94763939604323a1cf7d08a90b962ad82e48d9327044cb8742899b13345df46c18b761af400982950686195c5df406f8eea01ba1a1c3431ae238046ec8dee868747e46c083431d9519be2a986128c073a7c75188111776238425a8b72893312643608ea70d7e3aaa2e7c3a3272515d64f884b28adf26f41744535807235c225bc5150929114e8fc84451c0240946f443db87b647e475f8ec11c8e3b0c3648e7285cf474c02f91d101c60b9a21cc2470ad50e9e0089014873f))) (q (q (ReplayFast.packedGroup 6 0x4604494805b078e40f410485390e964a4c91e890686e7002c020875c825b04a4096436fa6e2240a1b0c49f1d3e0414083804104423cdc17380291d3604ac250884b1d390cf631e8ea886530324005404d9d7e36bc2c9804c860310641b98c7a85f701040d881b70cfd0a0e1c986d10f9d09863198b68846f191c26f41f9871e22ba0e0caf10712297a0cccdb71dee0c84748419389ba1b84901812b015600a20c4c7ef1bd636ac19a8eaa82633dd426c410d86d62a12077cdf11bee33bc6f440b18e2639ba03dc38306fa298a021ce0f075622ea010c38306fa0dac540400b8262008424a8d831d8600e402180f320e2002c2de82831cea01ec771857905424e5a03dce9f222a37d42e9826105e63b82005c0430262043406f907101e600847618d83007212540058ee301de4274058807a81df002c0218131021a037c83880f3004212547708ec31dc615e46c180391dba113441c87a500f63e7c8eb82951dca1afc0fc407b9b061f8c0c9920f197639d2005c021092a04c40218301021a037c9e5853f222a37d49338415041a14bc8388ec300163b74915882f107601ec17984651c923b342108edb096e03bc3c084eb0aca3e9a077c583072e122c077880106c101ee0108131008644548388467030e3992021c02100863a7c03d8199008a41dc48a8ee080f7008488a8df5092a17540218e9f074e004c098800b05f6160c03d83b90ba6168c81581d709c1010e24e80211d8644546fa8581092a17542f18d83007204c4238800b1dba3ca4226882f106a20ec44480430b06119476681c10d7a0e4436b8189211a3924746842103923b6a0e0c5b11dba0e5c81584d11c9223845dd8455046e1ada021c021222a37d41b681310016119c487806100fa010c6d88329066a1edc1d182151dc9069e3ba86dc826307041b38131008a069c380413180420dbc3f1833d1bea070438081312602324424a8cbd06f61b3436981cf0d92134a1bdcec31dca0cac8fc436f867a00846fa81c102624c046c18ec30072125400585e30baa16c438086bd197a226c2dd8d050cae075c7618ee506563ff219ec1c1004237d417dc2611dc1070609880f300423b0c6c18e9f07361af40e0804520ee3e7c88a8ee1052a3b8c4c481f9a3ae3b9401c844d107220d441987a511123dbc9078e7518de3acc7a0870d0a961a120e0c0211d8637d42c08e9f07360e4c35886bd1b0600e4648849503821b6436b81cf089a20bc41a883b1112062474681f91c92170476e84651d9a45a42108edb22be3dd496c859d1f2107060108df502624c0474f839b0726265c35e80f31b063b0c01c8c911dc2070424f82fb0fc648ac3be882f107220d4732883b0f4a222402f834f015e483c746800500fe39d40c4831711164e8c7598ecd11ba18b48bb42fb80423b846fa813126020e6c1c989970d7a32447618495245620d444482571c920d3c74681890daa16242ea84670c420cf20e0c0211d3e0e4c1cd8131093a00846fa84950baa3b8498089970d7a3b0c91588351112095c724834f1d1a06242c484670c4240da0c4cec30b023b9418f91dc826341d40c4870106ce008424a800b1bea09847708199094a04c20ccc02106ce1df43f590290ba504c66fa82611dc216ec2e0836706da004c2ea93cb0262184c0eb84cc8313008474f839b07261ac435e80130042360c7618039192212540c48ee1213a119436c86d70b8216ec6fa8edd1d9a073c772856b2456195c4178ffd1076244c18f8e491d1a108496c8eda831341d40108ec31b0600e42b9844d105e044419f800b1bea095c7248913069e40a42e793930efa3a346d887b7042a1c6477241318eea004c3568d050d1a1b7a047c72727f101ee7ee8c9d0c2501be2dd845680430084037849500f60c04009808f08ca04c43c085bb1f46078c25985d903ae250a098c06f004201ec047849d00160b941808465074e0db4009841513d612cc0f581e3085a14dc7f584e0811f119c0308021092a01ec255810d00fa010c1d3846708b20dfa03dc021082a01bc24a800b011e499c9eb9285041a04343a4852f01be04c424584fd00f6123c4e581c122f104c624e8021011e01bc88a907110ea119a047c02100de1254005836d20ea023c24e80131e5217542c193cb0a1604c43c08d050d5a3e8c36f86f70cd6077c17d4131921246441c28e991bd63a942c0837b0e061a048268eaa811f0084794800b20ea01bc24a846703321272010c49d092a175488a813100424c0485e849f01e601bc005836f07ce062427a846708b61b2404743e78dc2250c3e6436f8e02062674c85170971023e0eb84e10312023a010c0210939069e83b90b10b1a1b82010c13107ce32f403c930101e601bc24a800b0bc644542ea81a7004216c42c185bb086a0dba27ac5bb0b6217542f184359136075a1b7d30100de138426c808f25b206241b784348043119c3708c45004240dc9cf40218b121754310802122fe4f2a0d3c1a71d310f9e09880f300de12543808e99093a069e6be8039222a37ac2c0922b107220d43d28879034e39bc3c1920e834f49042858ea506f6149c381819b034e401c74b4131893a0f9c0378131094b12542ea801320ea127c232918f05e6129438085bb03ae41d424f800b08ca463c17984a50e0216ec2c184950baa0e9c1b680130ea2250c43f84b30d82) (ReplayFast.packedGroup 6 0x70611491551bd506567ad8dea832735840b58dc6811f1e1420a862b0c9a023c48e41919ece3cdc27b84f90b564a220c7d15511fd05861ca93848277200c533838514bd04be1148dea821b0c546f4410781c64b22063c32b1bd9030e096830a80f701ec0e040b99e563a5a03ec803070a043203cc9710775017e2b0866e80bb0a2498e82ea80b72f0452a84b51761015e559817d15f9013636d85f31a09010622d8476804f0cf4753400b8016016c06580270016016c02083a100f9009e02680270016028402090770f71009e005805b004e032c009402780b6002c0138057020e0414244807880af009c0058041025e01f2013c00b00b6032c005804100fa017c02e83a7009a015c02d829508ca009c2dd86d712da427499f85d30d9a1b5c36981d7072a073c25183db06c6094c44c4027801601041d3804d00ae161402d80b9004e119427e82e50eb6030c34d90fb01a2084c67486f326a5030e026800b004e0b9402083a70b0a016c33f869b0c2233a49ba84da817302e41b64091807a2e0202bc00b0082015c083807d025e138202bc00b00b6010402b840700f219fc22584e080f301e4061405b809a02442dd84650016016c0f081e5020e4f3c009836d074e460417d8ce909c246640eb405b809a0244005916700b61b4c36b8fa3032a031c02c87f30025031e02680910b76016c0eb86d30d2a1b342e08027012724b40e7849280b70244005805b00f2024c0b084e081570f247294093882a10641c9875080b70244049804d00160104009836d00fa4604063805d00b614e427084d91eea0f1c14187508127013400580410442474c02f82f300ae01f420380290f0e024c09d8942812301340058091020e0db48c0802701564334104804100fa017c17d9167108e0e9c0f1848b05ca13f423284e109b616142b785750eb62ffc26a904307360c2c3808602812302ac048412b89fa160c3e387250c25015e0f5810500ad02460058091020a01e402680270916010405d8029091204ac26d4091809a002c013848b09fa01041b683a700fa460404880ab882a10641cc83008123119402083c70a5e13840c785850eb633a2026c37b0016032c005837b08ce01e4026810705ce10540b081050156010405d80c927ae1e04219908b082a005413080910d9e1a5c34a8529125a102411e86bd005204b40c8836f11ce163c2b18e650f4216d2048cdc10db6064c0488c4482c30414083816085cf0dec00580cb01560b9c1ea800a85cf0dec00580cb009a0dec0058105020e01e4055804107261ac406480bb0782088c1128059132e100420581e927cd04be17d81ec818f0db40059181082a1e0410487e7086502ae005804100be01f406580aa816f2eb445e8f9281570134005804100be01f42338105020e017c8e980411e6e061c055835502ae329c3c340ab830e088430481f7005206440978cf6809b0dec0268079016e002c0658397250a1d343a4800b0b7a422c48b8415020a041c06383290dda1024055818b031233c40cb901316d20dcc5ff891e832f153c825418b83f206fa063c397250a1d3400585bd2116245c20a8105020e0324376939508123a648458deb007e3a7c082801501e63cdc8e882e7202612cc8d583ab277e0d842288ea907621d5c2f48b48816f1c04005837b020a041c03c804d072e31ec7538e990ae602dc14a80c70dda36ac01e83b900b23a5c0618113025604b47508e87089a198c18c882f23f204446f582f903ea204205bc70100160dec02683971d4e31ec082810700f2005402082311bd6065c74b80b70dda0cbc6d540b780b23a6401f8c7b0336062c05b81f7022604840968dab06460d020cbc04d072e1c04005823106f601e405d80c90816100437a939f001608c46f58e99245620c442b8c7b020a041c3768e9f1d4e03cc1108361032e0cf425d43d584624e7a026c04d0016032c1bd43b99d323a7c14a82b3057e39bc75485cd0c7a0f521d1cdad1d7a0c84744437f9b620ccc772437b801601043e1422f9216366a026c04d001601041bd8079045e4a1448b85bd0e964bc43b3422f801608c44cf800b0e0208c46f58ea7020a041c00a84190082197c3768dab045e3a5c197c32f037e24342d9884c845f10640058105020e010432f8401017627e443e8028832f1c0c00582311d321c943938eab031208bc9ca86571082065c465437b809a002c118804100fa0dec02f8701272901361cd841900160dec03c8107020a01340b0c4890dda06f402c80b6809b02ac005839b06f6041408380790462106419f8041014205847ed84330e961d341bf83730226007c0ab8941025a0f040fb8cf31ece064402691e7200a10941238be2809b3284399829f06de43840c3854f0ab2156c422869b1fda05e4229804c86ff04140838015083201049df80bb13f200a41e081f7108243840c88291216505861cd837b00f2002c02081050832041c11880a108560dfc00f8157128207dc3b3819109be058438e853524290586005823107360dec083810508320dfc096842b02ae01e4020801f014225043b3816106de1c0c26f84930d221a6438e83a306ae1ae42e38ca11cca158c2ae87a127350e8e20c8365039e11f421c938882c31064492867111e2183438f872706ca169c0b0437f87360dec03c837286f7002c20c804100260db41d3807d0fce)) (q (ReplayFast.packedGroup 6 0x219c9584301892a12a428c42fb89ba072422142f995ca287425a8ae085d72a0c54e8aa5150e2a4c54f412b8c722df41c7812a85cf177c1db81f10c810336066860b00b90a9e153832d062a36fa153cdcb06263c02152cd7f1d6603ec6a3429d9eb6108a14bc1250c3d0a264ca865085073af475d870b1d6d0a066a78df504c63b82108ca2126b2286a107c03919a5070e2e68cd283630c6c1998dbc831705240d88065005101f603e818a819b033432741858d22237a0b6c93b0ad620fc2b4412b8c722a22066c5c30b7216fc00a801300ba04ac234816d030e3cdc0358e110c2a18ac49181851f8640dc22090ed09620a04241847b019a033c658418592464b349da893f26a21a220b6c5bf00ba11a40c38615264904ae21190770092127202ec46f030a0174108812b238243ec03d805d042223e402e821102560f74151816d038624320c2c05d21f64334108840b00ba04ac2348185042209442d090d70b8a161c0c7ce971e5624320c2c5a10b0a435c2e2416d86ea05b40c2412b82564f3402e412b88de083c0c7805d04220c0486b812a841f11bc107805d04221c047ad879a841f11bc02e8211041e459c3808808841f063c2379167012a01741088469041e31a43808e991bd648ac41a886b0505083e00a820f021e3eb427e92c885073a646a28ea31b560dd439d82550a0a3a1c72184e3075604ba130c12d0611063e0c790fb00b9063e130828311fe162c89a818f09c10a0e13087450c9614ec02e426188de01742188f5b0e020d62063c34708d102e679580b9018e3af20c2cea3030a36ca11ecdf51a9e08ae12f8e9e842715942b542098b46277a0fcc6b906bd03ae075802882e321a4283416d82e205b469141e5800e079a0e0cd591a4e0a9c68e4077806601da0cac5850b89064e682816f8bb6177c2724161a2d208220aac18708d104ee03a82010f6104be47481868213097c6ff409d996e40da049c5e90ed62072047c20326cd01760478a6500ba023c09d809d002a0652047c46f011e3d6c049812e811f027402e812f0e0204240aa808f070a07e42078806811f023c24c41558e021e1400a80130b7e16e41c281f9100e103c35d8f671eda18ac4768f74821301740848aa2825f11bc0848f5b025e29e2084c46f00ba200c04e8f5b002a04bc0f2409da102042404e8a64814b4a0c24e409d91fe0174084813b1d4601740848b11091613f40b08155013a02920b0c10900ba04ec0ca410982c229e40b08b5900ba200c0b081bf0b6604247ad906d03263a8a084c8ff00ba200c751805d09fa0584403816f029e0424052c0a509b6127424984c70176123a084c05d029e122c27e809d814a12740848493017603140f6809d090e123a0b7c80303c9058602e8161070a200c55141619f1604ba0aac05d029f40ec2d0846880bb05bc02e8f5b01263a8a010c021029e29cc1b88a70829f0e241bb8b288127354c12f8df880bb05bc02e816115e60e0c532405d80ba05849eb819514c901760b08af3029e1a540b0807b14ca024c0a78f5b16260a9436685c10b861b4c4968b0304062be458789510b76075c0e084e302aa01744b88afc829f058457981610b76170410987750dbe1aac0a7895480bb2c0c57c8b0b04064d9c412880b265a11cc8dc915115fa2bac11c82ed00b9084e049816100f616ec8a4896b1eb602e49c181890816100c7a49289174623520e0cb130d7a2c2c281820910d634c441a85e7088a0a72049c1611eb60a942dd85c30b821ac44b48af303821b4c34a809308ad07062dd816100f6250c4b48f5b054a170435884e91eb60a9405c9383031237ac755840b080605240a581b3063e06e44668e870b2e14cc1294195a08a288a0b0c1610b8605be0c786e082c305bc10981c102de08f40e08a7904561a540b781710456065420a86cd0b823d6c3c0892d082a278c2dd85c10f02058422b41c182de0e0c11581950d2a1b342e08781082a24b40e08aa084a7018c86c41c19eb62a9411481c08483436400c852c845706543c0816f2292250c2b6822b047b29e41bb8b2a84571e042b6836b07062a0a109c6e122aa11d20e0c5e91bfd06560b7819514f20e2459c419582de0df41c18a8a82df05bc8aa821302de1a540ca878102de4554152823d038208ac0ca816f22aa0a942e086ff0f021b344968ea8845706540b781c10d2a2d643c09155054a2d742f4822b047b329c7fb8d250dca23ba115c78122aa0a942e086cd125a358c03a93d71461084e2e188fe832b05bc8aa81c114f22ce434a8b5d130e2094411880b112a06545ac86af27b6170c5a6869d0d6234940a990f7165506563b9867b16ba17a41f087150e7a4b84451416f838206540b78a790dc2170c3c086df0b82260c3568213029f17f40a7421396b22d742f493d7146201d46b1925d1a820a5c14c8d5d1a3e4a0c270416f832a08ac37085bb0b8617040e0816f16b229e43ba86df0d3a45244a188fb0e06085c35e8983130a2ce4595852b04064d9c0a885c7104a202c1a6834b04aa09046b2868b0cba3fa20b7c1c114f207040b781e59a8a01d4518416f8dc2170c4a181c11a8a05bc2d88b3916b22d740f285e912022c52104cf3725124f3a0f2c5b116722d645ae8203130e17a44128e1910ca1d0430d8b4527a221145a6844f02a63e0c27941c1845207040cac1950dc1) (ReplayFast.packedGroup 6 0x16c20a847d08d2004c67f84e10e5a0ff494183390601017e2e1858300b6343402f892d24ba175442884171896321410c8437196a2f446308c8d00a64e84019808d105e1e24089830d18ee046412a8c07211230aa09ec1b3029904be2fe818480ab002c0a780550c9203a6005846e80ff1d6454d836502b62e7a02ac055002601fc67880e9222e0e6a02ac60700a901fe3bb86530b720eec1cb40558016004c23785830b72192c324839700aa05b40af824480ab04bc02d801308de19242c1864b0b720e5c2fc86b911da102488d819b073610a40a4824512ee07bc146815b082a04f42a08055067e43541dc8377250601fc7c78fab0a9211144178111029609ac13480fb0a41052e5798a3105f6052c14c8d7704aa34720a5cde905ee37da0a4c39b085210541cb86490c9616e42c1817504120d5c2b588ed08120ee40d98149029623340fb412f872e0e6c23786490b72160c89c81e1048a0e6c237913903be192c02d864904120a2c097846882db160c11c81750412312c0b642098472312c2eb867106ae082210dc25d1c95065e68e825d1aed063e6898a5a80b7002c009805b056a01340c781970576160c2ff821b0e9a01ba10dc4230b7608242348bab073e0d6c96c8b3c832f063c2c1860b05e1063e005804d00b60aec47f407d8dae413202dc611001601f4026805b0026063c34785ff032d051e00f81470525065e68288fe831f01f4005804d0c16016c2c4833c80fb016c02682b123ae0af42c48e1100fa0e540cb8235001a063c00985ff03ad065e380832f032d063e2ad845f048e3b6203ec05b0b1208d40068e11057a475c158804d0c16004c0c7824d177e19b41b78ff100fa00840cbc21b1d2d01f68b0904d00fa37820c7c0130ab2156c0cb8d0508dd0136305804c81d3162436b90690c96192433489570ff2487a02dc60b00b501e60f68b9e80b7183c468805b009a0a5405c835f031e47943fe405b802601e4308805a80f318142fd86ad1235016e194805b0b06234202dc2950d7a0ca42c185bb0bfe01340098bbf0cae016c15b830e80b70a5419485830b7617fc026801322c2250c35691c5099a178c16080cf01a20db426c80e925b201e402d8274861f136496c830f06850ca602686e080b7016c17c8acf06523ada037c6ad00de1b8a1ddc41907750f1e359856e874f1d241d340fd882a03f21e2c00b266d0b7e2ed82de844b08943d343c184462362122c3ad0489000e20b800287771ddc30043b98f0a25ea1dbc22312e90ec629184ae875f07fc20643a78eaa0eba1d2c6170c321f4a1d1c00b07430e6c02e424b96262c342918ab281d3092c22e80e8872b10bc668842c86ff2c3c51184b516110dee1f282d9079a2b321bbc14b029200a2173c2e708f90dd616c8b2f07a62bc216fc2df25910dce18d8de886df156c35a930880c3119c2378061204d0d0600588fe867b23fc815842285e30bc423742a7854e3712196cd23066a349a184c25d1b49029e25f80a685f734fc6bc80fb1ce90bae8778404857f00445fd855b181903a607484b2854b105c182424b805203a4488404d8016013211bc1e30be907a64d783bf0df20c22026c04d279a053a0dbce011caa09546ad404d809a03440f4418b836e062a0f4c04d08de07a436b838683d3013415f80590c2211bc05f80cf092241347ec903b072e24a48de9269067a08da026d33708de160c0a786d711a211bc0a786d903d2105436886710dae004c68282fb06ce0a5430881e9029e11bc36c91bb082a1b4436b83910b760cb400986711a0a195c266804d0d7a0d0c15283ed05d601d42a48d5b1a4e145c21f824b22d6350a152d1bb052a0a942a4834100ea356c23c8d26868329741f48aa4809b11bc0a786d903d2105436886710dae004c682804d05f7132426c404d88de18440f4814f0db246ec00984150da21b5c2dd84cd06ce0e44518804d07da28ec52a83411499013633885bb002611a451882fb03da01342314341947a2a4c527432d849e07b4270421b838e0cb20f4d33708de18441cd829506820aec15a83730b060e4c36c885100261b4436b86bd0b76341432b834306de3e3c1b2821b04d207a40f0815b0a2e11344728839080a1e940cd91f713850dce1a082b5002611bc1c9839b0db221442f88d0525be0e7c234434188de18441c9839b0db2214436886d706820ddc83c90770056004c35e8d050cae190c1ba83a306e50dde1a0846f0736184436b811f00260e4c36c88510da2160c2dd836f06eb0d940f4836b1c060cb21b5c97107790d06237839b0dae160c4688013073611bc36c839310a2341432b834f0c221b5c35e829505820d0c221821b04d2130428b8447068220e43d283750336000407d836a86eb0cb40f6827d21b10dce75e8ffd1d590dbe96c84d886db415c270436b9dca0cc46fa42e3907a0b8a19ec15f067a3d9a1b1c1c902f10d86598925486bf38048fc8eca86b336940d08d7684eb09d49c9435580ea29aa1a5c37f1d650d0668e8d491a86356c01c831b1ff90cf681084c9177d092e35e82950496229c5df432f9fe245ea12bc257066235b412a8e6a84af0cc413182571a79013626c849509520132196c32d125e24841e2432d92420e9449743298a462ef45c48ba511d6293a191c4b516f503b65078a97096a2a82074c0e901d9053e0a7846e862b)))) (q (q (q (ReplayFast.packedGroup 6 0x364c0aec15d07f60e6a09fcf5b20ee00ac0be81a5052a3bb40b5882d10721eec3d29277027d069683c8db882fb41e40be8db883230c8432e8f6b26ee20bc35e811103e60e5a0bec17d03b606920becf5b03b60f0c42481a31de1057636b93f10b0e4274901869b00fa19ac234815d065e255c03f839682bb06441cf4151a47a0fd400d40db8afa3012027c5770cba00bc0ae8f6b26ee1c1c382882f107220c43dd804e811300f40ae404f8e2e07540fd8111051a05f438c865d0232087401e84370ff6036c1d485cd0fa6013c17485910e69013e02780890f11036e352841102a2046410e803d086e205c40d8815101622cc0ee888518824aac06d85910c761724169862285fb05f48e788c71e6623140c1804f03b9069617e81a50342365a17ecd9303463c7a178c2a905910ba63f688b925550b263868577059105760ae921885c33bdc32e8e908583015480d81f0856f0d4c178419d85e2161c2374115830e436423540f58016348a028c56b0dde19c4397402d810a15e417084370b9a067c0ce802d248a334c45681810ed620bc07a8f45245e187432288a103ba0454028818283e70cfc38c409983e60262150c3f10f6909061208f488317011c0c5424780b20daa10ac69527a5025600a82cb012a0b02103c4110ed21a943a340eb854238fa05bc1fb03fa07fc504409580160adc04a85d7078a041c7cc810f03c212f43068207080203ac05b82dd076d03ae1e285d7020e3e64075409586ea3f6c2eb83c5020e0254075c39300b902561ba810f03be025408540b785d2091c46b83a0812b088c492860d078a447410a918715be02540629315016e0bf40754375878a175c686846e856f461c085421580160adc390871b042a16242eb82230c2244742b2856b0d260b9215bc589078a497210ac589056e497410a822306ea042c8c38adf131a4c2c4de4375856e162492e87210e3644743ff847d078216a423542b7856e042a112c33904490d8e34b85c10dc100d601a844d10721eec1b1817a86df00d41a481a106c7002409f431189d60172141c3111d2909ae27191e2838f071c0474269850609ac13441f9a05613f40fc435fa0f203a216fc3c500b504f63b0874d0eb219244b3409981320b7a043c08723d9048e091813c8193002c08580c9070d0d7609283f322d50d5e3c083911b9d0d4e00a805b05160baa1a8c5c307350c4e1898bb683cb07940b6434382d60502059c0850fd21e8c7b78c1101660f5c913432f8f0a0e6a117c3eb0ef208ba194c06327dd0c8e06481f0836306c477d8dc8803f4b4400f89c4856b016415a430f80b60b2a186c6f105250c261ff913286031dc436340b19d5235f40588e9885bf45dc16f847c83a747ac449922681ef074c07b81ae85f7154c2a78c5a84271ddc2c2871b0bee19243ff821285b318f491142cf887a0b3a11bc2d9046d018600a806085ef238c707408f94ae023c55942f384061404351838d24410bae005805c82ef04cc7eb408f811e285c03a8f29155a0e2410182eb1562054c179875f02ee2ad43de87c110c6209421387370ee213c455b844f22250bce1758ab10a024f3455b408f9e522ab41758ab1002a2ad43b98389011e20944598cbd0a362ada175d0d7156a0bcc55b8cbd142e0bac11b8aaf096a035c7948aad0ee618d2179c2f321ae2ad211bc459091a08dc25942f39e522ab41c6808f04061dbc29d90cf091a285c45b8aae85d74b9c55942d988b21d343ac9290818f031c23741f18016042a021ce0f008607c418242bd8d8a2ba215acb9b0e5509ee2e6827a856712b468642b192864bb208ec775023a17f428f415f82be102a152c74d22510a8e1fd8818852f1704553428f898e30ec2fa875325710a36190927a8517005402a42759d22350c1318de884e3177c147415f85660baa0a7c2d9029e057c1ba426b8e1e1c4477c42699de21c34779426192de1e54394424d8b764db427542459b6e0c246914239869e484c5fd412d92b238b2061c63709d9026e04d83b50b5e030a02fc12d00bd08262bb8cc081a70a8c06941758d2a1cc208bc11723cd05b6019879d00ed034e069835c80bf0984986805e82bf2bec1e78aac82bb15f43c9414f86f60dd2098c34f1e9103c620584010dea4f4a03ccec91df23a4c38b8db880c301843bb8055002605b4394406182be05740ba888700c201540a7807908521e1490d83a718860ce49348ff9072e09c41a9835108fa1894314862b0d4e03c495f89a7081101e61f7813080c305d402a814f00260574030807902bd061614282c280f3248c0aa8785243616fc2dc839706a6061431284d1001601e4234418591da0a5a03cc785207a01e4328417582be057402a8061029e248c0aa8785001619441cb807f08d105b65af93ba82ab0bcc0aa415d82ba057e4c5839a82bb01543c284dd0026193c39c86511ebe189431385bf0ad64b642648397001611a481b807e82b7097477b414f8b8630920a5cab316260f5c57e401f803e132c0ae414986c6137a069c3df119102365228323171d017e152879680ab002c02a80e90b76004c2c186d70da21b6402f805b1736023486a81490bfa15ac67f872d09b24b64264846901a6052c24a830109522182069c1bd1b22011c20080d327cd052e4a384ea829301544bf80e8811b015400980e90dae1b4436c805f1736) (ReplayFast.packedGroup 6 0x3d2a0d2c88d0fa1068e446888481d7223444140b18e461c74075403b807626046f7403b807e00ec6d74037806e02b618482ea810f195c45540378646015468080370646004c7ee8393073625e447d40378e621384056830920da3f74381819b07ee068c058877504a237ac7558ea91afa00dc2bf80e31cde401474e80871ead02c60d1902306120c8c0098fdd0e5202c41288b9b034d02c618484e1015a0fdc471819b0161068e27083f7015a0c2483682f683330e6c82240ad837a1cc203ec28f0e961d24056407180fa1c8c03841978e160c9a0c9c5b10099014606f810e80430084028419180420aca0c7c0210425063601083288137008404d405f8042017a061c0210185062e010893c830f008417341838042062a0c0c02104a505be010816e82fb00840e7416d80420f2a0b2c02112ad018e010806280cb0084032415b804219520a2c0210ce5050601084ac826b008468c411b80421592089c02109d5040e01084e481d7008423e40b3804207da056d17f098e4e2a048c02105ba1692041c0210446064a040c021062101c601089650e3a01f2029c8bb03a2071a026c00b000d002673a878b1dc5001e6b4804d1fe6001c0048d892036422c0fa804904623bd44d48e7d23aa0a542e6815b0e1a0d7c10482448013001c0268d690106378400482c11de9002600489a9009a001c72880531ad23fcc0198579055211244178839106a20cc3f087bb0f4a22247b780b300e209140258e1120d6154c0ad870d05e23d042a1831b0a8e152c2e48e910d0a3cc4092876f067e090c04080fb0fe102063d2800100ef066c0a6407186de06840c640098142001c6528ca91ca201346b48ff3220a3bd4224882f02220024836824500ee39f47c6807080ef35a47a8800f04661544836824522aa001c332829102da0b840cc839d24f101c60168712801311244198f6f10721e944178f450af2014c10c8ca5195200cc21b8295055a39f4447878b0b9a48bc0e1922703060e7437582d1047e1dac0898f4b0fa6198432b830b1d21001e6b4800706be0912003c04d1ad23fcc92a88331ede0974048815b000e35dc80d908b03ea08c472989a91c7e0a5438683330b9a34e42d985ec800f02440ad804d1ad2020c6f08ff324aa20e43d2879f105e15cc12e814113524414729800700ea01c40ea8e410012046c040874f1eea27f471f4009806610dc0818183001208ca003d1051ca6001c0818233015a075403b8e41000a19940758180815b00cc21b80730322060c72080098cca38fa003c0330012001c056813500ed050692a88390f4a15cc0198333034205140a080091f95040e14a8033086e0ab471f818300e2483a048cd69009a163464a819722aa0a547f9857304ba4df40b58e4f006b068c01a408384ca0964728408184363b9a026cd571ad234cc12d8de10122356c8aa8081009a3562040cd571ad234cc0488d5b23aa01240cb9155052a00ac83582451a9215cc224882f107220cc7a287a51ede02044d482ad1a7e1c4c3c581c3245e483c913832503fa068c3758ff501aa3d92040cd49089220e43d287bb105e1f844199155052a4754024802b002215cc2ca8bd3179e0684059836f069200041008005001202040418ba90632350c99f833f048605f42e482d70fee1ebc0ee810302ca3c220bec573041e0b6488190e2812335a46ab8d49030e091404880110092065c0c78d59089205f4419854b0cae197432d8f6f1a863544185839d0f1634fc3a789a905523d020c7cd571ad234cc12d82c11bc105f66ab8d69030e09140488049032e34cc6a48573086e165410c8449105e20d441981110d0e1f4c4448f6f1a7e172c6a6817d200a08cc1ce828d1a8619944d4833305e105f66b48295031d02466b48d49046a3d442c582951ab205f468e82af057234fc04889a882fb35a46998d57046a162c6ac8f51052a352421b8595089220bc41a883311123dbc0be86871a7e063e15689a906660b220becd691ea208d42c58d591a9211244178835111220cc7b7817d1aa20a542a5865d1e82350c4d48f75055a0e743c58d3e830f0d7c6b4417d852a355c2b88d330b2a35a432d82cf1a7e0ab44d4870d0d0a16cc2a1415b9ab6056c72a416d9c82350c12e8e90828f0bec11a410780b215ac14986f9028d041614d922480b707c402d40f394fe0f8c52c40e3806e15ec0e940e1808e127206fc877052a041407280e301be0054079810704e2038401085510ab21714126805c81c3037c071810501c20a540798c131ad103ce08280e302da061c079846a82db04146b480f3804204149c280e303c607ac12980ab053e268c062832310ba008401980e303c607ac12980e101ca03cc0b68fb5004a05340938447105e216c12a8de901de37dc135834682db05ac0f2816d0452014c6ea40b7816e4d540c74095812a0c3a0aec04d059500869018419082a008463d41518cee319a09fcc95058d01e6764909d1ab205f483c813f02a201e47ad86d702ba1b5c83c85871eb641dc00781db058e24dc152839b1fca0a8c848830c82a307cc0d28f5b20ee004416982951df23bb40a8816b1d76072c41c87bb0f4a0dba169c1f3034a05f47ad82950afa3bb40b5803483e7076c6c5413f834a05f483b800d1eb6076c9f78caf067e04fc6ca8d8f02d61c5c08c85551b32151436b87b30632)) (q (ReplayFast.packedGroup 6 0xa3200dc31d1a4500460f193f48013002c23780451dca012400d8e8d0cda076c8aa9077002248f41ce802d1b063b0c0228ee500b6020c004402d843e063c0ce401b9d8601240ed8d83008a3b942c285b11dba006c6d88d4f02d6323c08c80671d3e1b5c7ad82b7052a3b8c2bc81e70aaa0c640168eb327e239d2033cec3003636c41898edc80933b7400d8db11a9e05ac76180451dca37d412a873b1c923a34115866d0442161436b818f2055011600d8db11dba01146fa83350afe3b0c02480671a9e3eac0b581d5209e3a3439f8eda80cf01b404840499d3e01146fa825f0121011600d8db11dba3b0c0248045213a3b8435f81f51d1a02b404c40499d8615f400d8db11dba19ec6478d4f25c205ac9d081d51dc220bc7468f4500ce392446990771eb6012414a8d83013e0d2c9f882bb1cea02ac771409f852a3b7400d8db102d60d0c82781a101463b6c7598f750e9e0aec1ce8e7504f63b8a033cedd1a9e4e8441a886b003636c40b581d51d1a41dc0068caf1d3e1b0c284401b8016006c97090791dc1006e00d800b0501006e76f80c71db637d476180df0b0a030c36b800b00ce48ac8fc801b1d660adc8ab406781be030c6fa8ec3018e3b6c6a7922b00363acc18b8e8d24ae264a00dc82f10b61b5c2c2843d0b623b7400d8e8d0cc633bc8f184c51d9a139c285850f0b42039c3c68e751daa088c80e9241013e199c22e84a901620594033842b06ee12740af8c4281cf20cc7b7882f1d86160410b8c8f01ce019c771810502860e9438481a681cf1c0c39381431dc5037e26c80c7818e37d426b8ee50016353c0188edf1dc61c2c761922b107220d441987df11123dbc7c2819702863acc746874f1ce9031e06184d701920152061c00b047902ce17d902a815b051c02640999d3e19ec2d886e118c502460058d4e8037072c00d406780aa07c400a80cb032203a2029cdff063e3a4a025c5f100ce012c2c380ac8097014c0488295009617c420d40678b46019c127835b0be2012c0488dab0d7a3a1c75581f51d31014e2f882ea809717c402985f100160264059805d052a012c48640b38442048403380290be2168c127835b0016436402e827f0166160c2c38ccc81674364005805d13ca18bc3a682210b46093c22b81f8815700b438940998b46019c127835b21b217c40f780ab0132161c7ad80b303620a9c156873321260ac2059c1ef0132161c03390d90be20194056c053205502662d1809880cb161403240ab8b4641e404cc067049e0d6c2f881ad0123019c86c85f103de168c2c280530b8a0196048868f015a1cca031c1b3037202ca02fc32b0505014e00580cc805737546fb82771be1005e11d88b50e820d32003c00b002e014c003806308521b5c7ad81b7270200ac79480c300be03944b18faf03e2037c53280651886056406340659f6e34cc19682bc80bf005c029802b0186002c00380631eb61e0436880991e5217042e181ef03d61b5c214836701ce03ec70780ab2506117c02f8525279e01940a240fb802e014c031800b000e3d6c01585c31e523eac06181ef0dae0d9c1bf87dd0a4a017c234928318e102ae00580071eb64e0470780ab270a4a0c12a8fb71bfe074437f40e78026002c029800700c61b5c36885bb0b8200ac0c580c38016001c03186d10b7617042e18191028201540728faf018500ae029800b000e018c36b86d1123600aa052c65d007e453a015c0530016001c00b80631eb61b5c2148367021e00ac05287dd00163ca4234845900bd0296214810f2506015424e405f80164e040a48af314622c545a68a7916563edc10080fe8057002c0298007002e018c7ad8fab1e5210a408793810dae1e0435e837f121208a4693802b00be35c424e80fb0322283c01b815b1f6d017e0da9283016605e4094805f060a0eac171402b8016001c7ad8429021e4e04006802b018e152402a84e302e202947db406380160a740034053802e0bac2148f370016014c0068063024625fc23640539e6e002c9f7846c802f081c00b91610f0210cc10681e3207a3f8c36b8f5b00aa014c9f781ed247208bc45d8af280a7002c08f81b700a6039c14f81171175039e15a836880a708bc8b5804386620dca00bc7810866077c02c8207002e25c41df4017801645841038f5b002e047c36b86d10f0240f402c804301020f6460481870dfa1bd449383391a1a08bc45d81e88087081c029800b22c23d6c00b811f0dae1e04219820d03be40f43aa85db077a039c99792ef067208bc0f48055008507a604782bd06b1039e8b082070f0210cc0ef8755077a3d6c0058017023e1b5c106805901ce015400581b70d7a15246828657060600a40158ffd11560cc43868dfe80a745847ad87810866083481e81ed24720154029418780161e040408c0904e1005e8b086d10f0210cc0ef93ef002e00640f49379030e091a103c04d1e6e002c23641f7807200cc01f8d1a83eb1974190937681ff035411d91b9101e20343d787e50fea03fc133829905a907ce2a78551052d07760928c6483a7002c6ab41d18c8605e20c7d0690b0a1ddc0c78288834b1f240d241cf83963f6c91841cb83960fc49a541cb801648c402e83f5247e16da0ddc01500262652056c2cd037626f201bc0371fba48c405641c7911a081a027c88d009d070e44682fc805b223401641a7911a) (ReplayFast.packedGroup 6 0x2c6dc8d591d5205a40eb8ef50b0e3b240e88313106a0964749886b1ca6168c06386bd02c22d9c774915f25b213842428c990935075e0058d5904ca3aa20e8c82d1d91073e764800f00f23be46ff8479253a47e412a8ebb1b72014c0ee8e528223003c17540cd86ce420a030c00b019a018408841cb9bfe37b43868e00832302f419c8190835b06c40d680ed02720e0c6d5419988e2124a0c1c18303322cec0e581cd896a00220e5c1991676072c0df818316722cd411b8b371c2a29ca0e5d3cd1671066653981830d06002c3808198808b00f402240db86aa055a00ac38d002900f601e80da83870b7c57a41c1801e35120bac0c902e901e602a8078837b07ec94f40e38536038a024c585009103ae20880ea83771dbc31f41b9964e2aec6a383e91629048618283070032306a04bc0bd013d00a605f80288027004c04b40318062048200fc013003d045e009811680cf004c03340498026012205bc031016d0236018808c80df004c03740ed806203b2020c013008106d60188210836700c491c41b1806224220d6c03105f106ae00989708353004c68241a780620cea0d2c01303ad067e018934e833b004c4fa419780624a0a0c8c03116c5063e0188f58831700c45084189806223da0c3c03111e506160188a36830700c45154181806228b20b6c0311461059e0188a048053004c0144165806228920b1c0311445057e0188a0082b700c45034159802615aa0abc031144d053e0188a3e829700c450a4149806229420a3c031148d050e0188a32826b00c4501411f8062286208ac031141d043e0188a0a820f00c45094103806228e2072c0311435038601889fe81bf00c451440dd80622822065c031148103160188a44818700c452440bb8062292a051c031145d015e0188a0c80a300c45214013802600c6191814300a20e6c0f880cb001626340a181f104621af402880550726015c05d80a301a6351c08f899d1bda0d3c007803109823a2475e865d048e037c14f87da8147015c005898d028607c4118805100aa028c9d8899c8147050c02a814f01c2073c7c9405780a2030c205405183e2032c118800b041a3ebc02b898d030201442f5405780163ebc106800b12c60454026405180a207c405d814300163ebc1068055260a26344b1813509260454083810280a3002c106814300aa01440f880a300ae051a051c1f1219e032c1254057841a002c02b810f03e2433c06580c512a2272c26780a280af03940058faf03e2032c873800b1f5e07c405090cf019608c45328b0915d6015c0a581fb082603746a3814902d6059c0d281a88293002c7d780e902aa359a0a3c0cb011d05160bf851321d206aa061c14300aa030c1cd4143878a0baa0a0c1411d3101fe03f80b8828337bc12f8d4881cb03940058f98827f161c2e240a7814e13ea09ecdff22aa3be207ec3892089038607e80d2812f124c24e809709c20db426c80e100521174139413782160132038c07106f20e2c5b2411186a6193a083c00f009903ae35280ea81fb0f0c088872a8187030c0ba40db8632036a000c361000101860078060802314ec008853c810304fc16140218042020427040df81220a4205ac0bd25e5008683c80208103003c8b04021a2c2001c1c880550f02002c81e82cb05862ee40f692f301224fbc0ac85bb0b8211a4010810680ff0624012805e80e32dac1b88b7c80b30c0490e91f080434564231400f8dae0e6c03886d70042413436b800e804301c402c80810dae01542c286910ef60a948a382a1004203f49a585a10b460e5c1b2916903c207bc0ab816d25e61272038c0710dae161406f8055075a0e5c1cd800b085601fc05a865080ff0594315846902aa01fa097c05b02b504a63d481c102d6469a040c6d70b0a00dc34d866b09b602f40404121840a07fc50f411b8c36046a08ec0d70c363ecc868411b8ede191208bc9711fed04460a786f501a5043625a8fbe8193015416f82ea815b348c6a18321063a356c8aa8d2681131dc41c0915c80cf1a543ba808910f6015408e401584060c548f8400f8516003c05682c317720b2c064801500260e6c1cb8785086622940ef8f1100ce10ea007c0c920ee161c0ed800f015a0a2c2e193ab058e0e6c1cb8785086622940ef86251e2206ec17f933481930184064862b15ba0cbc0b240c9a26202b6040800b015a0054064923921b2170c2df85b906a611a41cb839b0f0a3d7c15584d108c5032689d8350815b02b456e839a815b0a2c4914081893a015602a80e901920204390871b023602b402c812e815b02b4040c3c50b06002c00a813d039a02043a2410b828e003415f4105a2564a8c289406785fe061403341038ef6098205ec1bd00b202f407fc00b08d102f605e818281f70b0c0de82c481ef120c24b403f806600fc693404380863cb2078c3e9026d039e2ab81f281bf072c66e40c78b0e40aa04dc1eb0135030e61180f0815b1c9c06440ab83fa03da037c36300dd026e0ef809a814710248e3824a813f07b402d822480a3014408540078722001a04cd037009902462ed85df0225020e347808280b7011c02d849c80bf06b402f810d1c0102264bc821480cf16e4143404f83ee2f9c6b98d2c80931a3c4f88102808b0c84027402d8cba00e421b8321115204640448f6b0e2e07d40ea882f033e1da40b181110386))) (q (q (ReplayFast.packedGroup 6 0x228423884970f5e028405b8100808f43ec02393cd1731011e87d8a91008e08dc03980bb02762dfa023ca91017638545c340238eca001200bc115279a008c06e804700da038400b805702fe041c00281710111011e00b805700da038429180a280473ca408a4017802e008c02380c9174203b2023c06d011e052c0028023025201f40878f29279a037405b819f020e1a0435180590c7a011a011c06d022a04a404581350c3a008a045c08b0147052c047d0fb0229008e9e68f29020e037405b80228117045403680e11e524f3406e808b033e4a92045c8211026045403680e10116056c890826d19bd022e13e8cde80db070c00bc02f02bd001600b812b000a01b400b90fb011e022c09083e30eda4f04053406d802e022c09090fb011e028c0538205104a219405f806d279a06fc29d853d00fa1d240ef80b309de147205fc823112a20a440f87cb07c61db4291817f22e6144c85d81ae8147005c051801721f629fc06380c90ee2022c053820514b244ac45b849314ea11c423f810514ed02a625f8f66814f001406f408ba19a005a037c6a506f216cc3654017815200160028008800f002c6a2400581ee00140df80bf0f02029c0a4808b0902001c438887310161fd406a806f06ce0e4453c8b6d1656005c3ee8b1481ab022c0538149000e21cc3fa93d127222c5459580d51f39001e00281bf014e02fc0a4847f16a61204238878100ce2d742898ac500de070c00340bf814e03cc05380c902922e845a98005037e019c5ae8183032a2b12053c00501474f340df408b800a06fc9e6816c802b4f7c24680e70339001605f8f2903060054866811f03fe43ec0da80c90146060435186bd02ce067c28080050115028e00a80bf21f6061435e8f2900fa060c0cf90cd014614ec29e811f0e96078405340bf82da005600a8149017e116407f40f78192124a079c1c3005e2bca05fc015169a385453c401d817e03da00ac01d032e43ec25a876f118204ac10290cd0192004424e844f0026028433d817701e6005456187d916a103ce0798a59076229fa0bbc18f0326468c5a5412b9e52060a00ec197096a2d0435e8f29030629d4095850105e6054c0bb801c832f43ec25a823716923ca40c190cd1582065403e8b42832b03243ec90ad0209064e5a18a77046e14045a5417587f605d20c7c381071a29da01ac035058d062e05780c3118207345be402f819200bc14a8111005e05ec01c8340805f1384017806a81f301d407c417b805a01aa0b8c0a100d5018e01c806280cb1b7c371868f0d2e01941e3406180c206b209fc061027d00c6030803082d301840ca416180c20cf2046c061011903b603080ec82a30184826414980c206c20a3c06105c9050e03084fc827b018469d413780c240aa094c061031504860308ac682330184536410980c22a8207cc0610291038e030814681bf01840a140d380c22b5a063c06114f502ce0308b4e815f01845ca40a980c22d62052c061171d02760308b8a8137018406f408f80c22d82042c061164501e60308a8c80ef01845c2407380c22e5a036c06116a900e6005800f08dd001631e8000800722ec1658003011e0fa403180d31fc62c4a001c2690172000416588bb000615dc198804311760b2c6b88001033637bc26c849b089200e4389817b248a072439f882f1bca00142a3833f1baa1f8465d82cd0485000e01b819b1b1a380400180e31d02026c0e2820b1625018e03184e1032e01ae064849c80c703243984053889220cc7b788390f4a20bc7a2857711224e6460891eb244e03e4800404b80c202ca023c0c9000101061a78120807b496402f4035858600b664c835f09c1003603084fe8007089c02184c1062e3a52000c00100163562000c00306be0002001c00300da4102001cec9000200b47548079001e37fc77c922b04aa20e472987df000600bc5f484d902a2014a001c0611d9200b475480791bfe0954729804b0b4648ac41a888910721f7c0078ef9025a00046c5882b1d76003414a8e0f0452077474980a523de1af438184fd1256000c03182db2591000e204840b076610a4001400d9d9200b4754800100f237fc91588390fbe003c77c87a504aa394c0198be9039e014c73f8125195e47ac0068076805f02f4023835f052a065c0c7829e805b042483c80018082000477a80791bfe003c77c8ec9001635646dc929d005a362c0948f6b10721eec94e833503ca02a417a402d8082000477a80791bfe002c6ac8db91d92003c77c82551ca64a7414a8335025a3bb40b5834303aa066c74981b3195d000600585b1008235641318dff000204dc749400180163b246dc8d5900023be41318dff195a00b401e8d8b21163aea000c98900163b246dc80010b62356433d8263208201d409e8c99052a362c01a8ef08003002c72f8ec9008236e40c9810b1d2600046c58c9921163be401e8eba800301040058d590326042c74989891d9236e482a88390f4a20bc1138cad005e021473f802d027a0a54156800103423aea016c03d005900be6dc8119043a3b2421b800b1ab200bc0578789052a01cc0ea813c80833bb40058d591d52010412c8e52808301840b08ed10016356475480e904be37fc06386bd1b72002c6ac816901d23b241898e9300d600bc0b884e3068e13843218585008202720b0c00b1ab23aa40848061089e) (ReplayFast.packedGroup 6 0xce4091812f029a012400f818d024e087432e8027005622ac0048017047e0f4200cc0e9002603a400780050032007400dc095012e010c01d4019800e0fb400e80e9028e49640a1842907f2016c16f800f025a011c0288053115a20bc7a3885b025e0ce41cb81ed029a049c7b380570b4200241a384ab0032127c00d8ddf0061007600280e9001e08bc00383ed01d2003c16f801589ba3dd40224007801603a400782df003a41e4003803507361af42dd85c10122014c01d8059007e021c0ac400781d2007483c800f05be001c05e80fb009e09bc35e80910002014c01d81a90006021a003c01d000a0f0c07490790266003c1b382df07361af4003800100a600ec00a803f104a201401e865d000622aa00ec0e900260e6c07486bd000a003c16f812d00a2012c023801d02d620d44358508808b0004029803b009601240228046805b00b424e40038006417202cc003039500ae001802a80af000c07740099f860022029c0031bdd01460018df88097000c6cd4049800637a2023c0031a4d01060018dea807b000c19b403b80063802018c0031bc9009e0018dd48037000c6f94019859a0a4a00bc0f90211000e06480190006002c11388ff0846009c018805f002d006600c8039093a0db405a4019800a00ec00780030016089c00c827504c6006a01dc003044e05e2012c37d000d0066001822702f2003c1a24003807600e401d8055000a00bc00c802505da002c1138047045a012409980510322000401e80031afe012c0208d471d7a3ab402981ab02260b74738403d807a0012028c125016a0572024c227045d011e00280250016089c4ce83310d510066002803b004a00640078131007b002c113803d066206da01ec00b01810066002803b004a006409280390472011c01e4019800a00ec0128227045e0134124801919c5011e0058256807b002c1138842807700941138005007602e2012c03d004a01aa01ec4e10072138401dc00b044e108c47f80318b0a00a409b40278016089c0a0401d807611344134017805e47e200ac41f23b600c2009c00f002d002600980091e52036a009c0150025005e83c84e0802b002400b8fe3002a055c1008a6a802f00241fd83ed07f23ca40028085164e2aec00b8b250b660e14340800b1aae07046ad401796360014004800b14d60e0c09c8d4501ea0e448b58b1905de350a00ac0091fc6005446d800b02ea06e200ac0091fc602140ab80c9006a000459285b30f622c74535800b03a60e3c6a381c1028600746ad82930e1a1b9c5934013801200bc7948aea8013001c00b801300ce2c9c013802f15d6070c55d912b10521ebc3e583e302ae0814064800b01b6354c0868b1d174200540048b21163e148c05583ae8027009c00b8007164a0e2c0ab85b324522c740058a6b1c2a03f40098b1e804f021400bd3cd002e026c003800b02320e6c07e4017802e4f341d14017a79a0e6c003865900160b7c0048027093a00b400b4037819200a483c8037007a03ec1754037806e054201ed079000a00a402f9079000a051c92c83ab017100a6005802909c21b3436985bb0b82032401e8c95034a05f424d403d80521384369853b0052138436686d3022216ec01e8007085e0fb48d881e3034a01941208422807b00a420e84e10d2a04442e080c90106020416280d1080a045c0248061001100a683c803d000a017c014867709b100f636686d30b7606940be80f68053017406485c11c2206a4014807f058900a60b782850079005e0aa84228023167c0588150801b059403a8a68800f0014008800d0f3203140038075151500460068a8b06ce0034062801116f6035c0468017034e029403a813921c60e4c3ea87ab089e1f048b4817302a62e0a008c017001a0314064800515161e6403a8007072600445c993911706054c0de87bf0f9203c45d08b888023019c0084017801a00bc58181c315a9004e9c883988023003406285ef151601d4014400d8022004c04e90fb00e6038c86693cd016e034c0648079001a148c24e849300ea02842388145001604cc23781c109c1004e87d801100e6038c9e680af00f21da4005807d08de220403b4011802e230411b93cd0a7a03240f18011002618c4005816908dd00a61cd8006802f00a400b814f16ee4f345448e1516f9005e0048029096a032c02890cd008e1dac9e680b7002e030c0cf84690b664b92028c029001212d406580470ed6113c81b80510b620d1c034853b279a005c3a580c3019a2162028c099005303248668047005201449e68b8d01862df456c86e9096a035c2918199113d01469e6818a8053011c3b5802900fa014402b8b788053138c06490cd008e1ba402c8ad30a4600a40368b650d4a1af403889bb136e053c2d980470ed621c4436881f116622fc075806f0d8e130c30b86190cfa15343e2886b106e1414222800b00ea35aa014c059008e053c8668ad301262c0406491691ece118424e84cb019e00a202cc61b008e1ba428585b3019243343b58057031203940c3852300b206ec2f485e70bca0224439881f10de213c075810322d2113c045869f0d421f143eb88370fd2124c2389241094e3f1406c8279088a3a12045c61b034607640cc84a6811343340728047019201b60cc851280b31ba44508897103e071c28880a90205015e2d980c9219a12d406b811b023a)) (q (ReplayFast.packedGroup 3 0x132000c17b005e004c02080550002002c02380190072000c003800c8033001c0314017800e02b200ac00705d5004e003807a8023001c7ad400f800e058a004ca65000f001c00480e9001e1e440148150801f138400380e9006e027c2708007000a03a483c805e8013002c074801120f20044002800901d2001c014800f0035004616f802d001203a400380290046003e2c281608013003c07490790011003e00484e101d2001c014813d002204fa004c005000e009402040078016001c074800f05be006435e80211e520d5c36885bb11b60fb42148013008e00040288053007604b40198437274220bc00a805b06ba) (ReplayFast.packedGroup 1 0xc7948000800700bc007802f000a002c00a800300ea0022001c04706be005c023810b0022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28260 : (runProg 6 (evenMask 217) (s28260,get4 s28260 0) p28260).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  intro h20 h24 h48 h76 h88 h90 h100 h102 h104 h106 h108 h110
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28260 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3563,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z763 15),(R Z4735 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1547 u90 90),Z6104,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2790,(R (R Z7214 u24 24) u88 88),Z2790,Z2790⟩⟩,⟨⟨(R u1 Z195 1),Z3767,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1053,(R Z4980 u76 76),Z1053,Z1053⟩,⟨(R u102 Z1900 102),(R (R Z6359 u24 24) u88 88),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2978,(R (R Z7410 u24 24) u88 88),Z2978,Z2978⟩⟩,⟨⟨(R Z377 u24 24),Z4038,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1277,Z5365,Z1277,Z1277⟩,⟨Z2252,Z6600,Z2252,Z2252⟩,⟨Z3175,Z7587,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z630 15),(R Z4402 u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1407,Z5738,Z1407,Z1407⟩,⟨(R u49 Z2551 49),(R (R (R Z6949 u24 24) u88 88) u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩,(R u127 Z3297 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3614,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4767,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1628 u24 24),Z6163,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u63 Z2826 63),Z7246,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z247,Z3831,Z247,Z247⟩,⟨Z1086,(R (R Z5051 u48 48) u76 76),Z1086,Z1086⟩,⟨Z1978,(R (R (R Z6387 u24 24) u88 88) u110 110),Z1978,Z1978⟩,⟨(R u63 Z3023 63),(R (R Z7506 u24 24) u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4128,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1298,(R Z5499 u48 48),Z1298,Z1298⟩,⟨Z2347,(R Z6721 u98 98),Z2347,Z2347⟩,⟨Z3214,(R (R Z7743 u98 98) u108 108),Z3214,Z3214⟩⟩,⟨⟨Z688,Z4458,Z688,Z688⟩,⟨Z1464,Z5826,Z1464,Z1464⟩,⟨(R u113 Z2623 113),Z7050,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3361⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3647,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z926 20),Z4853,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6220 u110 110),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2882 u24 24),(R (R Z7307 u24 24) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z284,Z3874,Z284,Z284⟩,⟨(R Z1123 u88 88),(R Z5107 u90 90),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R Z2105 u42 42),(R Z6410 u98 98),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3086,(R (R (R Z7523 u24 24) u88 88) u98 98),Z3086,Z3086⟩⟩,⟨⟨(R Z482 u42 42),(R Z4258 u90 90),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1343,(R Z5560 u90 90),Z1343,Z1343⟩,⟨(R (R Z2505 u104 104) u108 108),Z6781,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,(R u63 Z3241 63)⟩,⟨⟨(R Z719 u110 110),(R Z4538 u48 48),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1499,(R Z5870 u48 48),Z1499,Z1499⟩,⟨(R u100 Z2687 100),Z7104,(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3706,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z985 20),(R Z4939 u76 76),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u100 Z1800 100),(R (R Z6294 u24 24) u88 88),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2927 49),Z7341,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z331 79),(R Z3959 u48 48),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1174,(R Z5168 u48 48),Z1174,Z1174⟩,⟨(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u110 110),Z6527,(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u110 110),(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u110 110)⟩,⟨(R Z3121 u108 108),(R (R (R Z7549 u24 24) u88 88) u104 104),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R Z562 u76 76),Z4318,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1390,(R Z5585 u90 90),Z1390,Z1390⟩,⟨(R u113 Z2534 113),Z6826,(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z743 79),(R Z4678 u48 48),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1515,Z6023,Z1515,Z1515⟩,⟨(R u113 Z2745 113),Z7186,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3574,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z787 79),(R Z4740 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1551 u90 90),(R (R Z6115 u24 24) u88 88),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨Z2794,(R Z7223 u110 110),Z2794,Z2794⟩⟩,⟨⟨(R u1 Z206 1),Z3774,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1064,(R Z5004 u76 76),Z1064,Z1064⟩,⟨(R u102 Z1907 102),(R (R (R Z6364 u24 24) u88 88) u98 98),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R Z2990 u42 42),(R (R Z7490 u24 24) u88 88),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4058 u76 76),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R Z1285 u90 90),(R Z5393 u48 48),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R (R Z2268 u36 36) u42 42) u48 48),(R Z6656 u108 108),(R (R (R Z2268 u36 36) u42 42) u48 48),(R (R (R Z2268 u36 36) u42 42) u48 48)⟩,⟨Z3191,Z7631,Z3191,Z3191⟩⟩,⟨⟨(R u79 Z645 79),(R Z4410 u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u20 Z1411 20),(R Z5743 u48 48),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u113 Z2572 113),(R (R Z6956 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3618,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z875 20),Z4810,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1644,Z6176,Z1644,Z1644⟩,⟨(R u127 Z2840 127),(R Z7254 u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z261,Z3847,Z261,Z261⟩,⟨Z1096,(R Z5074 u90 90),Z1096,Z1096⟩,⟨Z2015,(R (R Z6391 u24 24) u88 88),Z2015,Z2015⟩,⟨Z3042,(R (R Z7510 u24 24) u88 88),Z3042,Z3042⟩⟩,⟨⟨(R u65 Z446 65),Z4138,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1302,(R Z5510 u90 90),Z1302,Z1302⟩,⟨(R (R Z2373 u38 38) u42 42),Z6752,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R Z3224 u110 110),(R Z7768 u98 98),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨Z692,Z4482,Z692,Z692⟩,⟨Z1471,Z5830,Z1471,Z1471⟩,⟨(R u113 Z2634 113),(R (R Z7082 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3668,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z964 u84 84),Z4857,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6232,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2886,(R (R (R Z7313 u24 24) u88 88) u104 104),Z2886,Z2886⟩⟩,⟨⟨(R u102 Z288 102),Z3880,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1127,(R Z5113 u90 90),Z1127,Z1127⟩,⟨(R u106 Z2112 106),(R Z6432 u108 108),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3094,(R (R (R Z7529 u24 24) u88 88) u98 98),Z3094,Z3094⟩⟩,⟨⟨(R u106 Z492 106),Z4270,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1363,(R Z5565 u90 90),Z1363,Z1363⟩,⟨(R u49 Z2515 49),(R (R (R Z6796 u24 24) u88 88) u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3248 127)⟩,⟨⟨(R Z723 u110 110),Z4543,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1503,Z5963,Z1503,Z1503⟩,⟨(R u49 Z2701 49),Z7117,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3726,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u20 Z995 20) u24 24),(R Z4951 u76 76),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R (R (R u100 (R Z1866 u98 98) 100) u104 104) u108 108),Z6328,(R (R (R u100 (R Z1866 u98 98) 100) u104 104) u108 108),(R (R (R u100 (R Z1866 u98 98) 100) u104 104) u108 108)⟩,⟨(R u113 Z2943 113),Z7351,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3986,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1180 u88 88),(R Z5313 u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2193,(R Z6548 u98 98),Z2193,Z2193⟩,⟨(R u63 Z3127 63),(R (R Z7555 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z579,Z4350,Z579,Z579⟩,⟨Z1395,(R Z5628 u48 48),Z1395,Z1395⟩,⟨(R u113 Z2538 113),Z6836,(R u113 Z2538 113),(R u113 Z2538 113)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z747 79),(R Z4694 u48 48),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1519,Z6042,Z1519,Z1519⟩,⟨Z2768,(R (R Z7202 u24 24) u88 88),Z2768,Z2768⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3579,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z794 79),(R Z4748 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6122,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u102 Z2799 102),(R Z7228 u98 98),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u65 Z221 65),Z3816,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1074,(R Z5011 u76 76),Z1074,Z1074⟩,⟨(R u102 Z1960 102),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u106 Z2997 106),(R (R Z7498 u24 24) u88 88),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4070 u76 76),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1290,(R Z5413 u48 48),Z1290,Z1290⟩,⟨Z2318,(R Z6684 u108 108),Z2318,Z2318⟩,⟨Z3197,Z7642,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z656 79),(R Z4418 u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1427,(R Z5748 u48 48),Z1427,Z1427⟩,⟨(R u49 Z2595 49),(R Z6988 u110 110),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3633,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4822 u48 48) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1655,Z6184,Z1655,Z1655⟩,⟨(R u127 Z2849 127),(R Z7278 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z271 u38 38),Z3858,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1109,Z5082,Z1109,Z1109⟩,⟨(R Z2027 u104 104),(R (R Z6395 u24 24) u88 88),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3051 127),(R (R Z7514 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4148,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1306,(R Z5530 u90 90),Z1306,Z1306⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6762,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R Z3228 u110 110)⟩,⟨⟨Z702,Z4502,Z702,Z702⟩,⟨Z1481,(R Z5834 u48 48),Z1481,Z1481⟩,⟨Z2647,(R (R (R Z7088 u24 24) u88 88) u104 104),Z2647,Z2647⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3686,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z969,(R Z4898 u48 48),Z969,Z969⟩,⟨(R Z1786 u36 36),Z6252,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z7317 u24 24) u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u102 Z293 102),Z3884,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1142,Z5137,Z1142,Z1142⟩,⟨Z2122,Z6443,Z2122,Z2122⟩,⟨Z3106,(R (R Z7537 u24 24) u88 88),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z518 15),(R Z4298 u48 48),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1370,(R Z5576 u90 90),Z1370,Z1370⟩,⟨(R u113 Z2526 113),(R (R Z6800 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u15 Z731 15),Z4630,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1507,(R (R Z5974 u24 24) u88 88),Z1507,Z1507⟩,⟨(R u113 Z2727 113),(R (R Z7163 u108 108) u110 110),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3737,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1026,(R (R Z4966 u76 76) u90 90),Z1026,Z1026⟩,⟨Z1871,Z6343,Z1871,Z1871⟩,⟨(R u113 Z2953 113),(R (R Z7400 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z349,Z4002,Z349,Z349⟩,⟨Z1241,(R Z5329 u90 90),Z1241,Z1241⟩,⟨Z2214,(R Z6566 u98 98),Z2214,Z2214⟩,⟨(R u127 Z3152 127),(R (R (R Z7562 u24 24) u88 88) u110 110),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z585,Z4360,Z585,Z585⟩,⟨(R u20 Z1399 20),Z5662,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u49 Z2543 49),(R (R Z6903 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z753 79),(R Z4712 u48 48),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1530,Z6052,Z1530,Z1530⟩,⟨(R Z2777 u38 38),(R (R Z7206 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3594,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4754 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6152 u108 108),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 Z2811 63),Z7236,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3826,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1082,(R Z5034 u76 76),Z1082,Z1082⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R Z6380 u24 24) u88 88),(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨(R u106 Z3008 106),(R (R (R Z7502 u24 24) u88 88) u98 98),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4110 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1294,(R Z5439 u48 48),Z1294,Z1294⟩,⟨(R Z2342 u110 110),Z6712,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3201,(R Z7708 u110 110),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z660 79),Z4438,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5752,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u49 Z2609 49),Z7036,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z917,Z4827,Z917,Z917⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6204,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2859,Z7290,Z2859,Z2859⟩⟩,⟨⟨Z276,Z3864,Z276,Z276⟩,⟨Z1119,Z5087,Z1119,Z1119⟩,⟨(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R Z6400 u24 24) u88 88),(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z2052 u36 36) u38 38) u48 48)⟩,⟨(R u127 Z3062 127),(R (R Z7519 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z471,(R Z4176 u48 48),Z471,Z471⟩,⟨Z1310,(R (R Z5538 u48 48) u90 90),Z1310,Z1310⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6776,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 Z3234 63)⟩,⟨⟨Z709,Z4522,Z709,Z709⟩,⟨Z1494,Z5856,Z1494,Z1494⟩,⟨(R u100 Z2679 100),(R (R Z7093 u24 24) u88 88),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3418⟩⟩,⟨⟨⟨Z113,Z3691,Z113,Z113⟩,⟨(R u20 Z978 20),(R (R Z4907 u76 76) u90 90),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u100 Z1796 100),(R Z6276 u108 108),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2914 49),Z7331,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z315 15),(R Z3919 u90 90),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1154 u24 24),Z5146,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u110 110),Z6500,(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u110 110),(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u110 110)⟩,⟨Z3115,(R (R Z7545 u24 24) u88 88),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z551 79),Z4306,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1377,(R (R Z5581 u48 48) u90 90),Z1377,Z1377⟩,⟨(R u113 Z2530 113),(R (R Z6804 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z738 15),Z4642,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1511,(R Z5992 u98 98),Z1511,Z1511⟩,⟨(R u113 Z2738 113),Z7176,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3746,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1046,(R (R (R Z4975 u48 48) u76 76) u90 90),Z1046,Z1046⟩,⟨(R Z1893 u38 38),(R (R Z6352 u24 24) u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2961,(R (R (R Z7406 u24 24) u88 88) u108 108),Z2961,Z2961⟩⟩,⟨⟨Z364,Z4018,Z364,Z364⟩,⟨Z1260,(R Z5348 u48 48),Z1260,Z1260⟩,⟨(R Z2237 u108 108),(R Z6588 u110 110),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3163 127),(R (R Z7566 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z618,(R Z4376 u90 90),Z618,Z618⟩,⟨(R u20 Z1403 20),Z5727,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u49 Z2547 49),(R (R Z6932 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u127 Z3293 127)⟩,⟨⟨Z758,(R Z4720 u48 48),Z758,Z758⟩,⟨Z1540,(R Z6088 u110 110),Z1540,Z1540⟩,⟨(R u102 Z2782 102),(R (R (R Z7210 u24 24) u88 88) u108 108),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3564,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z764 15),(R Z4736 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1548 u90 90),Z6108,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u102 Z2791 102),Z7215,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u1 Z199 1),Z3769,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1057,(R (R Z4987 u48 48) u76 76),Z1057,Z1057⟩,⟨(R u102 Z1901 102),(R (R Z6360 u24 24) u88 88),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2980,Z7423,Z2980,Z2980⟩⟩,⟨⟨(R Z378 u24 24),Z4042,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1280,(R Z5369 u48 48),Z1280,Z1280⟩,⟨(R (R (R Z2263 u36 36) u42 42) u48 48),(R Z6612 u108 108),(R (R (R Z2263 u36 36) u42 42) u48 48),(R (R (R Z2263 u36 36) u42 42) u48 48)⟩,⟨Z3177,(R Z7607 u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4406 u48 48) u90 90),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u20 Z1408 20),(R Z5739 u48 48),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u113 Z2568 113),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u113 Z2568 113),(R u113 Z2568 113)⟩,(R u127 Z3298 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3615,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4795 u48 48),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1629,Z6164,Z1629,Z1629⟩,⟨Z2829,Z7247,Z2829,Z2829⟩⟩,⟨⟨Z249,Z3832,Z249,Z249⟩,⟨Z1093,(R (R Z5052 u48 48) u76 76),Z1093,Z1093⟩,⟨Z2001,(R (R (R Z6388 u24 24) u88 88) u110 110),Z2001,Z2001⟩,⟨(R u63 Z3024 63),(R (R (R Z7507 u24 24) u88 88) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4130,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1299,(R Z5503 u48 48),Z1299,Z1299⟩,⟨Z2358,(R (R Z6734 u24 24) u88 88),Z2358,Z2358⟩,⟨Z3216,(R (R Z7754 u98 98) u108 108),Z3216,Z3216⟩⟩,⟨⟨Z689,Z4460,Z689,Z689⟩,⟨Z1465,Z5827,Z1465,Z1465⟩,⟨(R u113 Z2624 113),Z7052,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3661,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z943,Z4854,Z943,Z943⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6223,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2883 u24 24),(R (R Z7308 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z285,Z3875,Z285,Z285⟩,⟨(R Z1124 u88 88),(R Z5109 u90 90),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R Z2107 u42 42),(R Z6412 u98 98),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3087,(R (R (R (R Z7524 u24 24) u88 88) u98 98) u104 104),Z3087,Z3087⟩⟩,⟨⟨(R Z483 u42 42),(R Z4260 u90 90),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1355,(R Z5561 u90 90),Z1355,Z1355⟩,⟨(R u49 Z2510 49),(R (R Z6793 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u63 Z3242 63)⟩,⟨⟨(R Z720 u110 110),(R Z4539 u48 48),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1500,Z5907,Z1500,Z1500⟩,⟨(R u100 Z2690 100),Z7106,(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z986 20),(R Z4941 u76 76),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1817,(R (R Z6296 u24 24) u88 88),Z1817,Z1817⟩,⟨(R u49 Z2932 49),(R Z7343 u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3963,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1176 u88 88),Z5178,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2189,Z6528,Z2189,Z2189⟩,⟨(R Z3122 u108 108),(R (R (R Z7550 u24 24) u88 88) u104 104),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z567,Z4322,Z567,Z567⟩,⟨Z1392,(R Z5586 u90 90),Z1392,Z1392⟩,⟨(R u113 Z2535 113),Z6827,(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u127 Z3262 127)⟩,⟨⟨(R u79 Z744 79),(R Z4680 u48 48),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1516,Z6024,Z1516,Z1516⟩,⟨Z2753,Z7187,Z2753,Z2753⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z788 79),(R Z4745 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1552 u90 90),(R (R Z6116 u24 24) u88 88),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u102 Z2795 102),Z7224,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u1 Z212 1),Z3794,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1070,(R (R Z5008 u48 48) u76 76),Z1070,Z1070⟩,⟨Z1911,(R (R Z6368 u24 24) u88 88),Z1911,Z1911⟩,⟨(R Z2991 u42 42),(R (R (R Z7491 u24 24) u88 88) u98 98),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4060 u76 76),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1286 u90 90),(R Z5404 u48 48),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2295,(R Z6660 u110 110),Z2295,Z2295⟩,⟨Z3194,(R Z7633 u98 98),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z646 79),(R Z4412 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u20 Z1412 20),Z5744,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u113 Z2574 113),(R (R Z6957 u24 24) u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3318⟩⟩,⟨⟨⟨Z35,Z3619,Z35,Z35⟩,⟨(R u20 Z877 20),(R Z4815 u90 90),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1645,(R (R Z6178 u24 24) u88 88),Z1645,Z1645⟩,⟨(R u127 Z2841 127),(R Z7255 u98 98),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z268,Z3848,Z268,Z268⟩,⟨(R Z1102 u24 24),Z5076,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2016,(R (R Z6392 u24 24) u88 88),Z2016,Z2016⟩,⟨(R u127 Z3045 127),(R (R Z7511 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4142,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1303,(R (R Z5517 u48 48) u90 90),Z1303,Z1303⟩,⟨Z2401,Z6753,Z2401,Z2401⟩,Z3225⟩,⟨⟨Z693,Z4494,Z693,Z693⟩,⟨Z1478,Z5831,Z1478,Z1478⟩,⟨(R u113 Z2635 113),(R (R Z7083 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3680,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z965 u84 84),Z4858,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z6238 u24 24) u88 88),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2896,(R (R Z7314 u24 24) u88 88),Z2896,Z2896⟩⟩,⟨⟨(R u102 Z289 102),Z3881,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1128 u88 88),(R Z5114 u90 90),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u106 Z2113 106),Z6438,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3096,(R (R (R Z7530 u24 24) u88 88) u98 98),Z3096,Z3096⟩⟩,⟨⟨(R u106 Z503 106),Z4282,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1364,(R Z5572 u90 90),Z1364,Z1364⟩,⟨(R u49 Z2518 49),(R (R Z6797 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u15 Z726 15),Z4546,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1504,Z5964,Z1504,Z1504⟩,⟨(R u49 Z2706 49),Z7127,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3729,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u20 Z996 20) u24 24),(R (R Z4962 u48 48) u76 76),(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨(R (R u100 (R Z1867 u98 98) 100) u104 104),(R Z6332 u108 108),(R (R u100 (R Z1867 u98 98) 100) u104 104),(R (R u100 (R Z1867 u98 98) 100) u104 104)⟩,⟨(R u113 Z2946 113),Z7396,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3990,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1181,(R Z5323 u48 48),Z1181,Z1181⟩,⟨Z2205,(R (R Z6552 u98 98) u108 108),Z2205,Z2205⟩,⟨(R u63 Z3128 63),(R (R (R Z7558 u24 24) u88 88) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z580,(R Z4354 u48 48),Z580,Z580⟩,⟨(R u20 Z1396 20),Z5630,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u113 Z2540 113),(R (R Z6844 u98 98) u110 110),(R u113 Z2540 113),(R u113 Z2540 113)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z748 79),(R Z4696 u48 48),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1520,(R (R Z6046 u24 24) u88 88),Z1520,Z1520⟩,⟨(R Z2774 u38 38),(R (R Z7203 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z810 u76 76),(R Z4749 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6126,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2801,(R Z7233 u108 108),Z2801,Z2801⟩⟩,⟨⟨(R u65 Z225 65),Z3817,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1075,(R Z5030 u76 76),Z1075,Z1075⟩,⟨(R (R (R u102 (R Z1971 u98 98) 102) u104 104) u110 110),(R (R (R Z6375 u24 24) u88 88) u104 104),(R (R (R u102 (R Z1971 u98 98) 102) u104 104) u110 110),(R (R (R u102 (R Z1971 u98 98) 102) u104 104) u110 110)⟩,⟨Z3002,(R (R Z7499 u24 24) u88 88),Z3002,Z3002⟩⟩,⟨⟨Z406,(R Z4078 u76 76),Z406,Z406⟩,⟨Z1291,(R Z5414 u48 48),Z1291,Z1291⟩,⟨Z2319,(R Z6696 u110 110),Z2319,Z2319⟩,⟨Z3198,(R (R Z7647 u98 98) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z657 79),(R Z4420 u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5749 u48 48),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u49 Z2597 49),Z6990,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3635,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4823 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1656 u88 88),Z6186,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u127 Z2850 127),(R (R Z7283 u108 108) u110 110),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z272 u38 38),Z3860,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1110,(R Z5084 u48 48),Z1110,Z1110⟩,⟨(R Z2028 u104 104),(R (R Z6396 u24 24) u88 88),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3056 127),(R (R (R Z7515 u24 24) u88 88) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z459,Z4158,Z459,Z459⟩,⟨Z1307,(R Z5531 u90 90),Z1307,Z1307⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6765 u24 24) u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R Z3229 u110 110)⟩,⟨⟨Z703,Z4506,Z703,Z703⟩,⟨Z1482,(R Z5853 u48 48),Z1482,Z1482⟩,⟨(R u20 Z2665 20),(R (R (R Z7090 u24 24) u88 88) u108 108),(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3688,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u20 Z972 20),(R Z4899 u48 48),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R Z1787 u36 36),(R Z6256 u98 98),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z7318 u24 24) u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z294,Z3885,Z294,Z294⟩,⟨Z1148,Z5140,Z1148,Z1148⟩,⟨Z2128,Z6446,Z2128,Z2128⟩,⟨Z3108,(R (R Z7538 u24 24) u88 88),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z519 15),(R Z4299 u48 48),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1371,(R (R Z5577 u48 48) u90 90),Z1371,Z1371⟩,⟨(R u113 Z2527 113),(R (R (R Z6801 u24 24) u88 88) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z732 15),(R Z4634 u48 48),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1508,(R (R Z5975 u24 24) u88 88),Z1508,Z1508⟩,⟨(R u113 Z2731 113),Z7171,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3738,(R u20 Z149 20),(R u20 Z149 20)⟩,⟨Z1027,(R (R Z4968 u76 76) u90 90),Z1027,Z1027⟩,⟨Z1885,Z6344,Z1885,Z1885⟩,⟨(R u113 Z2955 113),(R (R (R Z7401 u24 24) u88 88) u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z353,Z4005,Z353,Z353⟩,⟨Z1242,(R (R Z5336 u48 48) u90 90),Z1242,Z1242⟩,⟨Z2215,(R Z6568 u98 98),Z2215,Z2215⟩,⟨(R u127 Z3153 127),(R (R (R Z7563 u24 24) u88 88) u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z586,Z4366,Z586,Z586⟩,⟨Z1400,(R Z5683 u48 48),Z1400,Z1400⟩,⟨(R u49 Z2544 49),(R Z6907 u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z754 79),(R Z4714 u48 48),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1534,Z6058,Z1534,Z1534⟩,⟨(R Z2778 u38 38),(R (R Z7207 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3595,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4757,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6158,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 Z2814 63),Z7237,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3827,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1083,(R Z5042 u76 76),Z1083,Z1083⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u110 110),(R (R (R Z6382 u24 24) u88 88) u108 108),(R (R u102 (R Z1975 u98 98) 102) u110 110),(R (R u102 (R Z1975 u98 98) 102) u110 110)⟩,⟨(R Z3013 u90 90),(R (R Z7503 u24 24) u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4112 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1295,(R Z5450 u48 48),Z1295,Z1295⟩,⟨(R Z2343 u110 110),Z6714,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3208,(R Z7718 u108 108),Z3208,Z3208⟩⟩,⟨⟨Z671,Z4450,Z671,Z671⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5823,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u49 Z2610 49),(R (R Z7039 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3345⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3642,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z922 20),(R Z4834 u48 48),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6208 u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2860,Z7291,Z2860,Z2860⟩⟩,⟨⟨(R u102 Z277 102),Z3866,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1120,(R Z5098 u48 48),Z1120,Z1120⟩,⟨(R (R Z2053 u36 36) u38 38),Z6402,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z3063 127),(R (R Z7520 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z473,Z4178,Z473,Z473⟩,⟨Z1311,(R Z5539 u90 90),Z1311,Z1311⟩,⟨(R (R (R Z2501 u104 104) u108 108) u110 110),Z6777,(R (R (R Z2501 u104 104) u108 108) u110 110),(R (R (R Z2501 u104 104) u108 108) u110 110)⟩,(R u63 Z3235 63)⟩,⟨⟨Z711,Z4523,Z711,Z711⟩,⟨Z1495,(R Z5857 u48 48),Z1495,Z1495⟩,⟨(R u100 Z2681 100),(R (R Z7094 u24 24) u88 88),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3697,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z979 20),(R Z4910 u76 76),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u100 Z1797 100),(R Z6280 u110 110),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2920 49),Z7332,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3927,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1167,Z5147,Z1167,Z1167⟩,⟨(R (R (R u106 (R Z2184 u98 98) 106) u108 108) u110 110),(R Z6516 u108 108),(R (R (R u106 (R Z2184 u98 98) 106) u108 108) u110 110),(R (R (R u106 (R Z2184 u98 98) 106) u108 108) u110 110)⟩,⟨(R Z3118 u108 108),(R (R (R Z7546 u24 24) u88 88) u104 104),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z555 79),Z4308,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1381,(R (R Z5582 u48 48) u90 90),Z1381,Z1381⟩,⟨(R u113 Z2531 113),(R (R Z6805 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u15 Z739 15),Z4646,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1512,Z5996,Z1512,Z1512⟩,⟨(R u113 Z2739 113),Z7177,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3756,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1048,(R (R Z4976 u76 76) u90 90),Z1048,Z1048⟩,⟨(R Z1894 u38 38),(R (R Z6354 u24 24) u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2965,(R (R (R Z7407 u24 24) u88 88) u110 110),Z2965,Z2965⟩⟩,⟨⟨Z366,Z4026,Z366,Z366⟩,⟨Z1261,Z5352,Z1261,Z1261⟩,⟨(R Z2238 u108 108),Z6591,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3164 127),Z7567,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4378 u90 90),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1404,(R Z5728 u48 48),Z1404,Z1404⟩,⟨(R u49 Z2548 49),(R (R Z6946 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u15 Z759 15),Z4726,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1541,Z6094,Z1541,Z1541⟩,⟨Z2783,(R (R (R Z7211 u24 24) u88 88) u110 110),Z2783,Z2783⟩,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3566,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z766 15),(R (R Z4737 u76 76) u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1549 u90 90),Z6110,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2792,Z7216,Z2792,Z2792⟩⟩,⟨⟨(R u1 Z200 1),Z3771,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1058,(R Z4989 u76 76),Z1058,Z1058⟩,⟨(R u102 Z1905 102),(R (R (R Z6362 u24 24) u88 88) u98 98),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2986 u42 42),(R (R Z7449 u98 98) u110 110),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z380,Z4046,Z380,Z380⟩,⟨(R Z1282 u90 90),Z5371,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R (R Z2264 u36 36) u42 42) u48 48),Z6619,(R (R (R Z2264 u36 36) u42 42) u48 48),(R (R (R Z2264 u36 36) u42 42) u48 48)⟩,⟨Z3182,(R Z7618 u108 108),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4407 u48 48) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u20 Z1409 20),Z5740,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u113 Z2569 113),(R (R (R Z6954 u24 24) u88 88) u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u127 Z3299 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3616,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4798,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1630 u24 24),Z6166,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u127 Z2834 127),(R Z7251 u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z250,Z3841,Z250,Z250⟩,⟨Z1094,(R (R Z5053 u48 48) u76 76),Z1094,Z1094⟩,⟨Z2002,(R (R Z6389 u24 24) u88 88),Z2002,Z2002⟩,⟨(R u63 Z3025 63),(R (R (R Z7508 u24 24) u88 88) u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4134 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1300,(R Z5504 u48 48),Z1300,Z1300⟩,⟨(R (R (R Z2369 u38 38) u42 42) u48 48),Z6748,(R (R (R Z2369 u38 38) u42 42) u48 48),(R (R (R Z2369 u38 38) u42 42) u48 48)⟩,⟨Z3218,(R (R (R Z7759 u98 98) u108 108) u110 110),Z3218,Z3218⟩⟩,⟨⟨Z690,Z4466,Z690,Z690⟩,⟨Z1469,(R Z5828 u48 48),Z1469,Z1469⟩,⟨(R u113 Z2632 113),(R (R Z7054 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3663,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z960,(R Z4855 u48 48),Z960,Z960⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z6227,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R Z2884 u24 24),(R (R Z7309 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u102 Z286 102),Z3878,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1125 u88 88),(R (R Z5111 u48 48) u90 90),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R Z2108 u42 42),Z6416,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3091,(R (R (R (R Z7526 u24 24) u88 88) u98 98) u108 108),Z3091,Z3091⟩⟩,⟨⟨(R Z484 u42 42),Z4262,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1356,(R (R Z5562 u48 48) u90 90),Z1356,Z1356⟩,⟨(R u49 Z2511 49),(R (R Z6794 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u63 Z3244 63)⟩,⟨⟨(R Z721 u110 110),(R Z4540 u48 48),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1501,Z5960,Z1501,Z1501⟩,⟨(R Z2695 u84 84),Z7107,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3719,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z990 20),(R (R Z4948 u48 48) u76 76),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u100 Z1854 100),Z6298,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2935,(R Z7348 u108 108),Z2935,Z2935⟩⟩,⟨⟨(R u79 Z335 79),(R Z3974 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1177 u88 88),(R Z5187 u48 48),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2191,Z6532,Z2191,Z2191⟩,⟨(R Z3123 u108 108),(R (R (R Z7551 u24 24) u88 88) u104 104),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z569,Z4326,Z569,Z569⟩,⟨Z1393,Z5600,Z1393,Z1393⟩,⟨(R u113 Z2536 113),Z6828,(R u113 Z2536 113),(R u113 Z2536 113)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z745 79),Z4682,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1517,Z6028,Z1517,Z1517⟩,⟨Z2755,(R (R Z7188 u24 24) u88 88),Z2755,Z2755⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3577,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z792 79),(R Z4746 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6118,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u102 Z2796 102),Z7226,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u1 Z213 1),Z3810,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1071,(R Z5009 u76 76),Z1071,Z1071⟩,⟨Z1912,(R (R Z6370 u24 24) u88 88),Z1912,Z1912⟩,⟨Z2992,(R (R (R Z7494 u24 24) u88 88) u104 104),Z2992,Z2992⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4062 u76 76),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1287,(R Z5408 u48 48),Z1287,Z1287⟩,⟨Z2300,Z6668,Z2300,Z2300⟩,⟨Z3195,Z7635,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z647 79),(R Z4414 u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1413,Z5745,Z1413,Z1413⟩,⟨(R u113 Z2576 113),(R (R Z6958 u24 24) u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3620,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z878 20),(R Z4820 u90 90),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R Z1653 u88 88),(R (R Z6179 u24 24) u88 88),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u127 Z2846 127),(R Z7256 u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z269 u38 38),Z3854,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1107,Z5077,Z1107,Z1107⟩,⟨(R Z2024 u104 104),(R (R Z6393 u24 24) u88 88),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3049 127),(R (R (R Z7512 u24 24) u88 88) u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4146,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1304,(R Z5519 u90 90),Z1304,Z1304⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6754 u98 98),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R Z3226 u110 110)⟩,⟨⟨Z694,(R Z4498 u48 48),Z694,Z694⟩,⟨Z1479,(R Z5832 u48 48),Z1479,Z1479⟩,⟨(R u113 Z2636 113),(R (R Z7084 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3395⟩⟩,⟨⟨⟨Z88,Z3682,Z88,Z88⟩,⟨(R Z966 u84 84),(R Z4890 u48 48),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z6240 u24 24) u88 88),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R Z2907 u88 88),(R (R (R Z7315 u24 24) u88 88) u108 108),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u102 Z291 102),Z3882,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1129,Z5127,Z1129,Z1129⟩,⟨(R u106 Z2115 106),Z6439,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3099,(R (R (R Z7532 u24 24) u88 88) u104 104),Z3099,Z3099⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4290,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1366,(R (R Z5573 u48 48) u90 90),Z1366,Z1366⟩,⟨(R u49 Z2524 49),(R (R Z6798 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z727 15),Z4550,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1505,Z5968,Z1505,Z1505⟩,⟨(R u49 Z2707 49),(R Z7147 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3458⟩⟩,⟨⟨⟨Z141,Z3733,Z141,Z141⟩,⟨Z1023,(R Z4963 u76 76),Z1023,Z1023⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),(R Z6336 u110 110),(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,⟨(R u113 Z2947 113),(R (R Z7398 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z344 79),(R Z3994 u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1235,(R Z5327 u90 90),Z1235,Z1235⟩,⟨Z2209,(R (R Z6556 u98 98) u110 110),Z2209,Z2209⟩,⟨(R u63 Z3140 63),(R (R (R Z7559 u24 24) u88 88) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z581,(R Z4356 u48 48),Z581,Z581⟩,⟨Z1397,(R Z5639 u48 48),Z1397,Z1397⟩,⟨Z2541,Z6882,Z2541,Z2541⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z750 79),Z4698,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1528,(R (R Z6048 u24 24) u88 88),Z1528,Z1528⟩,⟨Z2775,(R (R Z7204 u24 24) u88 88),Z2775,Z2775⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z811,(R Z4750 u76 76),Z811,Z811⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6132 u98 98),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2806,(R Z7234 u110 110),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z226 65),Z3820,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1076,(R Z5031 u76 76),Z1076,Z1076⟩,⟨(R (R (R u102 (R Z1972 u98 98) 102) u104 104) u110 110),(R (R (R Z6376 u24 24) u88 88) u104 104),(R (R (R u102 (R Z1972 u98 98) 102) u104 104) u110 110),(R (R (R u102 (R Z1972 u98 98) 102) u104 104) u110 110)⟩,⟨(R u106 Z3003 106),(R (R Z7500 u24 24) u88 88),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4106 u48 48) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1292,(R (R Z5427 u48 48) u90 90),Z1292,Z1292⟩,⟨Z2338,(R Z6700 u110 110),Z2338,Z2338⟩,⟨Z3199,(R (R Z7692 u98 98) u108 108),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z658 79),Z4422,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5750,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u49 Z2598 49),(R Z7029 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3637,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4824 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1657 u88 88),(R Z6196 u98 98),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u127 Z2852 127),(R Z7285 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z273 u38 38),Z3861,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1111,Z5085,Z1111,Z1111⟩,⟨Z2040,(R (R Z6398 u24 24) u88 88),Z2040,Z2040⟩,⟨(R u127 Z3057 127),(R (R (R Z7517 u24 24) u88 88) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z460,(R Z4174 u48 48),Z460,Z460⟩,⟨Z1308,(R Z5534 u90 90),Z1308,Z1308⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6767,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3232 63)⟩,⟨⟨Z705,Z4510,Z705,Z705⟩,⟨Z1490,Z5854,Z1490,Z1490⟩,⟨(R Z2668 u36 36),(R (R (R Z7091 u24 24) u88 88) u110 110),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3689,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u20 Z973 20),(R Z4900 u48 48),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1788 u36 36),Z6260,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z7319 u24 24) u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z308 15),Z3886,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1150 u24 24),(R Z5144 u48 48),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2135,(R Z6474 u108 108),Z2135,Z2135⟩,⟨Z3110,(R (R (R Z7539 u24 24) u88 88) u104 104),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z531 15),(R Z4300 u48 48),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1375,(R Z5578 u90 90),Z1375,Z1375⟩,⟨(R u113 Z2528 113),(R (R (R Z6802 u24 24) u88 88) u110 110),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z734 15),(R Z4636 u48 48),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1509,Z5980,Z1509,Z1509⟩,⟨(R u113 Z2732 113),(R (R Z7174 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3739,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1037,(R (R Z4971 u76 76) u90 90),Z1037,Z1037⟩,⟨Z1886,Z6348,Z1886,Z1886⟩,⟨(R u113 Z2956 113),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z354,Z4006,Z354,Z354⟩,⟨Z1257,(R Z5338 u90 90),Z1257,Z1257⟩,⟨Z2230,(R Z6584 u108 108),Z2230,Z2230⟩,⟨(R u127 Z3154 127),(R (R Z7564 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z588,(R Z4370 u90 90),Z588,Z588⟩,⟨Z1401,(R Z5704 u48 48),Z1401,Z1401⟩,⟨(R u49 Z2545 49),Z6914,(R u49 Z2545 49),(R u49 Z2545 49)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z755 79),(R Z4716 u48 48),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1535,(R Z6084 u108 108),Z1535,Z1535⟩,⟨(R Z2779 u38 38),(R (R (R Z7208 u24 24) u88 88) u104 104),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3596,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4764 u48 48),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1606,Z6159,Z1606,Z1606⟩,⟨(R u63 Z2815 63),(R Z7243 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3829,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1084,(R (R Z5043 u48 48) u76 76),Z1084,Z1084⟩,⟨(R (R (R u102 (R Z1976 u98 98) 102) u104 104) u110 110),(R (R (R Z6383 u24 24) u88 88) u108 108),(R (R (R u102 (R Z1976 u98 98) 102) u104 104) u110 110),(R (R (R u102 (R Z1976 u98 98) 102) u104 104) u110 110)⟩,⟨Z3018,(R (R Z7504 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z420 1),(R Z4118 u76 76),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1296,(R Z5484 u48 48),Z1296,Z1296⟩,⟨(R Z2344 u110 110),(R (R Z6717 u24 24) u88 88),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3210,(R (R Z7723 u108 108) u110 110),Z3210,Z3210⟩⟩,⟨⟨Z676,(R Z4454 u48 48),Z676,Z676⟩,⟨Z1447,(R Z5824 u48 48),Z1447,Z1447⟩,⟨(R u113 Z2621 113),Z7040,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3644,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z923 20),(R Z4845 u48 48),(R u20 Z923 20),(R u20 Z923 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6212,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2871,Z7292,Z2871,Z2871⟩⟩,⟨⟨(R u102 Z282 102),Z3868,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1121,(R Z5103 u90 90),Z1121,Z1121⟩,⟨(R (R (R Z2056 u36 36) u38 38) u48 48),Z6406,(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R (R Z2056 u36 36) u38 38) u48 48)⟩,⟨Z3071,(R (R Z7521 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨Z476,Z4186,Z476,Z476⟩,⟨Z1314,(R Z5540 u90 90),Z1314,Z1314⟩,⟨(R (R (R Z2502 u104 104) u108 108) u110 110),Z6778,(R (R (R Z2502 u104 104) u108 108) u110 110),(R (R (R Z2502 u104 104) u108 108) u110 110)⟩,(R u63 Z3238 63)⟩,⟨⟨Z714,Z4530,Z714,Z714⟩,⟨Z1496,(R Z5863 u48 48),Z1496,Z1496⟩,⟨Z2684,Z7095,Z2684,Z2684⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3701,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z980 20),(R (R Z4917 u48 48) u76 76),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u100 Z1798 100),Z6288,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2921 49),(R Z7333 u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3931,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1168,Z5166,Z1168,Z1168⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R Z6520 u110 110),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨Z3119,(R (R (R (R Z7547 u24 24) u88 88) u104 104) u108 108),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z556 79),Z4310,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1382,(R (R Z5583 u48 48) u90 90),Z1382,Z1382⟩,⟨(R u113 Z2532 113),Z6818,(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u15 Z741 15),Z4674,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1513,Z6008,Z1513,Z1513⟩,⟨(R u113 Z2743 113),(R Z7178 u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3495⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3763,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1051,(R (R Z4977 u76 76) u90 90),Z1051,Z1051⟩,⟨(R Z1896 u38 38),(R (R Z6356 u24 24) u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2966,(R (R Z7408 u24 24) u88 88),Z2966,Z2966⟩⟩,⟨⟨Z368,Z4030,Z368,Z368⟩,⟨Z1273,(R Z5359 u48 48),Z1273,Z1273⟩,⟨(R Z2240 u108 108),Z6595,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3165 127),Z7577,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4390 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u20 Z1405 20),Z5730,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u49 Z2549 49),(R (R Z6947 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u15 Z760 15),Z4731,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1542,Z6096,Z1542,Z1542⟩,⟨(R u102 Z2787 102),(R (R Z7212 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3572,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z786 79),(R Z4739 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1550,(R (R Z6114 u24 24) u88 88),Z1550,Z1550⟩,⟨(R u102 Z2793 102),(R Z7217 u98 98),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u1 Z201 1),Z3773,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1063,(R (R Z4998 u48 48) u76 76),Z1063,Z1063⟩,⟨(R u102 Z1906 102),(R (R (R Z6363 u24 24) u88 88) u98 98),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2989 u42 42),(R (R Z7489 u24 24) u88 88),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z390,(R Z4050 u76 76),Z390,Z390⟩,⟨(R Z1283 u90 90),Z5372,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R Z2266 u36 36) u42 42),Z6623,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3188,(R (R Z7623 u108 108) u110 110),Z3188,Z3188⟩⟩,⟨⟨Z643,(R (R Z4408 u48 48) u90 90),Z643,Z643⟩,⟨Z1410,Z5742,Z1410,Z1410⟩,⟨(R u113 Z2571 113),(R (R (R Z6955 u24 24) u88 88) u110 110),(R u113 Z2571 113),(R u113 Z2571 113)⟩,(R u127 Z3300 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3617,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z864,(R Z4809 u48 48),Z864,Z864⟩,⟨(R Z1631 u24 24),Z6172,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u127 Z2837 127),(R (R Z7252 u98 98) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z258,Z3842,Z258,Z258⟩,⟨Z1095,(R Z5054 u76 76),Z1095,Z1095⟩,⟨Z2003,(R (R Z6390 u24 24) u88 88),Z2003,Z2003⟩,⟨(R u63 Z3037 63),(R (R Z7509 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4136 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1301,(R Z5505 u48 48),Z1301,Z1301⟩,⟨(R (R (R Z2370 u38 38) u42 42) u48 48),(R (R Z6750 u24 24) u88 88),(R (R (R Z2370 u38 38) u42 42) u48 48),(R (R (R Z2370 u38 38) u42 42) u48 48)⟩,⟨Z3221,(R Z7766 u98 98),Z3221,Z3221⟩⟩,⟨⟨Z691,Z4470,Z691,Z691⟩,⟨Z1470,Z5829,Z1470,Z1470⟩,⟨(R u113 Z2633 113),Z7057,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3665,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z961,Z4856,Z961,Z961⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z6228,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R Z2885 u24 24),(R (R (R Z7310 u24 24) u88 88) u98 98),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z287,Z3879,Z287,Z287⟩,⟨(R Z1126 u88 88),(R Z5112 u90 90),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u106 Z2110 106),Z6428,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3093,(R (R (R Z7528 u24 24) u88 88) u98 98),Z3093,Z3093⟩⟩,⟨⟨(R Z485 u42 42),Z4266,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1361,(R Z5564 u90 90),Z1361,Z1361⟩,⟨(R u49 Z2514 49),(R (R Z6795 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u63 Z3247 63)⟩,⟨⟨(R Z722 u110 110),Z4542,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1502,Z5962,Z1502,Z1502⟩,⟨Z2700,Z7115,Z2700,Z2700⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3722,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u20 Z991 20) u24 24),(R Z4950 u76 76),(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u108 108),(R Z6312 u98 98),(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u108 108),(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u108 108)⟩,⟨(R u113 Z2940 113),Z7350,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3978,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1179 u88 88),(R Z5189 u48 48),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2192,(R Z6536 u98 98),Z2192,Z2192⟩,⟨Z3124,(R (R Z7554 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨Z574,Z4338,Z574,Z574⟩,⟨Z1394,Z5606,Z1394,Z1394⟩,⟨(R u113 Z2537 113),(R Z6834 u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3264⟩,⟨⟨(R u79 Z746 79),Z4684,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1518,Z6030,Z1518,Z1518⟩,⟨Z2764,(R Z7197 u108 108),Z2764,Z2764⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3578,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z793 79),(R (R Z4747 u48 48) u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6120,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u102 Z2798 102),Z7227,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨Z218,Z3813,Z218,Z218⟩,⟨Z1072,(R Z5010 u76 76),Z1072,Z1072⟩,⟨Z1923,(R (R (R Z6373 u24 24) u88 88) u104 104),Z1923,Z1923⟩,⟨(R u106 Z2994 106),(R (R (R Z7496 u24 24) u88 88) u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4066 u76 76) u90 90),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1289,(R Z5412 u48 48),Z1289,Z1289⟩,⟨Z2301,(R (R Z6676 u108 108) u110 110),Z2301,Z2301⟩,⟨Z3196,(R Z7638 u108 108),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z648 79),(R Z4416 u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u20 Z1414 20),(R Z5747 u48 48),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2594,Z6969,Z2594,Z2594⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3632,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z889,(R Z4821 u90 90),Z889,Z889⟩,⟨(R Z1654 u88 88),(R (R Z6180 u24 24) u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u127 Z2847 127),(R Z7267 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z270 u38 38),Z3856,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1108,Z5080,Z1108,Z1108⟩,⟨(R Z2025 u104 104),(R (R Z6394 u24 24) u88 88),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3050 127),(R (R Z7513 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4147,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1305,(R Z5521 u90 90),Z1305,Z1305⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6761,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R Z3227 u110 110)⟩,⟨⟨Z695,(R Z4500 u48 48),Z695,Z695⟩,⟨Z1480,(R Z5833 u48 48),Z1480,Z1480⟩,⟨Z2645,(R (R (R Z7085 u24 24) u88 88) u98 98),Z2645,Z2645⟩,Z3397⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3684,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z967 u84 84),(R Z4894 u48 48),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1765,Z6244,Z1765,Z1765⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R (R Z7316 u24 24) u88 88) u110 110),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u102 Z292 102),Z3883,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1141,(R Z5134 u48 48),Z1141,Z1141⟩,⟨(R u106 Z2116 106),Z6442,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3101,(R (R (R Z7534 u24 24) u88 88) u108 108),Z3101,Z3101⟩⟩,⟨⟨Z512,Z4296,Z512,Z512⟩,⟨Z1369,(R Z5574 u90 90),Z1369,Z1369⟩,⟨(R u113 Z2525 113),(R (R (R Z6799 u24 24) u88 88) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u15 Z730 15),Z4626,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1506,(R (R Z5973 u24 24) u88 88),Z1506,Z1506⟩,⟨(R u49 Z2719 49),(R Z7158 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3460⟩⟩,⟨⟨⟨Z146,Z3735,Z146,Z146⟩,⟨Z1025,(R Z4964 u76 76),Z1025,Z1025⟩,⟨(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u108 108),Z6339,(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u108 108),(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u108 108)⟩,⟨(R u113 Z2952 113),(R (R Z7399 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3998,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1236,(R Z5328 u90 90),Z1236,Z1236⟩,⟨Z2212,(R Z6564 u98 98),Z2212,Z2212⟩,⟨(R u127 Z3151 127),(R (R (R Z7560 u24 24) u88 88) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z583,Z4358,Z583,Z583⟩,⟨Z1398,(R Z5659 u48 48),Z1398,Z1398⟩,⟨(R u49 Z2542 49),(R (R Z6887 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z751 79),(R Z4710 u48 48),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1529,Z6050,Z1529,Z1529⟩,⟨(R Z2776 u38 38),(R (R (R Z7205 u24 24) u88 88) u98 98),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3593,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4752,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6136,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 Z2808 63),Z7235,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3823,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1081,(R (R Z5032 u48 48) u76 76),Z1081,Z1081⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R Z6378 u24 24) u88 88),(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,⟨(R u106 Z3005 106),(R (R Z7501 u24 24) u88 88),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4108 u48 48) u76 76),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1293,(R Z5429 u90 90),Z1293,Z1293⟩,⟨Z2339,Z6703,Z2339,Z2339⟩,⟨Z3200,(R Z7707 u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z659 79),Z4426,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5751,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u49 Z2608 49),(R Z7032 u110 110),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3639,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z915 u90 90),(R Z4825 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6200,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2855,(R Z7289 u110 110),Z2855,Z2855⟩⟩,⟨⟨Z275,Z3863,Z275,Z275⟩,⟨Z1112,Z5086,Z1112,Z1112⟩,⟨(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R Z6399 u24 24) u88 88),(R (R (R Z2051 u36 36) u38 38) u48 48),(R (R (R Z2051 u36 36) u38 38) u48 48)⟩,⟨(R u127 Z3061 127),(R (R (R Z7518 u24 24) u88 88) u110 110),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z465,(R Z4175 u48 48),Z465,Z465⟩,⟨Z1309,(R Z5536 u90 90),Z1309,Z1309⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6768,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3233 63)⟩,⟨⟨Z708,Z4521,Z708,Z708⟩,⟨Z1491,Z5855,Z1491,Z1491⟩,⟨Z2678,(R (R Z7092 u24 24) u88 88),Z2678,Z2678⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3690,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z974 20),(R Z4905 u76 76),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1789 u36 36),Z6272,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2912,Z7321,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z309 15),Z3895,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1153 u24 24),Z5145,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2172 106),(R Z6476 u108 108),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3112,(R (R (R Z7541 u24 24) u88 88) u108 108),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z550 79),Z4302,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1376,(R Z5579 u90 90),Z1376,Z1376⟩,⟨(R u113 Z2529 113),(R (R Z6803 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u15 Z737 15),Z4638,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1510,Z5982,Z1510,Z1510⟩,⟨(R u113 Z2733 113),Z7175,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3467⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3745,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1038,(R (R Z4974 u76 76) u90 90),Z1038,Z1038⟩,⟨(R Z1892 u38 38),(R (R Z6350 u24 24) u88 88),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2958 113),(R (R Z7405 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z357,Z4007,Z357,Z357⟩,⟨Z1259,(R Z5339 u90 90),Z1259,Z1259⟩,⟨(R Z2236 u108 108),(R Z6587 u110 110),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3162 127),(R (R Z7565 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z590,(R Z4374 u90 90),Z590,Z590⟩,⟨(R u20 Z1402 20),Z5726,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u49 Z2546 49),(R (R Z6918 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z757 79),(R Z4718 u48 48),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1536,(R Z6086 u110 110),Z1536,Z1536⟩,⟨Z2781,(R (R Z7209 u24 24) u88 88),Z2781,Z2781⟩,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3613,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4765,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1627 u24 24),Z6162,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u63 Z2824 63),Z7245,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3830,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1085,(R (R Z5047 u48 48) u76 76),Z1085,Z1085⟩,⟨Z1977,(R (R (R Z6384 u24 24) u88 88) u108 108),Z1977,Z1977⟩,⟨(R u63 Z3019 63),(R (R (R Z7505 u24 24) u88 88) u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4126,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1297,(R Z5495 u48 48),Z1297,Z1297⟩,⟨(R Z2345 u110 110),Z6719,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3212,(R Z7728 u110 110),Z3212,Z3212⟩⟩,⟨⟨Z682,(R Z4456 u48 48),Z682,Z682⟩,⟨Z1452,Z5825,Z1452,Z1452⟩,⟨(R u113 Z2622 113),Z7042,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3645,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z924 20),Z4851,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6216 u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2881 u24 24),(R (R Z7293 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u102 Z283 102),Z3873,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1122,(R Z5104 u90 90),Z1122,Z1122⟩,⟨Z2083,Z6408,Z2083,Z2083⟩,⟨Z3085,(R (R (R Z7522 u24 24) u88 88) u98 98),Z3085,Z3085⟩⟩,⟨⟨(R Z481 u42 42),Z4254,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1341,(R Z5541 u90 90),Z1341,Z1341⟩,⟨(R (R Z2504 u104 104) u110 110),(R (R Z6779 u24 24) u88 88),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,(R u63 Z3239 63)⟩,⟨⟨Z718,Z4534,Z718,Z718⟩,⟨Z1497,(R Z5869 u48 48),Z1497,Z1497⟩,⟨(R u100 Z2685 100),Z7096,(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3703,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z984 20),(R (R Z4938 u76 76) u90 90),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u100 Z1799 100),Z6292,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2926 49),Z7340,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3943,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1171,Z5167,Z1171,Z1171⟩,⟨(R (R u106 (R Z2187 u98 98) 106) u110 110),Z6523,(R (R u106 (R Z2187 u98 98) 106) u110 110),(R (R u106 (R Z2187 u98 98) 106) u110 110)⟩,⟨(R Z3120 u108 108),(R (R (R (R Z7548 u24 24) u88 88) u104 104) u110 110),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4314 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1389,(R Z5584 u90 90),Z1389,Z1389⟩,⟨(R u113 Z2533 113),(R Z6819 u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z742 79),Z4676,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1514,(R Z6012 u108 108),Z1514,Z1514⟩,⟨(R u113 Z2744 113),Z7185,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3496⟩⟩,⟨⟨⟨Z194,Z3765,Z194,Z194⟩,⟨Z1052,(R (R Z4978 u76 76) u90 90),Z1052,Z1052⟩,⟨(R u102 Z1899 102),(R (R Z6358 u24 24) u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2976,(R (R Z7409 u24 24) u88 88),Z2976,Z2976⟩⟩,⟨⟨(R Z374 u24 24),(R Z4034 u48 48),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1274,Z5362,Z1274,Z1274⟩,⟨Z2241,Z6596,Z2241,Z2241⟩,⟨(R u127 Z3166 127),(R Z7583 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4398 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1406,Z5731,Z1406,Z1406⟩,⟨(R u49 Z2550 49),(R (R Z6948 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u15 Z761 15),(R Z4733 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1546,Z6100,Z1546,Z1546⟩,⟨(R u102 Z2789 102),(R (R Z7213 u24 24) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3561⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28260 ok28260)
