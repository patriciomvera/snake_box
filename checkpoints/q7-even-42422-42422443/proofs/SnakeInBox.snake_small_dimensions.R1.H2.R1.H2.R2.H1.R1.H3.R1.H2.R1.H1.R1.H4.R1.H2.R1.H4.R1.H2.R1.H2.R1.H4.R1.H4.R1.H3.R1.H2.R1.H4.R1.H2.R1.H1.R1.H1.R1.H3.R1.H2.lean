import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s8964 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 3375457) (lf 141838208024582) (lf 141838208024582)) (node (lf 12483674283) (lf 14965833736) (lf 12483674283) (lf 12483674283)) (node (lf 50033081278475) (lf 891806189405683720) (lf 50033081278475) (lf 50033081278475)) (node (lf 16108036296) (lf 127550328864828) (lf 16108036296) (lf 16108036296))) (node (node (lf 1243008891927830546) (lf 85772107743256) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 135252682399910) (lf 14965997588) (lf 135252682399910) (lf 135252682399910)) (node (lf 1810643) (lf 3758260236) (lf 1810643) (lf 1810643)) (lf 1974511)) (node (node (lf 1286173) (lf 8265123213309972791320) (lf 1286173) (lf 1286173)) (node (lf 499741) (lf 14965997624) (lf 499741) (lf 499741)) (node (lf 6510321755) (lf 127550328864780) (lf 6510321755) (lf 6510321755)) (lf 2105567)) (node (node (lf 6509830173) (lf 123158724870216) (lf 6509830173) (lf 6509830173)) (node (lf 1035945575865450695) (lf 1044957723861254236) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 942181) (lf 891806189405896746) (lf 942181) (lf 942181)) (lf 3178773))) (node (node (node (lf 9740205143287027277830) (lf 3375473) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 7315365931) (lf 122610311200776) (lf 7315365931) (lf 7315365931)) (node (lf 8781650092016033906830) (lf 5906038792) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 925805) (lf 8707908146763358076998) (lf 925805) (lf 925805))) (node (node (lf 14429905047) (lf 100065759117336) (lf 14429905047) (lf 14429905047)) (node (lf 3825655833) (lf 122606687027238) (lf 3825655833) (lf 3825655833)) (node (lf 48934106488855) (lf 1044926379994693644) (lf 48934106488855) (lf 48934106488855)) (lf 7986896979)) (node (node (lf 14765236378) (lf 7379562406379015110684) (lf 14765236378) (lf 14765236378)) (node (lf 1581247) (lf 14965997636) (lf 1581247) (lf 1581247)) (node (lf 123160135155868) (lf 129749620293652) (lf 123160135155868) (lf 123160135155868)) (lf 9445859000902036996286)) (node (node (lf 10805813393) (lf 123158724870216) (lf 10805813393) (lf 10805813393)) (node (lf 1646665) (lf 3758194696) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 4563894328) (lf 7315693637) (lf 7315693637)) (lf 3473695))) (node (node (node (lf 5301723147) (lf 3219847) (lf 5301723147) (lf 5301723147)) (node (lf 11745452199) (lf 122610311200780) (lf 11745452199) (lf 11745452199)) (node (lf 15101141137) (lf 108856349261832) (lf 15101141137) (lf 15101141137)) (lf 7584211023)) (node (node (lf 48932092846089) (lf 7896107267041817853976) (lf 48932092846089) (lf 48932092846089)) (node (lf 104466155389082) (lf 1004423674323501094) (lf 104466155389082) (lf 104466155389082)) (node (lf 53332287348809) (lf 4563861516) (lf 53332287348809) (lf 53332287348809)) (lf 1007675)) (node (node (lf 1319067) (lf 109963377180726) (lf 1319067) (lf 1319067)) (node (lf 11806492703664705568800) (lf 1004423676470984774) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1843423) (lf 91265371176998) (lf 1843423) (lf 1843423)) (lf 17248952545)) (node (node (lf 12215238823) (lf 123159664394326) (lf 12215238823) (lf 12215238823)) (node (lf 57730333745223) (lf 127550328242184) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257863) (lf 127550328700984) (lf 15638257863) (lf 15638257863)) (lf 3506497))) (node (node (node (lf 1187983) (lf 83572547584016) (lf 1187983) (lf 1187983)) (node (lf 16174817425) (lf 14965768212) (lf 16174817425) (lf 16174817425)) (node (lf 1522279351986053138) (lf 1062958370958917640) (lf 1522279351986053138) (lf 1522279351986053138)) (lf 16040714415)) (node (node (lf 1310873) (lf 117657945423896) (lf 1310873) (lf 1310873)) (node (lf 499771) (lf 14965833784) (lf 499771) (lf 499771)) (node (lf 1549287205854838808) (lf 5906071564) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 1056879)) (node (node (lf 1826971) (lf 109964048269376) (lf 1826971) (lf 1826971)) (node (lf 1630279) (lf 1044957723190165586) (lf 1630279) (lf 1630279)) (node (lf 12987084341976450695200) (lf 93462515351594) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3187075)) (node (node (lf 7046897703) (lf 14965997631) (lf 7046897703) (lf 7046897703)) (node (lf 48933166948361) (lf 91265370996744) (lf 48933166948361) (lf 48933166948361)) (node (lf 1908841) (lf 1062977062656868408) (lf 1908841) (lf 1908841)) (lf 3162439)))) (node (node (node (node (lf 2617319431) (lf 3490145) (lf 2617319431) (lf 2617319431)) (node (lf 15704899755) (lf 122608834625544) (lf 15704899755) (lf 15704899755)) (node (lf 128657491869899) (lf 1044928579017981960) (lf 128657491869899) (lf 128657491869899)) (node (lf 15906726091) (lf 129749620555836) (lf 15906726091) (lf 15906726091))) (node (node (lf 151734215417874) (lf 8043483061248158040088) (lf 151734215417874) (lf 151734215417874)) (node (lf 135252682399894) (lf 122610311200788) (lf 135252682399894) (lf 135252682399894)) (node (lf 1802450) (lf 5905743884) (lf 1802450) (lf 1802450)) (lf 1974509)) (node (node (lf 33537050976269) (lf 123155503644696) (lf 33537050976269) (lf 33537050976269)) (node (lf 532543) (lf 122609640030268) (lf 532543) (lf 532543)) (node (lf 6241869853) (lf 129749620555788) (lf 6241869853) (lf 6241869853)) (lf 2105535)) (node (node (lf 6509830169) (lf 1638472) (lf 6509830169) (lf 6509830169)) (node (lf 117661570236615) (lf 1062972122370768988) (lf 117661570236615) (lf 117661570236615)) (node (lf 1925351) (lf 1044928579018194986) (lf 1925351) (lf 1925351)) (lf 3195157))) (node (node (node (lf 5033271307) (lf 3482023) (lf 5033271307) (lf 5033271307)) (node (lf 7315218445) (lf 127558314950664) (lf 7315218445) (lf 7315218445)) (node (lf 16174932169) (lf 127550328602632) (lf 16174932169) (lf 16174932169)) (node (lf 16108069098) (lf 1062977062656868440) (lf 16108069098) (lf 16108069098))) (node (node (lf 31337759285257) (lf 105563317338136) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362543129) (lf 122606687125542) (lf 4362543129) (lf 4362543129)) (node (lf 47834326425623) (lf 93462246801420) (lf 47834326425623) (lf 47834326425623)) (lf 8255332435)) (node (node (lf 14765260957) (lf 109961632350236) (lf 14765260957) (lf 14765260957)) (node (lf 1564859) (lf 127558314950724) (lf 1564859) (lf 1564859)) (node (lf 1826911) (lf 129749620555796) (lf 1826911) (lf 1826911)) (lf 1056881)) (node (node (lf 12953329821) (lf 1753174) (lf 12953329821) (lf 12953329821)) (node (lf 48933166964805) (lf 4563501064) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274567) (lf 5906071608) (lf 7047274567) (lf 7047274567)) (lf 3359023))) (node (node (node (lf 5301723143) (lf 3416479) (lf 5301723143) (lf 5301723143)) (node (lf 12953444497) (lf 122606686879764) (lf 12953444497) (lf 12953444497)) (node (lf 16174882961) (lf 5906071560) (lf 16174882961) (lf 16174882961)) (lf 7584210991)) (node (node (lf 10738671766) (lf 8043681219631762702360) (lf 10738671766) (lf 10738671766)) (node (lf 137451705688234) (lf 1004423674591936554) (lf 137451705688234) (lf 137451705688234)) (node (lf 53332287348761) (lf 5906038796) (lf 53332287348761) (lf 53332287348761)) (lf 16846250171)) (node (node (lf 1319063) (lf 1490998) (lf 1319063) (lf 1319063)) (node (lf 140750441922720) (lf 122609103208522) (lf 140750441922720) (lf 140750441922720)) (node (lf 1827035) (lf 1044926379995103270) (lf 1827035) (lf 1827035)) (lf 17248952513)) (node (node (lf 15436464295) (lf 131956428636256) (lf 15436464295) (lf 15436464295)) (node (lf 48933166964745) (lf 93461307097096) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257831) (lf 129749620391992) (lf 15638257831) (lf 15638257831)) (lf 3178821))) (node (node (node (lf 1319057) (lf 6420169582758764707864) (lf 1319057) (lf 1319057)) (node (lf 12886327440) (lf 14965833748) (lf 12886327440) (lf 12886327440)) (node (lf 1522279352254488594) (lf 127550328864776) (lf 1522279352254488594) (lf 1522279352254488594)) (lf 1657386792662171752)) (node (node (lf 6107144219) (lf 123155503644696) (lf 6107144219) (lf 6107144219)) (node (lf 4362575901) (lf 122608834625592) (lf 4362575901) (lf 4362575901)) (node (lf 104575551798932480008470554) (lf 108856349327372) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 115457138689183988937637950)) (node (node (lf 1826967) (lf 109964048269376) (lf 1826967) (lf 1826967)) (node (lf 47834057990151) (lf 122610311200856) (lf 47834057990151) (lf 47834057990151)) (node (lf 12987084341976450662432) (lf 93464394399786) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3219847)) (node (node (lf 7046750217) (lf 14965440520) (lf 7046750217) (lf 7046750217)) (node (lf 57729259970569) (lf 1062940778772611080) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584161865) (lf 108856349327420) (lf 7584161865) (lf 7584161865)) (lf 3162451)))) (node (node (node (node (lf 4764803079) (lf 3514795) (lf 4764803079) (lf 4764803079)) (node (lf 15704998059) (lf 122609640030216) (lf 15704998059) (lf 15704998059)) (node (lf 15705161931) (lf 4026990600) (lf 15705161931) (lf 15705161931)) (node (lf 15906726059) (lf 1062958370958917700) (lf 15906726059) (lf 15906726059))) (node (node (lf 151734483853330) (lf 8264843990133075312664) (lf 151734483853330) (lf 151734483853330)) (node (lf 1107989974220062870) (lf 127558314950676) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1761367) (lf 91263223513100) (lf 1761367) (lf 1761367)) (lf 1974505)) (node (node (lf 10738704538) (lf 131951596797976) (lf 10738704538) (lf 10738704538)) (node (lf 516155) (lf 122610311200828) (lf 516155) (lf 516155)) (node (lf 6510321693) (lf 93462246801428) (lf 6510321693) (lf 6510321693)) (lf 2056439)) (node (node (lf 6509830161) (lf 8265105225299742343240) (lf 6509830161) (lf 6509830161)) (node (lf 126457663258823) (lf 1342275592) (lf 126457663258823) (lf 126457663258823)) (node (lf 1917158) (lf 8560181056392919564330) (lf 1917158) (lf 1917158)) (lf 3326229))) (node (node (node (lf 15944059559947) (lf 3506545) (lf 15944059559947) (lf 15944059559947)) (node (lf 7315365901) (lf 14965440524) (lf 7315365901) (lf 7315365901)) (node (lf 16174932113) (lf 129749620293640) (lf 16174932113) (lf 16174932113)) (lf 16108069098)) (node (node (lf 48929945329673) (lf 105563317338136) (lf 48929945329673) (lf 48929945329673)) (node (lf 94905178124558541550600218) (lf 1004418176765280294) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1108007568553951430) (lf 93464394285068) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16577781975)) (node (node (lf 221199) (lf 119857237147676) (lf 221199) (lf 221199)) (node (lf 1564855) (lf 1004418178912763974) (lf 1564855) (lf 1564855)) (node (lf 794719) (lf 91263492096038) (lf 794719) (lf 794719)) (lf 8657969249)) (node (node (lf 15100813469) (lf 1835104) (lf 15100813469) (lf 15100813469)) (node (lf 57729259987013) (lf 108856348868616) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274535) (lf 127550328635448) (lf 7047274535) (lf 7047274535)) (lf 3359035))) (node (node (node (lf 13892968591) (lf 3359103) (lf 13892968591) (lf 13892968591)) (node (lf 16174817455) (lf 122606955347988) (lf 16174817455) (lf 16174817455)) (node (lf 16175079569) (lf 127550328635400) (lf 16175079569) (lf 16175079569)) (lf 16175194347)) (node (node (lf 10738671766) (lf 8265042148516679974936) (lf 10738671766) (lf 10738671766)) (node (lf 137451705688218) (lf 122609640030258) (lf 137451705688218) (lf 137451705688218)) (node (lf 48934106505241) (lf 127550328602636) (lf 48934106505241) (lf 48934106505241)) (lf 16846119099)) (node (node (lf 1826977) (lf 123157516910646) (lf 1826977) (lf 1826977)) (node (lf 21743861829) (lf 1004423676739420234) (lf 21743861829) (lf 21743861829)) (node (lf 1827031) (lf 1062940778773020710) (lf 1827031) (lf 1827031)) (lf 17248821441)) (node (node (lf 15436529831) (lf 14965792776) (lf 15436529831) (lf 15436529831)) (node (lf 57729259986953) (lf 4026695688) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503777959) (lf 127550328864824) (lf 15503777959) (lf 15503777959)) (lf 3195205))) (node (node (node (lf 3422724115) (lf 6862891440528599253016) (lf 3422724115) (lf 3422724115)) (node (lf 16107700398) (lf 122608834625556) (lf 16107700398) (lf 16107700398)) (node (lf 14698602707) (lf 129749620555784) (lf 14698602707) (lf 14698602707)) (lf 1657395039200723052)) (node (node (lf 12550643867) (lf 1245208) (lf 12550643867) (lf 12550643867)) (node (lf 532541) (lf 122609640030264) (lf 532541) (lf 532541)) (node (lf 9224371956933029609626) (lf 127550328700940) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2105595)) (node (node (lf 1826959) (lf 1572928) (lf 1826959) (lf 1826959)) (node (lf 12027736550504854519879) (lf 127558314950744) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 1153045214564941984) (lf 1062942977796014122) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3326217)) (node (node (lf 7046897673) (lf 122606686879752) (lf 7046897673) (lf 7046897673)) (node (lf 57730333745161) (lf 93462246801416) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282160193960349040712) (lf 127550328700988) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3211609)))) (node (node (node (node (lf 4899151881) (lf 3211625) (lf 4899151881) (lf 4899151881)) (node (lf 4093992973) (lf 14965997576) (lf 4093992973) (lf 4093992973)) (node (lf 128657491869899) (lf 4563861512) (lf 128657491869899) (lf 128657491869899)) (node (lf 15772246187) (lf 1062977062656868420) (lf 15772246187) (lf 15772246187))) (node (node (lf 151734483877909) (lf 85772107743256) (lf 151734483877909) (lf 151734483877909)) (node (lf 4362543159) (lf 129757338238996) (lf 4362543159) (lf 4362543159)) (node (lf 48934106587207) (lf 91265370996748) (lf 48934106587207) (lf 48934106587207)) (lf 2105585)) (node (node (lf 120957017759898) (lf 102265050841116) (lf 120957017759898) (lf 120957017759898)) (node (lf 516143) (lf 122608834625604) (lf 516143) (lf 516143)) (node (lf 15101304989) (lf 4026990612) (lf 15101304989) (lf 15101304989)) (lf 2056415)) (node (node (lf 6510092321) (lf 117661166649416) (lf 6510092321) (lf 6510092321)) (node (lf 126458200178887) (lf 91262015340552) (lf 126458200178887) (lf 126458200178887)) (node (lf 7047258181) (lf 1062942977796276266) (lf 7047258181) (lf 7047258181)) (lf 3408159))) (node (node (node (lf 1946296333) (lf 3187075) (lf 1946296333) (lf 1946296333)) (node (lf 11142328850567594852366) (lf 122609640030220) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16175079625) (lf 4563894280) (lf 16175079625) (lf 16175079625)) (lf 1966317)) (node (node (lf 48932092846101) (lf 7600959361861928157208) (lf 48932092846101) (lf 48932092846101)) (node (lf 138001260044443) (lf 122606687289382) (lf 138001260044443) (lf 138001260044443)) (node (lf 1108007568553853078) (lf 4026990604) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16577650871)) (node (node (lf 86441664369572614215221262) (lf 105565330604086) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1564847) (lf 122608834773062) (lf 1564847) (lf 1564847)) (node (lf 778331) (lf 91265371144230) (lf 778331) (lf 778331)) (lf 8657838145)) (node (node (lf 15101075617) (lf 1966192) (lf 15101075617) (lf 15101075617)) (node (lf 40136939708425) (lf 5905678344) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 129749620326456) (lf 16577798375) (lf 16577798375)) (lf 3350935))) (node (node (node (lf 1224996691971784716) (lf 3383707) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 16174669969) (lf 14965735444) (lf 16174669969) (lf 16174669969)) (node (lf 123159128375440) (lf 129749620391944) (lf 123159128375440) (lf 123159128375440)) (lf 16040911023)) (node (node (lf 1253526) (lf 109961363914776) (lf 1253526) (lf 1253526)) (node (lf 4362575931) (lf 122610311200818) (lf 4362575931) (lf 4362575931)) (node (lf 53332287234073) (lf 129749620293644) (lf 53332287234073) (lf 53332287234073)) (lf 7315628093)) (node (node (lf 1269911) (lf 131953610063926) (lf 1269911) (lf 1269911)) (node (lf 178127595176005) (lf 122609640079442) (lf 178127595176005) (lf 178127595176005)) (node (lf 1827023) (lf 8707908129171172032550) (lf 1827023) (lf 1827023)) (lf 3162371)) (node (node (lf 3825524745) (lf 122609640030271) (lf 3825524745) (lf 3825524745)) (node (lf 57730333745221) (lf 129749619998728) (lf 57730333745221) (lf 57730333745221)) (node (lf 9076870068535266164902) (lf 129749620555832) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342661))) (node (node (node (lf 5570207763) (lf 7084252369413516525592) (lf 5570207763) (lf 5570207763)) (node (lf 16107700368) (lf 122609640030228) (lf 16107700368) (lf 16107700368)) (node (lf 14631485651) (lf 1062977062656868360) (lf 14631485651) (lf 14631485651)) (lf 1657395039200706664)) (node (node (lf 14698373275) (lf 117657945423896) (lf 14698373275) (lf 14698373275)) (node (lf 4362575901) (lf 12818513976) (lf 4362575901) (lf 4362575901)) (node (lf 1810525) (lf 1044943972181000204) (lf 1810525) (lf 1810525)) (lf 2105591)) (node (node (lf 8191210140627507527822) (lf 123158187999296) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027736546106405347334) (lf 129757338239064) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 843877) (lf 93464394432554) (lf 843877) (lf 843877)) (lf 3457297)) (node (node (lf 3959808043) (lf 14965735432) (lf 3959808043) (lf 3959808043)) (node (lf 15570903238) (lf 93463052107784) (lf 15570903238) (lf 15570903238)) (node (lf 16108036326) (lf 1044943972181000252) (lf 16108036326) (lf 16108036326)) (lf 3391835)))))
set_option maxRecDepth 524288 in
private def p8964 : Prog := (q (ReplayFast.packedGroup 6 0x67c001812101c2000413f827b05020a1406a828680030024009819f00060384090805d00b6015402c8001057a0ae40368297005a007c0234001833e000c02a805b006a04840e381c100b2000414f802b051e032416180450086087c05a80ac800301dc004801301c2032c075815302ae0a840798187003e081c002802302c2057c0b481e105be076406280010206037c08d810105a503ae02a805b006a032c0aa81570062035414980e7053a049c11f40d5803e0352065c29b059200ac0b681e3019601dc09c81928013002403d807904fd038607480e101d60b3c07481090026038414180f9058d042607b811e81ab00bc023c04701a903ce02e805b00aa016408440eb81d60a1c07782c881d703cc075828081c305540ab80e0823f0b2407e8280821301b4143802b054100b6016802f04fd028e0a28141049901a601c8069014606f40844065839a019208dc01f0235012e0e8804a8213014c0644039838a06fc01c80b4816705240ce40b181620c3c07a837c816303bc076831480ff03ec1b24051816202cc02881bd019101ce0d1809e80830c9c0468350807301440644015802a0422012c07f007100760c5801782c605fa005c01700e60182001c00305aa010415982910306022c17140038522002c151801d058a010c01281e100020a240aa815700060014098401d803a0ada067c0cf032e0722070c17101c100fe01f81b5016904660488072820f0d841b180f505fd03960ba80e481e306b4096406d85820afc02f4067839e019c0364061835e0182039c17500e5037612e80ab0479036e178807905cd036606c831f00f20bea06cc07d00ee0d5a068c305069a01ec1b640c785da03b417840c3869e0dd403d8308817f05ec137407f829e0562036c07f00d902e6077833e816f00b41a340ad816e02fc123406980d202d2047c0d1026901a602b80a280c704dc12d406180520292026c31f070e03bc1c4403b81ea03ec1c2403380d20112010c0b90099005e0d780c68023073c061400d80d60322004c107033e0024006812105b600b4144400d801205ac06c817901fe0534078816701ae07d40ed81f3018a07640a88155002200b41428127003e00341324011850e00ac160400d80c604940a5802d026605f4142827501ba04640c881cd035206ac056808e8013015402d803302d603640bc80ff029a03c40b380d703ee04bc0f281f302a205540a98157046208cc1178235033e047c004801f003a0ad2004c0db02960084008800100c200ec080812904f20a1c16b80090256003400b4129829604a40938277033204ea08fc15302aa047a0cfc15502a604fc0cec11f024505360b580f101b2016c0a8815500aa05e41648107050203fc019802d0462053411a416b82d6059c0c9416b832606c407d810702d6061c0168206832705540ab819c82d705540a9801f02d505b600f819282d7047c0d94125820e016c02a803502d605b40c3819f005e05440aa8125047d06ce0aa8157055a039c16641b182aa055c14180e704f9067e0aa81570576039c15440f181e203b41644107820e0a320c2c1850109041e083815302a2015402c80450291067615580e7058d061e0aa8157055e039c16741318562039c16841078546041c1538299010e0a540c281c700b202d40424107836e0a62009c2dd00260a94016828a808f06740fb404182a6055c0c38106802706cc02381b902a2054c0a4804104760b74098812105960a9416c80d5003e06c2008c01100260002023c2e102a2054c0238143833e050c0a28240808f015402c80468373055411c81b380b6015401a41b183fe00820c1c15302ae040e0c18102833f088c0a08224831b06140c6419d83ca008a0cdc16303150496092826a832700bc011415b861a00b41a44135848604d413840d182b604dc068415b84ce0536099823681a304c411f404f828a088200bc04f002d031e014812c811f08040a6404f83be013a03fc1f1032a056a026c1b1018e064c03f820903d60344026808e827b00fc0da813c82b3067c0dc819a80cb01840a6404d809a01920a7c1950419031e0e5819c8187030c0d9408f818e023a0a6c14d02b104ee0a7813a825f07bc0ee40ad842e02b2068c21703d9032e10881fc8003083c00040c5841e07ea056c2150375013e0f4804e8003075c0004065818a02b201cc065007101b60e780d0809701b402540a1819a0282052c0cd014902ce06580b28163032c058412d82aa04ba051c0cd0145034e0aa812c81930324069413d82a604f20f3c0cd03cd00f601e804481cf05d4073415b829a056a0b9c17302fd081e01181ff01ad029e10380a68417061c0b240b5819602d2103c0ab0152093a053c229014e08b209cc127027104d6099813504d1003e113800f043108161028031005a0c82102c33300560c8a101c2fd068a00b41ad41ff83ee07960f781e483ab05d403a406f8192075403780d2833b064c0c4819c807305340e68158806f00dc029803881a3030c06841eb842e07aa0d9c14d00ce03440ac81f1032b081410140d180ce03420aec0cb036606540e4404b82a2051c0ae40498092014402541f9811a0daa0f3c1af0052028a0ccc04f03fe084c0f34105830e0412084c157033204220ecc1d903f1076e0ed820683bf082c0ef426b847a09b4099826a8387070c0de803d0169) (q (ReplayFast.packedGroup 5 0x3a40138017847a02a412940098102069c00b8008804f017401a8011804e00b40084025812200ac01e80690101006e02680fe802f020401c803c80270694000c00103ce09aa000c013000200c400b818f005d005e00d80010062004c0ea801701fe0084012402f83120362012c189004900ae0488070804b00ec11b4021826e02a41284017833601d2009c001003605e400e801702e605fc0b780a1014e00840188085010600fc0098093031200ac0a18024804305fc000817302de0284053803102e20624028802100920484069826a804305fc0bc801b000205cc0b780a1006205641068195003a00bc0538021009e0092010c093009e019410e8021043500c612280a904ad00960158025043100be018802f00b60112000c18f0002016402a823700ba009c02a801101fd009e0b3816906f1004600280d703ee079408c8035004e0234068400180b2006c00e8005002e05fc042808302de05c401f8001037a02bc008800d0192014c0214011813e00cc0a180110455000601f8001016a070c02b804381e202ca013c34906de010c013405d86620da40468372806b0cd4174807b0649001601a8005066d016602280590059006e00d824300560624139401b80ba006c1218031005e02a4022825500d2061402d405d84860166022818d00b100b6015808d0059016e179808705e9016602c8202805700ac0ad4059810e00b2005c00b00e1015602a80fd01f20dc202ac30b01ee0c1a023c1a5013d00f604d8003013900a605f8262803f051c024401b848602ac12f40038346000a00cc1ad02ed001e0b18082800b0cac044832e8007044c0868097034a06840d38005003600641318007005206bc001801f01ca0292001c0030101001e0718006800b00dc0024035806a0234043835c806b0dbc0458358803f015401a808b007500160028099022a044c053801f06b60ddc0458332803f029c0478059027e048c08e804900b5001601b8004800f015401d808d003d001604b8081021a041400d8099022a044c0538005007a001a002c0050611001e02c813f027a016a002c047000e08f2001c0cd005206bc00180af0009016e13680a300b309b400880630455011e12c806704c101160238044801300240b2405580aa031c07d80b880ab0cec19e80f505d5013608580e6805700ac17b802f0639011e10282e5005e0bba022c20505d100ee026803b062e03b418c4035820e00d403f8300806b03b40778302803f02c400f837a805700c4015834a805b0c1405b836a804702f40608248803f0dfc07d8310802701ac01e40018002033a004c00102b9001600081c88007017c000c0090026) (ReplayFast.packedGroup 4 0x1b8001003e000403780dd000e000408880090006063c000806f007a001404880c300aa00a412c824b01760db2004c0070002000c0888180800f0004003806f0096027a003c007000201bc0394007800201bc04f8007021e0374000806f007a00140048091001d002601e800500aa02440044007800201bc0234001806e00340c780010026002c012800680170004061800b0022010403d82ef011a0c4a008c341011a0e02007c0c30022003c17c4013801a0074000800d002605cc0008015002e023418e807706a9005e189807706a100561778077064d004e19981f906ed0036000800d004a068c003400d83460032008c07900ee0c6a007c07d00ee0d4a006c001000e069400080c301ba02540408069002d002e1c5807d0639001e003800b06ce021c1c1400b811a022c1af4007865a0d0c044833880030004003800d011e002c04a800f03ce029a007c001000e00940d18004801b001c009800101fe006c0f381d4800f004c0008003004e023c0158061000e029c0e9800d001e02a40108254800f00040d18013004e023c00080030342001c01e811700aa00140158011002a0064105400980460342003c005012a001c0044027804e09aa015c03501b601f403b83288023004402e40278002004c07f80610346)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok8964 : (runProg 5 (evenMask 217) (s8964,get4 s8964 0) p8964).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h38 h60 h82 h84 h86 h88 h94 h102 h104 h106 h108 h122
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u122 (R u113 (R u82 Z2576 82) 113) 122)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u90 := (R (R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86) u114 114)
  have u66 := (R (R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86) u114 114)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u122 (R u90 (R u82 Z1323 82) 90) 122)
  have u92 := (R u122 (R u90 (R u82 Z1329 82) 90) 122)
  have u74 := (R u122 (R u90 (R u82 Z1334 82) 90) 122)
  have u121 := (R u122 (R u106 (R u90 Z3001 90) 106) 122)
  have u124 := (R u122 (R u106 (R u90 Z3007 90) 106) 122)
  have u126 := (R u122 (R u106 (R u90 Z3010 90) 106) 122)
  have u17 := (R (R (R (R Z4613 u38 38) u60 60) u102 102) u124 124)
  have u33 := (R (R (R (R Z4615 u38 38) u60 60) u102 102) u124 124)
  have u97 := (R (R (R (R Z4616 u38 38) u60 60) u102 102) u124 124)
  have u20 := (R (R (R (R (R Z5283 u38 38) u60 60) u84 84) u102 102) u124 124)
  have u22 := (R (R (R (R (R Z5388 u38 38) u60 60) u86 86) u102 102) u124 124)
  have u62 := (R (R (R (R (R Z5816 u38 38) u60 60) u102 102) u124 124) u126 126)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u82 (R u66 (R u65 Z64 65) 66) 82)
  have u70 := (R u82 (R u66 (R u65 Z67 65) 66) 82)
  have u98 := (R u82 (R u66 (R u65 Z71 65) 66) 82)
  have good : Claims4 f s8964 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3758,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R (R (R Z1070 u69 69) u81 81) u86 86),(R (R Z5992 u68 68) u98 98),(R (R (R Z1070 u69 69) u81 81) u86 86),(R (R (R Z1070 u69 69) u81 81) u86 86)⟩,⟨Z1886,(R Z6784 u68 68),Z1886,Z1886⟩,⟨(R (R (R Z2699 u84 84) u114 114) u124 124),(R (R Z7724 u94 94) u108 108),(R (R (R Z2699 u84 84) u114 114) u124 124),(R (R (R Z2699 u84 84) u114 114) u124 124)⟩⟩,⟨⟨(R (R Z481 u2 2) u42 42),(R (R Z4912 u38 38) u102 102),(R (R Z481 u2 2) u42 42),(R (R Z481 u2 2) u42 42)⟩,⟨(R (R Z1389 u89 89) u92 92),(R (R Z6152 u74 74) u108 108),(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨(R u122 (R u106 Z2168 106) 122),(R (R (R Z6889 u70 70) u74 74) u92 92),(R u122 (R u106 Z2168 106) 122),(R u122 (R u106 Z2168 106) 122)⟩,(R u104 (R u88 Z2895 88) 104)⟩,⟨⟨Z671,Z5047,Z671,Z671⟩,⟨(R u62 (R u22 Z1520 22) 62),(R (R Z6476 u92 92) u108 108),(R u62 (R u22 Z1520 22) 62),(R u62 (R u22 Z1520 22) 62)⟩,⟨(R u62 Z2351 62),(R (R Z7028 u70 70) u108 108),(R u62 Z2351 62),(R u62 Z2351 62)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u15 Z762 15),(R (R Z5757 u38 38) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1812 u97 97),Z6692,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u49 Z2511 49),(R Z7444 u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3412⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3826,(R Z163 u2 2),(R Z163 u2 2)⟩,⟨(R u22 Z1085 22),(R Z6016 u68 68),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2029,(R (R (R Z6824 u68 68) u92 92) u108 108),Z2029,Z2029⟩,⟨(R u62 (R u22 Z2768 22) 62),Z7794,(R u62 (R u22 Z2768 22) 62),(R u62 (R u22 Z2768 22) 62)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4989 u60 60) u124 124),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u20 Z1402 20),(R Z6248 u92 92),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2198,(R Z6929 u70 70),Z2198,Z2198⟩,(R u49 Z2926 49)⟩,⟨⟨(R (R (R Z722 u70 70) u74 74) u94 94),Z5138,(R (R (R Z722 u70 70) u74 74) u94 94),(R (R (R Z722 u70 70) u74 74) u94 94)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6552 u98 98) u108 108),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2398 u102 102) u126 126),(R (R Z7116 u74 74) u92 92),(R (R Z2398 u102 102) u126 126),(R (R Z2398 u102 102) u126 126)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z786 79),(R (R Z5784 u60 60) u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1818,(R (R (R Z6719 u68 68) u70 70) u92 92),Z1818,Z1818⟩,⟨(R u49 Z2547 49),(R (R (R Z7633 u92 92) u94 94) u98 98),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u15 Z315 15),Z3868,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u88 Z1156 88),(R Z6088 u70 70),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u104 Z2074 104),(R (R Z6830 u68 68) u94 94),(R u104 Z2074 104),(R u104 Z2074 104)⟩,(R u63 Z2814 63)⟩,⟨⟨Z585,Z5015,Z585,Z585⟩,⟨(R (R Z1494 u89 89) u94 94),Z6280,(R (R Z1494 u89 89) u94 94),(R (R Z1494 u89 89) u94 94)⟩,⟨Z2247,(R (R (R Z6972 u70 70) u92 92) u98 98),Z2247,Z2247⟩,(R u63 (R u62 Z3128 62) 63)⟩,⟨⟨(R u79 Z742 79),(R (R Z5615 u60 60) u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1631 u24 24),Z6588,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7348 u94 94) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3298 127)⟩,⟨⟨(R (R (R Z964 u67 67) u81 81) u84 84),(R (R Z5858 u60 60) u124 124),(R (R (R Z964 u67 67) u81 81) u84 84),(R (R (R Z964 u67 67) u81 81) u84 84)⟩,⟨Z1826,(R (R Z6728 u68 68) u70 70),Z1826,Z1826⟩,⟨(R u113 Z2623 113),(R (R Z7649 u92 92) u98 98),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z4749 u60 60) u124 124),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u88 Z1228 88),(R (R Z6128 u74 74) u94 94),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R Z2107 u33 33) u42 42),(R Z6854 u68 68),(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,(R u127 Z2852 127)⟩,⟨⟨(R (R (R (R Z617 u68 68) u74 74) u92 92) u108 108),(R (R Z5023 u38 38) u102 102),(R (R (R (R Z617 u68 68) u74 74) u92 92) u108 108),(R (R (R (R Z617 u68 68) u74 74) u92 92) u108 108)⟩,⟨(R u62 (R u22 Z1509 22) 62),(R (R Z6456 u92 92) u98 98),(R u62 (R u22 Z1509 22) 62),(R u62 (R u22 Z1509 22) 62)⟩,⟨(R (R Z2266 u42 42) u60 60),(R (R (R Z6987 u70 70) u94 94) u108 108),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z750 79),(R (R Z5708 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1765,Z6664,Z1765,Z1765⟩,⟨(R Z2478 u40 40),(R (R Z7423 u92 92) u94 94),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3318⟩,⟨⟨(R u20 Z979 20),(R Z5934 u108 108),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1833,(R (R Z6774 u68 68) u108 108),Z1833,Z1833⟩,⟨Z2647,(R Z7685 u92 92),Z2647,Z2647⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3762,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),(R Z5996 u68 68),(R (R (R Z1072 u69 69) u81 81) u86 86),(R (R (R Z1072 u69 69) u81 81) u86 86)⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z6790 u68 68),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u113 Z2732 113),(R (R Z7725 u94 94) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R (R (R Z483 u2 2) u26 26) u42 42),Z4916,(R (R (R Z483 u2 2) u26 26) u42 42),(R (R (R Z483 u2 2) u26 26) u42 42)⟩,⟨(R (R Z1390 u89 89) u92 92),(R Z6156 u74 74),(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,⟨(R (R u106 (R (R Z2184 u74 74) u98 98) 106) u108 108),(R (R (R Z6896 u70 70) u74 74) u108 108),(R (R u106 (R (R Z2184 u74 74) u98 98) 106) u108 108),(R (R u106 (R (R Z2184 u74 74) u98 98) 106) u108 108)⟩,(R u104 (R u88 Z2901 88) 104)⟩,⟨⟨Z688,(R (R Z5052 u60 60) u124 124),Z688,Z688⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6512 u94 94),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u62 Z2358 62),(R (R Z7029 u70 70) u108 108),(R u62 Z2358 62),(R u62 Z2358 62)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u15 Z765 15),(R (R (R (R Z5759 u38 38) u60 60) u102 102) u124 124),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z1813 u67 67) u97 97),Z6696,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u113 Z2530 113),(R Z7450 u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3830,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u22 Z1086 22),(R Z6020 u68 68),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u104 Z2062 104),(R (R Z6826 u68 68) u92 92),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R (R (R Z2800 u102 102) u114 114) u126 126),(R Z7846 u108 108),(R (R (R Z2800 u102 102) u114 114) u126 126),(R (R (R Z2800 u102 102) u114 114) u126 126)⟩⟩,⟨⟨Z579,(R (R Z5003 u38 38) u102 102),Z579,Z579⟩,⟨(R u20 Z1411 20),(R Z6256 u98 98),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2204,(R (R Z6934 u70 70) u92 92),Z2204,Z2204⟩,(R u49 Z2929 49)⟩,⟨⟨(R (R (R Z723 u70 70) u74 74) u94 94),(R (R Z5148 u38 38) u102 102),(R (R (R Z723 u70 70) u74 74) u94 94),(R (R (R Z723 u70 70) u74 74) u94 94)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6560 u98 98),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2401,(R (R Z7165 u74 74) u108 108),Z2401,Z2401⟩,(R u63 (R u62 Z3266 62) 63)⟩,⟨⟨(R u79 Z787 79),(R (R (R (R Z5805 u38 38) u60 60) u102 102) u124 124),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1820,(R (R (R Z6721 u68 68) u70 70) u98 98),Z1820,Z1820⟩,⟨(R u49 Z2597 49),(R (R (R Z7638 u92 92) u94 94) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3536⟩⟩,⟨⟨⟨(R u15 Z318 15),Z3875,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u88 Z1216 88),(R Z6108 u74 74),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u104 Z2075 104),(R (R (R Z6834 u68 68) u94 94) u108 108),(R u104 Z2075 104),(R u104 Z2075 104)⟩,(R u63 Z2815 63)⟩,⟨⟨(R (R (R Z613 u68 68) u74 74) u108 108),Z5016,(R (R (R Z613 u68 68) u74 74) u108 108),(R (R (R Z613 u68 68) u74 74) u108 108)⟩,⟨(R (R Z1495 u89 89) u94 94),Z6336,(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,⟨Z2249,(R (R (R Z6977 u70 70) u92 92) u108 108),Z2249,Z2249⟩,(R u127 Z3165 127)⟩,⟨⟨(R u79 Z743 79),(R (R (R (R Z5623 u38 38) u60 60) u102 102) u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1655 u92 92) u94 94),(R Z6612 u108 108),(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7389 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3299 127)⟩,⟨⟨(R (R (R Z966 u67 67) u81 81) u84 84),(R (R Z5869 u60 60) u124 124),(R (R (R Z966 u67 67) u81 81) u84 84),(R (R (R Z966 u67 67) u81 81) u84 84)⟩,⟨Z1827,(R (R Z6733 u68 68) u74 74),Z1827,Z1827⟩,⟨(R u113 Z2624 113),(R (R Z7650 u92 92) u98 98),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u104 (R u88 Z399 88) 104),Z4906,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z6132 u74 74) u98 98),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R (R Z2108 u33 33) u42 42),(R (R Z6875 u68 68) u108 108),(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,(R (R Z2882 u24 24) u40 40)⟩,⟨⟨(R u15 Z622 15),(R (R Z5025 u38 38) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u22 Z1514 22),(R Z6460 u92 92),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2317,(R (R Z6992 u70 70) u98 98),Z2317,Z2317⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z753 79),(R (R Z5715 u60 60) u124 124),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1783,(R Z6676 u108 108),Z1783,Z1783⟩,⟨(R Z2479 u40 40),(R (R Z7429 u92 92) u108 108),(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3320⟩,⟨⟨(R u20 Z980 20),(R (R Z5960 u68 68) u74 74),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1834,(R Z6777 u68 68),Z1834,Z1834⟩,⟨(R u20 Z2666 20),(R (R Z7688 u94 94) u98 98),(R u20 Z2666 20),(R u20 Z2666 20)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3763,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R (R Z1074 u69 69) u81 81) u86 86),(R Z6008 u68 68),(R (R (R Z1074 u69 69) u81 81) u86 86),(R (R (R Z1074 u69 69) u81 81) u86 86)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u102 102),(R (R (R Z6818 u68 68) u92 92) u94 94),(R (R (R Z1920 u69 69) u97 97) u102 102),(R (R (R Z1920 u69 69) u97 97) u102 102)⟩,⟨(R u113 Z2733 113),(R Z7739 u98 98),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R (R (R Z484 u2 2) u26 26) u42 42),Z4917,(R (R (R Z484 u2 2) u26 26) u42 42),(R (R (R Z484 u2 2) u26 26) u42 42)⟩,⟨(R Z1392 u92 92),(R Z6160 u74 74),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2189,(R (R Z6920 u70 70) u92 92),Z2189,Z2189⟩,(R u104 (R u88 Z2904 88) 104)⟩,⟨⟨(R (R (R Z718 u70 70) u74 74) u94 94),(R (R Z5054 u60 60) u124 124),(R (R (R Z718 u70 70) u74 74) u94 94),(R (R (R Z718 u70 70) u74 74) u94 94)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6520 u94 94),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u62 Z2364 62),(R (R Z7070 u74 74) u92 92),(R u62 Z2364 62),(R u62 Z2364 62)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z767 15),Z5775,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1814 u67 67) u97 97),(R (R (R Z6713 u68 68) u70 70) u74 74),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R (R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114) u121 121),Z7458,(R (R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114) u121 121),(R (R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114) u121 121)⟩,Z3420⟩⟩,⟨⟨⟨Z249,Z3831,Z249,Z249⟩,⟨(R u22 Z1096 22),(R (R Z6032 u70 70) u74 74),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u104 Z2066 104),(R (R Z6827 u68 68) u92 92),(R u104 Z2066 104),(R u104 Z2066 104)⟩,(R (R (R Z2802 u86 86) u102 102) u114 114)⟩,⟨⟨Z580,(R (R Z5010 u60 60) u124 124),Z580,Z580⟩,⟨Z1471,Z6272,Z1471,Z1471⟩,⟨(R Z2236 u108 108),(R (R Z6941 u70 70) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 Z3061 127)⟩,⟨⟨(R u15 Z732 15),(R (R Z5160 u38 38) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6580,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7332 u92 92) u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z788 79),(R (R (R (R Z5812 u38 38) u60 60) u102 102) u124 124),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1821,(R (R Z6722 u68 68) u70 70),Z1821,Z1821⟩,⟨(R u49 Z2598 49),(R (R Z7640 u92 92) u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u79 Z346 79),Z3880,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u88 Z1217 88),(R Z6112 u74 74),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u104 Z2076 104),(R (R Z6836 u68 68) u94 94),(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u127 Z2834 127)⟩,⟨⟨(R (R (R Z614 u74 74) u92 92) u108 108),Z5017,(R (R (R Z614 u74 74) u92 92) u108 108),(R (R (R Z614 u74 74) u92 92) u108 108)⟩,⟨(R (R Z1496 u89 89) u94 94),(R Z6428 u89 89),(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨Z2251,(R (R Z6979 u70 70) u92 92),Z2251,Z2251⟩,(R u127 Z3166 127)⟩,⟨⟨(R u79 Z746 79),(R (R Z5648 u60 60) u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R (R (R Z1734 u2 2) u33 33) u38 38) u42 42),Z6616,(R (R (R (R Z1734 u2 2) u33 33) u38 38) u42 42),(R (R (R (R Z1734 u2 2) u33 33) u38 38) u42 42)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7390 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3300 127)⟩,⟨⟨(R (R (R Z967 u67 67) u81 81) u84 84),(R Z5874 u68 68),(R (R (R Z967 u67 67) u81 81) u84 84),(R (R (R Z967 u67 67) u81 81) u84 84)⟩,⟨Z1828,(R (R (R Z6737 u68 68) u74 74) u94 94),Z1828,Z1828⟩,⟨(R u113 Z2636 113),(R (R Z7679 u92 92) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4909,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z6136 u74 74),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u106 Z2110 106),(R (R Z6876 u68 68) u108 108),(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R (R Z2883 u24 24) u40 40)⟩,⟨⟨(R u79 Z647 79),(R (R (R (R Z5027 u38 38) u60 60) u102 102) u124 124),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u62 (R u22 Z1515 22) 62),(R Z6472 u92 92),(R u62 (R u22 Z1515 22) 62),(R u62 (R u22 Z1515 22) 62)⟩,⟨Z2345,(R (R Z6998 u70 70) u98 98),Z2345,Z2345⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z755 79),(R (R (R (R Z5723 u38 38) u60 60) u102 102) u124 124),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1786 u33 33),(R Z6680 u108 108),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R Z2503 u108 108),(R Z7432 u92 92),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3359⟩,⟨⟨(R u20 Z990 20),(R Z5968 u68 68),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1838,(R (R Z6781 u68 68) u92 92),Z1838,Z1838⟩,⟨(R Z2668 u60 60),(R (R Z7694 u94 94) u98 98),(R Z2668 u60 60),(R Z2668 u60 60)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u20 Z161 20),Z3794,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u22 Z1084 22),(R (R Z6012 u68 68) u108 108),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R (R Z6819 u68 68) u92 92) u98 98),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u113 Z2745 113),(R Z7766 u98 98),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R (R Z485 u2 2) u26 26) u42 42),(R (R Z4919 u60 60) u124 124),(R (R (R Z485 u2 2) u26 26) u42 42),(R (R (R Z485 u2 2) u26 26) u42 42)⟩,⟨(R u20 Z1399 20),(R Z6164 u74 74),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2191,(R (R Z6927 u70 70) u108 108),Z2191,Z2191⟩,(R u104 (R u88 Z2905 88) 104)⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R (R Z5136 u60 60) u124 124),(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6536 u98 98),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u106 Z2387 106),(R (R (R Z7107 u74 74) u92 92) u94 94),(R u106 Z2387 106),(R u106 Z2387 106)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u15 Z768 15),(R (R Z5777 u60 60) u124 124),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z1817 u67 67) u97 97),(R (R Z6715 u68 68) u70 70),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u49 Z2544 49),(R Z7481 u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u22 Z261 22),Z3866,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R Z1153 u24 24),(R Z6080 u70 70),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 Z2073 104),(R (R (R Z6829 u68 68) u94 94) u98 98),(R u104 Z2073 104),(R u104 Z2073 104)⟩,(R (R (R (R Z2805 u86 86) u102 102) u114 114) u126 126)⟩,⟨⟨Z581,Z5013,Z581,Z581⟩,⟨Z1493,(R Z6276 u108 108),Z1493,Z1493⟩,⟨(R Z2240 u108 108),(R (R (R Z6971 u70 70) u92 92) u94 94),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u127 Z3063 127)⟩,⟨⟨(R u15 Z741 15),(R (R Z5606 u60 60) u124 124),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6584 u108 108),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7338 u92 92) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u79 Z794 79),(R (R (R (R Z5814 u38 38) u60 60) u102 102) u124 124),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1822,(R (R (R Z6726 u68 68) u70 70) u108 108),Z1822,Z1822⟩,⟨(R u113 Z2622 113),(R (R Z7641 u92 92) u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3613⟩⟩,⟨⟨⟨(R (R Z377 u24 24) u40 40),Z3881,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u88 Z1218 88),(R (R Z6124 u74 74) u92 92),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R (R Z6846 u68 68) u98 98),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,(R u127 Z2850 127)⟩,⟨⟨(R (R (R (R Z615 u68 68) u74 74) u92 92) u108 108),(R (R Z5019 u60 60) u124 124),(R (R (R (R Z615 u68 68) u74 74) u92 92) u108 108),(R (R (R (R Z615 u68 68) u74 74) u92 92) u108 108)⟩,⟨(R u62 Z1504 62),(R Z6436 u89 89),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2260,(R (R Z6980 u70 70) u92 92),Z2260,Z2260⟩,(R u62 Z3197 62)⟩,⟨⟨(R u79 Z747 79),(R (R Z5650 u60 60) u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u42 42),(R Z6656 u108 108),(R (R (R Z1736 u2 2) u33 33) u42 42),(R (R (R Z1736 u2 2) u33 33) u42 42)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7395,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3317⟩,⟨⟨(R u20 Z978 20),Z5930,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1832,(R (R Z6746 u68 68) u74 74),Z1832,Z1832⟩,⟨Z2645,(R (R Z7680 u92 92) u108 108),Z2645,Z2645⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z415 1),Z4910,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z6148 u74 74),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R Z6881 u68 68),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,(R (R Z2885 u24 24) u40 40)⟩,⟨⟨(R u79 Z660 79),(R (R Z5045 u60 60) u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u62 Z1516 62),(R (R Z6474 u92 92) u108 108),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2348,(R Z7006 u70 70),Z2348,Z2348⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z757 79),(R (R Z5748 u60 60) u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1788 u33 33),(R Z6684 u108 108),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u49 Z2509 49),(R (R Z7439 u94 94) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3395⟩,⟨⟨(R u22 Z1025 22),(R (R Z5984 u68 68) u92 92),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R (R (R Z1868 u68 68) u98 98) u108 108),(R (R Z6783 u68 68) u98 98),(R (R (R Z1868 u68 68) u98 98) u108 108),(R (R (R Z1868 u68 68) u98 98) u108 108)⟩,⟨(R (R (R Z2695 u84 84) u114 114) u124 124),(R Z7702 u94 94),(R (R (R Z2695 u84 84) u114 114) u124 124),(R (R (R Z2695 u84 84) u114 114) u124 124)⟩,Z3735⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p8964 ok8964)
