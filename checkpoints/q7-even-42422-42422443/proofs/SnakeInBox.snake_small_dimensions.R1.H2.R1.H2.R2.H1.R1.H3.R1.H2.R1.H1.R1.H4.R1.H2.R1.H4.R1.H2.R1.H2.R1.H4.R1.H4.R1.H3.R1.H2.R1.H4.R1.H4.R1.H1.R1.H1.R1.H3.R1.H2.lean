import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s33600 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539313) (lf 6936804511016068513804) (lf 90117)) (node (lf 1564815) (lf 702645109048705048) (lf 7674728343549600366652) (lf 1564815)) (node (lf 120410282221707) (lf 9298276005921082507318) (lf 120410282221707) (lf 120410282221707)) (node (lf 16309182643) (lf 122607492628530) (lf 16309182643) (lf 16309182643))) (node (node (lf 1006739467) (lf 1116982327987077144) (lf 7453331363877431509012) (lf 1006739467)) (node (lf 15906201741) (lf 8043744270026546003992) (lf 127551134302300) (lf 15906201741)) (node (lf 14698602707) (lf 1008923971792142422) (lf 14698602707) (lf 14698602707)) (node (lf 68727732019293) (lf 1044943972181205062) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12013756563) (lf 112162669617210) (lf 108859436351524) (lf 12013756563)) (node (lf 1515577) (lf 9150593952646429409308) (lf 1515577) (lf 1515577)) (node (lf 1843297) (lf 765688908842614796) (lf 1843297) (lf 1843297)) (node (lf 3244301) (lf 7305541231908302716936) (lf 3244301) (lf 3244301))) (node (node (lf 828746454143238280) (lf 1116978477548142608) (lf 1044928579823796266) (lf 828746454143238280)) (node (lf 70922862567481) (lf 112162401321014) (lf 70922862567481) (lf 70922862567481)) (node (lf 16712016103) (lf 111063492804644) (lf 16712016103) (lf 16712016103)) (node (lf 3408193) (lf 7231970428395444469768) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1204363) (lf 3359103) (lf 7453367388276404027404) (lf 1204363)) (node (lf 123156108116120) (lf 981868287690653720) (lf 8560226102284798001212) (lf 123156108116120)) (node (lf 130306155323589) (lf 123158993305664) (lf 130306155323589) (lf 130306155323589)) (node (lf 7986798647) (lf 1062954527768805432) (lf 7986798647) (lf 7986798647))) (node (node (lf 1155085) (lf 100066497314862) (lf 8560226080294565445652) (lf 1155085)) (node (lf 11289668611578869858322) (lf 837755296490569756) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 7986667591) (lf 14966030399) (lf 7986667591) (lf 7986667591)) (node (lf 1056891) (lf 1062972121162809418) (lf 1056891) (lf 1056891))) (node (node (lf 12147925139) (lf 138549404860480) (lf 6936804525309719674918) (lf 12147925139)) (node (lf 16711622809) (lf 100059853537326) (lf 16711622809) (lf 16711622809)) (node (lf 1925349) (lf 76972190040076) (lf 1925349) (lf 1925349)) (node (lf 3522845) (lf 666607517815701512) (lf 3522845) (lf 3522845))) (node (node (lf 14698111123) (lf 113261777895440) (lf 7674737345251296985138) (lf 14698111123)) (node (lf 15369609413) (lf 123157382692928) (lf 15369609413) (lf 15369609413)) (node (lf 9224444023324234301610) (lf 12818743332) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3244363) (lf 891787499184635912) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10000343173) (lf 83567380201488) (lf 945832893736435724) (lf 10000343173)) (node (lf 56628540203047) (lf 6863008534118911098904) (lf 8560226106682844512324) (lf 56628540203047)) (node (lf 114912858300559) (lf 138546787516480) (lf 114912858300559) (lf 114912858300559)) (node (lf 8121131113) (lf 1004411581708681284) (lf 8121131113) (lf 8121131113))) (node (node (lf 918820095354028164) (lf 138549404860462) (lf 891810587452260388) (lf 918820095354028164)) (node (lf 8929043885775664726162) (lf 981883685282988060) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8120967193) (lf 860290892048072712) (lf 8120967193) (lf 8120967193)) (node (lf 2023647) (lf 122609640112210) (lf 2023647) (lf 2023647))) (node (node (lf 5838675991) (lf 119857707090010) (lf 8707800042780114944038) (lf 5838675991)) (node (lf 7010609527555859234970) (lf 117653516058670) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7047258149) (lf 882786897200971796) (lf 7047258149) (lf 7047258149)) (node (lf 3326247) (lf 1062924286098178056) (lf 3326247) (lf 3326247))) (node (node (lf 85835946946058649289785356) (lf 117653516058640) (lf 8707709980683172020280) (lf 85835946946058649289785356)) (node (lf 8486466157489704943750) (lf 981902378591273046) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980484301) (lf 1004418176765280294) (lf 16980484301) (lf 16980484301)) (node (lf 3391835) (lf 1044909888126124040) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13355786375) (lf 89620398587928) (lf 6789167512429386874900) (lf 13355786375)) (node (lf 15637880969) (lf 963853888912883736) (lf 1044943972986585158) (lf 15637880969)) (node (lf 62127843434513) (lf 136353133035632) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389615675) (lf 1062957277017636932) (lf 8389615675) (lf 8389615675))) (node (node (lf 10035389081661512728584) (lf 136351522422819) (lf 936852081955274788) (lf 10035389081661512728584)) (node (lf 65424767508519) (lf 1116978477548437532) (lf 65424767508519) (lf 65424767508519)) (node (lf 68725718605853) (lf 122604674056200) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050873) (lf 1062977068226936936) (lf 17249050873) (lf 17249050873))) (node (node (lf 31337759285257) (lf 112160386777104) (lf 7305793452179133595690) (lf 31337759285257)) (node (lf 139100906021045) (lf 1135020364117164078) (lf 139100906021045) (lf 139100906021045)) (node (lf 6912794663) (lf 105014769303588) (lf 6912794663) (lf 6912794663)) (node (lf 3424567) (lf 7674647250169005228040) (lf 3424567) (lf 3424567))) (node (node (lf 221199) (lf 1135020364117164048) (lf 909828285973217336) (lf 221199)) (node (lf 7046995977) (lf 918836590779252790) (lf 7046995977) (lf 7046995977)) (node (lf 13577380161132323242088) (lf 1004411579963850794) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3195235) (lf 936825693676011532) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 155655) (lf 3309941) (lf 7674674273965792755724) (lf 155655)) (node (lf 2214830097) (lf 8043483061248158040088) (lf 7453376421863937851452) (lf 2214830097)) (node (lf 129207314768011) (lf 102262098100282) (lf 129207314768011) (lf 129207314768011)) (node (lf 13724936103172250681444) (lf 846777891391242296) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 2885902347) (lf 819744752848519196) (lf 8707709960891962720276) (lf 2885902347)) (node (lf 15906349197) (lf 9298122867041077215256) (lf 15906349197) (lf 15906349197)) (node (lf 14698569875) (lf 9298276023513268551766) (lf 14698569875) (lf 14698569875)) (node (lf 68727329366109) (lf 1062972120894373958) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 15944596496389) (lf 1008908582051905594) (lf 114355383959588) (lf 15944596496389)) (node (lf 66524816023577) (lf 9298275991627431346204) (lf 66524816023577) (lf 66524816023577)) (node (lf 140752589668560) (lf 1004403881369075724) (lf 140752589668560) (lf 140752589668560)) (node (lf 3375377) (lf 630578720796672008) (lf 3375377) (lf 3375377))) (node (node (lf 1946378259) (lf 4295344144) (lf 7674674294856513683506) (lf 1946378259)) (node (lf 11806492703664705601568) (lf 1116992775226589238) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315742795) (lf 122609505796132) (lf 7315742795) (lf 7315742795)) (node (lf 3522881) (lf 7748479262460251439112) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1089541) (lf 3506559) (lf 882782500563746828) (lf 1089541)) (node (lf 352291) (lf 1134990677302951960) (lf 1062952873400959036) (lf 352291)) (node (lf 1062963875027697860) (lf 963883575726948416) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16712130775) (lf 882808887433527356) (lf 16712130775) (lf 16712130775))) (node (node (lf 9887580933094851559428) (lf 4496818222) (lf 81371645837332) (lf 9887580933094851559428)) (node (lf 92487031319406406267060242) (lf 963856087935991836) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 999917328870719638) (lf 1004379691844468744) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 909407) (lf 122609505894480) (lf 909407) (lf 909407))) (node (node (lf 99516071190661) (lf 13691543664) (lf 8707691956389057855526) (lf 99516071190661)) (node (lf 67624059232307) (lf 1116992771199516718) (lf 67624059232307) (lf 67624059232307)) (node (lf 1925351) (lf 1044957718492545036) (lf 1925351) (lf 1925351)) (node (lf 3473695) (lf 747672307484622856) (lf 3473695) (lf 3473695))) (node (node (lf 8043618171440365453450) (lf 12080513040) (lf 8560226096787239862322) (lf 8043618171440365453450)) (node (lf 1630279) (lf 113263389343822) (lf 1630279) (lf 1630279)) (node (lf 13429788193594314408036) (lf 860285396503117862) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359055) (lf 8707773004689676255240) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13221666949) (lf 12080930832) (lf 8707908114877520871436) (lf 13221666949)) (node (lf 12282290311) (lf 8043600154838469885976) (lf 107759924904004) (lf 12282290311)) (node (lf 113813078204559) (lf 981902380201885782) (lf 113813078204559) (lf 113813078204559)) (node (lf 113643749955258445950943288) (lf 936856480001851455) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3154239499) (lf 102266661527610) (lf 882806686598234148) (lf 3154239499)) (node (lf 101716973740181) (lf 1135006072613863452) (lf 101716973740181) (lf 101716973740181)) (node (lf 51133398278219) (lf 891817738707189768) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445859000902036996286) (lf 1062964968028889170) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10268893331) (lf 123156241973344) (lf 7231925411090868355114) (lf 10268893331)) (node (lf 9224227823600260169882) (lf 138546787123246) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852564549) (lf 936853735786283028) (lf 7852564549) (lf 7852564549)) (node (lf 3260715) (lf 6936741458422261956616) (lf 3260715) (lf 3260715))) (node (node (lf 103914386186389) (lf 138546787123216) (lf 7674728341350577111096) (lf 103914386186389)) (node (lf 4765294601) (lf 1135024765922148438) (lf 4765294601) (lf 4765294601)) (node (lf 7584211047) (lf 1044940128051331110) (lf 7584211047) (lf 7584211047)) (node (lf 3244381) (lf 6936642381429482881036) (lf 3244381) (lf 3244381)))) (node (node (node (lf 13355901063) (lf 89620398735384) (lf 7305712375291212873748) (lf 13355901063)) (node (lf 58827831894059) (lf 1116976278525181976) (lf 1044946172009840714) (lf 58827831894059)) (node (lf 62128917192721) (lf 8265105228598277226574) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980599027) (lf 107759924928580) (lf 16980599027) (lf 16980599027))) (node (node (lf 1812111379) (lf 138550545711171) (lf 1062952873400696868) (lf 1812111379)) (node (lf 65424633258007) (lf 112160655933468) (lf 65424633258007) (lf 65424633258007)) (node (lf 12839492374438441861148) (lf 1062954524547579912) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3162371) (lf 127551134302303) (lf 3162371) (lf 3162371))) (node (node (lf 3825410057) (lf 1008889885857349648) (lf 882798993238163498) (lf 3825410057)) (node (lf 12685058205) (lf 1135024762163740718) (lf 12685058205) (lf 12685058205)) (node (lf 15638257831) (lf 122607492284452) (lf 15638257831) (lf 15638257831)) (node (lf 3211577) (lf 8707664918298619166728) (lf 3211577) (lf 3211577))) (node (node (lf 1319067) (lf 1008926169741606928) (lf 7748569360841078079544) (lf 1319067)) (node (lf 860169) (lf 981884780365217846) (lf 860169) (lf 860169)) (node (lf 13577380161132188991568) (lf 93464864456746) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3342691) (lf 1062926485121433612) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 8707691942095406694412) (lf 77978150488493595035746308)) (node (lf 4362346521) (lf 9297861658262689251352) (lf 8707755018878469062716) (lf 4362346521)) (node (lf 8634058123378647646346) (lf 1117004870257147962) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1675407238955417700) (lf 936853738202202168) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 11476770955) (lf 112161126055964) (lf 882786896999645204) (lf 11476770955)) (node (lf 61026049810447) (lf 1008889886931681304) (lf 61026049810447) (lf 61026049810447)) (node (lf 14161584277) (lf 1135026961187209306) (lf 14161584277) (lf 14161584277)) (node (lf 114852675792889672658288700) (lf 936859779543466058) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1243006692703223812) (lf 13691543616) (lf 127550328897572) (lf 1243006692703223812)) (node (lf 101717107974297) (lf 13691682862) (lf 101717107974297) (lf 101717107974297)) (node (lf 843877) (lf 891817738975625228) (lf 843877) (lf 843877)) (node (lf 3178773) (lf 666607514057605128) (lf 3178773) (lf 3178773))) (node (node (lf 3959644179) (lf 123151745138704) (lf 7674692309255023198258) (lf 3959644179)) (node (lf 614467) (lf 1008908583192756282) (lf 614467) (lf 614467)) (node (lf 7181262891) (lf 6376095780) (lf 7181262891) (lf 7181262891)) (node (lf 3260741) (lf 846751504521461768) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630585349) (lf 10939293742) (lf 8707754992490189996044) (lf 4630585349)) (node (lf 1466531) (lf 112162266873880) (lf 7674737355146901635140) (lf 1466531)) (node (lf 1062962225558880396) (lf 117655261069376) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16577781975) (lf 936852082962071612) (lf 16577781975) (lf 16577781975))) (node (node (lf 1206980094371930116) (lf 117658683621422) (lf 801731996492808228) (lf 1206980094371930116)) (node (lf 102816485367955) (lf 1116978477548290076) (lf 102816485367955) (lf 102816485367955)) (node (lf 794711) (lf 74773166325768) (lf 794711) (lf 794711)) (node (lf 2105583) (lf 1062963874087403600) (lf 2105583) (lf 2105583))) (node (node (lf 10537312389) (lf 1008919577168183374) (lf 8707709970787567370278) (lf 10537312389)) (node (lf 67623924949035) (lf 927843783054671918) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925283) (lf 76973599350796) (lf 1925283) (lf 1925283)) (node (lf 3195173) (lf 846751500763168776) (lf 3195173) (lf 3195173))) (node (node (lf 18143888187405) (lf 112162400288784) (lf 8707908135768241799218) (lf 18143888187405)) (node (lf 127008023109831) (lf 13691682928) (lf 127008023109831) (lf 127008023109831)) (node (lf 1639378441399517284) (lf 846767995786592294) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3539279) (lf 8560226073697495678984) (lf 3539279) (lf 3539279)))) (node (node (node (lf 2617368583) (lf 13691543568) (lf 846758097832935444) (lf 2617368583)) (node (lf 1515687) (lf 9297978751853001097240) (lf 7748569368537659473990) (lf 1515687)) (node (lf 8781650092566125265038) (lf 1135024767532761174) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1153058410315186360) (lf 945863680263340100) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5301985295) (lf 113261777895459) (lf 945857082320945188) (lf 5301985295)) (node (lf 103366442524850) (lf 918836589034422300) (lf 103366442524850) (lf 103366442524850)) (node (lf 104576584825608357357895706) (lf 909801897895477256) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658067553) (lf 127550328922204) (lf 8658067553) (lf 8658067553))) (node (node (lf 12282159251) (lf 138549404860528) (lf 7674674290458467172394) (lf 12282159251)) (node (lf 68723570860061) (lf 123158993305646) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638241477) (lf 122605479362580) (lf 15638241477) (lf 15638241477)) (node (lf 3457327) (lf 7674611221371986198536) (lf 3457327) (lf 3457327))) (node (node (lf 720662262378037388) (lf 123158993305616) (lf 8707746009480191049784) (lf 720662262378037388)) (node (lf 860231) (lf 1135026964945403994) (lf 860231) (lf 860231)) (node (lf 7449731119) (lf 91267250511910) (lf 7449731119) (lf 7449731119)) (node (lf 3318163) (lf 8559955859918876213260) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1140924423) (lf 927831143637172248) (lf 7305739396888977145876) (lf 1140924423)) (node (lf 12550758539) (lf 981896879154085912) (lf 945870278742392912) (lf 12550758539)) (node (lf 15034097870) (lf 9150593980134220103758) (lf 15034097870) (lf 15034097870)) (node (lf 16846315739) (lf 1004413780866187334) (lf 16846315739) (lf 16846315739))) (node (node (lf 3422773267) (lf 927841589735833654) (lf 1044942872669356068) (lf 3422773267)) (node (lf 135802102669491) (lf 9150512887853136592924) (lf 135802102669491) (lf 135802102669491)) (node (lf 794719) (lf 122604674252808) (lf 794719) (lf 794719)) (node (lf 3285391) (lf 129757338304620) (lf 3285391) (lf 3285391))) (node (node (lf 101715094462601) (lf 85764994203664) (lf 891806192492920874) (lf 101715094462601)) (node (lf 1135011022429913244) (lf 123152819290158) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16577781927) (lf 103360468844580) (lf 16577781927) (lf 16577781927)) (node (lf 3473723) (lf 7305739390291907379208) (lf 3473723) (lf 3473723))) (node (node (lf 1826977) (lf 1135030259721961488) (lf 936849885348102200) (lf 1826977)) (node (lf 12175256455500754599946) (lf 1135007169977516086) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7852679251) (lf 1062972119015325738) (lf 7852679251) (lf 7852679251)) (node (lf 3260781) (lf 7231871351402665394188) (lf 3260781) (lf 3260781))))) (node (node (node (node (lf 1335429) (lf 3375485) (lf 7674692288364302270476) (lf 1335429)) (node (lf 6510092321) (lf 83567179055128) (lf 8560199080687033729084) (lf 6510092321)) (node (lf 114912724082829) (lf 1135009369001164858) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121147447) (lf 101161244287032) (lf 8121147447) (lf 8121147447))) (node (node (lf 11476885643) (lf 1008895937198424092) (lf 8707754996888236507156) (lf 11476885643)) (node (lf 1466419) (lf 1134990677303492632) (lf 1466419) (lf 1466419)) (node (lf 1605780) (lf 9298276029010826690656) (lf 1605780) (lf 1605780)) (node (lf 140754468946108) (lf 1044946177043005514) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 99516071190675) (lf 119857706909760) (lf 6936741474914936373286) (lf 99516071190675)) (node (lf 136901614297241) (lf 123157382692910) (lf 136901614297241) (lf 136901614297241)) (node (lf 942183) (lf 936853735249412108) (lf 942183) (lf 942183)) (node (lf 3424537) (lf 7231790284410349322248) (lf 3424537) (lf 3424537))) (node (node (lf 10537361547) (lf 100067638165520) (lf 882803389674061874) (lf 10537361547)) (node (lf 1663171) (lf 13691682880) (lf 1663171) (lf 1663171)) (node (lf 16040943819) (lf 127558314950692) (lf 16040943819) (lf 16040943819)) (node (lf 3342663) (lf 8560172030501967134728) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483200005) (lf 10939662403) (lf 936825694481678348) (lf 2483200005)) (node (lf 1315106069256880132) (lf 1008905282778824728) (lf 7674755369545411149892) (lf 1315106069256880132)) (node (lf 100949364644900102929465358) (lf 123152819290176) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66528440393785) (lf 103361878417468) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10537246853) (lf 10939662382) (lf 936839987327189028) (lf 10537246853)) (node (lf 133602945163411) (lf 98966516006940) (lf 133602945163411) (lf 133602945163411)) (node (lf 712729) (lf 860280996443275272) (lf 712729) (lf 712729)) (node (lf 2056431) (lf 114356994695248) (lf 2056431) (lf 2056431))) (node (node (lf 1237015) (lf 1008923975214694486) (lf 7674737338654227218470) (lf 1237015)) (node (lf 103916399648939) (lf 102262098051118) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876069) (lf 122605478903828) (lf 1876069) (lf 1876069)) (node (lf 3326245) (lf 936823494652755976) (lf 3326245) (lf 3326245))) (node (node (lf 33537050976269) (lf 102258876825616) (lf 7453331383668640809016) (lf 33537050976269)) (node (lf 1035945575865442498) (lf 981897980544761934) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15906726093) (lf 909832139229970470) (lf 15906726093) (lf 15906726093)) (node (lf 3293523) (lf 1044909887320719368) (lf 3293523) (lf 3293523)))) (node (node (node (lf 4765048839) (lf 123156241842192) (lf 1044916484390027284) (lf 4765048839)) (node (lf 15637733513) (lf 9150422813661565763608) (lf 936857581929496646) (lf 15637733513)) (node (lf 7583965263) (lf 1135026966556016730) (lf 7583965263) (lf 7583965263)) (node (lf 140754200363192) (lf 122608700588100) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 18143082815497) (lf 119858848358490) (lf 101162854842404) (lf 18143082815497)) (node (lf 1499191) (lf 112160655540252) (lf 1499191) (lf 1499191)) (node (lf 1126021967331803290) (lf 945830694914506760) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 8658034753) (lf 129757338239068) (lf 8658034753) (lf 8658034753))) (node (node (lf 14429905047) (lf 98966247243792) (lf 828755797709619242) (lf 14429905047)) (node (lf 1423205656064114716) (lf 963883575726948398) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7047274567) (lf 1062930883168428052) (lf 7047274567) (lf 7047274567)) (node (lf 3195187) (lf 6789203534629336137736) (lf 3195187) (lf 3195187))) (node (node (lf 846764701413179532) (lf 963883575726948368) (lf 891813887463702584) (lf 846764701413179532)) (node (lf 7047094341) (lf 136351522422896) (lf 7047094341) (lf 7047094341)) (node (lf 62129856946281) (lf 882810541734133802) (lf 62129856946281) (lf 62129856946281)) (node (lf 3490145) (lf 846753699786424332) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10268778631) (lf 981891931351760920) (lf 8560117993903508357140) (lf 10268778631)) (node (lf 1053944578863022218) (lf 1135019266484961304) (lf 8707908152260916215888) (lf 1053944578863022218)) (node (lf 12470404365078690807826) (lf 9298276019115222040654) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16846119099) (lf 108864469696582) (lf 16846119099) (lf 16846119099))) (node (node (lf 10403094675) (lf 100066497790006) (lf 936857579513495588) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 9150548916650155622428) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843423) (lf 122604942032908) (lf 1843423) (lf 1843423)) (node (lf 3350935) (lf 6567671468958578475016) (lf 3350935) (lf 3350935))) (node (node (lf 101715631349897) (lf 112160655245328) (lf 8560226092389193351210) (lf 101715631349897)) (node (lf 516151) (lf 138546787516462) (lf 516151) (lf 516151)) (node (lf 7584161895) (lf 122608700391460) (lf 7584161895) (lf 7584161895)) (node (lf 3244349) (lf 828737104401334280) (lf 3244349) (lf 3244349))) (node (node (lf 1826971) (lf 702645107840745496) (lf 8707908139066776682552) (lf 1826971)) (node (lf 120410416455883) (lf 9150566945342316298294) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577880275) (lf 846774592856358962) (lf 16577880275) (lf 16577880275)) (node (lf 3375473) (lf 7231925394598193938444) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 155653) (lf 3178869) (lf 7231952416195958210572) (lf 155653)) (node (lf 8191210140627507527822) (lf 918820096091324440) (lf 882808887232200764) (lf 8191210140627507527822)) (node (lf 129206375243915) (lf 112162668806202) (lf 129206375243915) (lf 129206375243915)) (node (lf 1126035163082014898) (lf 1044957721042681906) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 1812045835) (lf 1134996726496591896) (lf 7674692292762348781588) (lf 1812045835)) (node (lf 1548429) (lf 8265105198911463276568) (lf 129750157590620) (lf 1548429)) (node (lf 16309215443) (lf 9150593984532266614870) (lf 16309215443) (lf 16309215443)) (node (lf 68727732019261) (lf 1044957722384859206) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14161436819) (lf 927843788759089210) (lf 936859778536783908) (lf 14161436819)) (node (lf 35737953558553) (lf 9298167905236374257692) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510321745) (lf 860285394758287372) (lf 6510321745) (lf 6510321745)) (node (lf 3260685) (lf 7453115184498247565320) (lf 3260685) (lf 3260685))) (node (node (lf 828750302635278472) (lf 1134992876326060048) (lf 1062942978333311018) (lf 828750302635278472)) (node (lf 11806208975238779568160) (lf 927841590876684342) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16712016101) (lf 111057050353700) (lf 16712016101) (lf 16712016101)) (node (lf 3440961) (lf 7305757404690416893960) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335435) (lf 3383707) (lf 7674728317161321299980) (lf 1335435)) (node (lf 1335331) (lf 1008889885857529880) (lf 8707800054874742849596) (lf 1335331)) (node (lf 114912724033677) (lf 13691125824) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986667575) (lf 105015709433912) (lf 7986667575) (lf 7986667575))) (node (node (lf 15944059559947) (lf 102265520603182) (lf 936830094138802196) (lf 15944059559947)) (node (lf 11289920815357227327522) (lf 85766202310684) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 118211661586583) (lf 127558314950719) (lf 118211661586583) (lf 118211661586583)) (node (lf 1056879) (lf 111058459811914) (lf 1056879) (lf 1056879))) (node (node (lf 86321931657349) (lf 113263389204558) (lf 7231952430489609371686) (lf 86321931657349)) (node (lf 1116994424628740248) (lf 112162400288814) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1990885) (lf 122604942491660) (lf 1990885) (lf 1990885)) (node (lf 3359007) (lf 8559955857719852957704) (lf 3359007) (lf 3359007))) (node (node (lf 12550627467) (lf 117659824472080) (lf 891810590539431986) (lf 12550627467)) (node (lf 13758931077) (lf 12080513088) (lf 13758931077) (lf 13758931077)) (node (lf 1941613) (lf 7785406500) (lf 1941613) (lf 1941613)) (node (lf 3260747) (lf 8560181037701221892104) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13221568645) (lf 89620666875920) (lf 1044912086343974924) (lf 13221568645)) (node (lf 56628540137479) (lf 819738699360550936) (lf 8707800059272789360708) (lf 56628540137479)) (node (lf 131405666967751) (lf 1135043453861691456) (lf 131405666967751) (lf 131405666967751)) (node (lf 66528306077753) (lf 909834889686761540) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1140973575) (lf 100067639058486) (lf 936846584397053988) (lf 1140973575)) (node (lf 8929061900174174208146) (lf 1008905283047260188) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 991257) (lf 882810539452432392) (lf 991257) (lf 991257)) (node (lf 2023615) (lf 1044950569250971730) (lf 2023615) (lf 2023615))) (node (node (lf 3691175955) (lf 1117012565295038554) (lf 936839989743452198) (lf 3691175955)) (node (lf 9224227824150620029098) (lf 123151745286190) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852630117) (lf 891817739512496148) (lf 7852630117) (lf 7852630117)) (node (lf 3162411) (lf 74774575611912) (lf 3162411) (lf 3162411))) (node (node (lf 85837127663781805736280084) (lf 123151745286160) (lf 846777892800528440) (lf 85837127663781805736280084)) (node (lf 5436399685) (lf 1008923976355545174) (lf 5436399685) (lf 5436399685)) (node (lf 1135037413930598604) (lf 105014501277734) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3473755) (lf 1062924286635638792) (lf 3473755) (lf 3473755)))) (node (node (node (lf 11208351879) (lf 98966986489880) (lf 6936741465019331723284) (lf 11208351879)) (node (lf 127555698213000) (lf 981868287690801176) (lf 1062958371496099910) (lf 127555698213000)) (node (lf 7584096337) (lf 138552156323952) (lf 7584096337) (lf 7584096337)) (node (lf 8255332411) (lf 1062957271447494724) (lf 8255332411) (lf 8255332411))) (node (node (lf 10035389081661512712200) (lf 136351522422851) (lf 945859281344233508) (lf 10035389081661512712200)) (node (lf 65424767508503) (lf 963882480913006620) (lf 65424767508503) (lf 65424767508503)) (node (lf 68725987057693) (lf 1044940126038065160) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249050849) (lf 1062977062656868447) (lf 17249050849) (lf 17249050849))) (node (node (lf 1677893641) (lf 927825091356721168) (lf 7674728333653995716650) (lf 1677893641)) (node (lf 12685107357) (lf 1008923970718318638) (lf 12685107357) (lf 12685107357)) (node (lf 16040927463) (lf 93464864047140) (lf 16040927463) (lf 16040927463)) (node (lf 3506487) (lf 7748434226463977652232) (lf 3506487) (lf 3506487))) (node (node (lf 778267) (lf 1008923970718318608) (lf 8560199078488010473528) (lf 778267)) (node (lf 860241) (lf 9150422830154240180278) (lf 860241) (lf 860241)) (node (lf 13577312605488510992464) (lf 936842187357421610) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3228003) (lf 945832893064970252) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 155659) (lf 3342709) (lf 7748461250260765179916) (lf 155659)) (node (lf 4362346525) (lf 8264843990133075312664) (lf 7674737350748855124028) (lf 4362346525)) (node (lf 8634058124478226456770) (lf 1116994970222854202) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13724936103172250681444) (lf 882810542673657912) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5033517067) (lf 837759151358033948) (lf 7305793440084505690132) (lf 5033517067)) (node (lf 129754989936780) (lf 8265123213309972791320) (lf 129754989936780) (lf 129754989936780)) (node (lf 16309182611) (lf 1008926170815397978) (lf 16309182611) (lf 16309182611)) (node (lf 68727329366077) (lf 108859436556358) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10182728842672787832836) (lf 102265521045562) (lf 1044949469739221028) (lf 10182728842672787832836)) (node (lf 1405189058262908952) (lf 100067638165550) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 123709957996704) (lf 846753702135431180) (lf 123709957996704) (lf 123709957996704)) (node (lf 3457297) (lf 8559919828922833928200) (lf 3457297) (lf 3457297))) (node (node (lf 1946378251) (lf 13690585104) (lf 8560118010396182773810) (lf 1946378251)) (node (lf 11806492703664705568800) (lf 1135007173736103990) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315742763) (lf 115461539381284) (lf 7315742763) (lf 7315742763)) (node (lf 3547567) (lf 846751502910849032) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 3539327) (lf 7674737324360576057356) (lf 872488965)) (node (lf 417827) (lf 819754098428919832) (lf 8707908141265799938108) (lf 417827)) (node (lf 936861435992506508) (lf 1117005965339246656) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16712130743) (lf 1004410481660166204) (lf 16712130743) (lf 16712130743))) (node (node (lf 1206973497100812292) (lf 13691543598) (lf 8707908119275567382548) (lf 1206973497100812292)) (node (lf 102816619602099) (lf 981870486713909276) (lf 102816619602099) (lf 102816619602099)) (node (lf 1108007568553951382) (lf 860268901815189512) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 115457138689183988937637950) (lf 1044949475577888848) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10268876933) (lf 136353133387896) (lf 7231970444888118886438) (lf 10268876933)) (node (lf 33539064422427) (lf 1135007169977434158) (lf 33539064422427) (lf 33539064422427)) (node (lf 1990887) (lf 1062954524816015372) (lf 1990887) (lf 1990887)) (node (lf 3490079) (lf 765686706262540296) (lf 3490079) (lf 3490079))) (node (node (lf 1286173) (lf 136351522422800) (lf 936846586813218866) (lf 1286173)) (node (lf 56630687948871) (lf 117661435854934) (lf 56630687948871) (lf 56630687948871)) (node (lf 13429788193594314408036) (lf 860288695038050342) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3408207) (lf 909801899304763400) (lf 3408207) (lf 3408207)))) (node (node (node (lf 882786900221427845) (lf 100066497314832) (lf 1044912087149379596) (lf 882786900221427845)) (node (lf 15503646887) (lf 8264961083723387158552) (lf 8707908145663846449220) (lf 15503646887)) (node (lf 8781650092566125297862) (lf 1008923977966157910) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136905775456441) (lf 936856481008582724) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5301723147) (lf 12080930880) (lf 891813885987192868) (lf 5301723147)) (node (lf 103915996995733) (lf 819740898383806492) (lf 103915996995733) (lf 103915996995733)) (node (lf 67626206978123) (lf 891787499385962504) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105473) (lf 1062972121699680338) (lf 2105473) (lf 2105473))) (node (node (lf 10268893319) (lf 1117015863829921888) (lf 801734199945347114) (lf 10268893319)) (node (lf 1548349) (lf 113263388508206) (lf 1548349) (lf 1548349)) (node (lf 7852564517) (lf 945860935041040404) (lf 7852564517) (lf 7852564517)) (node (lf 3309867) (lf 7231889363602151653384) (lf 3309867) (lf 3309867))) (node (node (lf 88521223348365) (lf 113263388508176) (lf 7748515317645549535288) (lf 88521223348365)) (node (lf 663623) (lf 1008926175378800730) (lf 663623) (lf 663623)) (node (lf 7584211023) (lf 1044957720237375526) (lf 7584211023) (lf 7584211023)) (node (lf 3277149) (lf 7231790286609372577804) (lf 3277149) (lf 3277149)))) (node (node (node (lf 13356032135) (lf 83567380529176) (lf 8560090972305744085012) (lf 13356032135)) (node (lf 10994520702000933650442) (lf 1134990677303099416) (lf 1062960570519355466) (lf 10994520702000933650442)) (node (lf 123709085573325) (lf 963883577471844430) (lf 123709085573325) (lf 123709085573325)) (node (lf 16980599019) (lf 122608700784708) (lf 16980599019) (lf 16980599019))) (node (node (lf 3422724115) (lf 837769597188259894) (lf 103361878130724) (lf 3422724115)) (node (lf 65424633159703) (lf 1117004868243882012) (lf 65424633159703) (lf 65424633159703)) (node (lf 1567320846287716380) (lf 1062924286098661384) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 3219847) (lf 127558315049064) (lf 3219847) (lf 3219847))) (node (node (lf 84626873552489231146975240) (lf 83570400100368) (lf 7674737340853250474026) (lf 84626873552489231146975240)) (node (lf 16980091061) (lf 1008926169741606958) (lf 16980091061) (lf 16980091061)) (node (lf 16040911047) (lf 105015708942372) (lf 16040911047) (lf 16040911047)) (node (lf 3277113) (lf 801715508247674888) (lf 3277113) (lf 3277113))) (node (node (lf 1319063) (lf 1135026961187029008) (lf 936849883737489464) (lf 1319063)) (node (lf 12101532530699875680264) (lf 1008906378532094006) (lf 12101532530699875680264) (lf 12101532530699875680264)) (node (lf 1990771) (lf 122606955757610) (lf 1990771) (lf 1990771)) (node (lf 3211625) (lf 76973598867468) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1106053) (lf 3539321) (lf 828739305035202572) (lf 1106053)) (node (lf 6509830169) (lf 98966247424024) (lf 891816088097570876) (lf 6509830169)) (node (lf 8634058124478159274122) (lf 1135019268766662714) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1675407239156768868) (lf 1004417078461595704) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 13624254603) (lf 112160655564828) (lf 8560172037099036901396) (lf 13624254603)) (node (lf 11142328850567594852390) (lf 9150593950447406153752) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1720516) (lf 9298276025712291807322) (lf 1720516) (lf 1720516)) (node (lf 114852675792889672121417788) (lf 945866978798223434) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1243008891726479364) (lf 13691805760) (lf 1062977062656868388) (lf 1243008891726479364)) (node (lf 136901614297269) (lf 113261777895470) (lf 136901614297269) (lf 136901614297269)) (node (lf 876645) (lf 891789698409218060) (lf 876645) (lf 876645)) (node (lf 3277077) (lf 6567707497755597504520) (lf 3277077) (lf 3277077))) (node (node (lf 3959644171) (lf 7516569616) (lf 8560136024794692288562) (lf 3959644171)) (node (lf 680003) (lf 102266661896250) (lf 680003) (lf 680003)) (node (lf 16040960235) (lf 14966030372) (lf 16040960235) (lf 16040960235)) (node (lf 3293509) (lf 7305793433487435923464) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1409392645) (lf 10939293760) (lf 891789699818504204) (lf 1409392645)) (node (lf 160531180961796) (lf 927840489486008344) (lf 891820484533469252) (lf 160531180961796)) (node (lf 1062963875027648652) (lf 1117010363385823296) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16577781943) (lf 1004417078730031164) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537246859) (lf 119857706909742) (lf 828753594659684388) (lf 10537246859)) (node (lf 133603213615283) (lf 1134992876326207516) (lf 133603213615283) (lf 133603213615283)) (node (lf 8120967255) (lf 122604673597448) (lf 8120967255) (lf 8120967255)) (node (lf 2105567) (lf 1062963868517261392) (lf 2105567) (lf 2105567))) (node (node (lf 12147990677) (lf 1008919579315667022) (lf 882796792604295206) (lf 12147990677)) (node (lf 67623924883483) (lf 963872580610506798) (lf 67623924883483) (lf 67623924883483)) (node (lf 1990851) (lf 122604942688268) (lf 1990851) (lf 1990851)) (node (lf 3227941) (lf 882780298319003656) (lf 3227941) (lf 3227941))) (node (node (lf 51129505521685) (lf 1008906378532012048) (lf 1044932977870307378) (lf 51129505521685)) (node (lf 118211393151111) (lf 136353133527160) (lf 118211393151111) (lf 118211393151111)) (node (lf 1639378441600868452) (lf 882810541465698342) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3162451) (lf 8707800026287440527368) (lf 3162451) (lf 3162451)))) (node (node (node (lf 4764852231) (lf 113260637044752) (lf 882786895388770324) (lf 4764852231)) (node (lf 1368201) (lf 837753097870065688) (lf 936857580318883910) (lf 1368201)) (node (lf 8781650092016033906830) (lf 1008926176989413466) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140754200477880) (lf 1004418178778546244) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 13892706443) (lf 113261778591822) (lf 101161244229668) (lf 13892706443)) (node (lf 101167217918100) (lf 8264979100320919928860) (lf 101167217918100) (lf 101167217918100)) (node (lf 1126021967331868874) (lf 1004413776705437704) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 8658067521) (lf 127558314950748) (lf 8658067521) (lf 8658067521))) (node (node (lf 14429642899) (lf 1135043456478969976) (lf 828755796099006506) (lf 14429642899)) (node (lf 68723839311901) (lf 13691125806) (lf 68723839311901) (lf 68723839311901)) (node (lf 15906676933) (lf 1044916484390510612) (lf 15906676933) (lf 15906676933)) (node (lf 3506479) (lf 765686709618032648) (lf 3506479) (lf 3506479))) (node (node (lf 846764701413228692) (lf 13691125776) (lf 882806689819557944) (lf 846764701413228692)) (node (lf 581641) (lf 123157382824032) (lf 581641) (lf 581641)) (node (lf 16040943823) (lf 122606687518758) (lf 16040943823) (lf 16040943823)) (node (lf 3375457) (lf 666609718449569804) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13745036271621) (lf 963859940656201752) (lf 7453313349478921994260) (lf 13745036271621)) (node (lf 15772115115) (lf 1008918476918358040) (lf 1044949469739319376) (lf 15772115115)) (node (lf 15034097868) (lf 9298167932724164952142) (lf 15034097868) (lf 15034097868)) (node (lf 16846315707) (lf 936857586962661446) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570256915) (lf 963870386754863158) (lf 1062957271447273508) (lf 5570256915)) (node (lf 100617327796375) (lf 8043744272225569259548) (lf 100617327796375) (lf 100617327796375)) (node (lf 778331) (lf 860268902083624972) (lf 778331) (lf 778331)) (node (lf 3293443) (lf 5460866824533992112136) (lf 3293443) (lf 3293443))) (node (node (lf 88520954912905) (lf 98966515712016) (lf 7674755355251759988778) (lf 88520954912905)) (node (lf 1564735) (lf 1117015860944044078) (lf 1564735) (lf 1564735)) (node (lf 15503777959) (lf 122608163455012) (lf 15503777959) (lf 15503777959)) (node (lf 3506491) (lf 7453313342881852227592) (lf 3506491) (lf 3506491))) (node (node (lf 1269911) (lf 136347495825424) (lf 1044936275599786040) (lf 1269911)) (node (lf 12175328513094792527882) (lf 1117004869988712502) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7852679219) (lf 93466273767466) (lf 7852679219) (lf 7852679219)) (node (lf 3309933) (lf 7674593209172499939340) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1138823) (lf 3391869) (lf 846753701934104588) (lf 1138823)) (node (lf 10805813401) (lf 112160386957336) (lf 909830486607085628) (lf 10805813401)) (node (lf 130305886871749) (lf 9298276008120105762874) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986896983) (lf 105015709237304) (lf 7986896983) (lf 7986896983))) (node (node (lf 13624369291) (lf 89620667564060) (lf 891794097865015316) (lf 13624369291)) (node (lf 32439284424723) (lf 9298275989428408090648) (lf 32439284424723) (lf 32439284424723)) (node (lf 1761367) (lf 1135043453861691504) (lf 1761367) (lf 1761367)) (node (lf 1153060609606910140) (lf 1044946171204460618) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10268876947) (lf 123156241842240) (lf 7231889380094826070054) (lf 10268876947)) (node (lf 12416622745) (lf 12080513070) (lf 12416622745) (lf 12416622745)) (node (lf 942187) (lf 936825694683004940) (lf 942187) (lf 942187)) (node (lf 3391773) (lf 7305577260705321746440) (lf 3391773) (lf 3391773))) (node (node (lf 12550643867) (lf 102266661453840) (lf 8560172053591711318066) (lf 12550643867)) (node (lf 1728707) (lf 113261777895488) (lf 1728707) (lf 1728707)) (node (lf 16846250187) (lf 129755190755364) (lf 16846250187) (lf 16846250187)) (node (lf 3408201) (lf 8707745983091911983112) (lf 3408201) (lf 3408201)))) (node (node (node (lf 4630683653) (lf 138549404860483) (lf 8560226075896518934540) (lf 4630683653)) (node (lf 1315106069256880132) (lf 98966247964696) (lf 8560199085085080240196) (lf 1315106069256880132)) (node (lf 100949364644900102929432590) (lf 1117015860944044096) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 66528440295481) (lf 122608163913788) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 112710479093893) (lf 7516741678) (lf 846770192460890148) (lf 112710479093893)) (node (lf 133603213598867) (lf 112162266906652) (lf 133603213598867) (lf 133603213598867)) (node (lf 8120885273) (lf 860285394489851912) (lf 8120885273) (lf 8120885273)) (node (lf 2056415) (lf 122609506091088) (lf 2056415) (lf 2056415))) (node (node (lf 1677910035) (lf 117658683834454) (lf 7748569350945473429542) (lf 1677910035)) (node (lf 103916399648923) (lf 1116994970222805038) (lf 103916399648923) (lf 103916399648923)) (node (lf 7315726437) (lf 860278798225293332) (lf 7315726437) (lf 7315726437)) (node (lf 3162407) (lf 945830694041714696) (lf 3162407) (lf 3162407))) (node (node (lf 51129237020685) (lf 102262098051088) (lf 7674692312553558081592) (lf 51129237020685)) (node (lf 963883583311200390) (lf 113261778174030) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 139104127590605) (lf 1004413778718703654) (lf 139104127590605) (lf 139104127590605)) (node (lf 3342675) (lf 1062924286098636808) (lf 3342675) (lf 3342675)))) (node (node (node (lf 9597689991) (lf 10939662352) (lf 1062930883167944724) (lf 9597689991)) (node (lf 1515657) (lf 9297996766251510611992) (lf 1044943972181180486) (lf 1515657)) (node (lf 5436465169) (lf 123158993436768) (lf 5436465169) (lf 5436465169)) (node (lf 2056315) (lf 1044942878508122180) (lf 2056315) (lf 2056315))) (node (node (lf 44531361882121) (lf 123157383241824) (lf 882808885621522468) (lf 44531361882121)) (node (lf 31339772796967) (lf 963856087936139292) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956382669815962) (lf 1004418174752014344) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8657969249) (lf 12818743388) (lf 8657969249) (lf 8657969249))) (node (node (lf 1253401) (lf 819738698689216528) (lf 7674692304856976687146) (lf 1253401)) (node (lf 1423205656265465884) (lf 1008919572671741998) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 7047274535) (lf 105013293514772) (lf 7047274535) (lf 7047274535)) (node (lf 3227955) (lf 6936777487219280986120) (lf 3227955) (lf 3227955))) (node (node (lf 270363) (lf 1008919572671741968) (lf 8560181064089500958776) (lf 270363)) (node (lf 5436383241) (lf 138550545711216) (lf 5436383241) (lf 5436383241)) (node (lf 70926084186217) (lf 882798991828877354) (lf 70926084186217) (lf 70926084186217)) (node (lf 3514795) (lf 882782497342259212) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10268778629) (lf 1008895936929988632) (lf 8707691946493453205524) (lf 10268778629)) (node (lf 1548459) (lf 7896134288639582126104) (lf 1044949470544724048) (lf 1548459)) (node (lf 12470512451469747699730) (lf 8265123247394833252438) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 9298289549712696230074) (lf 108858027245638) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12013707411) (lf 1116992774085738550) (lf 108857825738788) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 981870488190664732) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827035) (lf 860278797688422412) (lf 1827035) (lf 1827035)) (node (lf 3211529) (lf 6789032397843495747592) (lf 3211529) (lf 3211529))) (node (node (lf 6789122479188201341064) (lf 981870486713761808) (lf 936842188766707754) (lf 6789122479188201341064)) (node (lf 516143) (lf 1135043453861691438) (lf 516143) (lf 516143)) (node (lf 7584161893) (lf 108864469516324) (lf 7584161893) (lf 7584161893)) (node (lf 3277117) (lf 8560117987306438590472) (lf 3277117) (lf 3277117))) (node (node (lf 1237135) (lf 810733705034432536) (lf 1044936276405190712) (lf 1237135)) (node (lf 129206509478091) (lf 1008906379606097974) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577880243) (lf 882810542271004722) (lf 16577880243) (lf 16577880243)) (node (lf 3457393) (lf 7674647252368028483596) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 286725) (lf 3228021) (lf 7305739392490930634764) (lf 286725)) (node (lf 1318945) (lf 7600761203478323494936) (lf 8560172059089269456956) (lf 1318945)) (node (lf 129207314800843) (lf 981886979388473402) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727597867123) (lf 1062972119552196658) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 2885787659) (lf 89620667023388) (lf 846758099980615700) (lf 2885787659)) (node (lf 1941693) (lf 963853890657894424) (lf 1062977063193772136) (lf 1941693)) (node (lf 14430134419) (lf 9298167937122211463254) (lf 14430134419) (lf 14430134419)) (node (lf 70926889558125) (lf 1062958376529264710) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1220629) (lf 963872585778118714) (lf 1044946171204288548) (lf 1220629)) (node (lf 66524816023607) (lf 1116978477548830748) (lf 66524816023607) (lf 66524816023607)) (node (lf 106390194929471084095471648) (lf 1004400582834143244) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3293453) (lf 7674476113383164837896) (lf 3293453) (lf 3293453))) (node (node (lf 828750302635262088) (lf 12079972368) (lf 6936804531906789441586) (lf 828750302635262088)) (node (lf 11806492703664705601592) (lf 1008906384169500726) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 136355080093924) (lf 114362027737124) (lf 136355080093924) (lf 136355080093924)) (node (lf 3473729) (lf 7453331357280361742344) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1335443) (lf 3408255) (lf 882782498953134092) (lf 1335443)) (node (lf 303139) (lf 83570400280600) (lf 936852084371357756) (lf 303139)) (node (lf 130306155323533) (lf 136353133035584) (lf 130306155323533) (lf 130306155323533)) (node (lf 16712130803) (lf 122607895478328) (lf 16712130803) (lf 16712130803))) (node (node (lf 15944059559941) (lf 4295344163) (lf 1044916484390486036) (lf 15944059559941)) (node (lf 11289920813158002606098) (lf 112160655392796) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 135804116066455) (lf 860264503768612872) (lf 135804116066455) (lf 135804116066455)) (node (lf 1007727) (lf 114362027835472) (lf 1007727) (lf 1007727))) (node (node (lf 99516339658901) (lf 117661435715670) (lf 7674674288259443916838) (lf 99516339658901)) (node (lf 1531963) (lf 927841584031383598) (lf 1531963) (lf 1531963)) (node (lf 1876163) (lf 1044940126306500620) (lf 1876163) (lf 1876163)) (node (lf 3408159) (lf 8707529810309797806088) (lf 3408159) (lf 3408159))) (node (node (lf 14698111115) (lf 119858847760400) (lf 909824989048946738) (lf 14698111115)) (node (lf 15369543813) (lf 136351522422848) (lf 15369543813) (lf 15369543813)) (node (lf 68727060930667) (lf 14966226980) (lf 68727060930667) (lf 68727060930667)) (node (lf 3293515) (lf 8707754990291166740488) (lf 3293515) (lf 3293515)))) (node (node (node (lf 10000375941) (lf 10939121680) (lf 1062926485121892364) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 918834389742698520) (lf 936856482417868868) (lf 10847144907794593103878)) (node (lf 114912858267791) (lf 113263388786766) (lf 114912858267791) (lf 114912858267791)) (node (lf 8121131065) (lf 909834883244310596) (lf 8121131065) (lf 8121131065))) (node (node (lf 3154255887) (lf 100067638272054) (lf 97864319909924) (lf 3154255887)) (node (lf 8929061901273685835922) (lf 98966516400156) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1549304248956272664) (lf 882780300131205128) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 1958111) (lf 1044957723190165586) (lf 1958111) (lf 1958111))) (node (node (lf 3691175943) (lf 1117012567442522202) (lf 1062940779310055462) (lf 3691175943)) (node (lf 9224227824150620029082) (lf 7516717102) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315693637) (lf 1004411578487455764) (lf 7315693637) (lf 7315693637)) (node (lf 3195179) (lf 7674593206973476683784) (lf 3195179) (lf 3195179))) (node (node (lf 85837127663781805736280076) (lf 7516717072) (lf 7305793459875714990136) (lf 85837127663781805736280076)) (node (lf 581701) (lf 117659824685142) (lf 581701) (lf 581701)) (node (lf 1957999) (lf 91265841201190) (lf 1957999) (lf 1957999)) (node (lf 3490139) (lf 666609713080860684) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13355835527) (lf 837759151089598488) (lf 7231889370199221420052) (lf 13355835527)) (node (lf 1400875) (lf 1008889885857677336) (lf 936859780952752202) (lf 1400875)) (node (lf 6510223377) (lf 1135043459230433400) (lf 6510223377) (lf 6510223377)) (node (lf 8255266875) (lf 1062972120760156228) (lf 8255266875) (lf 8255266875))) (node (node (lf 1204243) (lf 138550545711139) (lf 103360267517988) (lf 1204243)) (node (lf 30239992635415) (lf 981896879422521372) (lf 30239992635415) (lf 30239992635415)) (node (lf 1567320846489067610) (lf 1044909887320743944) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 17249018081) (lf 1062977070374420584) (lf 17249018081) (lf 17249018081))) (node (node (lf 3825410069) (lf 963853888912556048) (lf 882798991627550762) (lf 3825410069)) (node (lf 16980091067) (lf 117655261069358) (lf 16980091067) (lf 16980091067)) (node (lf 16577798375) (lf 122606955348004) (lf 16577798375) (lf 16577798375)) (node (lf 3522871) (lf 801715506637062152) (lf 3522871) (lf 3522871))) (node (node (lf 188431) (lf 117655261069328) (lf 8707773031077955321912) (lf 188431)) (node (lf 663561) (lf 112162400370742) (lf 663561) (lf 663561)) (node (lf 13577380161132323242064) (lf 1004417077522071594) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3260771) (lf 76971988254732) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 286739) (lf 3252619) (lf 828739303424589836) (lf 286739)) (node (lf 6509830173) (lf 702645112269930520) (lf 891816086486958140) (lf 6509830173)) (node (lf 8043708269824413548682) (lf 1008918479200059450) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1675407239156768882) (lf 1004410481391730744) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 9597722763) (lf 89620667170844) (lf 7453367392674450538516) (lf 9597722763)) (node (lf 25841409253391) (lf 9150566928849641881624) (lf 25841409253391) (lf 25841409253391)) (node (lf 133605361377491) (lf 9150593986731289870426) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727329235005) (lf 122608835002438) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10182728842672787832836) (lf 1116994973108994106) (lf 1062963868517138468) (lf 10182728842672787832836)) (node (lf 1405189058732695576) (lf 102266661453870) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 140752589668512) (lf 882810539720867852) (lf 140752589668512) (lf 140752589668512)) (node (lf 3490065) (lf 8707493781512778776584) (lf 3490065) (lf 3490065))) (node (node (lf 3959660571) (lf 113254932529168) (lf 8707691962986127622194) (lf 3959660571)) (node (lf 565315) (lf 102266661503034) (lf 565315) (lf 565315)) (node (lf 7449960491) (lf 122609640030244) (lf 7449960491) (lf 7449960491)) (node (lf 3178821) (lf 8560136001704948105224) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409359877) (lf 10939293712) (lf 891789698207891468) (lf 1409359877)) (node (lf 1368227) (lf 837768496938434584) (lf 1044938475428446268) (lf 1368227)) (node (lf 8707800064226900869260) (lf 981902372551442496) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577880279) (lf 909830485197799484) (lf 16577880279) (lf 16577880279))) (node (node (lf 1206980094371930122) (lf 113260637044782) (lf 1044916485195890708) (lf 1206980094371930122)) (node (lf 100617462112403) (lf 1008892084880785436) (lf 100617462112403) (lf 100617462112403)) (node (lf 1108007568553853078) (lf 1004384089891045384) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2105595) (lf 1044949469739343952) (lf 2105595) (lf 2105595))) (node (node (lf 12147957909) (lf 136353133035587) (lf 7453331373773036159014) (lf 12147957909)) (node (lf 67624059232299) (lf 102258876825646) (lf 67624059232299) (lf 67624059232299)) (node (lf 1892515) (lf 1062926485121916940) (lf 1892515) (lf 1892515)) (node (lf 3522847) (lf 801715503818375176) (lf 3522847) (lf 3522847))) (node (node (lf 15944730714125) (lf 138550545711120) (lf 1044932977064902706) (lf 15944730714125)) (node (lf 47834057990151) (lf 119860459110490) (lf 47834057990151) (lf 47834057990151)) (node (lf 1639371844329750628) (lf 1004403883113906214) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3457359) (lf 7748569334452799012872) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1105927) (lf 102265520603152) (lf 1062926485658894348) (lf 1105927)) (node (lf 15503515783) (lf 819738702581776408) (lf 1044942873474957380) (lf 15503515783)) (node (lf 8191291231262545068174) (lf 117661435297878) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 141303956185273) (lf 1004417079266902084) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3154239495) (lf 12080144448) (lf 909828284765110308) (lf 3154239495)) (node (lf 103916265447573) (lf 918834390011133980) (lf 103916265447573) (lf 103916265447573)) (node (lf 51133398212635) (lf 1004411577682149384) (lf 51133398212635) (lf 51133398212635)) (node (lf 8658067577) (lf 122609640308818) (lf 8658067577) (lf 8658067577))) (node (node (lf 12282175639) (lf 1135030262339436640) (lf 6936804527508742930474) (lf 12282175639)) (node (lf 35738222026781) (lf 117661435084846) (lf 35738222026781) (lf 35738222026781)) (node (lf 6778560549) (lf 105013293318164) (lf 6778560549) (lf 6778560549)) (node (lf 3326251) (lf 7305676339897124077576) (lf 3326251) (lf 3326251))) (node (node (lf 103914386137229) (lf 117661435084816) (lf 882806688208945208) (lf 103914386137229)) (node (lf 7047094343) (lf 119858847940698) (lf 7047094343) (lf 7047094343)) (node (lf 7584210991) (lf 1062954526560845862) (lf 7584210991) (lf 7584210991)) (node (lf 3293533) (lf 7305577262904345001996) (lf 3293533) (lf 3293533)))) (node (node (node (lf 7305658333200028598407) (lf 112160386867224) (lf 6936804515414115024916) (lf 7305658333200028598407)) (node (lf 10994736874783047434250) (lf 927853683625541656) (lf 945870277131780176) (lf 10994736874783047434250)) (node (lf 14027440332) (lf 9298122896727891165262) (lf 14027440332) (lf 14027440332)) (node (lf 16980599003) (lf 909835989198389318) (lf 16980599003) (lf 16980599003))) (node (node (lf 5570207763) (lf 100066497396790) (lf 891820483057057828) (lf 5570207763)) (node (lf 93696104730989123407855638) (lf 1135019266753396764) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1567320846489067548) (lf 105012488208392) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 3227907) (lf 129755190820972) (lf 3227907) (lf 3227907))) (node (node (lf 84122774184073) (lf 1116976278524854288) (lf 891806190882308138) (lf 84122774184073)) (node (lf 139100905971869) (lf 1117012562409111598) (lf 139100905971869) (lf 139100905971869)) (node (lf 16040911015) (lf 122607894986788) (lf 16040911015) (lf 16040911015)) (node (lf 3359035) (lf 6936804508817045258248) (lf 3359035) (lf 3359035))) (node (node (lf 1319055) (lf 123152819290128) (lf 8560226100085774745656) (lf 1319055)) (node (lf 1663051) (lf 100063074844726) (lf 1663051) (lf 1663051)) (node (lf 7986913395) (lf 1044940128319766570) (lf 7986913395) (lf 7986913395)) (node (lf 3178861) (lf 6789149493632830849036) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 7231970430594467725324) (lf 1138821)) (node (lf 4362346513) (lf 819738698689396760) (lf 7674755365147364638780) (lf 4362346513)) (node (lf 114912724082885) (lf 8265069188806141919290) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023543) (lf 945860937456959544) (lf 2023543) (lf 2023543))) (node (node (lf 11476787339) (lf 927831143905607708) (lf 882786898610257940) (lf 11476787339)) (node (lf 11142328850567594852366) (lf 9298167903037351002136) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1720468) (lf 1117015860944175200) (lf 1720468) (lf 1720468)) (node (lf 140754468946156) (lf 111057050501194) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 1243008891927830532) (lf 113260637044800) (lf 127551134302244) (lf 1243008891927830532)) (node (lf 12416639129) (lf 117659824472110) (lf 12416639129) (lf 12416639129)) (node (lf 942181) (lf 1004411577950584844) (lf 942181) (lf 942181)) (node (lf 3293461) (lf 6789068426640514777096) (lf 3293461) (lf 3293461))) (node (node (lf 6107389979) (lf 136347495284752) (lf 8707709977384637136946) (lf 6107389979)) (node (lf 1614019) (lf 1116994974249844794) (lf 1614019) (lf 1614019)) (node (lf 16846266603) (lf 127556167467044) (lf 16846266603) (lf 16846266603)) (node (lf 3342661) (lf 7674728314962298044424) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483134469) (lf 13691543619) (lf 7674755338759085572108) (lf 2483134469)) (node (lf 160535408844834) (lf 963869286505037848) (lf 8560181070686570725444) (lf 160535408844834)) (node (lf 1695823) (lf 1008926169741606976) (lf 1695823) (lf 1695823)) (node (lf 16577650871) (lf 105015977672764) (lf 16577650871) (lf 16577650871))) (node (node (lf 112710479093899) (lf 123156241842222) (lf 846767993437601828) (lf 112710479093899)) (node (lf 102816619585683) (lf 819754098697355292) (lf 102816619585683) (lf 102816619585683)) (node (lf 6510272537) (lf 860278797419986952) (lf 6510272537) (lf 6510272537)) (node (lf 2105535) (lf 1062972121565462608) (lf 2105535) (lf 2105535))) (node (node (lf 12147925125) (lf 113260637323342) (lf 8560172046994641551398) (lf 12147925125)) (node (lf 94905178124558541550665754) (lf 981886979388424238) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990819) (lf 105013292859412) (lf 1990819) (lf 1990819)) (node (lf 3260709) (lf 891787497707962376) (lf 3260709) (lf 3260709))) (node (node (lf 33537319477261) (lf 100063074762768) (lf 1062947376379822130) (lf 33537319477261)) (node (lf 127007486173319) (lf 138552156782716) (lf 127007486173319) (lf 127007486173319)) (node (lf 139104127639757) (lf 1004410480183771174) (lf 139104127639757) (lf 139104127639757)) (node (lf 3227987) (lf 936823497069035528) (lf 3227987) (lf 3227987)))) (node (node (node (lf 2617434119) (lf 117658683621392) (lf 891794094777729044) (lf 2617434119)) (node (lf 1908903) (lf 918836588765986840) (lf 8560226107782356140102) (lf 1908903)) (node (lf 1712209) (lf 119860458553434) (lf 1712209) (lf 1712209)) (node (lf 136905708339384) (lf 107764958068804) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 13892706439) (lf 113261777895491) (lf 1044936275599491108) (lf 13892706439)) (node (lf 103366241173652) (lf 837755300114546716) (lf 103366241173652) (lf 103366241173652)) (node (lf 999919527894007962) (lf 936853734980976648) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 8658034801) (lf 129755190755420) (lf 8658034801) (lf 8658034801))) (node (node (lf 12282159239) (lf 702645106632753168) (lf 8560118005998136262698) (lf 12282159239)) (node (lf 1423172670715281436) (lf 136353133035566) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 129757943210180) (lf 1044957719029415956) (lf 129757943210180) (lf 129757943210180)) (node (lf 3522863) (lf 8560054936911655288840) (lf 3522863) (lf 3522863))) (node (node (lf 846764701413228684) (lf 136353133035536) (lf 7453376419664914595896) (lf 846764701413228684)) (node (lf 7047012361) (lf 1117015864970772576) (lf 7047012361) (lf 7047012361)) (node (lf 16040911055) (lf 860288695306485802) (lf 16040911055) (lf 16040911055)) (node (lf 3408225) (lf 801717702841630732) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1677860873) (lf 963877532842246168) (lf 7674674278363839266836) (lf 1677860873)) (node (lf 15771984011) (lf 112160387498008) (lf 1062963868517236816) (lf 15771984011)) (node (lf 1728595) (lf 1117005965339525198) (lf 1728595) (lf 1728595)) (node (lf 16846250203) (lf 945864779774967878) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570453523) (lf 981884785264377910) (lf 107759924707364) (lf 5570453523)) (node (lf 135801968418983) (lf 8265105201110486532124) (lf 135801968418983) (lf 135801968418983)) (node (lf 778327) (lf 105012755988492) (lf 778327) (lf 778327)) (node (lf 3318163) (lf 630578717038575624) (lf 3318163) (lf 3318163))) (node (node (lf 101715631349909) (lf 837755296490422288) (lf 8560199070791429079082) (lf 101715631349909)) (node (lf 532543) (lf 1135030259721961518) (lf 532543) (lf 532543)) (node (lf 9076870068535266164902) (lf 107764957872164) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522875) (lf 7674674271766769500168) (lf 3522875) (lf 3522875))) (node (node (lf 1269903) (lf 138546787516432) (lf 1062950674377703480) (lf 1269903)) (node (lf 12175328519691862294538) (lf 1135019268498227254) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7986896947) (lf 122606955954218) (lf 7986896947) (lf 7986896947)) (node (lf 3342701) (lf 6789167508031340363788) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 8560136003903971360780) (lf 1204359)) (node (lf 15100813469) (lf 927825091356901400) (lf 7748569363040101335100) (lf 15100813469)) (node (lf 112713566560397) (lf 117661435084864) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986896951) (lf 1044940129259290680) (lf 7986896951) (lf 7986896951))) (node (node (lf 13624500363) (lf 1134996726765027356) (lf 909808496374530068) (lf 13624500363)) (node (lf 63225878470707) (lf 98966515859484) (lf 63225878470707) (lf 63225878470707)) (node (lf 5839151175) (lf 107764958093380) (lf 5839151175) (lf 5839151175)) (node (lf 139105000063164) (lf 1044957722653294666) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 99516339626131) (lf 10939662400) (lf 6936777503711955402790) (lf 99516339626131)) (node (lf 16711622837) (lf 136351522422830) (lf 16711622837) (lf 16711622837)) (node (lf 106994141370981130044981282) (lf 945860934504169484) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473693) (lf 7453151213295266594824) (lf 3473693) (lf 3473693))) (node (node (lf 14698127515) (lf 12080119824) (lf 8707746006181656166450) (lf 14698127515)) (node (lf 1613893) (lf 117659824472128) (lf 1613893) (lf 1613893)) (node (lf 16846250155) (lf 129749620613156) (lf 16846250155) (lf 16846250155)) (node (lf 3539273) (lf 882780301540491272) (lf 3539273) (lf 3539273)))) (node (node (node (lf 4630814725) (lf 83565232717840) (lf 8707800028486463782924) (lf 4630814725)) (node (lf 1368103) (lf 1116991673835913240) (lf 7748569367438147846212) (lf 1368103)) (node (lf 114912858300615) (lf 1135030259721961536) (lf 114912858300615) (lf 114912858300615)) (node (lf 70926621122665) (lf 891820491177246788) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 13758472325) (lf 136347495284771) (lf 936842186350477348) (lf 13758472325)) (node (lf 6863008549520194945170) (lf 927840489754443804) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 991329) (lf 860288693024784392) (lf 991329) (lf 991329)) (node (lf 2056383) (lf 115461539463250) (lf 2056383) (lf 2056383))) (node (node (lf 1677910023) (lf 1117010366271782998) (lf 936839988132839462) (lf 1677910023)) (node (lf 102816351084699) (lf 1135009369000722478) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852597349) (lf 860280997248581652) (lf 7852597349) (lf 7852597349)) (node (lf 3211559) (lf 74772964999176) (lf 3211559) (lf 3211559))) (node (node (lf 51131384569877) (lf 1135009369000722448) (lf 846777891189915704) (lf 51131384569877)) (node (lf 1035941177349128326) (lf 1117005969366122574) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16980484325) (lf 936853736994242598) (lf 16980484325) (lf 16980484325)) (node (lf 3293529) (lf 74774576070664) (lf 3293529) (lf 3293529)))) (node (node (node (lf 10134560903) (lf 136350381572112) (lf 81371645378580) (lf 10134560903)) (node (lf 1908921) (lf 112160387104792) (lf 1062958370959097926) (lf 1908921)) (node (lf 62128917192783) (lf 1117015866581385312) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389615731) (lf 1044942872669577284) (lf 8389615731) (lf 8389615731))) (node (node (lf 10035389073414974177288) (lf 12080930928) (lf 891816085010481188) (lf 10035389073414974177288)) (node (lf 31339772796951) (lf 1008892084880932892) (lf 31339772796951) (lf 31339772796951)) (node (lf 68725987057755) (lf 105012488011784) (lf 68725987057755) (lf 68725987057755)) (node (lf 8657969217) (lf 7785406556) (lf 8657969217) (lf 8657969217))) (node (node (lf 1677910037) (lf 837753097467133968) (lf 846770194608521258) (lf 1677910037)) (node (lf 12685107381) (lf 113257214492718) (lf 12685107381) (lf 12685107381)) (node (lf 7986798663) (lf 105014500835364) (lf 7986798663) (lf 7986798663)) (node (lf 3277107) (lf 7231925392399170682888) (lf 3277107) (lf 3277107))) (node (node (lf 270351) (lf 113257214492688) (lf 8707755016679445807160) (lf 270351)) (node (lf 860229) (lf 1135043457619820664) (lf 860229) (lf 860229)) (node (lf 62129722695761) (lf 1004410480452206634) (lf 62129722695761) (lf 62129722695761)) (node (lf 3539297) (lf 891789696731217932) (lf 3539297) (lf 3539297)))) (node (node (node (lf 83572078723204) (lf 1008913529116033048) (lf 7231970434992514236436) (lf 83572078723204)) (node (lf 1400973) (lf 9150512885654113337368) (lf 1062963869054238800) (lf 1400973)) (node (lf 12470512453668770955282) (lf 981902374027870294) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2072701) (lf 122608834805830) (lf 2072701) (lf 2072701))) (node (node (lf 14161191059) (lf 1135007172595253302) (lf 1044943972181000228) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 9150566931048665137180) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827031) (lf 1004393985764278284) (lf 1827031) (lf 1827031)) (node (lf 3293449) (lf 6936606350433440595976) (lf 3293449) (lf 3293449))) (node (node (lf 720660063086346376) (lf 1008892084880637968) (lf 1044928579018391594) (lf 720660063086346376)) (node (lf 1564859) (lf 837769598329110582) (lf 1564859) (lf 1564859)) (node (lf 8121098345) (lf 108858027065380) (lf 8121098345) (lf 8121098345)) (node (lf 3350935) (lf 8707691939896383438856) (lf 3350935) (lf 3350935))) (node (node (lf 1564823) (lf 6715317487938654404632) (lf 1062950674914705464) (lf 1564823)) (node (lf 113813212455051) (lf 9150593966940080570422) (lf 113813212455051) (lf 113813212455051)) (node (lf 16846315731) (lf 1004410480989077554) (lf 16846315731) (lf 16846315731)) (node (lf 3482023) (lf 8560090967907697573900) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 548869) (lf 3277173) (lf 7453313345080875483148) (lf 548869)) (node (lf 2214830105) (lf 7895909108658213191704) (lf 882808888842813500) (lf 2214830105)) (node (lf 129206509461643) (lf 1008908577555349562) (lf 129206509461643) (lf 129206509461643)) (node (lf 68727597867109) (lf 860290895269298232) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5033271307) (lf 98966986522652) (lf 8560136008302017871892) (lf 5033271307)) (node (lf 1941645) (lf 9150548914451132366872) (lf 1941645) (lf 1941645)) (node (lf 16309248211) (lf 1117010363386036310) (lf 16309248211) (lf 16309248211)) (node (lf 70926889558077) (lf 1062958370959122502) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 15944596496403) (lf 981886984287633466) (lf 945870276460675108) (lf 15944596496403)) (node (lf 66524279136281) (lf 1134992876326748188) (lf 66524279136281) (lf 66524279136281)) (node (lf 141302345375905) (lf 860288693293219852) (lf 141302345375905) (lf 141302345375905)) (node (lf 3326221) (lf 7748263089678137262088) (lf 3326221) (lf 3326221))) (node (node (lf 1269787) (lf 102258474074128) (lf 7231952437086679138354) (lf 1269787)) (node (lf 96718788228421268288241696) (lf 100067638640694) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925227) (lf 114355585286180) (lf 1925227) (lf 1925227)) (node (lf 3506497) (lf 7674692286165279014920) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7158066364012550996100) (lf 3473791) (lf 8560172032700990390284) (lf 7158066364012550996100)) (node (lf 319523) (lf 1116976278525034520) (lf 1044938474623041596) (lf 319523)) (node (lf 130305886822541) (lf 138552156323904) (lf 130305886822541) (lf 130305886822541)) (node (lf 16712130791) (lf 882810542942093372) (lf 16712130791) (lf 16712130791))) (node (node (lf 9887580933094851559428) (lf 10939269166) (lf 1062930883168403476) (lf 9887580933094851559428)) (node (lf 11289920815357025861650) (lf 927827290380156956) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1108007568553951430) (lf 630578720997998600) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 974959) (lf 114355585384528) (lf 974959) (lf 974959))) (node (node (lf 10537345173) (lf 123158993854560) (lf 828753597075750950) (lf 10537345173)) (node (lf 33539064487979) (lf 1008906378532012078) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876131) (lf 1044912086343999500) (lf 1876131) (lf 1876131)) (node (lf 3440927) (lf 666607519426314248) (lf 3440927) (lf 3440927))) (node (node (lf 14698373275) (lf 123157382692880) (lf 7748569357542543196210) (lf 14698373275)) (node (lf 1026932878448541828) (lf 138550545711168) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 68727060930661) (lf 860280998456541222) (lf 68727060930661) (lf 68727060930661)) (node (lf 3342667) (lf 891787500795248648) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221601413) (lf 4496670736) (lf 76973599326220) (lf 13221601413)) (node (lf 10847144912192639614982) (lf 7600878297068635340824) (lf 1044942872669552708) (lf 10847144912192639614982)) (node (lf 131405532717255) (lf 1135020369486250062) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121032761) (lf 1004413780731969604) (lf 8121032761) (lf 8121032761))) (node (node (lf 5301739535) (lf 102266662314042) (lf 846777889042399268) (lf 5301739535)) (node (lf 103916265447603) (lf 1116991674104348700) (lf 103916265447603) (lf 103916265447603)) (node (lf 1794139) (lf 1004410478170505224) (lf 1794139) (lf 1794139)) (node (lf 1958079) (lf 1062964973599031378) (lf 1958079) (lf 1958079))) (node (node (lf 5838921751) (lf 1135026963804553306) (lf 6936777505910978658346) (lf 5838921751)) (node (lf 9224227824150619963546) (lf 136347495432238) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315693605) (lf 909808494965243924) (lf 7315693605) (lf 7315693605)) (node (lf 3244331) (lf 6789167505832317108232) (lf 3244331) (lf 3244331))) (node (node (lf 86322065875085) (lf 136347495432208) (lf 7453367412465659838520) (lf 86322065875085)) (node (lf 7047012421) (lf 1117010367412633686) (lf 7047012421) (lf 7047012421)) (node (lf 7584211051) (lf 122606687322150) (lf 7584211051) (lf 7584211051)) (node (lf 3178845) (lf 6789068428839538032652) (lf 3178845) (lf 3178845)))) (node (node (node (lf 11208417415) (lf 83567178965016) (lf 7231925398996240449556) (lf 11208417415)) (node (lf 32438747488267) (lf 83570400428056) (lf 8707908148962381332554) (lf 32438747488267)) (node (lf 7583965201) (lf 8043744299713359953998) (lf 7583965201) (lf 7583965201)) (node (lf 8255135803) (lf 107764958265412) (lf 8255135803) (lf 8255135803))) (node (node (lf 1543675923) (lf 138550546030716) (lf 1044938474622779428) (lf 1543675923)) (node (lf 65424633258023) (lf 1008918477186793500) (lf 65424633258023) (lf 65424633258023)) (node (lf 1567305453124927516) (lf 1044957718224109576) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 141304157634784) (lf 127556167565416) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 3825475609) (lf 981868287690473488) (lf 8560172049193664806954) (lf 3825475609)) (node (lf 139100906021021) (lf 1117010363385823278) (lf 139100906021021) (lf 139100906021021)) (node (lf 15638257863) (lf 105015306240036) (lf 15638257863) (lf 15638257863)) (node (lf 3178809) (lf 8560090965708674318344) (lf 3178809) (lf 3178809))) (node (node (lf 86441664369572614215221262) (lf 1117010363385823248) (lf 909828287583830072) (lf 86441664369572614215221262)) (node (lf 7047094281) (lf 927841584031465526) (lf 7047094281) (lf 7047094281)) (node (lf 13577380161132323209296) (lf 1004418177033715754) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3309923) (lf 1044912086343516172) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 548883) (lf 3424633) (lf 8560117989505461846028) (lf 548883)) (node (lf 2214797329) (lf 9150287705672744402968) (lf 8560181066288524214332) (lf 2214797329)) (node (lf 8634004080183119200394) (lf 112162669199418) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1675405039932162148) (lf 1004411580903374904) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 10403029131) (lf 112160655302684) (lf 7674728321559367811092) (lf 10403029131)) (node (lf 61026049810471) (lf 9298140881439586730008) (lf 61026049810471) (lf 61026049810471)) (node (lf 8929206034056095482002) (lf 9298167939321234718810) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68726792364093) (lf 936859785985917002) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1243008891927830546) (lf 1135009371618508858) (lf 114356994572324) (lf 1243008891927830546)) (node (lf 12416639157) (lf 12080119854) (lf 12416639157) (lf 12416639157)) (node (lf 1153045214564843680) (lf 882782499154460684) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3522833) (lf 630578722407284744) (lf 3522833) (lf 3522833))) (node (node (lf 6107144219) (lf 117653515911184) (lf 7305757427780161077298) (lf 6107144219)) (node (lf 581699) (lf 112162669756474) (lf 581699) (lf 581699)) (node (lf 8255266859) (lf 12818546724) (lf 8255266859) (lf 8255266859)) (node (lf 3227973) (lf 8707709954294892953608) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483101701) (lf 89620667195420) (lf 8560181039900245147660) (lf 2483101701)) (node (lf 1400995) (lf 98966247571480) (lf 1062952873937961020) (lf 1400995)) (node (lf 1062963875027697804) (lf 1008923970718318656) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16577880247) (lf 936853738470637628) (lf 16577880247) (lf 16577880247))) (node (node (lf 1206980094170578948) (lf 113254932701230) (lf 1062930883705405460) (lf 1206980094170578948)) (node (lf 133602945179827) (lf 85769423536156) (lf 133602945179827) (lf 133602945179827)) (node (lf 9076798001593970114710) (lf 105012487553032) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105591) (lf 1044957723055947856) (lf 2105591) (lf 2105591))) (node (node (lf 99516339626117) (lf 138552156643452) (lf 846767995585265702) (lf 99516339626117)) (node (lf 32439015923739) (lf 112162668757038) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990891) (lf 105012756643852) (lf 1990891) (lf 1990891)) (node (lf 3178789) (lf 828737101985251336) (lf 3178789) (lf 3178789))) (node (node (lf 33537051025421) (lf 100059853537296) (lf 97864320254002) (lf 33537051025421)) (node (lf 98531217821735768159698950) (lf 123158993993824) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1639378441600868458) (lf 860290894061338662) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3490127) (lf 936823495458422792) (lf 3490127) (lf 3490127)))) (node (node (node (lf 2617319431) (lf 10939269136) (lf 828743699055018004) (lf 2617319431)) (node (lf 1035927981061849222) (lf 9150404799263056248856) (lf 1062957271984472132) (lf 1035927981061849222)) (node (lf 8781650092566125297806) (lf 1117010369023246422) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140754200477928) (lf 945863686705791044) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 5301723143) (lf 13691682979) (lf 936849882931986468) (lf 5301723143)) (node (lf 846777897163571348) (lf 9150404801462079504412) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 104576584825608357357961242) (lf 909832137216704520) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658067569) (lf 127556167467100) (lf 8658067569) (lf 8658067569))) (node (node (lf 14429659287) (lf 136350381572208) (lf 7231952432688632627242) (lf 14429659287)) (node (lf 68723839311931) (lf 119860458373166) (lf 68723839311931) (lf 68723839311931)) (node (lf 15906709733) (lf 81370236551188) (lf 15906709733) (lf 15906709733)) (node (lf 3359023) (lf 7453250292487068925960) (lf 3359023) (lf 3359023))) (node (node (lf 6936696433977169445004) (lf 119860458373136) (lf 8560172056890246201400) (lf 6936696433977169445004)) (node (lf 5436399625) (lf 1117012566435889242) (lf 5436399625) (lf 5436399625)) (node (lf 7449927727) (lf 105014501474342) (lf 7449927727) (lf 7449927727)) (node (lf 3342685) (lf 7674512144379207122956) (lf 3342685) (lf 3342685)))) (node (node (node (lf 1122313) (lf 112160387129368) (lf 7231952420594004721684) (lf 1122313)) (node (lf 10994736881380117200906) (lf 963882480644571160) (lf 8560235120479169036368) (lf 10994736881380117200906)) (node (lf 123159329751244) (lf 1008919573745631310) (lf 123159329751244) (lf 123159329751244)) (node (lf 16980598971) (lf 909835982755938374) (lf 16980598971) (lf 16980598971))) (node (node (lf 3422740499) (lf 112162401181750) (lf 936856480001851428) (lf 3422740499)) (node (lf 93696104730989123407757334) (lf 7896134290838605381660) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1826911) (lf 74774576095240) (lf 1826911) (lf 1826911)) (node (lf 3260675) (lf 129750157590623) (lf 3260675) (lf 3260675))) (node (node (lf 101715094462613) (lf 1134990677302771728) (lf 8560181056392919564330) (lf 101715094462613)) (node (lf 16980091037) (lf 1135026961187029038) (lf 16980091037) (lf 16980091037)) (node (lf 16577781959) (lf 105015977410596) (lf 16577781959) (lf 16577781959)) (node (lf 3391803) (lf 7231952413996934955016) (lf 3391803) (lf 3391803))) (node (node (lf 1564833) (lf 1117015860944044048) (lf 8707800052675719594040) (lf 1564833)) (node (lf 12175328519692063694914) (lf 1116992771199598646) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8255348851) (lf 1044957720505810986) (lf 8255348851) (lf 8255348851)) (node (lf 3244397) (lf 6936723446222775697420) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 7305757406889440149516) (lf 1204357)) (node (lf 6509830161) (lf 837753097467314200) (lf 909830484996472892) (lf 6509830161)) (node (lf 130306155323595) (lf 9298167921729048674362) (lf 130306155323595) (lf 130306155323595)) (node (lf 8121147479) (lf 1004418177973239864) (lf 8121147479) (lf 8121147479))) (node (node (lf 13624270987) (lf 981874339434151964) (lf 7674737328758622568468) (lf 13624270987)) (node (lf 11142328850567594819598) (lf 1116976278525575192) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14094467220) (lf 1135030259722092640) (lf 14094467220) (lf 14094467220)) (node (lf 1153060609606910140) (lf 122609103241290) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 86321931657363) (lf 117658683621440) (lf 129750157590564) (lf 86321931657363)) (node (lf 16711622839) (lf 119858847760430) (lf 16711622839) (lf 16711622839)) (node (lf 876647) (lf 909804096918732812) (lf 876647) (lf 876647)) (node (lf 3326229) (lf 6936642379230459625480) (lf 3326229) (lf 3326229))) (node (node (lf 10537361555) (lf 138546786975760) (lf 7674728338052042227762) (lf 10537361555)) (node (lf 1630403) (lf 1135009372759359546) (lf 1630403) (lf 1630403)) (node (lf 15906726091) (lf 127550328922148) (lf 15906726091) (lf 15906726091)) (node (lf 3293511) (lf 882780299929878536) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630618117) (lf 113260637044803) (lf 7748569336651822268428) (lf 4630618117)) (node (lf 1315106069256880132) (lf 981883685014552600) (lf 891820486144081988) (lf 1315106069256880132)) (node (lf 44535523139655) (lf 1117012562409111616) (lf 44535523139655) (lf 44535523139655)) (node (lf 2039929) (lf 122608163717180) (lf 2039929) (lf 2039929))) (node (node (lf 13758472331) (lf 7516569635) (lf 891803990382395428) (lf 13758472331)) (node (lf 133603213631667) (lf 837768497206870044) (lf 133603213631667) (lf 133603213631667)) (node (lf 991319) (lf 1004393985495842824) (lf 991319) (lf 991319)) (node (lf 2056439) (lf 114362028032080) (lf 2056439) (lf 2056439))) (node (node (lf 6641530511650192507012) (lf 1135020366734786638) (lf 8707745999584586399782) (lf 6641530511650192507012)) (node (lf 94905178124558541550600218) (lf 1008908577555300398) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8929278100447367282850) (lf 81370236092436) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309861) (lf 909801896485879816) (lf 3309861) (lf 3309861))) (node (node (lf 51129505521677) (lf 1116992771199516688) (lf 7231970454783723536440) (lf 51129505521677)) (node (lf 127008023044231) (lf 963883582035247182) (lf 127008023044231) (lf 127008023044231)) (node (lf 16980484331) (lf 1004411579695415334) (lf 16980484331) (lf 16980484331)) (node (lf 3277139) (lf 945830696323792904) (lf 3277139) (lf 3277139)))) (node (node (node (lf 4764917767) (lf 119857706909712) (lf 936830091722522644) (lf 4764917767)) (node (lf 12416508041) (lf 837753101091291160) (lf 8707800060372300988486) (lf 12416508041)) (node (lf 6510223439) (lf 1117012568046501978) (lf 6510223439) (lf 6510223439)) (node (lf 1153058410315186360) (lf 107758515617860) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 9346855575561) (lf 117659825102934) (lf 1062950674377408548) (lf 9346855575561)) (node (lf 103366442524820) (lf 9150422815860589019164) (lf 103366442524820) (lf 103366442524820)) (node (lf 1126021967331868826) (lf 945860934235734024) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8658034785) (lf 129749620613212) (lf 8658034785) (lf 8658034785))) (node (node (lf 14429642887) (lf 83565970915344) (lf 8707691958588081111082) (lf 14429642887)) (node (lf 1423205656265465914) (lf 138552156323886) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1892455) (lf 1062954525352886292) (lf 1892455) (lf 1892455)) (node (lf 3162419) (lf 8707628889501600137224) (lf 3162419) (lf 3162419))) (node (node (lf 846763051944411276) (lf 138552156323856) (lf 7674737348549831868472) (lf 846763051944411276)) (node (lf 663621) (lf 1135030263480287328) (lf 663621) (lf 663621)) (node (lf 131407344877774) (lf 846770194809847850) (lf 131407344877774) (lf 131407344877774)) (node (lf 3473761) (lf 828739301008506892) (lf 3473761) (lf 3473761)))) (node (node (node (lf 9739988966106397196292) (lf 981874339165716504) (lf 828743701471100948) (lf 9739988966106397196292)) (node (lf 129205167022219) (lf 1117004867975446552) (lf 114356994670672) (lf 129205167022219)) (node (lf 12470512453668972421186) (lf 1135020364117442638) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16846250171) (lf 1004418178912763974) (lf 16846250171) (lf 16846250171))) (node (node (lf 10134659219) (lf 1008906383028650038) (lf 909835981346619428) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 963856089681149980) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778319) (lf 76972189581324) (lf 778319) (lf 778319)) (node (lf 3326211) (lf 6272523563778688778248) (lf 3326211) (lf 3326211))) (node (node (lf 101715094446217) (lf 85766202163216) (lf 8707773023381373927466) (lf 101715094446217)) (node (lf 516155) (lf 136347495825454) (lf 516155) (lf 516155)) (node (lf 1908841) (lf 107758515421220) (lf 1908841) (lf 1908841)) (node (lf 3178813) (lf 7748461248061741924360) (lf 3178813) (lf 3178813))) (node (node (lf 1564827) (lf 1135043453861691408) (lf 101162855137336) (lf 1564827)) (node (lf 99740291233317385788735498) (lf 9150512902146787754038) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7718199347) (lf 1004403883919212594) (lf 7718199347) (lf 7718199347)) (node (lf 3285391) (lf 6936777489418304241676) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335431) (lf 3539325) (lf 7305793435686459179020) (lf 1335431)) (node (lf 15100813465) (lf 963853888912736280) (lf 936852082760745020) (lf 15100813465)) (node (lf 130305886871693) (lf 119860458373184) (lf 130305886871693) (lf 130305886871693)) (node (lf 7986798679) (lf 1044957721445335096) (lf 7986798679) (lf 7986798679))) (node (node (lf 7453250302387237781643) (lf 12080930862) (lf 936830092528189460) (lf 7453250302387237781643)) (node (lf 63225878437907) (lf 819740897712652316) (lf 63225878437907) (lf 63225878437907)) (node (lf 5839151127) (lf 114362027860048) (lf 5839151127) (lf 5839151127)) (node (lf 140754468831420) (lf 1062960569982378058) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 10537312403) (lf 136350381572160) (lf 7674647266661679644710) (lf 10537312403)) (node (lf 136901614280857) (lf 138550545711150) (lf 136901614280857) (lf 136901614280857)) (node (lf 1892581) (lf 105012756447244) (lf 1892581) (lf 1892581)) (node (lf 3490077) (lf 7674512142180183867400) (lf 3490077) (lf 3490077))) (node (node (lf 12550627475) (lf 13691682832) (lf 882803391284674610) (lf 12550627475)) (node (lf 1459221259480481796) (lf 119858847760448) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15772246187) (lf 129757338239012) (lf 15772246187) (lf 15772246187)) (node (lf 3162443) (lf 7674737322161552801800) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9463472261) (lf 89620398407696) (lf 936825696092291084) (lf 9463472261)) (node (lf 30239724199943) (lf 1135006072345427992) (lf 936856480807256132) (lf 30239724199943)) (node (lf 131405666967755) (lf 136347495825472) (lf 131405666967755) (lf 131405666967755)) (node (lf 70926621122617) (lf 891820484734795844) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 13758603405) (lf 136350381572142) (lf 846774590507466788) (lf 13758603405)) (node (lf 8929061901273753084066) (lf 963869286773473308) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 794649) (lf 1004403881100640264) (lf 794649) (lf 794649)) (node (lf 2023663) (lf 115455097012306) (lf 2023663) (lf 2023663))) (node (node (lf 3691192343) (lf 1008926174237950042) (lf 8560226090190170095654) (lf 3691192343)) (node (lf 138001260109979) (lf 13690732590) (lf 138001260109979) (lf 138001260109979)) (node (lf 7047258181) (lf 882810540257738772) (lf 7047258181) (lf 7047258181)) (node (lf 3227943) (lf 1044909887320260616) (lf 3227943) (lf 3227943))) (node (node (lf 51131384569869) (lf 13690732560) (lf 8560136028093227171896) (lf 51131384569869)) (node (lf 1035945575395639430) (lf 1135020367875637326) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676941) (lf 945860936248999974) (lf 15906676941) (lf 15906676941)) (node (lf 3359067) (lf 8707908112678497615880) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11208302727) (lf 138549404860432) (lf 7231871355800711905300) (lf 11208302727)) (node (lf 1908873) (lf 927825091357048856) (lf 8707908146763358076998) (lf 1908873)) (node (lf 53331750412305) (lf 1135030265090900064) (lf 53331750412305) (lf 53331750412305)) (node (lf 8389615707) (lf 1044957722250641476) (lf 8389615707) (lf 8389615707))) (node (node (lf 10035389081661512728588) (lf 12080513091) (lf 909830483788398628) (lf 10035389081661512728588)) (node (lf 31339772698647) (lf 85769423683612) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332555816989) (lf 74773166784520) (lf 53332555816989) (lf 53332555816989)) (node (lf 8657838145) (lf 14966227036) (lf 8657838145) (lf 8657838145))) (node (node (lf 31337759301641) (lf 83567178874896) (lf 8560136020396645777450) (lf 31337759301641)) (node (lf 103916399665309) (lf 1117005965339246638) (lf 103916399665309) (lf 103916399665309)) (node (lf 7986798631) (lf 122606686879780) (lf 7986798631) (lf 7986798631)) (node (lf 3326259) (lf 7453286321284087955464) (lf 3326259) (lf 3326259))) (node (node (lf 221207) (lf 1117005965339246608) (lf 7674755362948341383224) (lf 221207)) (node (lf 565257) (lf 837769590544482358) (lf 565257) (lf 565257)) (node (lf 111225898279995991999184976) (lf 891817740988891178) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3162467) (lf 909804095509135372) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1138699) (lf 89620399128600) (lf 7305757411287486660628) (lf 1138699)) (node (lf 1941675) (lf 9298086838244058185752) (lf 1062977062656868444) (lf 1941675)) (node (lf 102158438020456222074355730) (lf 9150566962934502342742) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727732084845) (lf 1044943978019749958) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12013723795) (lf 102265520652346) (lf 1062958370958917668) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 1008892085954936860) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827023) (lf 860280996711710732) (lf 1827023) (lf 1827023)) (node (lf 3178765) (lf 7231754255613330292744) (lf 3178765) (lf 3178765))) (node (node (lf 828750302635278484) (lf 85769423388688) (lf 8707908131370195288106) (lf 828750302635278484)) (node (lf 1564855) (lf 100067638247478) (lf 1564855) (lf 1564855)) (node (lf 13282196226605860044900) (lf 122608834625572) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3375425) (lf 828737106011947016) (lf 3375425) (lf 3375425))) (node (node (lf 1826967) (lf 6862891440528599253016) (lf 7305793462074738245692) (lf 1826967)) (node (lf 129207314784459) (lf 1116992771199991862) (lf 129207314784459) (lf 129207314784459)) (node (lf 16846315699) (lf 891817741525762098) (lf 16846315699) (lf 16846315699)) (node (lf 3506545) (lf 801717707270930444) (lf 3506545) (lf 3506545)))))))
set_option maxRecDepth 524288 in
private def p33600 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d3a999c39926654cd63009334a6430e6499052e5871a4b929c6c54725fd4e2e10e9314a60b018498252e384624b8a98bc377262d4c4e1ca9312a5a70e5496952ef8aa24b3a960c37d2581114e27f8452874f0e541d344d389f6134a209c399082510361cc840c88170e64205529b84624a6a226c4ff0899112e27f844a88a313fc22842f986fe0be217ec37f05f90bfe1bf82fe86930df41a4434386fa0d0a1a0c37d0681093e116824e857b08c415e42c184620b02247c39b091d0efe1cb83be895f13f425744ad89fa12b2255c4fd09550bde1bf82f685f70dfc17d42c584620b1215fc231057d0b0e11882c284f308bc13c43bd872e0ef21dcc39707710eee1cb83ba881f0e64207441187321042253c4fd094d12a627e84a889b713ec26d44d789f6135a26ac4fb09a9136627d84d88a1713e4285450989f214221e0c39707814b7627e92dc83b308c40ec52af86fe4bba408c047255d1c664088718a1a312448685389824e05f2392c72503cd1d864088760a5134a2415253878336073a9c2c71510110f06035857307814e0e118866f0cd20b12946c1a325194e06105834d26ff06340e1537d841a1f740e187218f161c829bdc66f06854de61bf814d05ed203e408880ea6eb4dd49bbd377037a06fc77953779e4206e478453759e2e3bf40dd8f8aa6e71abc35b8694a6e3066405981cea6df0e642cf85368a1b13e410f86e30a190d161be8344a6db07a40f9817aa6d7087c28653698b16021428e826d0fd21d363be874ca6cf07c40ff817a8ae34d9410d81f303a515b62b8856d0d910a9611582a4a6cb086c0bd4c11984a2bac1a68c10a6c7162c11493028dfb1f4437e52cb8bce1d3e965874ea6c3031414b46f98abe17d4173851d048e1be43f4434786fa0d1a9afc37d0cde0d1a9aec19b03a94d6e114808504dd2e269ad935d16fe0c245c4535d86060c1c5d2535b947a28ac1828a2ea6b31adc3568656a6af1b3c3485355829e12aa95ec3910b224af49a75353806e0e7a9a8c1e903e605f29a7c229011609ba1cfc545073d1e4e3e88792a69b07a40f98182a69703b401c92df0e8f4b6408847158fa21c5238bc77d0e2d1c2e23482170db613c42e6837b018a0c943e987d710461ff4391874f10421c2c3fd9349052e037c07085e50bce09942ad804f010a00ac2c5853b04de1d2c3a387d1101a1bcc3f1873f0022147412381430c3a079c35581870cb60d1a9a4c5cd06f6031414a53478da60e1a9a2c4f10db611a4282469f817e02cc34f8063004d4d0e2a19341805e4a4299fc08526114c1e2a19306a67b151c2c58229010a4bfc136933ba58e1cba99cd3270dc21b22326c39709fe13f41e0464b8c961934364533782c6044287ac08b04d91d5e40a8756830b06142a58547249d0616879854321e906060c081eb03094cd6081848e85db0de4176531986ea4c6215cc02725420ae417d533381261032998c77f265f208c3a7532d8faa1c6e40e871aa657053c0c153298bce4b2c3d453278cd619a429b532583c2037a991c66d0d354c860498410a63f0dbc34e531d89e2086498c850526371e1c3ecc7db0fb14c6610c838aa62f199c0ca8334a62b13e4286531380920e9a0ecc60102060b020ebc1d703d20762981c51d260616c2988c0eb022508e62a082388df71cc440b86fa8cb300fc06046558cb21abc32a530fa5224c362d7930b8fde1cca984c02b01b602aa983c68b0b614c16292851f07794c0e3f688150fbd4c063448610846b089411a52ff844a00d411d52fd8b1216b237ad2f90f261bd439b92fb807a4a4297cc38d073d4bde2c585aca5eb086c0bf47ef901a1fba979c68b0c214bc639b92908de31bc44038610a5df18d40ac82faa5d3023c974479f8f3e20543c652ed886a11b2975c79f102a1cba11bc0370452153411b52e980360054046807d25cf05cc0b68202a5cb152401d839ea5c717fc33c82c2a5c303b408952df8a9608ea96ec63502b212aa96dc11325b31cd4389c7f70e254b5e05792d58f3e205437f52d3808e0e9a2d9c66d09ad143e27c850e8b5f16cc28985aea5a316242d852cf872a10841d352c18cee0d0a3a0c00500061d0207bc0f901ee080a944c757102a200a34fc1c7039602cc10180f725111a7634e86ad0d3d4a2611680c1004e071c94452b5a53e060a944c1cb2511001e003800125811d062f982a4889f13fc22746f98df21d023cbc7d10f2d1d0e95a8742a59b1aac2f388212597208c3fc52c9902a1e7a963c8150e854b1634485b0a57f162c95f52c3829e080a3f5c76706151ede37887b68dd71bac3f552af8aa24aba3aec6f10eb94b062c483f28eb31e8440687b48e7b1cf440b8758a57f1fb42d852bd87e64aee3d2874aa57316c495bc79f256b20543f652b38d9e179a958c8170e794abe1ca8423074d1e9637a87a4a55b3f6c2a88fe68e77205439d52ab8e7620543b3475b8eb64aa64068746a54f1f5c952c7fd0e154a8e0a98157004d4a860aa8151004d4a7e0a58149004d4a7606280e090331db4411881887130dd41c4529b859203ec160529983d607cc0ea529794ee317425a8c4ea52b07b40fa81d4a5270f8c9025291844a08da947c22d0a560adc127528d8d6a1ab41388346a517018c944c06704054a1e9439289005600bc7e25289a50e3c4401a8ef2a50f00b401980391de9) (ReplayFast.packedGroup 6 0x1caaa0ec06100f916762ce8278a6c319dc1a34bbd8dba4f5410e89ab27922ef41c4935d172b0d3c5ca4bcf8ea64cbc386877f01c24e3c037830102d228f410d8182978f4f2494c936109ba07a410d8bcf147a12d45e3941b8902135c35b84aaa6c34f2426e936103a950663979290a82f1b8c98a531d818a173498e53db86a64f6a9ead3d51765173e1a885cea82b031406f53d5a7aa2b1aa09c4e30da214129eac9ab27aa2e945ec820927921b745de93b5069a0d4c5ca8bdd0b82504633786e30d354f564d58bd5174a08249e488e311c22f649f88bdd27aa0d34a088b94a7e30d4c9f85411963a03143859345037e137c06f8bcf0e12069c997940fa6be09949a453d593562f645ea820927de137c5e7866d27a950363308336a58713f496154078da64fe61c486930247201c3c041178246045c01353c997664fe49e4821d280e11542855407a7f22f649e4834b280e1b8c9ec8ba513561b7410a8bbd2769501e4d59407281708545d2540980ea0382a03d3c927f208745ec8bdd0d9e0d2c5d293b50a162ef63c287fb0f0e1ebc3868bbca7f34f241b793f8a78f06749e353f9a7f22ecaa02c21926354fe65ee8bd917aa4f241a589ab042e2e949f784dd179e067405f93bf097e28f29f9c48126a902ee05d813103a14f265ec89ab27e64f245ea86e327f2500e22a8508a74b01d43c54bbd977a4e929e4cbd9279226ac9fccba5158e0d2c9fc8b1ca7c71b749f154018cda4f4a9ffd32f0e114ff695082fca7f7034421d53d597aa12c49ea8470a7f34edc9fbc7850ff61e1c38686dd0b9a1e2c9fac3e90bcd4fce5ee8ac7174a0dc44d58b1d17b20c94233834b27e22f542e680c5276e1dfc9978297052a1e143fd87870f5e1c3410586d306ea238c47093e327d6179c3c585a50b4e4d6c2ad804f17661d1496392a9177a4ac439787e3048e08d432e861d1b0e1f929f8c20b09c64fba2e7c661031a0ddc27186d1041a13c43e987d50eda1c6c4038337066a070c0e286930d224a74042858b0be603ac2d687ed258e1d5c3ef826d054a18842e787e4a7df11a498d53ad8b964eb25dec46b177a172c9f6c0c708760f542f353eb818a4f9a9f4c04501814f9e1c493b301bd4f962e693e3a76e4e9c2f247218e42207a268c19509a14f860f681fb02f94f7e0a682fca7bb0fe426a5393a7261412992d32503894f6e3698388a7b3087428753d78ace112a9eacbc707f24f4e24084d2a7a3172c21c53cf8ae60efa9e6c18f09c24f2e32f84d0a79311a44d553c787f213629e2c54727874e349e0d30b0b614efe10d812703a14ef61fe809ea7771ffc2f353b987f21a8e0d3867909b117a635f84ac8bc717a435185e2a76f082c9dac6dd07114ece3868786a7631b7c1c453af8b761a5298dc6df07124c6c28253ad818e10e29d5c7fb0bcd4ea633684d8a74f1e2440053a588aa03840638bbd08d62eca9d1c50527431f643ff539fa62203829cec7a90e114e6e32f84cea733044c9cbc00b015d4e560fd8182a7271a4c40387d4a7234d1495380e08e9b1d343965389804e4da608d817ea6c306745e7534b80b6017410153478de61caa99bc1e70fcd4c7606f85e526231c3c400530184364e2296fc0c701c11dd63ba87dca57b040c30082c2a53b1a442a186928e170df4385469f808a1a7a87ac22926d10ae61bf82b88df3089c37c482b805a4cda414c5432601209e2a592f2904b150c962482386ea4c7240ec08b2579206e1bd9360902f0dd49a34815844a4d2a1cfc38d073d20362c890f48ffb00e496f47db8a964a4211cc22504711f4601d93108f8b1b8434c42a184560a82119c22504650e2e1ba838a852b0dec14a426f845209ba136c22904d90fde1c883f68f17085494e450589e21412177c37905dd091e1138246848b089c122429786f60a5a1f9c39107e50a4e1bd829284d708a413542a984560aa2153c22b054d0a8e11582a2870f0dd41c3438586ea0e121c1c375070511ee1c9847a875f0e3c1d74477872611da23fc39308fd11e61c9847889a313cc268443989ee10e2393c78b0e4d1e263c587888eeb1e2c3ba47658f161d923aac78b0ea91c3e3c5870e83cf1f6c0f3471f8fb61c7a3d7c7db0f5d1df63ed87c48e1b1f6c38640118efa004239cc77d0e711c1e3be87068ebf1df43af46f38fa21bca3e6c7d10f991ef63e887bc8e0b1f4438247b98fa21ee23fdc7fd0ff51eb63fe87ac8ea31ff43a84807903a206a3e0c81d0f811dbe40e876e8fcb208c3f246f790461bda3dfc8230f7d1ea641187a88edb208c3b647f78fee201a3e5c7f70f951dee3fb877a8ed71fdc3b547c9901a1f223d0c80d0f411de640687788e0320343804769902e1da23efc8150fbd1ba640a86e88f6720543d946ab904e1aaa410c82b0d551fa641286aa8fcf20a435547e590421aaa28ec7e50a391f8e3f1851c8fc31f8428e47df8fbe1472396c7e90a391cae3f3851c83cf1cac0f347298e52079a393c72d03cd1c8e39381e68def1c8c0f340118dee0042379c6f300211bbe37780108ddb1bb400846e98dd2004211dc2250a8608ea19ac37706690cde1bb8336899f13cc267443b89ee10ea1f8c39107e10fd61c883f487df0e441f7447d872611f29bdc37d26f516ce27d85b2a6d713e49b5535589fa4d529b7c22f26dd4d1610b9344a71f1b7c98c534f8b22)) (q (ReplayFast.packedGroup 6 0x35746d4803519f6109c6e685471b4e36ac95c95191b6635746d4803519f6109c6e68da7083a36e40008dc329d236fc69d4da9aa3236cc6e18da91b9a109c20d8cfb1b72021c6e787370e0a02bc0df8dae9b9f3574948854b1b9d36fe1fa84c9092236fa6d4d5191b6635746d48cfb083a36e46d595218a8e4a4498592d09b57370c3448dce9b53369c6ae8dc3271a1ccc3f788251b9d32d6a8c8db31b86357465a8cfb006a36ac39787370e664b2438287ef1b52108420a8dcd1b72151c6d392d128eb021ca3a80ae9b5354646d994e91a7636a46e4951b8aa24c4a6d4cd5d0a8236ac39a87f71b9e36a4a844dab9aba32d467d803529d234eca8c8db300924e346e692ef0472372265ad4e91a7654646d984231b9e36a46ae88111b9215046d586410c1e202c39c80492a3600bc65a812d0266547e03e951d80360302a8dc2391ab95466a6e8d5caa2f153437a55158e5e1cdc39992c90e0a1fbc1f980ab08c216b2a17d42f0385544e04395118e6e543e38280aeaa1b01841df550b811616441fa5503810e02baa74cdc31aba08946e787fd1b9e36a46ae950300721cdc39a87150fee20a46e694e902255426320860e9b5f0a146d75507a99e08d2a82c7350c171fdc3054b2196420c1c50c54e9837606f46d7828919f536a62f994e91b51540e07680eb1b7e36a4a80c37d06fe53fe0818601058953f62cb85c2a9f7010c1d354f985060b5aa74c37d06fe17ac2f882c5020636fa6d3c58b29d2369aa7bc23329eb538405554f3884e0e9aa78c001000609bc3ad82a697db30fc1838beca9df04449c2860ea9db0d345cb54eb810a02baa74c37d0b0e162413c809d1b71539e19394e58b164d6aa70c7010e6536ae6d5825d29c12ade55c8ab7069e2b22a71c64111c15386a708cb507d23722a70c25b1b55537e08892d9047136aea688dab11c1532e01c94ca9b5736ac3228dcea9bb1534a6dc03d0de9536639b879325f1535e2b383bea9ab28e4a69ca3709ba28faa68c6b50d86194aa67c60f299b1fdc39a54cb8222532638987352521531e2f9860ea98b152c2f994c38c1e530640594bf8e724a42a5ec5cd0bc952ee1bb86610fc952e636e94b7842a4f9aa5ac789104152cea59846508ae2762a59c9e308b631a2a11c5ff284552c63308692a95f00e411954ad843e053ca55d3150d5e12b2a54c5cd08ce179aa53c1ed089d52960f984daa84b0344a1246fb8df64a42a51c1a70cf2135aa50c6e10ca5527e3728652a93b1b949c548e3843e238a9d9d3b30715526e0c694998cc20cd2a4bc36526bd525637185c106ca1a6aa49c63305fd524636884dd0a09523e3729314a793085c22f93c88e5b1ce439645df8bbe1fec355548da542009c15682fa8e3b1fec38e546f88c651baa45c46319215226183813f0c320bbaa43d48723f2191494254878c82191c8fe4c8399062a4c25b8a82990712e42618c82a90b12fc25e8a0ea90712f42588c7f09ba3222a3ec4bf28f952060ac84aea8ff1374508547d897a2a1e2588a86a8f7130494b54798902129aa3bca7909c6280aa3ac4e107e951ce1be819b040531d60cd834693bf277c22d846718e9277e4f9845913bd51c654d84dd151951be22b8c74a77b034c9de546d8b0a098aa35c33728d31dbc3c053b184324ec2268c66709a1519ea3489d4a8cb1154377946728ca51a662e846918c1519e4ea946586de50b2a31c21526921b74997877f07152ef63f28bbca64b0824386871f26494a9e95380dea8c3051c31181e70ec60bb2095c11b0256009a9ead3d501bd517e24084aaa8af515c0d082bca8bb013c123545783b2515c15f545b8cbe1a4aa0fd41f0385516662e84e315d5515e2ff84d6a8ab010403e54538f5a1f5aa28c0bf06c64d72a27c2f70c5e0b0aa26c0fb0579512e0ac84aca7271b449c95443a8861204a24c6b709ad511e1cd839909a951160cd81d2a887120426a84ab08024a8aa20c401034a13629c4d38903060604095929ea71301e403d929f271150fe00e8136a87b051c3119336a87701bc0705439a73a0382a1bc1f5089d1c8639081c4a83f1c7c3b94439887610e42ac941f07e950d624092dca86709bc0278bdd8de61d2a5ecc21d0a152f5633b8273068d2ece020934b004d26ae2b783be91c326ac4708bd8963b0fe4285850903d21ab426c48e188ce238224fc77d031e197c0f3849f099d2b1e0a6817e91c71b8c287413d84e204f2470cac711c202fc5d948e191c22c745d948e197ba2b1c4708bd5043a238c28548e191c22b1aa18c389038a50be38f8786a793031c06f4ac797662b1c5ee8b1d8b822c725d2c6e30a112c769e4869c958f2e945638bd90da60d4c47193c9285e4f9458e542fa43e1a2491246ef8dc64f6209ec2b5004d04ee09e813b054a1d74377540b831a502aa06c1970332009aa05c3512819238e4718bb2a7ab4a943944bbd8ff21792471c9ab28162f6447193d5279202fca168bdd177a2e92a16c5c10d3950ae10d812702fd2f3e0cb811f03a5238e4718bd517b226ac9ea8b1d174a2ecc0628bdd042e4f2405f85c125322f3c9a4942984ca0a2a98dc6af0d6e1a6a5e3c7070fe92e5613c828a91c72f545d993d5017e23865ec89ab163a2e945e382172792238c470934526361c2c5ca54278c5a1b22a12c5d10871508e2fd86c8a843174414a541f8f4a) (q (ReplayFast.packedGroup 6 0x204a0b3c2891aea059c6b5825d1b2a096c1f08cae9b171fdc3f84d678db20e2a5f0cacd17ca0d345f0416782ce15246d041679ace362c75b815b00be0b6c18086b503de0dfc3618da10ca64c54322816717122fbc5fe82d10dbe0d2c6ef837f17de2ca49f589b69d6f34d402f82db06021ad41bf86c31b42194c32288e1025a293a6efc4551b420c0435a81ef06fe1b0c6c7850f0ca619142818bfc9b17359c075803b02ca2e5e08887130f224be2413c51905490a264138da1104e33d4a3a88272a02362c9728cf5051235d46ef9541172e34d26efd4750a5e377c6b0858b2a02362c2f88eb71a6a0b2c6b7868b0c222014984c7ef260d3adea808d8b172f17c475b88090c221a2c1418d6e851354046ba837d06fe0af4a2682bf01ca008469a852f04f236846b08b9705124c246c786891b354c261448d9b0b163adc3f985b0972f36846c58d751a6a35bc9848b9728eb0a1c6cd53098d7a1ad41438696972f00ec1be868b1c7a2e5c5d38809069a549a972c82725ca15246ba52e59b42209e413854d0a96399a75bc79325c93a661b482d69d0b14ac29185849cff00fca8f4e798a9e1612739c04f02c201da736c58b0b620d449a74e3d8be24bca50ac305061228526efc37d2a71370e321860e9b5f005c00e807c9b53005c01080c0904f536c4134cfb883e33ea413c2351a1a209c1438e60904f1cd43fb8d0d2a02393c1418e271cce17c44134d7b8b162092660c08709920fd265ac739046910de98585ac80bf35ec21b854100be370c71e8cc10846107465a92910e661fbc6d483cd1d1e3a9496886891d6d36a671e805f1982109c6d74cb59c7a017c660841d0846109c6e18d7b086e150465a8da91d0a39cc73685dd0b1234462d68cc9a97e1fd2660c437196a094c6608cc9079a0f5466a4cc9886e32d41298cc11b5233241f38e729983330471e8dc31af610dc2a0805f196a36a420a92911bbe1cbc39b87331a2239b473c92c90e0a1fbc73f4ddf996a094c6608dc31af610dc2a092911bbe329439987ef0e6e1c1439792c900be38f420a8dc31af610dc2a08cdd199e39fe968858928e9377e1ea8436998333046d7c437196a36a4742825307aa33a2660ce3d00be108465a825304fe377c6e18d7b086e15046d4828525221cdc3828daf2a6653ac73f80db19ba06fc6604e7f9d4a06fc7174ddf886e32d46d48ddf07aa32e271eccb51cfe54d421b8cb51b5238f273fd531086d370e65a82531af600bc01a803d086e32d46d48ca52aaa332221bccb504a654a402f8ce31b8610dc77084272a7510dea948ce32a7654a4aac8dc3261232d46d48e7f19c635ec017805f084610747558e99086e55746f6808b2ab60fcaaaec27d1b85556e6bd94bf0f4d4c266bd952900be55142a384271dc1370ea948ce31b863b84aad95291b863b84671805f261209fc6f685911d32106ca9dd53b1cb5556ea948cb51b5239fc02f954508420f3c7555309aa52370c7708d251af6338c01792912a5232d46d48e7f00be1cbc964953b1cb6108420d8eab1d3210dc04383f29b8754a46928d7b19c600bc2a395591b863a6404393090e5e1cdc39992c90e0a1fbc1fa80af0b62138476753099af64b2e2a393409b8754a4aac8d7b1a4a151c671802f1b8637b494880850e5e1cdc39992c70e0a1fbc13680ab261216b42d885cd0d9e4b2c40d55598b1616246f68dc31d31555602f8cb51b5255541ea83cd084633526bdd5291b2a32d46d48d7aaaaf2f1c9685555998638f61ea8e3caaa71d2c38294eaaa6354c465a553baa5254ec65a4dff807237fc65555518d125482aa7c68f2a4155361938dd880bf32d412a805eaa9714bc13c5549810a021c6ec8dc31c85551e2c8874d269d5516aa285410a7e35d2aa2ce5b0a9a3652a97c5290b85017e65a805f2a5d550e375857eaa830df41bf953f81f60b12a9ed4bd0e9e206aa9dc3c91b520f8473f55378c6e2e241918e0a9af735ec12983d5195d54c66d483c707c254c2a97d52f1cb6094ca9b8ce2aa73024413c55379b520f2473f5533810a02aaa97d52f2a6654d61298cc2aa6736a41e3953184a63322a97cda907aa0f8471e4dc386fa350e2cf809d04f1017e65a8d430aa20dfc28f824f00be36a46e1552d8b161f7a6e1cdc307a60fa473f4dc399920f446714d43996a350ca94931325a60e9c0218cab1b863292a95d297189651ec537552984aa32d2a93c715022554962c883f29a87350c65a552394ee537ea6f8bf29bff00bc0168d349a8736a41be837f26260e9c00980170052093c2958569058a0f4c73f8d431af637fc0b18dbea52f126c94b84b3097629caa8cc529081d53a675281bb1a91537e181830718494e16989817ca57303ac6dc93851055388e2608c7a9b7314f46dc4e1d805e08e26e7c4b51919373625d84c113c5279e4f3896d096a27ba6e1cdc302ca094465e4dc3814236f467181ef03fa05f435a81f70d860744676864f1b85372627b80d103cd370e3208a0e92b7256c182895e9b7f03aca6f4dbd837633726dcc5f32a1136ce2a58ee69b5f34441ea8ca49b571bcc39b4da986fe369e2b9806b049d35766ae86470c8a3b9a6aece1d0c82388a69dc01b049d33ee2cb9320996b53a469d95191b6633ec98995191b6633ec65a8dbd0d7a1ad42a885531b92373434a85dd1b56318a67dd5191b66) (ReplayFast.packedGroup 6 0x13f41d5841508361e7e7698eaf1dca1a54281868919090eae0ad84f909fa0eaa34dced3010e0d9c741838f072a001c27e84fb09923b1499a84911c06355411580eb006606ec0b281131c3e1c44374805904ae372a22fc69b1d3a1c0c72f800702b61acc27c84fd0d82193c3cf841508bd1e7e6738d29000e056c27c84fd1d5e036c4f3469b99ce1c0c72f839f1da6132476280070922058c6aa445f88be0eaea3d8c4a873f001c35984f909fa1b0427d864f073e373c63f439f89f213f427d84bb1c450e663cf839e800f001c3818e5e801b4b5c1fa4007800e3b14775800d0b460e6474e869b0d761acc27c86c109f6193c769869509921a2464984b3191d042e2c484c907dd001e0068eeb0a860e541cc8e9d0b120e44085869b03fe13f40f884fb266a12447018d55045617cc0758ed302fa20a41b3880310123a0c96487df0e2a0eac003811086cf13f427f957e801b00341b38d288e0721f454546f5975e2aec26f8bac801b3b4c77583991d3a021c7728af30dea35540dd80af0e061c143898737021a003450246f59dd62a3c37a849295e700cc01b8d551cbe2a3e1cc8e9d0d36124476284c90d6613e436084fb0c9e2a3c25b8c8c951f13ec259850318ae10847574a058ffa366237ac4911cbe366401b85490de90e6627e84fb09fe281476283991aaa124407e8e5f091e14ac297841300361934545c3c51d052a0e27e84fb09fe103420580210a5e123a1ccca831a5200cc53f8def010a13f427d8399140a3b1499a8e0301d63b4c0dd80af0e061c4c0864a8389fa13ec1cc8a051d8a4cd470180eb09fe33ec9998ee5083a397c2a2803b172d29fe27d84ff147b02742cf8412940b1a6c24e88771d0521f627e84ff07be0eec0308ce6819f032c06786e888bf1acc27c86c10c9e4a5a1b3c2871dc9042e769845f10fa042c6aa8ed309f213ec22f81331411042e7758ed309f213ec22f8a0903560d9c0f881f9020a074c50282c71c06366407580390a9653240854a059da6117c43ec4f909f6535243cc4fd09f6345243bc4fd09f613fc1dc83bb0a52006c209445f88be3b4c35d86b309f213ec34a85c1140629cc26f8a708bbf151ca6d445f86de0db635d86b30d310d9e76986bb0d661b0427d8e1f0ca2117c34a869906ce0db443e85df151a137c50745df9da6387c35986c10ca2117c35d869506ce1a641b6887d06c23bac65181ff09f61b5c31c85df10f221dc531830514e228f452445df8b4613bc27f84df140a27fc33385df141921f635d81ff0d6613e4360887d10f62a4c532830514e6292c51ed3af0b6a28de17d82fd055e092c29b43678d761acc22f86990d2a1b043288eeb1c3e3b4c65184f9147a18e451c86d70b4613bc27d84ff146e28cc26f89fb06ce28b451d86670bbf172c22e85de88bf3b4c27c84fb29aa3b4c27c86b30d8219447758e1f1506117c3228a9288bf13e427d8a0903e207e427f84dd28e229fc36b813303a2074c050834b12de29ac22f8217018e4f9a541c4fb0d661b043288eeb1c3e19145464a0994122a0c54584e3151d2a0e26f84e115292a0609981d28d3713e427e84fb0d362a045418ed309be13745038a890d761acc27e869906da28d2577c0d128411a6e0ff81f10d3605fc7698127025a2bbc27e84fb1782137c55f4aef825a13e427e8bc295b74e842824a7b89fa13ec26e84e315e5270627c84ff09fa52ca34dca7b09fa1a6c1808c3109fa13ec63e84ff18d613e464081ff03e21b7c10c93190f0e1c344f280c708be0384411806f09be05f40938af68d370c0427e84ff2b1a1b6c4e08c2904324c643c387850fb21fec4ec84fb09fe13f463386bb0d6611a49a294910bc6137c63685a315de0dbc34d49c18db60c0427e85cb08ba179c3ff88010e1a1e249c789c12b124f240508adaab1b0c0427c84fd09fe31a461789e30dba172c10a84612b17561c1c555898db611a49a293a1a742179a616c0ab0e021bb256dc4fd03f213ec9c78c2d09be4efc56d4a7b89fa13e454184ff14f60c045308a1f12ca2a1436f93190ba21184ac3d3ab0f09048e0918690ab0b03f42474d1587364cd267ecd15078233f2ac1c4fb09fe56062cb840aaaff01841dd557d8dc64e2aabdc679034e0d1aa3fc35306a2294a9fcc6d30cbe4fe29e7c06b279d2826504947f141555e618a82fc9b9b06ec79e49e79b9a279aa84c53d2a111ee638a87b9022212ec23d5577854e1d6ca7255758a3611f2325c5c30a5216542c9864b1cf155ce2a39290a5e31c149785515810e1624a8a55718ace0ef2ab7c7130e054b6e96d938caadb06e4970556b837255a696d9290881f165c20755678b3e1042976d2ed2abd03ce04380aa81070e4c07980830dd155962c495638bba16b2ab0c68909c9557e043955d8b120fcaaadc55b28b94cee2c5929126764d6aa40c63529015556290851f087a0ef400d840e8ef34a441ac87790e6554d601a802f1dfd53c613881a306811d763ae8515046a1cbc96387572a691d7615194f10eba54ee39a82328e9300e419380eb04de1d24963875d0e5e0a9c28a9290aa734ac4398553585460a8428d800b04dd54c62618b00aa5305f4130817eaa4f1b7c28252fb8a9a4beaa8fc54b0be64a4415294bf8eae1cbaa3ad3db0dee1dfaa18c20b28614b9607a85f708f93ade16d830a9bbf002c15348138f12)))) (q (q (ReplayFast.packedGroup 6 0x19fc3f255478ac20ebaa9ec15905f954d601780351e192eee4d4845b177554b60f5850ea9e70f4c92a54d98416205e1a98816a9ab1f043c054c9882a1362a59c03525e254caa4dc03525e202b2a4ac18f0e42516aa45d2eb07e951ee19c82d2a8e31d84720482b81d620aa643cc95152e12d46435461a57a0bfaa25c04300f9508602e84aea82b50541f283d71e65505687783df1e71504e0d38348a7df0fa488553ed9f4e3f041e38f9ca7d7186409f9336a7cf4f9c79983c51e694f9e1e983df21d94d4e00a9352a7cb00b479953db81f60b029e4c0f7026d02c609682d6815b02c400080aca75f0184ab853a1864e46c29a9c01b00f94cd603083bca66717cc07582a6a65703ac6aa469f845a1a7a37dc02f0df5374e2338dd2a5b700d496d53198722551a299c4f528c10ae629982b89b8714f46e1530f810a1a6a673c54319cd36fe01c8dbea5cb1734a9e52d78dba4f92707c21527d537c62b18e0e9bdf37c46f74dc7842e371a6d6c4df1b594a9e01c9290a52f00ccab65289806e4be2778c53b2ac937261bd8dc89dd70854a0a4ee5842e4fba701c1551c053b4e0a695789d9b00f4a9a4ec586a2526a757c66f29293a8610593da9d3b0834a094e89843e4caa6e5c38d26a52036114880c8ffb08943fe4b1d88d62c721e0c3c11b953a0e042858b04d939de1fe80d3089939c631a944a9cbf1544a7d4e538aa24b4a720c61905d9388e28294530875387e2408c6f833a135a4f6c069077527760f981eb03a1276e4ee89db08b6119c63749db93ba276c22c89ec9c1f164c2a7853693bb1194231845713b9316e032820293a32744232846313a527464e8846718b5380e12482fc9beb442c1e790fc9be30f6c6f842458ab609126f8c3e1079249526f7cdef1f620f1c7cf4def87b20f0c7d146fb8df601da43ad423058521ce43988750a6d379e1058215042225526f2c7c90f6924f649e84b5129537861a68ac29ba7172c06387870f0a1c343d787fb27da03826e7c5d30a6d371e0628469254e4d12411c6df1045370606384610b9610ea6ddc6b10d721a526dbc6e10c9d36d62e595889b5b063c6bf4d99841a070a6bfc20d0389033e06380cf0dfe02aa6afc30506062a4a6aac5f3054934a627e84fb09be312267ec4fd15c5333626e8a78996f00e4ab44ca3899213aa614cd93037a35ca5e0c4c92aea33021e0c3d107812bde2708af4950f03ac2f992891b711e5e3cb873687830f041b38ccc940b00e4ab5425784ae156c2ac83c187d232da12bc3c10ab2156c12b45118072044212bc36704ae36da1e0c55b0ab235fc1e08d550aee2a1c651864d19fa144428c83dd178234a46148af71abe200c40587b30e724a44001847d099228126bfc577150e2a2c24883dd17812a1e0ff81f1020a05fc2ac855b1aaa059436085770d66195c32384f9152613f454343c189fa13fc6e083c11ced357e28885191b8533361298db6996f13f427f8ccd078232da6aac4fd09fe383c1e08dac99fb13f427f8cfc994713f427f8ca29a8b154c02394f29a7313e427f846f884611ba694c4fb09fe10749994cfb845214eca964cdb9de23b7c3478e3a99233a842648eca928b3244583464d928a193466d95830836001c1ee8d7899b7336c3268d3899b7336c326894514fe001c6b28d9307ba35e42488d8d1b4a14ec32085f11af6362c673c6890c11336e3268d9e90ef17c4307464d928a001c66d864d10ed2a0e010813690ef21dc1e88e888c9b193427c84ff08e2162c01a80070a822a0c66495629923324426f8c96950700d42a08ea9199235ec75d464d928a336c53f80070a82089427d84ff19ce2a0c206840b1bce006c2c38529072619346f0855910fa1cbc3ef85f11be9339e53f80351be2001c6f58ce70a8233ec20a8de50bba4c3c27c84fb09c2138c6454cfb806a15046ee94d910f9339e01a854109f613fc43e87370e661c143f780af00fe104c2c38a7f09f213fcab184711bc9336e00383dd09f6251427f8597082601fcac1841b006a001c2a08e5925e200d405781bf050a38aa669c0fb026d117e22f92f8998f1d5c1514cad8ab6013c1224ca38ab615646af83c11afd25164a28a8b9516001a618caeb09be3172545c3e907a232b41b38d44928b2a2c4a28c311946001c35986c10c9e124466384c907d20f4466d83671ced331e27c84fd09f6323463fc4b118fd328e545894518621244003864109f213f427d8ecd099212f425b8c7a98fb19043238e249863001c1f483d119a60d9c7384c2989fa13fc2ad85591b760f047384bc189fa13fc2ad85591b6a0f0472049459516001c35984fd0d8213fc3278b971c8e39ac3208bc1185225142648e5307a22bcc720852b077125166da81ff09f213f436084fb18fe32344a28493096a4cd45468dfd05fe05dc5fc82db1c1930a627e84ff07820f447204bc1800e0fa46634b9787ba001a57bc4fd09fe374c1e08e8c95e713f427d9584951f03ec1614a8b800e0fa41e88ce106ce39f2502c4fd09fe156c2ac8dc7078239f243ec54125fd1e7e26492e48e070c9c9a7469b837e02ba22fc7950e0e02ba1d5c03f00f90e7ea458c8e800f0e7c3818e5f1dd6001c35d86b309f213f4360864f08be0eac21384230f3d117e25c8006873f001c25c8eeb0e06397c694845f0d821acc327839f0d363a7400386bb09f2) (ReplayFast.packedGroup 6 0x18a4a5056758b9611842f253b3842a4ecab39c31927bd59c6314864eacdf4b54aaf53b3a7660382b36c25f0ca959ae3708694acd318a4256435f86be31d2b33c56f0d9159969a881d097772eec23384591341598e10a9638aca702fc10e81272ca559862e68d5eaca707444ee965326a1597e10a8388acbb4e34a70d4e129d5596e10a86dd1ba60e223a7c5cd052e1d3c6afc6d51abd59662e894252c7e0a5ab2bd3b301bd51b6116852d0a4e51b2b2ac5670b09594e12d817eaca3049c0e9564f88c252e2032c3bf00ca113ab26c25105fd592e1b5869cac932bbca12963f8f5e1d4a08ac21f0dca143a087c1150006043a6d5c225009e36ac1194c078aa610842e14b07869e2c1a569cad3180d310636d86d11881588e6458c9709c22bfab03d1c907ba47b2739c02d1ce538f62a18e3cabd709c4b1f45458a9a1512ae2c5a32c451b5e36b95eaab4f083cb03553d8c5a57125ffc6d517fd520631795a69c830c1c72054478c6a52029fdc5d127f531be3388c6ea88718d4a9e449f89e6127a067c081019d1ee607687b88c97153c3255421a88e510a09dc13f0275315e0309420986304b424c493d9862315a439c873127a2202439c87310f612ec49c4873898212cc43956479846303c1a68ae8aba3574496e5255a4aa48c41e89240a4ab0f741e29254ac8b0f141ee83d724a9590e11a94cd0c2559060f984d68f1f1f243c7563f83465802054c1bb0226002c0544c0d869a30322f0c5e12c3d1d362c8874d10195876b0e8c3aa7471b6c9d185e4ac7b0dac0585633ac66587ab1dc12d0301175e2b584430bad17869d385e0ac7358cc9da56379e020f1c785563587c20f249305633a74e5862a92c08b2a4958c62a092848a8b151429f9112ac5f15042a3854d24953d8e2f885f31ec558b62f98610ac5717c43085629809e1bea5f3c34d17cd2b6e36d8adaac2b424c1ed8f22ab2f565c7a58f5507b23d42acbd59707ce5852b13d6271f1a3e041ec8f86ac4f589c1f383e12401589e90283db2441291e1828a46a9ef0214a7b562580723c62b11c5450309561e36e9587276d2f9e0c69430959f0c1c5f349fd959e0c244fe4d5f8afa179a5fec219042221ea525cd5f17fa0c245255621831e137c6cc561f8dba0e2ab0ecc2f09762992b0dc4ad1905291618283091489586636e85e4ac2f0f24817561587b6459ab09c13305ad178636e85e0982f1b742f08b03a74e4ed251bc30f2b7a28da569cb03069e0d4c5694b03982e0d3458156118cbe063c27084ce959f2b3c1818a0ea8df0b1416a47759d3a1dd4a054bfd9abe2ff2638d46f192a11646384c1b94b20c0c5f14ad798360d3c1a98ad698372c241a68c1aaa8f551c16b55b995360c0c600559fab3e56e24e4c9751391583e0f981fb013e4a7ab06c19d277d26e602c824692ef04cc0eb497592ea25dc1a889b890332064a05560b83d64c52af5c6d92bd55826ad08c8292eb0d3c1a98974ac0f08441038976ac0b47b432091f0ac07164c2e1560186ba0d1a602c65f180957fe2de8536abfb23844ce830912b1564608282d2aa8f0d74ac849b788d2308a4d7c0592a8d256e4db895b06120c1c4d749b7938e25b418189b6abf71b4471155f9935a0d4c4b955f783d2143aafac3b300d957ce22b89e0abe312d45b34b63898212ec5b149e782b6279aaf7c0fd09255476009951cabdb07ac17e49fd94020c144fe4a4194a60c1452055eb8d9a30f247dc91f060623eaaf4c2af05a1579e138809ea8b3252c25f8880870f1b641c34c0795ba301c1a88c3c95a30d3c5684c87a8b23192542cc872bce2a1454855e7898212ec6404a8589662a125ffc6d70db230e2526ca4d060a299a5f6cbff17d9579624284aaa91b380ca4655e39a2a1252af0cac11586137456455c389ea570aaefd5df07ba0fa47c055dfa40a0f7c7c655dd97460d4c5ed55db9ce2320aaecc5512b7556ae00f801b00260924950806c9813310456f8351181151f635c86b10d2d317662e8a72990751f464142b99c060ae2ad0d5ab2b41575e2588af88d8b2a741a98b1e83331b1c35c86c50d620662aeac57d1f7215b692d83c9248d0e6e047808d040506662b6824e832f086c092831b0ae2074c03d8079032e06640138231059d0e561cd83950925574ead48492aba30564ad482feab9f08bc1188919282623faae6d5bd11d9206640c94b0ab9704e417f4bad89ba2eb2ae4c1eb05f5571e25b8a34a8e304b418d81808e4751c439155c5890612aaae1c6172975570624383f909a556fe0228136ab7b08b411882f8ab77158c2c24dcf8baa373aadac2b3068952060ac95b5290156e6ad58536ab6f0c74a4f4c6f890e31baadac60105fd56ce35c86bf0906180aad8c6b10d7e0c7432855af890656b625584a702ae0ef2ad5c39b072e129aad4c2310736180429b55a7855e0beaad2c667032a133aad1d0fd079243c2ad0d2a30959567e2419354ab3b08344bb4c5d89863172acdc0ed196d566618782ab255d565e8bc83e122c556560ac82feab271ac435f864ea6fb4df42825591858a0b4aac7cf0520760f84811558d80c21132ac2c1e909ad560e25f84c319292ffe184830317fd55fe18782d6aaf307cc17f4e41827e3902abac3e107aa43b2ab6cf3921de0f84885556b82ae093aab4c03d25f155961d08554aac71a3c34591f68cff)) (q (ReplayFast.packedGroup 6 0x13fc40889db1d51015e27c84ff08e20f0a029c40d19c213ec27f95171cb2014c74b805708161484a7d40579a46545c72c80531d2e015c76c938d0e661fbc53f8deb0b16151c2068ce1082a16b475485dd04be001a02bc4fb09fe5602029c40d19c2545c72c83671cfa014c2a385411db2001c97783cb1d51014e691840d19c2545c72c83671cfa015c0298ede80af0d9c73e84f909fe35442488ec1093a2704b674053ad7a00d494887350fee1cdc38a872f0f664b1c043838f044a328427c84ef09fe5ad43798a052996044c30894c300b2015c0298e37040e06b439281e70ede1d8c26094892a3e38047628879269e3b046f5847b06720eb460a55179a4600d4a8b440d9a463b7c2a596d11d2e1034b658e58881b13ec27f96d3081610342908015074d5b4e53f8deb082a52cc06d8ea8ada33b7c2a58d23010e00d427c84ff25221cdc38296d0ab03106cac056d18156036cb67c4711d515b2e27e84ff07c20f240038c691cf90f0e27f8ea907ba0f0c1ed80071cfa4ebc67054c18a965304b1556b581da03acb5a56bd8be617c4b5ace0110f23b02b20c5f108f952be2a994fca94b1074b5b4e5d843e05fa71fc19d043a074a635c629094d31a62b383b898ab1ab42844c4d89025904a2f4479834a11e25f4c03f2d6929260a789d9843605f2390c7210d2124ce4998309060a2922499ca63060e2fa240fd6c90a6e101426c4747a95e00e4075874689b7069c33c8344891b207c3c48388872f11541cb8509091a0e5c62a84550d5e5af4a2f448d89ee13d42468c6b08ce2762246c39718aa13d458e89cd08ce313223cc1a1004d112618f8180872f315423c84f709ea13c41cb8c69126224cc2248e3f09b63974a7d84810c625b2424694a50a6d39761e583e51995136e27884f7072e112427a8c6928f23152246c48d2d95112627884f7072e24c427a8c691cba112426d96cb8c5a56b272ecc5507c611e431885671cba0f9467294fb0086517c0f9942089b713c427b8397126624c427a8c6918aa11e41de96c90a6e4cd4009844909b60e9ca52c3ff09a511262408c54872f31541cb8481089138fe1e583d71c7d50de35895bb04c2194a224c4f509e25b2a1cbcc5509ea13c41cb844907f2312a26dc3e507ae3312224c455286e31521cbcc5508aa5b3c1cb86bf0d72111ca5284aa872f11541cb8c5503f6113c1fc89d0872f1154b6783b1072e315423c84ab0d6e18b4224844f080a0fe429b8019074e397422a96cf076211e425586290b0911260fa844909b55b3e25484a703f61afc22856cd8dca500a624c4f509e63122b5ec1eb0a15319e0f584ad0d5e142262ad6bd08f213dc27984f508aa5b3462a96870a12142c35886e503d65b3c2c285672d0a319ab67c3e31cba0f941e583a319ca50747404e5d87c60f5c72e56cd88aa07b42854c5598aa13cc23389ce98ab13cc62a56bd89e613c4b5e543789a6135435c9436ad97278c2338c80ad9319c433a8536ad8f120462956c58a961a34b1556c38a924a22b60c73927195afeadd85850ace1142b5ecc8b08ce27a26acc5650c5a14da273c4f309e23b5c24884e703763562b5dc6e50a115ae6336969d8dc61a626f2c0350fb50fde27b84f3011616441fb4479ad3a11e42a885531bca0f8c7714de58aa2147c1f183e507963394740950d074213cc27884551bca3b0c2408ed10d12314c5d28c589bcb379476856af9d265a9c3d196af1d7d5a8eb5396a308fd5ade02380c0ad631914a6156af8f9611fa23cc4792d395ab61438cf6ad4b13dc27996a488f30f5c23c83e31cb95a6601f9698ad5717c427984f508ed11e61eb84791c7e0f3c12f8cc49bcb13cc27a85f108fe379423b447f89e613c4ab0447987ae35dcb558e5108fe350423c87bb0a4b1ce43fe447f87ae5aac7288d770a7211fc662802f283217c427984f52d6111fe2f8854f1cc635dc64e85270a4a13cc27784f5275e018402096b31a1e5abc01380e501f211fc3da87a12d4e391422496acad5f01849d78c9d09de034cb5756b58126009ab59c5f109e613d49c6872f2d631ecc23b56ab8a9e0f5c7318d77193a149c292853909de0f9466293af00c25aac6a0804101fa009c03f80d32d5e343c01a938d2a2a1cdc3998e450e0a1fbc04e80ab1bb6119c97b56af811e5ab697383aaad570f5c6bb87fd07ae153c73184f309e2395c39b86890f9a1392b54c08d0126113ab53c4f709e616241f74e39850638e2b52c08707e15a76b4e83e32d3511e627984f501da11e2b51d2c90f8d5a861438d30ad3f03f40134c6788a2319ab4ec3e519dd5a6e12f8ee8ad33024c0605697809e119c37d5695a58e022413781910dd101deb2f8389042201da967c553259d5a4e2fb82a4ad2316241fa52ef80864bbab47c6e526d55a3636d85048b571a2c2a185aaacb30344b2c4cc785b608cc3ae872f0a36331a3a6c2290e991c8e07480e701d61c8aab3c09d2acd5a260359688ad17529c2855687843e142aad1c6b108a14a2e945824ea2c345848b383d51e9555d6b4395752b455a262b983bcad0f3cfc79983c71e695a1631884acad072384ae3c4c32b8d530e2a594c2a83f0634a0f940aad0317f42fc86c8acff18b436485fd095d59f6103820912c1570633895c0ac430d4cb10567b8c4e189429b567988ce1b743c59311295157fe2db95feacef) (q (ReplayFast.packedGroup 6 0x1cc2a76c6b90d3145be1f0916ea9cf08f414b547586ea063ca3a54bf8c560bf2a5ac6b70d3152c61a68388895f1afc2575495860a4e3aa3dcf971f420f1c7dc537f86a24dfaa35c0bf183123162e588c48b1f0d4c2c742a78bee0a9aa34c21b039e50e60f9817ea8630f8c91a542f8dba179aa13d42f2cbd127e1ba849f284d1e363c681dca84f1e1c75053c38416063c0e153af8cbe1b4c3484c15806a30529c9d4691d894e1e31582f88eb71cec4dc42a781ea0c9c153875b269d4bbe964878d25114aee0cd83409cb705dc03e472d844a151c2c4872d2521396672d8e58a52f0a0c2185233805e34462a38d108b2f0aac17c82f70d6e165a879c6b70d5a194a4dcc56113713b7e062821701bd3b6622a96868b9f173c74e4ec185560b42754c14f09513a5e1a894b09cfb07cc0f581d29ccf0f54919431986322b1a730d47b05ad396e1a98ab69cb353b455b4e55898612f451c440f887a103a727c363270d390e17e8e378ade18d4a864e278346579a705c20d09be4df2700c4e3041a4e4a6fdc56f0c52543264ec4151939164e2c985950d9137ae31a95d09bbf16fc2dc853698330da40eb4c098d5a180a583c6e10cad2b566048b0715aa0d4c60c4b07869a2c1a6ecc6292bc9101e06984068a8b58bc2a290f30a7643c26c9d0d50c8243620aec15d01ce14426bac3271bbe09ba203c407089d3546a9292bb101934fe7f381bb20b134e695e92ae9a47053c686c6290955338631a9594998f554ca724cc38ae60944957824e994310f44f64c9daaaa10f41d38013002a54641de4c158be2530a601c715021d2f8e315967296fb0d349db4a7f860658ca3a1c5b10e864d3a52bc18d06a20712529c4e12929281635e86b50d31270665a880a8d37021c34d49bb8a9e170a03bc07729cd26663ab82270be603ac3ef86e904863552489c0a10b4610ba46fc4fd284d2336a1182c49193148c2e148c588c258e23b1c5f101da53ba0d0c1a1091213523aec33b05891c965f68a9683bb153494440e380825a7a06ec0dd03ba038a343c1ef03fa05f22cbc1f30689163e369818f09c250c22c6c0c72c9d146610a8513818e50e46e0446f869a4edc0c6946a881719ccada43818c56195a1abc9131222009a1aac8e1061228c2194c0f52d250ab607a94bf2d250a962a08234854703d4a8f42a18b2e104214fc5810b0614da144c22f051509ae2a68541239d06d628f83be81df14a42908584814f18ac17d4083855a0bda007cd75001e389c13d8283050a37646868e61271a1ccc3f78e671af63952007cd7506fa003c6ec8d4304fe09f47218e611a1a16242a393c30d16399a007ce6701060c9c6fd82891aea00d41bf837d29fe393c00787db0e6e1c5494b8d3f059211bc7054083801e35d41be837f01de37eca7f82891c9e00d404182c9054234fc39b8715252d020e1bf837d01de37eca7f8e4f1aea0a2401a954900be089c64e83731c1608cc39787370e6a4b1c382877b04d609bc147828d0a2e163c14f823f05c20b7c0418e67014e06d40f387e707021a1c1ab40a786b2029c1aa8687042a4cda14fcd75051200d402f8e0b04661cbc39d837d0d6a0dfc361945d1986097c3b18e5a81df35d402f80ef053e382c16d82350a261d7214fc0ef1aea0a84017829e854308cc6ba40ef9aea017c3978757054203bc70542a185b6331c00182a081df1cbc151851301dd0a8e3ab92c704de002c20582a681df1cbc3ab92c700be146c2c6858f0b160a9c151800b028603c4173826b051a399c73082871a1a1cd43bd800f1aea327402f837d06e60c6c18e825b19860a94077835506ae302c52981b50d0e4faa152c9bb00ea295a077c6dd0d561f9c3fd81e70bca0844b4b400f9aea017c1138c9d06fa0dcc1bf89c1001e2c345be8b8d11920b6c17382e5047e382c12e825b2a8a330c4cd8b93046a00bc10a80c52c3e1734a3186dd0e5e1e1c3bf81e70fca163cb4a4077a58e1cbc9c6400f938235d403b8d0d006a003a03bc27d05061c92007c9c11aea0df400783271bb2350c13f827d1c86398468685890a8e4e34aa493c30e6e0d44a87400f801e0dfc1b9805f193a35d44e080ef1c16089c713827b05060a146ec8d0d1cc20cc4aa4938d267a1cbc39b828f0dfa0a94173823f0dd2233412e825b1cb6330c46f85db296a01da152cd7505063434aa4805f06fe23146d5829f84b6330a007c37f06e6017c64e8d75138203bc7058227001e0a6c14f8b0b054a389c13d8283050a37646868e6104d2151c9c6872f0fbe156c12e8e5a854b27041bf829b16fe1af435a834b064e0d3c6ec8b8b04fe1a5a077c2db04662c2c5bf872f0e761d5c4cc8b87042a03142e686dd0a320a94004819101de091c0f387270abe1e1c41083292cbd146606282150a32198c2fa82470d561f9441080550efe1d44393965f06560a524e0cd7506fa0dfc6fd8e6729fe0a24a2682bf1c9e00d469f85eb102a056ca9b94c28ec7399c328864317c51c96aa68e268b5b10f49d744378a8e10dc9c6449d86a2300a237d5411cce17acb58440d86fa0dfc16482bc881717cc73343c3842208544b443ad8b1616c2029c0531b25015eab7811080a7015c0298ea880af0eb400383c31cfa0d9c1f38ce080a7015c72c8d3900a50f0e1d6800700a6015c72c84f909fe0f342378ea8875b014c02b8e5909f2) (ReplayFast.packedGroup 6 0x2260ed88bf01120854108883f06362122044c8bf0da6076c1808231045e0e2c044865b0d4a197c3308343120e242c4268db108c211a44808903163a2422044c8bf0da6076c180838b01120c6c0c380f11091061e06785cd11b903c670488dc811322fc36981db06020e2c3bf80cf0112061c07885cd0602064e704838a81e303c447c4187819e08c4116885b1096173467088c52702215442695c310b9022645f86d303b60c041c580890f0e061c0c8883f10920c74261885c83230e2c3bf80cf06f606446d883972d621f920c8c0cf018a0e2c3c3837b10fe04fc0f383972a3d061e067837b0d52173442d887f018a04fc0f340898f061d8445f81db04b60c040678231045e077c0c3834101121a9c2e6890b10720d3c0c8819301e223e4177828f217636ac7a440f1861e2372044c231045e061c1a081e303c21dfc99788bf0da6076c12e825b019e0dec14b82950fca157c04489050c46185c30d82a901e21a4c1978f5b28ba54e449d469391d64e0448640f184623cc485f945d0e7a03c2154c34f0d260c3c47540f1865e03c4154493b805e08ca482c77f265e07840678295046208bc0c3834110aa241449d8df91b6102263bf932f03c2033c14a8089052e08c411781870682573c416884d069e064419790bf1b563d6aae7c231045a33843bf932f03c2033c14b837b0da6078c3f2822f030e0d0470488f9121621fc173834f00ea3d6a704c4671b6137e61a7832f1eb6464c06d85dd1fee0a1c8ca4db18f0a1fec3c3870d019e08bcb0c88c11dd522fe0ed88cb06360c7443484c3123d076eb6581db119522d632d865f0cc2573a0edcdb103b65b2c0678231045a08bc36986931092235c46e82152cbe13d42e687870efe4cbc45f81871bf20d0417c88b5118d22fe0678849018a0dec118822d2da222fc0f34db1ad96239a0edd6cb11ce08c4b65822d19c25b3c6d896bd03b61b4c34983890efe37e69978231045e061c1a080cf06f6212446188dd118e4d242e68661065e1f9440d82e1230936c6118822d11ce1a4c6fc8db11c120b6c46156bdad96239cb678231045a3384b6586932d7a082c75087870efe4cbcb68c0cf06f608c442488c311ba03142e681e7052e0b9416f9184ad7b5b2cb6786930da608c41168ce1019e212446188dd110e597c2e696bd0efe5ac4a5d88c6ad9f232cb65c23105a15ac63bf932f0f0e0dec062821510365a7e17581e6ad271b4cb2f8ea1108555e618183051101431e86394dd236d54de05f89108df30cd437c83369b5700bc6d546938d265af41a98886859f0c6c1675381846208b4b654e31872e38c25fecbfd1236084c4344d9984365942462c231045a08bc1a183410d6e55e2460c5a301420a2a37cc2690df122fe09c82f690e714d411885270a6208b42968ce111720c441898872917308c41168ce10a6a149c298852d26f24e1c43948b58c2a52ea459c7fb254a08b42e592df0bce01bca8748b189be5012456c33105ca0b9c99b48ab8c2a0bfa453c91b10d212d448b48a3909e21341a6884288bb3b94a02845d10a522862719404913f123c24a4885842a1b74a9b48618b960c04aa2857d293a2172422c6dd042a374c7504831842a587a40bc45b08ce24d2349c8cb11ce0d3c463458d842a2312121c34f2cbd033e067889f06d6090a144c231045e0d949bd4243819e1a742e088aa819f227c46088a72d6222141a9820b117208c445f88170f0e1e1438f87fb019e0b5416881052d2622d412188a32b0222cc27093c28487229c1a9820b0dba06349c081c109c2028445588b305122c742d188ad2cea2112067c8c12d62221445f88b906ba228c06782cd04860c6c430424384860c3c4504243914e082c40b877f0eda502c7628661031a1e0440387870e3e1e0c3b083530dba20c4111829b053a04fc45881090b1a0714349929d010a3a0c87a874b0c421bcc12182ee8b1b229c1a984e309c206ec45a88ab11662c74456858d108922c6453820b102e1e1c38f938109c222cc24a8481097222c2067c8a70416205c3bf876d1d8a06343c3871f0f061c641a986dd06ea20c41188223045a0b4c6cc8105116a4e040e084e1115622cc58e969f115a218427b85cb2976185417c88a1053604fc173816b03ce42cc01780ce917f229c118822d06020b4c096886106120c0cb6788bead63227c11883692d615b3e9c388a0ad970c5c9c356bd846208bc1b192baad6b170405f8288ad6304cc16a569f84625a5e09682d29b3308c475087870e3e56446cc5581834e56026ccc35309c608349bf96211b32228c45981872b015a4e271820d020a08bc16688a7102e1e1c38f937f2c42228cabd88b2ace708740e8564f81264fa2ae8d3cf070b38dc9ef41238da6048c1c25231aba23d8e91883d7078a3e7a1a4c27b069117de7b18f6b0bee3edab17d2710bee46aaaf2d5e507a60f9492955e59f5e0f2c7d055d1a4623e4c1e58f94a4630f4c1f283df246156d61a88ba6ab2b406490f81bb2105562e106820b0412270aac0c231045e19e41a455558902348aaa9c20b0412213aaa6c4e30d2555261ca81fb01a603540c180e302fd551636e958aaa8355047c083d5240955061e483c71f1954de6e9961eaa3f01d49d9531d842e11a498e55178bce08f4a87c57704c553be2298470a9cf1734a7353ff8f164ffc40d47698ed2))))) (q (q (q (ReplayFast.packedGroup 6 0xae61cb8c9e85530de49f540a9806602a2148c20d26f904ee115813a848300d4a7b41e38c5e0ae20f0c52b2b5d0706114931883230de429940f18c4a56da044c1e110a207843328929042a07840c880f10112033c2e693b51b62115423481c083c303c4b5a808883831bbc4934191832203c4abe8088832307040c88089019e236c42488dd043211a42e68db12c3e0c0445c88c3292a2384258967711ad077e36d931c8383022448e884f01e207040ef957d1235077e2bb80cf0b9a0314118822f01124dec47f837b09e21b6c23482170bce1ffc3fc932f2692206c196832b259a079c12e861505d657320e0c08901e255f40f180f1024e54dc0eb4191838203c4044957d019e077c2e6819117fa090414881e128ca2174440894b1b624e3c43988fa83c309040c880f1011255f4118822f26f60b3cabc961f0f061d8415481e1019d0b3e0c880f1011255f4154887311ed0aa615484c1107d0aa606785cd08d236c4323938e852309040c8891b10d2130448f424184620c7416841e19212216443d9463064e39020efc0f1011255f44a4823105a20644148887e838303c4044957d048208c4117937b03220784485894910fe07040ef8291863a13044a741e181e20224abe824103c2078e48d88690982229c48f86291b6d07860678bfd0b9a03c411781c10bc255142d1828b017e27420efc231045e462c1939154838308c418082d0832303c41188125059d03c60e080f10482221a078c1c11086064404480f1019e226c2e6888d042a07849da41918382221c118822f01124dec0e0888b1086223444d81e31112064412d96ca83231b7406785cd042a08b413183010636518c196832b032107060ef885b046208bc044937b109a0634451884f2aa62df43c3871f05220aa408281c101420a2c2e08850855308c416a429183be2122120c25d2d95078637194031b61077e0ef85a3019e19940f0808901e21b8c12085cd28064f8a120c0890b8224a211fc6e3264507860f0834d0cc9078e118823e83c308c4117808926f607840f188eb047f0c3c16841e3846208bc044937b11fe03c40f18865027e0c0c48580cf04120314118822f01124dec1bd85cd2c3e1dfc6d8839708c21bdc4808903031e2c7448341e38112143407841e1918e0d3446540f18cca03c4118822f01124dec0f0828b0b8222441a6890083c308c4117808926f603c40f1834d03c2231a0f1c089110e0786143964a83b74de443440f183b6078c07888ed0dbe0224067822f11f223bc2e0828b0142212c2348e0e81e3078c30d80f1046208bc044937b047e222c14888ff046208bc044937b019e0784146890b0dbe08c4117808926f624042e0828b01421a4c42641e1846208bc044937b019e4ec412087871202078406280cd01921c7c1544291846208bc044937b019e1734485423f83c6186c27880f1019e0dec118822d047e447419783310b9a0a4448e93b10f0e079c09f82dd2242237418d887e866308c4116823f223a03c4198832f019e09a40f1861b09e20dec1998337052e0e0c3a9875103ce0ba4355433781120cdc2e08910866f08b406780f101a242d4044867d004608bc14591310a8e16c43f687f525921ce4a9292fb225a52948954333846208b411f911d05360a740788331065e033c133826903c613c41bd86df276209043c3877f018a033438f87e50c420ccc898822d216a151c0f1861b01e2022433e8223260620bc1548834866708b485a8089044617041438fef006a20d46164241a7624cc414b423f81e2033c133826903c6186c27880890cfa0dec1188223051e0a34120865b217e199436f93b10efe08fc19b818d0666170441787e5232a18742a39302847f4ec43c38231217e033c11f861b09e202241bd822303ce04fc0a182df230a1aa42e082871fee097412d803523263d6c70e872f106a1ba2354c231217e46542a3822f0516028436f825b1eb61bec919869388d252da332c089285a244232dc0cf051a0a3c278837b065e0e0c456461b8432083444643838dbe1b6c48e41e383c6033c48d88591292031423394b883c7022411780a10516170449341db83c6246c44c8927046208b4670893909ea082c117808926f624240c680cf0b82216406281db0f0e597c1c186d906024e1c4a541db8112033c1bd8231045a079c09c81da866f08c4117808926f624040c6889085df23fc0c6888c855308b485a8231223a022433e8223045e170414591310142162c2a381c1105a16c407580390fde1bb20f1c08903be17042d189111122033c49492d708d221420efc69d0111076e98d82fe832700d4a6240f1832603c448d8899019e21644a4934926622df2078c193019e08bc078884f111a247406282090db64d242348753265e1c343fc80df118252f2078c0cf045e08640788843113603142e6934908d21d4c997870d0ff2037c460961881e302240678231045a08bc1a6818d2232451c9d8877f265e1db419b86a50cca198c14a80c5019a032441680f1229a214416d85c110964c6c17c4193846208bc044937b019e222c48488ff041a2134062890b0b9a4d2423487531b621f6438693b1268a061e0df80de81e308bc85d8231228e08b488c822304ba096c8af8f490ab61504017872b0fc21bcc958829b28b9022606781db06020224490895110be173436e82150325) (ReplayFast.packedGroup 6 0xd2c067852702820aa426682890019133610b80c50db617343d887a90e1e1fe4175d3f501c1003629382a9122a05049d68dc1001a033c06282eb0943330c1ea8db485d7132c2668217019e03141d486db09e2033c2e6837b046208b41e885e7259a1ffc3fc8615094237249978139052e0bac17f84ad11e500361548527001a24549d68141019e1b6c2e6855d0ea61ffc9a494bd0bce14ec027455d819e245410b80c50e1a03841e98dc085530aa4427445d890212a2154c00d10be214c0a080cf0a4e1734044834b08ba4ec410c96390f0e1dfc3c287af265e1feca128aef0dbe14ec47c884309be013ea8592c9257d003629381410db613c406785cd01120d2c1bd800d10a6213c22e93b1043258e426e86810f0e1dfc42b87e50f5e18549fd83a9094251e442a400d8a4e050436d80cf0b9a031410b82a9001a17943ff870d0f5e038406785d11229003648a80cf018a00342718cc30b9a3a743e9932f052e013c3b682170db61f640d585a709e202241a5837b1c460e3c45a87e71bbe063437c400d819e173406286db122a00349dd80cf018a173410b800d0ea60a5c9a485a50b4e1b6c27886630f621c3c07080df009e20cc2ae466387a237022aec77301120d2c067837b044600ac66394eb0cc21bfc3f396950df100362d282170fb21c343d7949101c2037c01593ad010e0032174c217018a1e1c38683e901c10aa60678527028202241a58289a7ee4ec20a0c52701120d2c14481411262596c48d41418512149c0a0808906960ba4154889485d30ba4331892f0a4e198c011808906c60a240a08025003e00641ab86cf019e03142e6808906960dec11196632972597c2d385a50f0e1dfc4808923106a1c343d7932f0eda198427b878b275a4d2414b87e50056013c043855c8cc7594c0678289018a149c2e6866310d22fa4a4e891e8cc7033c044834b0dba597cb2d87871bc621c22aec0af0df25a5437f42e982820224174836f11290ba61448527028202241a588f90553596c44642898282149c421885310b2213c00f801910a2594c41f821100fa5274430946c8283033c29385cd05120504429884d0552217c367818d019e034427b8089069608c41169553109e0e243c3877f1b924cbca5d8139052e185417582ff10950aa604481db86d621220a0c52701120d2c0a0836b03b6596c46941db811205041b588ca8283149c14481ab01120dc42ae88ff1242245417784f70d9e198410480cf018a17341bd814110d20c6c45981db0ee21ca435582e91d89050627b80cf018a17341bd814111da0aa409f891f0e520c74459414189ee033c062837b046208b4670830f122e22cc0a087288abb02240d583710a4e0d2c06780c50b9a088c11695870dba598ca5c965f0aee14ec05180a50f0e1dfc386932f0eda1e2c9a4829700de013c2c5855b04c60c74187831b0aba198c41b890311e23b1414d829d268d198e044834b2cb5157610480cf018a088c487893710764c0c4a988fd1106063427b866305510a262938089069615746f882891242596c49b4df181120d9442f455d811215741ae88488abb19f40d5808906ba15744694ddf8112245447f828906ba157249ac231045a33849c089170966247a47cc36f011117461e993fa8a63138ca02891c8a4f377c49a8df112a2226c06785d109ee237429389412b02242c330818d123a216c44d8209019e174427b808906960dec118822d0da65a4c3c3877f1b921f9409c86152d620bfc47c452790b6226c10480cf018a02241a5837b0a4e14c40c7865f123a1b4cb4994750efe04e43f286152d6223ac47c4df181120dac46e4de38e1a4e922aec0cf0ba213dc443820911ce02241a5837b06e2232c19295810da63a8446c87870efe1e0432f84e127f21df43d7932f0fca201c3488543279a4fec577855d0bda07026efc08906d223726e7c87302f9316e0348c5a9b63086c9b681ce9b3303540134ac786222b1a1c3c305070d361e0ce8d989ab302e405988649a37063c9cd94d529b1330e23482172721327e2a88c41808e10741d3462d894e39c431682c09383152c4e08dc2985b01b40134bfda62a07aca2f4be9841e01d45d9d39f1abd28de1b781d6929f15acb334395872a377a4a5c3952bfd038e1ca80e2853f0e5414f493b872a2fa240fc395103d24e61ca96c8924f0e546ac4479872a11e2488c395281924361ca967a920b0e549fe48fb872a4ad247bc3952c1d23ae1ca8a36827b0e5409e48d7872a56aa462c3952919065e1ca819691830e546e748bf872a37c208bc395022d04ae1ca812a91730e545d948a7872a4e2234fc3950d3d228e1ca933891030e54993487f872a4a82439c395253d21961ca92a2804f0e540134537872a14da41cc6890b5d20be28d88248fc317c43aecd7b1b16339a39ec0392989076e118822d03b623b2379cdf51e7d0c4e118822d06264e1a377c363026d16ce2d983708ddb13849fc46e9842a0e2a121c6d304851b7e2e6942e8a33118428c46a980d6330a29ac66d0d29078e29a81e283c318940f0469382021d72332c541254d0f0e10c83c282a3024ca52408382a2020a32dc41b295d188636f8c40880f174c203440d81f6103230ec3971c95186e1cb8eac8a670e5c7534383872e378a19bc3971b0d0cce1cb8d1a86630e5c75942dd872e3a42167c3971d71)) (q (ReplayFast.packedGroup 6 0x95c6d284ef0df235e41c6827d050e35949b18d9e8df317ac2f88af31b1913be34682831ae509166bc8105092e112443c87951ad21c5c3e88283185107e614484f909fe108c12240a9800e0bac05481f8848b276c6c441f984b60fa465940a9815234cc326810503fe1acc27c84fd03e21b043278c8304b605f2054c00706021acc27c84fd0d8202a40c88a8b0c9e320c0bb83e919510646082803925221cd43fb849510f236e468240a9800e095c27c84fd03e207e4277864d037600d408281d1196e4a4400480eb01d21cbc39b87350e761c5438287f7048a091c08780a906f6031410781910e462bd453d86128cc721e46b4462d8042123a2ddc98312f613744be453f8d1a336a224c53f00764be21b6c7170fe90d5e68a8e1685130d5c1b684490d7607c40fc87c52ca216ec27c84fb051212cc49e44498d7613e427e862c86db0db422443578cc60db41ab466386da0dbc22445bb89f22ebc1b6c36d06d60da42dd436d83e207e41b68a810b750d561aa8b988c5b1f14a9545d1999a29c22ddc4f909f614c62988c5f18a6138457345318a622bb426e8ae48a63137c2718c58889313e427d801f803e2ed21abc4f909f61bd2177c01117ad0bae29e85411b490ba643c8dfc851334a467e4269817e075a133c6bf0d62194a111d47f13fe0d3c50041db8b6a16ec4864195825a11220a2c0d301aa04aa067c1610ec5015616282c1058e55ea011c62d02a612a200fcbad175d004656184e1179500360448011001a076c42f400d80220034044802306d20d741b5801f121e22744a8818d042a033c062808906960dec118822d0b9a1b749db87870efe24bc997876d10364d2402a894709e64c5c33381e7115a1f9409c88ab11f9015658e894d08d21742011c011019e031400680890696239c1b783651196221c463821511ba173436e93b70f0e1dfc3c28789119e1c3499787fb0b82206c141802311b20fe4217845505d5008e3338288803f02241b58920802302241a580cf04620044416884910b61b3c427836906ba210cb49884d04161e0c3c3877f0f0219840c687610e3e1db4403846f066a099c13480230b4e214400f935717ce070c082803305a654cc18e831b061e1bfc42e883f10962664a44401f801a138c270801f10b1008e330800d01120d2caa68e9710b21384428801f963a215a008c01f0a62003421a80890696008c1b4835d0022247444d890b042a1b4c1c4818d0cc21e1c3c0871f100e01544a083f9163a25242718d7f1226553202ac6d307121e0440387870efa1984270858f279a501c94e92fd256e198a008c089001a14c400f802306ba0da421a834b019e004444588ff276e4fc43c3877f12121df49978b1d269221a448340118d9e033c2e68089001a14c400f802306ba0da4062843506960dec118822d0cc20ba40088215276a1e1c3bf8789265e206c02a889709e606540f387e510c204e430a82ff1111015606785cd01120d2c10a93b50efe4cbc40d87850ff60a6c3c487870cc21b3c062818d00aa24fcb5d8943028a0e5c6af4145819e0dec118822d03ce1f9443081390c2a0bfc47a4055831a02241a593b50f02201c3bf876d0f0e1df433086cf019e17341bd84f309c251d49e687e5253a01541c886f880231b3c06780c501120d2c1bd8231044608b4419888d05de246410484f309c20d5c38f877d03ce295c9bf93cd2736039c05180a50cc61e9c3af8739002208cc02a8145065242c2331d5252abe20621abc6610d9e033c2e6837b0ea61dcc3f3881b1d8a185417388ed061e5732174c531003e022400683f9050a0a0c217429b8f0a1fec36785cd08d20ba42f34023819e031421a80890696237446585cd0d9e08549da87870efe1e243be932f2692206c0118363017e231c330828911b20fe458e842f11b6168c23496628513033c1bd8231045a13cc0ca87e503ce218430a813905fe230a011c67d01120dc444383252b0220749e688d8803f14c406780c501120d2c1188025003e008c1168019119e20d4494836906ba1734367889106ae240410493b70cc2063423782670f0e1dfc3c4870d265e1db440d8ec5051213d41cb8337124a1e2c6d58ce1053623ba144c661019e0dec118822d2976079c43082888a63115429888511252033c2e680890696009400f8023045a00643318891119e0d5c1049587276a15dc2be878712561c3418e878b00de098a331c08906d2233a298c455001a02241a5846b0a622164424884f280a138c1b488428a6314c410a88550cc514c643188dd129202241a583690a62226a431c0cf018a21c43ec870d01c2220c74e9491112a221c46c84bf033a1a04431489581120d2c1b4888d0ba25a4a441c06f019e1734044834b045a236c1b480751132246c43d95870636543a438c08906961e1c9da891b01120d2c3c393b5019e03142e68753052e4d243b986cf119613c406780c506f602241b4835d111a23fc17789351d8a22b44764869903a4f32430d69f1041215610b820f1236594c43448538aee193a41dc46b2d7520de9b994a0902f18a4329472987a643f2091c65f09c2048a340c0bf277d198e10b8209113117469fb80ce8abb086c9df81272871149e36d85e6899b031466142a989c2346a0a0c1ed0a1d00360a0881700190a2630a95cb11dd050642d800d08ce1164429400d8112) (q (ReplayFast.packedGroup 6 0xf5477f402383b2008a492c5950ce614da46fc8df0c6214da491c4e31575248687783e321e1247e48f90ed07a243c248fc3dd078a43f247cc8f91885243e5f5890f1875084e109895e923b05a40b28f2492371904807484f909e0c1c5f249199eea47b41ea91d6922f18cc317853683e3279c0f8459b8b360d9a48ac3e907a23c02489c4fd2535243e1838a64894b01a4252490b9eda0f7c8db49019202191c322922c92132ca41818a268227044c80c4907a2c2241c8b78f4c920f0f1c1e48f548227487c90a908302264872481c90d0ca123c6aa088f123fd24068e18641237d23fe2ba888091fb23cc35b8b0691f32fc41838a6a91eb08f402f84fd05ea164c29b48f38dc21a5a0e9c1f503da074a1edd56d07b63ccc1f390f087b70f641ed8f3e91e3483c1f08f8291df154c21094fa85770aec29b417985660b420b8c17902e2080a476c42325a5239e488820291bb03ec0134721831e197c39048db80b6563246cc8810d29225e22a889691a721cc97a48cf8376233646187369197395447048c784e61682462c93909a5147628e94fe918700cc38a870527311d6e16c875a917353fc16948b5aa2208ca392cbed149a1c92459cc2b06062fda455d4bf05fa15942c248a38d1e1a3493e489daa2a4e3241cd30b1071226e2a3854b215d2266a518d42912300d49788890912f5aec4ed489590ca12a2448c03501e522362f894ce911718a4ad6486390c6238204dc5892915025e04d80970c950cee19d833d0515222627e82c0910f487480c8c152449220e25c8c848827166c20948798d1e16ba3a1c58b0e8521d688691090d1e438220fd373083d21c64388c7308b627c2438c4652be521a604381bb006602bcab7810e822703b40dd80330a7e1c4408947a1a57a14763518d148503150c2c48391099217c43f1851d0f421edc14040578066015c0794863897a12dc5e1447988f2100404f486186ce1a541be837090bf44240dd8fe090bb3f5c86981bb209d216e20084d490b3068c42bc19f004d21562588b9c894b12944d5483f808a05b40b9839b107e03040e3849690a3319c285484f86060c245f9484d86fe0534101484b81a611c20c8c3210dca087c315814d17c6064432b4849924e5682421c481294520fe006839b008a045c0604835843e20ce0a7817e905b1534ab44819806606ec97047d18eae1d9a3b9c1c704051d8e04c82028ec30c840c0475f861e2312391c6290cad1be637c816902c6413a37ccf2f02ca3c42378c5470469001e0038c5a8d93001c4a74593800e164a360c00711991aee003967e8d67001c43a439b800e0e6a34fc0072d011936003928a8c97001c97344ff800e192a27ec007284513ee003947289f3001c45c4497800e4d2a22bc0070d3d107e00388a28783001c97440f7800e03da1b3c0070d91080e003820286af243432942e9800e071c9e441ad806a00cc827405381d206b40894007800e014a144c4c1186507fea7a887c83f3063c70541f192d22594259896c8383004ca1f419184b2060a003c3c1000e056c27c84fd190502a65cf8ba109ba2e9a003c41f000e07042a08191015204146df849729b60ba2054c41f1516107c00381c103e2064436080a90d6619442a084f909f6536c735864311c204b40998a0f151a137c54941f18322107c00381c10a8202a47068e25007a55a43ca87390fb506460e0841f01520d5c54581911c4a07c468481f90e261cd43fe41f181520a2427c84ff0846276c7094191883e0d5c54581f106ce001c0e085410cca36fca6587370e6a03b438a87f7021e06ec0ff81910c863514309868908ad0d5e20f86c101521acc328800709f213f463e88e1025a320a0f8c41f0d8202a4359865103e2001c65f8cf10c8623841ab812d26cd0d5e20f80a90d6613e427e86c10cae320a0ffc289083e001c7468d3308460f3475d41f9815213f427d81bb006604340ff80ed06ae37da0e0c6bb083e001c0548d6d1af236940fc81c119f219340dd8dc31806202235dc41f172d07fe075811083e30f0403780a903fe13e427e81f10306320a331c10508ea12522d4c23d04c514fe96487b31781004600884e309ba2b02194c2db0651107e05483c103fe13e427e81f11906097c0c143c181521b04359865286930d241b840a984a202a2175c28708550a06b48800b2c81095e2a5962c848b00bca6041c18be217cc3318d8c8153097400383c105d602a412281c1020a00e412b8281083e0a2421184f909fe276c75d441f80724a4439a87330fee1fbc20f95090a3617c422b86890c2615f42d4445789fa13ec7028d151d95107e01c839fa5221cd43fb8db88503125c43c94db252239ac7328dfd0e6a1a242f986f084af0f0414380a88383001c1e0824501520bac0e08257050638ea12bc00705d60f04054824503820a2435984f90d8213fc14194db1c56108c719864f0c8231c20e0ca8b000e095c14486bb0d6613e427f834b0d320e7c2138425083e14fc34694db1c9a391c0e082c917ae115c5df41c19bfa17cc1408ddd064e070229fc00707ba39aa1cfc34b0a7e1aec359834b0d32001c14484f909f61be4211841d09221c8c3088c91073e3ad2391c3e31d751be637c94db1cd51c5e39c92fa8df3536c7328611846a1cd439987f70fde13be308851b260d091600383c1015207e41228a8b05d6) (ReplayFast.packedGroup 6 0x464e4408698a317513494d85ff8bfe31d28c2cba1170a2c6451c8a7f17a523fe04485bd11fd45ce43f82fe91ff1a6435c88fea2df06e482150bb86860d0435695f691e323c449390bb15aa2b5c0df95d4a2c32bac8a9c4c3140542ee49395752176241c76694e11bc9451e1a183410d5a07a498a5119a232587a898c14f0956237e35788de945b28b451f834f145d44b65c88ba0a243105ca7748df8d6e1afc46f511da5360b040a4817ca2334e9c2f14e239c46248287ec0371fc143b635b86bf0d86237a85fd0e520a206ec7ec4c0d984230345734db191c228cc1848b9a8ec7049c3b18db0a1774fb4b1a923707aa493285ac6450c8e412a858c8e117420c145c2469791021a5a82dc87300d9407e48b93de9fef32dc2328f488ec702e4059887326c9025604a87629fdf16bc98586f0860f0c1c5ef4fa5877e24a400d81a89f273e4c78583dd1dfd3e4e1ef83e9204d27fe0ea929513fd3d6e20c964e9e97558c8fe868d23e9055e0ab8f4a8c17182c3f84f558b163442515c2db1455253e046894e9e970354afa4f49abf22672565c9fd159628041838ae09d97256c232890e911307ec4444ebb823e071c00380269d7313846464a6d94da4fec50d436186c20b5a75ad5eb06860ac41a3802703e607d40364e4d817202cc48240c1873603026fcc2732c01316e139853694a30b44a9f82d688af39345288f6e823b047422b48398a8e20e4948406580ca31a2616c27b18b5296e04f88f718592916569822309822b5a111c223148a29ac1a68a5a95af2b5c6fc4eb3a3c619048f347699eea058c83a430d861a1da494843b9ad120ee2756c3e91f253a9e02488fa9d23159c2294e8d83de07f40c14e6b83da4e526b9c56712510ffe29783ff1ae527b648b82fc8773510c1dc89ed0ade0bf2252c2f9094a0bda732d4ff0929184e21184728c1b03fc16245158c2614543064943826a250a48dc91b202539563d0849293d313844f44e4d87be0f147b84e4b896212fc51a4e479ef21a247be49e781fe0b0a4ccc99913cd3906460844a9c773fa40dc905a97ff587c1c58bff19292e465c8834f17ad37e66fc8c0b06a2310a719c08722e5304e92394dd22212bb66098c27069a2bb2715c93504f6136a712c3d72525388e1ee910a9c2f06ec4614e13858e0a2a706c36b2859382e2a592849c1317342e58aa69c0b2e6455d8353176937f66fb9025037a3f2a6fccad715c137de0df81b9212137d653084b314d134a60f98d2888bb11746414c918d861ad4327435f86be0b1249bc6bf126d03fe07f8c9087031b941c04df18c56193a6f1c5c11b7537864d38959096a268a2cdc2ff257a124a2ccc4110b32166a6efc30911c137764b08a7508d229ca5d6c51f2a5d17a62f48bac9bb337648e783c523b537661e883dd2389372637089029b8710f4a8c93349b7f487c81c81b9213d0cf619e8c03aa960b121a2cc03068a29ca6dac6b70d5a193a6c6cd8d1a8536aeab384db1a853696345930c9b3f1afc35c86031181363626d8a3c9b13121c4624d7f845e040ca7f8271004d35e64ba89e09ae7123c2494d6d918211426b4c6b70d7215d26b2c553083653ea69cc917120934ce6328c2506a62baa4e6cae918c60d4c61148c98a5e232225dc96113aa12ec4e64d2983d6073a4a2c5011289346e0f6954894ff084453f4c7d88ce5982029c03300a5216e2a383ac8ce719cc63e41a5834a216a684c46127590cfe2ff833e82a7054c6ec4d05801a009a67ec4f5287933e61049426893f138424f487b90f6582253fc5cd14fd33c635f94368e9b0e443a64cdb86a2507a15dc21b2cc904f6118813c833f067c15d4ccdaaf63452661d4ff04e656a265fc0950132192a65bcbd717420d4c56142fb85f656f443f4cb383722ae2654c2f705fa08c448b4905ab7a2412528c3d3238921eea2c84c3097a21ea525c309060a2942487ca4b121d0aee04482bb068d3246080820298fb0acc1a14119823205fa639cba11bc22e421a2c4b918950aee13982bb068931c6ada8b8c98cf4424a6e923e98b7350c205936e98b321942554999897e2662614c09904f1300e25884bf14dd237e46f836697ef24346db42a7a186441c88190bd054e43821b0c2d306c20b125f8c20b071504be08e812f004d2fb60948119004d2f9e7c683d11f052a365f383e515192f9e7c383d3241507fe01a81fe8e5b0e443964bcb87aa3ce2444c1f3013e21fa19fc33f02020b1233dc347033e22241a141a3834a068c33d4bc3829e154c9c24bc1a4aa59141e59430975b1aecb428536972f454c0dd9060965318c42ba4afb8aa653ea57ac3e71e692bce1e683cf1e7d2b9621783a6819f00b40674ac194f643e41e98f3895270f941eb8f4a951b0f2c7c14a8b82c6415a07bc873004e03dc0bf4a8187960f947d24a7b87ca0f2c79a4a4d885e4c4a522c223142127fe036891093cf29942618c3a9357548c4278a4514b9213e42794de933312f4534497b87f616824a9ca2316c62dca4a8c5490a9a571488b494f8126114a4a2c94509c6137457d494d8ce619dc14f49498ace5a124a3c6c303fa12b24a1c121004d24de35b8936928347243219244927f243432749398d8607f4b0d49378b42245a49ac679282524c695793ce925f0ff4227492b9a724b72494c007077d249e493963707c2585a493d01f204e)))) (q (q (ReplayFast.packedGroup 6 0xa9c4348886990f0c5c8c54869a576392c89642f18aa617049898a3682df0bc494a82f102de068c98e827f050a0a1c1808c870cb621a44788cb72af632cc82d95e09967427c81c88231965321e0d1931d02de0a14178827f001a154c2e085b729f62fdc12e88e12632321ca4b93511195321e25e8c7297ef09745fb42f182de068c98e8285001a154c16a82f113a2276c20d83a326461252178c31d0346396c32d828502de0b5498e827f050e00342a985a3092a040c30082f107464c3412e830104b60c6c18780552672416c50484c31c110bc616a860102061b9c12e931d0aa6170ca7d82f129fe01549b093512672321c2618a089cb70c740d185530b8253ec142816f263a0a1c12e831b2672416c8b0416f83460a142a993130b824d1c72d816f1fee09748aec3e307ca3e3240ed217103a45728c2c011179105be0d18553262616e4143828504fe4c740248491083617049a3816f0b460c5c1908137230a054c725416f801a05bc2068cd32262218a0b7c6e7232205bc9458862a68f068c2a993130b72170420d849100924c7413f8285050e003409682c9024208849a389db063a464612e86e723214d1e98688ff0a5619cc6c4844f089a1b1cad98fa4a3230a9c9a38193a3224064912931903254d1e6418b2921da53c462c53399f5e0fa493953358b2a0df4960867b05e30dfc1788592936f26dc4df5327889e11342ea83bea6471804081930ca63b1084239531b91b601f2434d0192b2a487c90a9083158612fc4345319a44219049125317843e03fa986c8ff1182113a985d2212b2a23842be8ac48333112c226806303314c0e23a82a8a603076424a528da51a009a97ad2bd09294bc625384a90d5e54b294dd29b006600e47f0529ba0ae00d47e751938dc6464a82dd05b2b2938265828e0925362b82635cc6b11160ecc49752e9828a1142973c323257f4b746414e5b82ee07040208e5aa56b23fc2285295a52a26a42328bd2a52b119c23189a698bb317425e84bf14ed24be01388ff125d4a4e87081bf1fc115ae2b5950ca4ab541411a50a191fe24ec2264d7988ce11646bc4eb989263ae42474ebba11e42841f08f1e96c7036ca59495383963aea259c95316c612cc5134b6392a62d8caf8520ba52a4a64036505b837a06fc7e74eb9abde126264cd05b004d2ea675c8c98943f173458c44b38966130450f458d97522ec44cf858d17313e4e10e9450985308740ea935d1851313e018803b1e211aee11e805f0a5655ac35d4c318166304e05c8026822f02cc05c8116823b08f402f811c822f086c08b8dce8b374f3c96e8da6894712e462741a384b6068c12e8ab7050a0a1c2518977293a4e2c10e9295253213ec3579301064609442cd4ab7a4aa2adc1ee83e91f292ade92a924107be3ec22ebc6e5127d128e2eb831d0946175c142827f04b6068c12e8ab72bbd2fd64fb8353138d281e26184b7140d2ade55b8c311653088c2618ad68baf0a1413f84a304b6068c12e95df11e20a1c7c991470bae124c0ec82f116523d24235830111c22fd455e8ab9110a2b125fac1bf182615f4aee4b298dca193a55bc4990592451a2fec37d11e10f6e6138b5714f229fc5fa41a38346097412d827f2b2e0f6c1429627050e17f20d1c287050a09fc12d81a304ba11cc23895df06420c5c18e825109460224ac98ab711e244b494c8e4b2a7a2ca41ca4c71a4423e1c1ea920a956f36d424981d9068523c672c8c71156d068e12d828504fe0a1c0d1825d2c4e0f6cacb85fd9d9a537411987370e0a4954ac785f9a61e48fa2ebc4a304ba096c14284799c0a577a0d1c47103460a1c1428473082e16fc044827f0636175c1ca88c10932124c090813511fe114c1da83b1004e11e424745d78926120c64144fd876239c20d1c4a30dce11cc2dc85bf050a022423881a30646245c128825d09fa17542ba83b1190513f6044839519060dfc6709447088613f20d1c47109461b9c23984170b72096c14280890bae09742ea852b09324a4c0b78175028a080c22983b50d92068c09545d7850a11cc134827f01120c54251825b050e09742eb839484d3049c13445d78dce124c0ec85fd0bf20d0c47892930bad37ae2e687e69b331a34a604c6789c627da536c6d70da21b6c64d48ff81a636622ebc5930bae0d9a251c25d050a02242db85bd17ee4afc5d284a30deb17044e844a389460c6c12e92bf0b82096c142827f050e25dc24c82c926f6319c8b092b52c4d128e12d92bf04ba09442e0828525424b84249849901fa29b434c919511fe1af4337866d0cd21acc2478ce10762128c19189db26021bd46334a6d8602096c2e092bf04ba12642498285254209442db85bd04fe1b2c536832303b2049c9bd88e1097a31ccb134a6d9da62664aed8deb07860e2c1d489db0f0e1ebc62e84bf14d937ae64195db076237aa95fc5c1050a4afc239850d0dc6505c24992a106461a640f5866f04a25182970c6b129d94afe2e0828508e6170437194170932124c34c919503d604843368669091e5a141d8846ca56f190428a52b59822591c0df857d1fce537481352a38d6215d2950c6af29694a7e0dc9058a537379cb194b2987622ca2949c00f07be0f74671528ba1da12aa92ac3e507ae0f8c7cc5247813e219291bca6915360d4c507523381b632ba1c6c38d072648f28cac0890b7a) (ReplayFast.packedGroup 6 0x351417853838db219229c0c9bf167e3094611936714b94df646b8322a6f71a549bd866b0cd20a7a3c7c78f25f14dee9ac86949c6f00d4a8992fe978f53ac5e383ac920b23fc71b89049b27364c3238645222938de35f8e3708a54de60ec94a328ad4dde18f90f2a6df11b4285536d88d65a1a9b3c0c50b9a2fa29b2c3b91ce11f063e0939aa6c70b4c1a45361a7263a829aecb030dbd4d5e36f93a7276149562a59254a697152c11a93478e6a1fdc30794c70be2469a0b3c00f29ba059a8c8d4d723213a9e0c0821f1d4d2ff62408bfd262a1adcac2533580f24d32644d33519114ce61d884aca4c30f7c9304af989722be299ac353186549861e28fa29f4f01249674e0ba4c20f441f48fa68e53382c3948f3e9b171a2428a8d8b25a10bfe44482fea4c349841e98fc0a63b4fecb1f8aee98131abc604530b8aa64c4a17fc93705fd4b9e2a883a6a5831734b1c41b5836a0e9a213c4270d29416679f816320b1497e1f483d324bd45de043808522ed104e2098430a577156c12344138a6a104c34a414984ea0a2a08cc14902311b2636483bea55b0f7c1ee8f3ea547151c8c5459d8b3a134a4a8c66f11e506164a88184a51b08b4035802692eb02244ba4881811222043e2528b956e535c9184923976a248c5d750f19e660fa4878526d997633b4a628caea4a74dcc6db524790e604ac0bf520f958e05fc0a49546a32747cc83c81bb201d16cea5185b2a3234f3c13146098a7a18228c5cf352226150c88a4f358a8214f429d91169c170fa41e88f34990b4a44ab98e0a8c13190430440ff840603fc19e4c7f81d64b6a5f3cbe707d231ee1e9920e95ef2bf4a4184b7190a2bdc63d467f897a31fc26f95d68787176433f42138786084a532c3c314ca083c4e14c6798ce27ba532c3c3042629928b0c13327d14476010848518b1008e73880228427085c109462d8c5a10420e4c1c9026d379e6f38a00948f291c52f50ed8d5e4a8a84fd4ff049656a242bc34129e2215a82dc9bd11c132fe65f812a96c7421c82890631e2e3f242a08b629fd338242544fe3856a4a32567d2531f5e0f5493948b3959e22ca174c1f705d1184634586109fbf273cacf433d81320cf2536c50114d91c8e37287229bf319dc6fc440f882e103a002c02f005600c47ed806f250e3f847f584911fc617c40018029255a0e9c20a8fdf1fca132423e87b7000200149678fe90502145c3d183f491bb08c446e48ad86ee22b25d9c46717651c86270872091eb08c447a42e983d20ba2308c5430c212fa62338be899fb0de467e449f8416127a72dc5c70b921f7a5d4c1e304960e5257ecba916022c2426e8afc9703245c5c04c75911227b2492c92518e92b3e1848ace921324245a34e338d62529a704c1f303f6491a6dfcbf5037e06f47e34d79810a38ca45ac035116932ce05f8976950700545414c158262047c0134ba99752138c26f8c9297ef416c6df4bf5a0da46f40dd90008bff03ec9ed85ff0579012e05e804a97e705940b48f1e978701bc2d44b81911223aa53fc45517b1064e0c988e0939f1abc87649c9a21249dc81c8c1524d926f6b0286450c8e49ea4c1c2172b3925d64928346928325049204887922e23aa40ec6af2c15067e160819f057d1bb68fb864123e50c4612a944283272c3c1848a1282df068c0b78193062210845ec431183260a1414381a30aa60a9e98981d6832705bc0d1831108425aec0c983110b82068c210841b02de09fc1428287054d170e56a84670b1b27244ba89bd069a260a153c25d0a1614240f481ed0d5a1ac41a3844f092a0a9c4788bbb26150a9e16a830f29fd064e0d18311084205bc02496870a1614240f586af03260c8c669964c8327068c188842102de106c143850b0922142435881ed089e1ab40f4827f050a0d1cb43825b04ba1704164819322ba35e456a4193854e2ca40c943118346154c0b7827f050a0c44372858d0cb6580c2e18bad063a4cd447886e5074e004ca7d825d2ce20efc546846d08a607b498a468794622e045cc8b1114fe2ec22c6c1a30aa600342db8bf68623068c2a983a7002e53ec989816f04fe0a142d183110dda196cb0185c3175a232440e821f178605f49a8868727c224a40a68453223a163240ec31104a20c8c0d18553050a05bc98983a7002e1bb42e1859511922eb432d801304fe5a0c67093d31ce20b0c1de8325086a381447084c314f229c450184e110391bb63718699282e143465986b703d60f6eb2683228623068c2a983a7002e53ec989816f050a0b5465985c3119216541ed831126a238221edc30f02de068c2a9828526260e9c00b82d51966196c2e18595050e09fcb018bad1192396c9e98013139e4d840fa83db08aa214422783bc87b7168c1ed91612cfa1bb42618bf318c22d5453f8c248ddb297453c86ed14e10f6e2a994fb2626168c8b089cd26ee0f6c443835300ea2972533ca99141a0d4c5334887910e130c5fa89809cb70c3c16a801700aa578a704cdf9139d32ce00686e30d32464c5d2866d2706125423684fd1a29163696088f10b190506225844d0d620502643c1e90a15311e6318461188d273e00b804928dd221e4b7895f06a62552434c9d712f213844e7416f850a0a1c0b78977252a0a1c0b7828503ae068c143816f05e2196c142827f12ee4c74248812725324b9c31b8d0d190e)) (q (ReplayFast.packedGroup 6 0x1dce0e581670ee5260e10c8982915b022475a432f865e22b25ffd38f17fd0ffe20a83fe92a700fc8504947808a254a33dc37d0cf517a64a385e8854f4b4c1534bf58a4636225e5c23126451aee6d386ba960f465434e40658ace019257ac1ed017623fa579c1a70cf25802379c62b0ebd1b361bc86cd0c321aaa2eac3210ca9081e10382090416257a2dac6f30b6a2bcc57a45b5979643e21e7c5b523b60f3c7bd45b5879a0f9c7b8452d9b7e2fd480681b920ed149e35b86af0b6a1a521dec4ab095215bc1de442d81c24c4429343d99e460f6478c42eb805e00e478f41a38baa113c06981fb03da112c1da852d0346010c013807d04b64da20d1d05d085a068c58382eb1759427614282d6960f1754225856f0ace2c1a216c5d5089e034c0fd81ed08960ed412d842d213a0eaa216c5d508960ed422781ed04b607ec069842d213b05fc296812a885b175422583b5085a515428f94fb09312b9657286dd0da6318a572cc230d9e309a216c51f15ca10b282ed05d0baa113c06981ed08960ec412d852d114e320a572c04315c9426e86794dd2391425616b8bed28a90d263568348a0bb1754b454fd380865a1c03e4f2785a63984a7f43f5a0ba0fd4a6e9094913706fc45a43f5a0ba16647938415213a42a421090af07ea20447e9889b01353c9e1fa825f1e4e0f9485145998b3211cc4e890a28b330fd42a883a70026097c7938599215e42b41e9909aa15b159c1df8e790c52356e0b7949e8b330fd42a883a7002a004c82e8e531fa6356c856909b0ace0efcab88585086a18a4372938d17fa1cbc2cc92c9222142b61fa825f07a63c9a1facd5b215a46bc79383f51fa64b64211847308da030495749118992013a060c00d0846010c03081b5283a11140a7821f2586244406052d9a5b242b21fad0ad07ea4b661f190a287eb46bc793905d215a150447790af271a1cbc96483f5255f0f4484d409b810e4e3404d85891c6e13849e251b384b620d28d7c3e9215946aeb6087a6a34b105472f5111aabe42721facc9d213a16240438e37278a0fd427090a8a03f1b942394f4ba336493499990929a7f34fc8884e9183ea07b40e84e4fa55e23d4a214945928a588a4f4c4e313d138d66cf84529b9356ec74885849823055417b4c0da9ba003a430c6b503de143a0b3c8610142059a5e1d31508e5218635a81ef262a35146068bc303fa1af436386b503ee1b0c24884ab0d2a135c641831b024e17f44308af71c6930365e186b50d8609743274bc3a9a207f435a81ef0d8612442559315190604b44314aedaab23b82479cf4b238646f434491c090e723845c58305174d17fe125901e88bf00dc22f4117801a045a1a0c21b024e0c840bf821b001a0d8c7279371017221ca0e4c19b0bfe0d0207cc0f903910a8e16d82a2910300d4a9946ef85ae238234bc0fb05961bbca2645e190b24d7a24ed1af0d2e178424e834d14ba0c6c2f08697093a0d3452e91af069602c224ec5e1235e1274576834b14aa2f0c608888126ee23ca440c5e114aa0d2c24e8aed235e2f0c608831f11012f0e2f08a55093a2bb425e850d181923f6233857d018a59e45e1874e8bc317848d7831d235517868d5849d15da0d2c47e91a50d2e0d342f08b2e8d2f1a5c60891b325b22b9a34bc49d15da0d2c04486970b7a16dc0b7890d29411a5e6e4849d15da0d2c34b4dc9893a2bb48d7834b0112592c37085bd0b6e05bc4814be191fa0c74440c0890b7a16dc4408dc891fb1a5c47e45e18422127457691af069602242d185bd0b6e591c6e485cd0aee17841818be12bd20a7a96cc49d15da130c2868a02a36712f460851af97322aec1a68b8ea357130c60851a5893a2bb41a587c5093a2bb4334866b17320d2c044831d23470a7c9ac4ad1814250a224ec49d15a22b6224ec3530939467e24993130929237e46f84a6a29707b40fd817ea18b0c946a14937911224dc17e4f6b8a964d020eecf6b236607741f191aa9ed707748d5825f07ca3daa7ffc00d00824ba46d792b483bb431496c87370f260774416919e83bb46bc8d18c9d234a4b6439781dd1ffe108c13e914b27234b248dac46d086a54928d7c1dd1ffe20441e891b283bb07748da92d90e5e4b248d793911ed6397c97691b3234a32741e891a2a35f07748da90c50a8e4b6439987ef0e5e4b2420a91a5235e021c9688e3709c25a429c8d2d90e5e4b240ee91b525da469464e83d32345077696c872f03ba23bc7b5842104fe452c964846d086a0f4c8d18c9d2a4a46920eec1dd050e3ffa0eed19f25b21cdc3c981dd21894b6686292d91ffe00d411952d9a5b246cc862881125f6467a96cc2a521891aa635493ce8e0306ec0874517a5b2043a174c1c100b6004c17481cb092d10de9c684370e62145caa143ad810a4aa438087ef29ca02bc1a883aca7134e247e083dd1f394e261ef83e92499380633083511c014e164e8847323d928de51b931e9c9b18ac7269299297d35660448d591a5128de143836f011227b42de85b705e2068c6e4957d146e04cc46542f185e24c7a4ffc4ab190527b61b789ed0d391a5e04486e10b02160c34b49b7936e30824f6c9ed017204c451b49ed93da0dbc2de88818b0222024f6c36f0b824b9c0d19613050e17041b792e7034639e42b385692afa27442db85bd0b46022494c89ed04be27fc10d868685e3) (q (ReplayFast.packedGroup 6 0x914844905107a641fc64e83f286fb0f8c841908520a20df478b802f048a42242a382b920fa08e439987ef07ea1a249689081193a0f5483f437d86fa0e7c82882b920fa09148448423082a3f241f9d081013642121cfc39f07a241fa1cfc2b920fa0df4a7d851f0c6254341bfd1b308e50df61f19082857353748284245848a421c15c8f1704fe418c143837d06fe2d8c841437fa10e414478b8e1d0e5e4b24210846d086a0f5483f8c9d2a4a42021bec3e120f90ae6122908720a215041438fc904fe418c01a92910e5e1cdc9648705057223bc6b290832102220422d9524857341441438fc9006a0914843854125221cdc3c9928920f9091612f82b9048a41f21b9c25f1e2d0ae612f825d05ae41b478b818102d228c41f28421210509161ef8f1684030124669417b80f205ea0feca3f06a627ea0fbcab516fe0d4c5c5405789c2197c0c7820b0f0e1c7c3be93c3038a4f2c26780ed00ad07be1b2941083ab0dec6f54167801e4c5c6d740e780f201ec42c40cf9c0a487a02fc6890a29003e007816701ce033c0fe81ef02fe04b46ae88e0801f059c06780e7001e017c11e86b503de4c5449c863104c5059ea6880e781ce059c12d8cec82cf033c1f48ee681cf07dc0ea80e7019e059c12d8ce3005e08047708aed25221ccc3f781d5019e4b147674201819e003c13f8d45040237b4a598d248403033c0078d45259e349406d8eaa82cf096c0fb81d506fa059c1f48ca5040232ac3fe87370e661c143f7824519d20ae465c8d431bce333a15ccd7b19b9091601a827f197236f4a754201806a10341cf8cba82cf07dc0b38dff03aa0fa43208cab25221bcc66b950124d907de12d80cf1b2a0fa465741d5819e15046d940e78572003c0248043008e033c0fe81ef03ee05f464881d101ce03a6a4295311415039e0078047019e324436181fd03de010c024817d190612ac24083a303ee074407389d108e653a2073c0cf1a3e34bc69286411279033e0ea84550d6a07bc28789d101ce07bc12281f703a21ad40ea84550a1e097c0749287001e154435e837d0d8e08044ed825d089e5afc6a1841b0c6e59ac145823326c61cdc39995010e2a1bf438287ef06fe151c1b98ca51956033c65e437386e64cfc42d8d1f0d1234ba1bfcec71daa34ac40c8d5686e7017c67f8d3d1baa036c739424584ba0fca0eac25d01ce07bc0fb83f303a207f412f817b03aa168c35e837d0d6a0dfc36182452a020b4c34a865306e2381a122c1ef07e607f412f817b01d207541b9938d0e6e1c542a38245084e0dfc06788c30c6e06ec4ad8cdd1d7a3b6c03a8814884f386c40c8e14819f230c0dd8cdd1d7a033c76d4245995635346a583f50d1209121f9c25f001e07f435a81ef0d86124474683f286e703a412f81d50a8e039c0078ca51a3e341c01792910e6a1fdc1b98cf3092234bc68e86892c550dce12f80e7194a151c0b094cb01d603b468195011a390756074825f01ce003c0ea8cd51a323ac401782851c5e27b432d82331d1e1cdc382869b1d49075612e81d501d23b5412f81ef03fa003c0c18e2119d2039c69586b50d863bb47b587370e2a0dcc6ab849107e7194c98a89fe86e7058438041d5801e1ad40f78421178503a6073800f03fa07bc0fb837f0d8603a40ea8cf51b0a366c2108fa7050a11cc69a96732a5209746b789ed037217f46b595b71595075622a80e904be039c007837d03de07dc67a8d9b223a0a146b789ed03a903a607482b983de1ad498a40e984be03a4073800f19ea36142398471082a10d46c78d812abe162496487ed104a3682074c2010d8e11544ed844f01ce0df46a18cf5195e358499f87070fea363c6bd8da081cf003c35e86c704021ad46a288111ca6327c430844f01ce366c6c78d851b42109c344887081cf003c10086c71022327c227886113b6003c4088d451d62327c74785890a8e097c66a81671a920ae443080a103fa0dcc0f7825d2a5238441098161254e532c37d872f0016039c07492c927aa031c1f948b39166291c53e4e07971223c47034de781363372103c2072b4e379a606c07900f6009a007c00f232a3034a6e8d9483ab07542c6519587ba003a8b7c6450a2915362a6803d2522372e39b87931b953036606825f001e0f7c657511da46636125f8c6dd17e1426684c81bb2061444647f844ca15f273c62c50ad83763eea31ec08508bd04369cb810c8c171a2463145af8b124c1a29ec53d0bb618f430585aea153489c940868b24fd429e85381bd03764072853d16f244d4116822868b208d428e2a18d8a89df1a2c2a184eea14317cc9794ebb8d1a429a1eccebb2c2a3aec1f383d89aeb4b1c3ab8d74a0bb0c9c3a14d758be635d2175c2eb20ae00b479c42978b9a0a5a60bc3e7182d28161b5828a93db0a1c2a7825513da170498992e7002e281412e82d720ba1614add88e10aca4284371850d2d3a19bc35982f9171214b455d50a193a211cc5fb84bd158541763708581160d3dc698982d69d6b0c7432a4dbf80064a42174c83f05d11beea6580090df50ba6a2a8e7f02660ba2379c7350fee1cdc01c85f10f7221da189c3130de5244e20689128bc302242f0409b8a8e026a174c16705d1362600b911c97eb14ac5fa483f82ce20fa1e0c1670781299637185348c63010ca0e433d8c624ce2109ca650a02084a080c1010679) (ReplayFast.packedGroup 6 0x91420783d31d0d103e12283831cc632741fbce9f010e09141c18e6300b213dc27983f10f461edc3e596ab09ce3b221c1c24500b215241ee83831dc63a7c1e28e870b5a0f7c67543c99bb60fdc7224383a5de5a92122c28700b20f2412242a18a961bca122c28504fe0a1c02c82a10706154c1d393130052091468096ad081e345a122c2451ac635c46c88d8307ee4b5434d424580b2091422f43af8e6e0e5e3e684e8848b01641228e2d1a8e1f6c0df88cc848b13dc279808707e21e9c38387390d361ff4122438384fe0e0c6bb8d0f006a10921c1c27f050a0e0c1cb83af037e5374b5643839a4215646c842a1850a09fc143805905420e0c236843d0c7a395c1e28e7a8c7b0a1413f8397075e06fc68783c51a250ebe71494dd1ae10e5e1cb8e291a16375c2a4863c872f13cc278868d09d21f3c3e587390f220e5c67b96c31aed0e5e6f292fb1a1d0e0e1998383066e38c4299861d010a152c1d742a1850e01641cb84f309e2154c1d3931300520a847188bf70a661a3427483370fb6166639c87ce8543154c1d38015054211ccb5c865a879309fc14283c906660e0c19b8e31006a379439b8705261e14ca1e4c28504fe105c21083c90ab253746874559806a5374212445f9d2a103c6f444259bb63914207c5990fb50f2667b8d771ac635c46c88549010a0ebe0df845e859f1b9440b4237907e20d202cc0591dde5a8411b8ea3075e33bc2128e69059e0f2474542cf875e33bc02c8eef059e103c21e801b2ae20f847744425846e3a8c1d78cef059e32742ac4237846e39a402c8eef059e3e9c1fa83af19de00acb5287a704fe1c1c6f994eb03763b7211bc0591dde5a943d3873904fe368c11b8df2875f016477782cf11de39a46d187971d460ebc2128d312d4a4b243c643af859e01647778717180a3ba447783ae980b159c2398e7904c237eca4f47978e2e016477782cf11de39a42d683dd1dd11c5eb4d8e8b00b23bbc16788ef078e39a22ccd2eb07ed016602c8da28ac310646e143ef8bd60b1202cc0590bbe39a202cc059005e151c1f78d3128320b3c4088ee925920f547458c9d2d4e3a8a1f7c05907de15661e98e8a87df0b3c27b8c9d0ac23a8a02cccef00b20fbc69882cf0ab239a420a8edd01363a8a2acc3ef1a62372c1f7938d1a610166677969b19de01641d7c3dd1cd101661f78d31006a151c1678e5f1dd216647518c9d1d1601641298dd080b3156427b84f500b24a443cb83ae8b330fbc69884f70ac346acaaf43ef87de39a4167842305d2166471c80390a8e13cc27892910e6e1f3476e868f037a13a21f7c2cf07de3a8c04984191b86158474543ef89ee13cc2c483ef0e2e1e9a2b0c4f709ea0f1c77482591ba201642b083af0e2e1e625f8c151083253ec174852126421efe71f847288771ea43df843b0d4a133a49cc661180913ee91593a122fd03fe27d893880cf019c12480fe84af1a2412b4bc394a223c24ecd3e108a1253e10d800d26e2373a37dc2152cad0aee006807b00f21bea08bc11704b6253a08bc12713b20aec0a58116839f073c1ee9260839f073c1e983d11f31073e7569234824b04944ec814b26a2086c1b48117039d253eb29800d04364e2c09388330aba1ac40c0817f007e052c923849926de06d44a74b978b9611649f14b8b852e4cc45f84b63a6ba27e257cd09924b92bb62a393c12521291e7a083d321fd282e12d928685ff143470682fe93cb08e464246b387d23f9a2ebc9f3096e279217fc5c1001a175c1d193730dc61a5433783a111b236ec335824b0d66097417f4a079b9a3c422bacf25215a3c3217fc6e3001a0e841d193731b761a5433788d904961a74abe857504f60a0c17f820125e90cd60c6833485ff0bfca498ce122e605541fe83ba8d6734e417c80210d65240e5038af9141d175e2eb825d0b824dcca4f88e10dc60e8400688d9262a07ac4a495c68baf1b8c2e086950cd650b4141827b07420034abe867d1416240c2eb8322920700344818b8911c22bb442e8a471f8e3fd48079011007215f47aa4a47948e47d40dd907a95db130c4fd4a4790ba4f142c58b9694171b8c34a866b07420034abe8049150612442eb90af2d0527fe8f190d5013647e20b8cfe7253e439a007c00f02e11836007860c8183003c0604097801e025a04ac00f0129237e00788de8d93003c36440ff801e03fa4f3c00f197d251e00789469397003c898493d801e3e9249cc00f13cd24a60078d7281ef003c07b4919801e24a220fc00f083d001e00780068b27003c2c946c1801e1b02359c00f0d650e6e007839a8d3f003c34f464d801e1932325c00f0c9513fe00784fe89f3003c27c4497801e125a1b3c00f06cd080e007820291cf0fa4a7948a7879e2462438c4e3041a3a749968a5690c353748374819841e50223bcc017026a551a3bbc0d318291c0610e9371179e304c0eb46fd801e025407b46fb801e086c47346c7801e060403d80f68d87087c45346bd88ce11644e546b58c52517a2fec36912ed0ad600b82b505f5143e18b9364884f0c741ae8ec0881b1b1458743f3864e151c347858b06b21ddc3bd92c70e6a09bc0009290873f00e43bc437d8742124a1b9c37307a60f147c04373a3fe0f7c7c142b9857241f41be908706e62044841825f07ca3c5a1b9c37d210e3f241b9839f07ca420a1cfc2b920fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e6622a879907ca097c78a4799a0f20f8c83a452d8f3214b483745ff801a147c29485fe8f6b21848274799a9ba413a296d04f04be41e42a08d451f8e35948398e37050a14b20d6d07b035a105483990770136413a0d6d079209e06b411c872f25924bb48398c9d07a241c201bc28305ae41e432a94e2806300dc018803d1de91836296838084ef14bc0f981fb10ca183413b83468f2f510c1258e4e860f290418483068f2b306c6054791a4ea1a2c93b478f92122854590478d8c32139a1c0c3810f1a12dc571478d87021e3c56c83810f1a454a298c94d26b10e0656c838115d612fc2588a030a622b8a1c0cae915d62b9c4bc83812d1e280c03a846715b21b7418093b3018a2a921c0caa52d1e280c03a846715b21b740629679276615dc181838115991e3e25e8ae68f1b1e3441a812d15751e365748979060220c43c287fb18fa2a92298cae92d1e0c8457385310fba1e244bc86dd2cbe12741a5888f11261c2c552453192f22b9c314934527e65284298474783d250e2393c89713bd1bde2a585f12d8a1324401880b0f661ce46df847c8de71054229469f89261a7c75c46cd859a0702364c6c907be0f747df46c9a4960fa47cd46aba55a43c2328c6b70c521b2230ec915205e0f4c785461b8c363c141e58f008c370f941e9902a8adf15bc1db8d89004d182602d84528b7718c495a45ad9412130c57e44a38b5a130c25145ad94ee12dc5374599a5d227620e8c12703a115d600a801b012e01f22b8c1630e8d15862ba83d315f11566017962486db0db408845499f6a1a247d940678b7627a44f584df13e1018e03180668a67087c42644f998ae0eaa156c2ad0de113de238842e8807100c217423184623f8a15dc12719050a262b88e7d03a60aea0ead61d1bea12d4144405980b20752279c0590d990f0e02c83c2865f016419744f180b24cda274c0591779139e02c92cc89530164a5d447f80b24f520f3c05903cd117e02c86f6884b016439343f780b21aaa1e4c05910410f1e02c87e8878b01643f343bd80b21f9217dc8dd05f50eee370937a83a3277410d817d03a207d415d43af80ba51521ccd1eb23ea17748f9439784be2f021c1c3bd07750d7e32893590c560d7c16043378ace222c634433381261582198c06107550b76006812a84b30c0ca8f424597fa1abc3568c4c81c70674b394059870609641228d2d01c60b7402c8d212d46345c64e8d1307a20f4c69391a5194d096612c83e900b209641e886410666038c19882dd048a016464e833719be3344b518cea866f038c16e88ed0a3e204427984f10c624c14a8685d501821204646433385ba038c211824500b213cc2788ccb1cf63a1c34496a31cde5a6428a81ab072e202212cc25905ba038c2118811048a016427984f11dc6354c76886892d463a6c64e8e8107a63394b4c8d9703560ebc3fe4331892a096616e80e308460ba4408824500b2096419883331dc6365cb5587bb0e724d0a199c0e305ba204421182e904b20fa4198c0590be209146728ceb0c825aac3d9880319ce337a12cc0e309220b74071842305d22044122805919b23b2476183d51cea3274b5740e384b20f7c07142598706343c16e8059048a398c72b96a31c8a1a2427984f104b213a40d58f5b0931096602c82451cc6038c3e787390849038e00682dd0706091402c84f309e209646878e631cae331434496a31c8a1064b4c81ab01c613a46a087cf0e720cca071c4f309e206ac0e381cb09d2125c3e392c90f660cdcb5580e31ca109661e4800d05ba09141cc8ed719be09646a78d91007a0cc474a80931eb6071c0e5811f09f109661228ed705ba016401d83311d2a024c20c8dc31cf60f1c76882591b8a0fdc3cc87390ffa36421ccc245073253746ce439980b20b7423f839907ba1f1c01e92c92d4e0f146cb8cb11b0616b46be43c987060f2401e8cf6884b4d0c6bb43998a920e621e4c0590a920e0c1228d2d1a420e663c7847e866f024c04883c886671ff46bb433187325a9a16ec059048a0cc429982dd0c3a11fc3e58791105a0cda16ec533048a0cc402c838306660b7496985510c361a2423f87cd10124ada16ec41d2d460b721c1c38300b20914198853308be0cda207c1bb119a1ff21c1c40f00b20e0c01b854325f21e443e5847f0f2a1ce49c68d90881f0e0c02c840f09ce109420a84a9020a1562254c40f09ce109420a84a90922351a27ac82f0c11109625484e70706016424884251a6e117c6a7442580b20e0c20784e7095212442ac8425193a39ec1e88ed1234a0f4c66f44258706091402c84f50d1211fc3e787cb0e721fc43fe8d7b1ac6559c27b8a65084915666c18e951a8e11fc2cc87fc8953103c1c1805909523a4cb5587b50f9211fc74a44a989ce13d42788415193a15643798c4b0952129c0f994488e2f15442b485848de7327437994790d5e2ff2379c24514ca0e0c02c841509ea314434486f28ab310546248415193a18f42ac46f39d7e5acc6c8463d89522074253455989e613c462944f789023142273c38300b235dc72b845f88fe5b043e7440f80b20e0c27b955f0f461f2c23f840f1cad109627984f509e25b1c625440f89ee557c3d187cb08fe1edcb558ebf1b2213dcaaf87a70e721ff42488d4e87ef13dc27a89ae870709141c18e63081e3a1c2128ceb07a23b8c8d283f6884b) (ReplayFast.packedGroup 6 0x1656a78849c8247297453c812314e10aa652e8a79055229c227ec27b0b41038e4d38b1917ae2f4c51c80c525664c4440c401781c6160423680e308e61b942a883a704ba4c4c40b801906ae14bc00b948f092a07a440f848e833f1b8429a4139951212c454a40e388e6038c2ca825d0aa203bc1d380152626398413c40e388da165412e85510b0a3a141d380172626038c27e954681c709742a8858508da16540cf881105160d741a58a05074e006400a86c32626038c2b28e8501de005c22a85770e7a1a8435282d32a8e0a6447581392702081c1c485d70f0a4eac36c473d86ba0d2c1d380172626081c1699547053223ac09c93810bae1b649da877f0eda0e0419a8b2e8db32de455793611671175e1ba820726ba175c06286512cbe1e1c38681e70db2063460746d990322832328c6d90da6326a2cac55110224c4c1d3801508e611b40718595033e03bc1a58b9503de38122cac25d0aa2204498983a7002a11cc23680e300321b0c10384550b2715dc27f40e38b0a14a40719673082207d46e444ff97622e649ae8b10833f09743dd819f0aa24c4c27f83f5074e1edc014801729f6301c07784730c6e527c31587790582164c82a83d31e21164ea62906907a63c4a27fc551074e00643db80130ace535c2c285370c52407c2c9419f8aa20e9c3db801329f64c4c0cf87bb180e13fc077859529ae18a4a4f84728b2b11cca4f862b03021be400b8779058209542ca8f291e5e28ac796459587a642dc8608a2b2195067e3dd819f0aa20e9c3db801729f64c4c60384ff01de18dc3b08473293e18ac3bc82c11462165439e8165035916560b28f58833f1eec3e4855104fe0e9c00c87b7117e00a40098c0709fe2eb40778595050a11cc31b94c51ee20a9ca4f86e50c56194433d819f17860f4c8c747c98aa20e9c00c801526261eec27f81ad050a11cc0b08f710d8628c23dbce850c4a356c2394383888a0e0a3dacc6308d2317a292c8290a4a202a3cfc0392a9d1e66a7d851f2a191e5616593da805b00cc0168efc860f0c1c3ca47658c8a428a005c00b1022327c1b0831d008e003433fc2670ba1002e141800a80cb256c23387248017154400586bf0d6256ec18e86528017022412f855125a6011c05b800b112e276c2c28e850ad2159c2b2875f04ba01922f6c2b90d163aea032c0471022294413e85090d5a22b2005c5511a8a022412f800b193e20443b285850c6e0c7416b849121e6222c032827d0b4214dc2f585ed0cfe530c0178fb28bdb21d42f6476584ba011c044855125a602dc2b2875f0b02159c2b4852b10220b5c0588a51092209f44568721894e1ab4377c509190519fe3088a8c8bdf488c344921e8bdb14544058ac1151a1ce43088f6b1f651746225844f00ca054c47f43618aa257649eb8584836731e425b8c6c82230a0c16a400b80160974a7c400b8922327c12f800b1f6e35147e18fab1f7a3d0c264854702220004b488cb50f4d04462a3952125221a3c39781111f21002e1f2800a82231ecc088400b9a8a327c408926524fa49dc887800b092249c412f8fb5005e151c94895210e5e1a3c3d9922502231e7c16581dc801720448878d4524fa151c64f92650b1249dc05083f50ba200e4088834b25223444a9091f10e5e1cdc36792c90e2a002c12f8fb48017151c0b094cb021e002c0d987212d210446887803924fa151c13082c71f6a077494880eb0e5e1cdc3d987150f3e04441b092708ba30a1c93e910f07ea00e49128c9f24ee553c932442d8e761d5c413945c86c312440b183f4821b1c1438a81bb02190bb61bc837506ee2f7a11cd4771c3e17420d8c2170859057606280e1273a5092029c3531141014602880531fae014c12f86551b26030614186ee80a700dc02881ad04be014c3fe825f11de1ccc3f780c123e6403c344827d10b64552060c7350fee190428a868911e60a0c806405391de40448fc842311da0f448ee9305018211ca028c037035a0d842a580a104a6097c47782390ffa1cbc39b87350e621cec38a87f70dd6014c46181bb0362464c70c91270dda156ca84873d0a2a15fc0ae85ef0bda1a142ec84f1079201443b282ed048d08e601991f923ea08e40dd873707a21c548ee810f02b618c21b0c8ef21ae1e640d690d30d121054050885d21a6097c24a825311de19546c987b50aba1d1c58493a905fe4dcc58093df0cfe120c242836111c11ed612f90d50c620f448654799835a028412f90d310ba1a241c086551b2631942ae957d18b91c4e2a38e36837b00cca8141ada3ee00dc3cc91c3037a06b47bf88ef23fa1c4c80981d7070210548f3809b21b11c4e0d68f7f0f3200dc21190d900721c4c5f891e68f3306b47bf803723ee436401c88ef23fa0a0c13d901322b206ecb2e41ad835a4362389c7131a8a47f447995208e2747dc01b91c3037a14b60eb8380835b47dc01b81ad07d247ea0d6c163005a204480981bb021e1c4ca9d40378f6a1e6483a852d006e3f1c0d6879920ea14b483d904f006e3f1c83b809b20e63274838825f07a63c52296c0371f8e413c3cc907504fe1084830852d20f21f2483987b725fe152c1fa47c98aa653f43ddc28513d91ede9c8872e8a5b1e6483a90610a5a3c54210904f1c3a1cbc96487b7236a41ca3dbc52d1e2a1e6483a8c9d07aa41c201bc7b50f3241d4408803707e9)) (q (ReplayFast.packedGroup 6 0x1f4174807f01220234047800f006e376439e8039254e0f7439791c7229e4b1c2c8934f064a0a1c8e8828304a646dc23991230e9208dc2ad872d230e57441f7449b807e1c9a1e6c3cd0a8215dc01f80a10cb2547403e82e901220234047815b001e014401b92a707a20f8c39787370e6a475c8f889bd22a24b1c38a87bd0fee1e649a7810f0a2a126c43884c48de71964318808d011e003a1e6c577079a1e6432c863105d20234047800f106a175402891df1d66519a1e6c03f0cb25474046808f079a1bcc393c2e900a2003c03e46f384b6477a1e6c25b079a475235ec28303791ace4d9846313691ac62328c388cff031410a86dd2cbe4d743bf8577265e539c13145f78b9a1c24386932f0ffe545c14b45bb9cf20a2a2cecb050612283227ccc2308ce26fa246c27b185107e661081f9183d11f6105821512e5111e1fd8472883f24c49c343f18b8220da117c2730685042e085803d006a408a085d0fd21dd00a6085848d086a12bc01483f1045e00bc359422f895e123421a802907e2042c785841f122a10d421e822e883f1244018410b895e123421a802907e200c401580351e863cf42488f3b02163cdc64e872887e3115401885770d4a0014248822f006a3d0c79b8f3d02163cea117cf0f1e063c24783810b8be20fc2014c10b095e00c421a848d000600a431b849109f200bc01a8f0f1e0e3c1478485f10a06167497385510c36159c1f88f03088e106ca9a868919ce200c40488050f661f343f7847b09da216c24d84b903563bdc117841f0272065413d8ff71df90fc60018001099211f43ac83f08b3b00d401783e31e1513e625784f91e7216741f18f3e8b3b12bc018810b09f23ce453d85670aa200a47a1800d0b3a00342578f391dea00c42468f3d0a06124479d85f10c6e29347a084470d12339c20f880913e21f3405284ec8b3b4b9c12e841b0cfd13e601583e51fc1042eb5d848d08d612bc01884911f4e115427c86e5086a18dca4e86552b2636d46f889130d2a4c540f484d70b3a00bca9a80351e1e17dc7838f0919ce200c30e92c9087a042c781459d8b3a3bd479e8381014a21a22cec02b0d6500c60188ecd1e6600ac7ed44f9806200a42bb92e7000a3b347994367812e2fb20edc6e103b60d9a257c25b2cd90ebe0b683ae85df461425882ee891b4a1c12f8a0b0ca9121600684710de611ca225c78b162510fe10a843e88871af4622845b13a510fe369848d275d0eae432802711fe0ecc2578452837b096cb3681bd07561c9c21f9454837b1c9c1d581bd04be2404030844b05d2107421189df243e110c910444b837a097c1d5849100c2006c39389010516112ca518d430b39112e1458a3d0ad62084221c3d1242648448519208887f022403c812b13ce0f0414543ab84be20b215dc44b222203ec6cf41bd837a397c15d8861025a05dc41442bb837a53ec29082bb090a10fc17483ab1cfe4d4c30487bf082110fe0de82bb0e4e218424894fb0a42010c03e93530c121044a518b94837b06f42428423082a1c9c12f856a837b110c3938485082a0aec304804300fa108c21a843f0aee096c0de91c10c8e195405888e088871214211825b103906f62118415086a056c39380890516279c15c8033021a1cdc9c690df2cde1c9c044828b13ce0ae485f81bc887f48a480d92172abe1e9c39c938d21c90aee393808909f22304a3e8485087e53ec5fa85eb08d623b42e984430d621afc427849119e224fc25385bb244e0aec57b45bb90420aec2dd484f8d621afc39382b903ae097c129825b0cae15ac2dd922921ca44bc90b80390ab61cb22ddc9450afa2bf22b5d22b203a4864913809b21cd13e6242843f0aa2564c1d085390d621afc393804304b611cc480936b00fa380c53b884f2382470c8de8d8b2371121604485bb090a13e41d0885c89f3010c62088c111b613e424a848b090623fc99344f99882236c35f84911b3e13e407d856b12a512162dd8089090a21761748860890b010c20e88db10ba112c4978495090a068ca8644f9a6aa13e2377c1ed2b4516ee377855107421c9c02180890d3a21ec446888b2d0e14246d786b10b7522361f192269117223444583e3245522361f1922c91171a242818c5e90f71a74911921f263248943448c6504b6195243ac2d7252910de2a384368ddf022443a8043074e21843db83fd07f61244857825f04b619543188fff0d621bba3dbc0790f6d21d602183a70e4e10ba430c25f04b620b2393c0430112154c4778d451aca1c9c46d827f04b601f43f388f7089e4c9ca9e88c08e4f097c6b28d4511de09fc3939221242a43848ad85410b22406490f92ff1c6e1cbc5fb92c90922330490e472784be096c480872690bb236c227814528a920be021863126a621ea416c2d7105324043f2482787f63902410c3d12419207e44687fc903b097c80e90010c8e1954470901d103a0fa477e481d85ae010480e83d1202e0184058807c80131d5c39d82db1aaa002495d460980c218223f8c47108e60ff422946f391fe1bca3f4c4e309991f9e0a2914a8fcb195447047cb8a961914a678f6a8ed32fcc3b447c9a24211423ddc1d726ea0e023dbc097025507fe0ff824122bd1de64c1958b15b91cf6b0383d707c6473a1b0c5d106c11b6621080168d4b105400b46a1803e47aa2ebc03d189d00ee01d803927c9) (q (ReplayFast.packedGroup 6 0x21f65178959142619fc51d487b83ce1d4c14b48718fd621be1f283d323ad21b6284850b0d5e57b2434c36905151bee2ef8f188dd311ac087466f818a1ba437d866f0efd06c62e680c508d206c2430c1e917a9204e30c93831026359a42ec96f13e213044fb4857842a082c4bf484f8b96213a429c0c70b964ca49e8403b8076414a0b0cf9502c2423a427c6d50bcd208601a889c903b5aec3f58850902f5374797465384ce194c87981db26e5203e2c186548f4f45743d3477781aa1ddc7484139827212fc4414805a7de3ce2311cbeb0c4630ba3f5c5512ca91f1698f816f001a1efc1b787c48f7f19ac33491a28f7b049ca3447b988c24b7a2a4c5491f5d1e9e7c383e924411e5e74286491c811d66021931a8e9354349a689188e5b23048908d6c8e4f097c0c04711824e1d82144c12705111bf60ec92bd28863332216c2db085a1faa379d32d0416137ca9346a78bee3baa349c4690dba031433bc5f7093519d606282091d420d4c338c7870cfe1c34a1d466fa65e2b4414a417986ba05e2301c6250c05199612084671ea9024608b80908cb34f642e142798a5e0adc13c460992b61c9423088b28a2f145c23284671521145e4b5846312d10e0e338867523450dfe0c6866109e101f603e860908e10cc632c825f250a0f44931863102b60cc4826911725060dfc1fa86650376145a1bfc65904be4a141e8926304b6521c1f1927d0c62175400683af024e0e0c325837f01ce48bc34e8ad687070184248838286ff196412f928507c649f412983d124c6096c1d78e430c6205cc8a2855b290e47f464e926b0722056c00680610662413488b86510086089432586fd230621f42c8872f0e6a1f7c3b585eb1d6e1a4c0ee43318cb2097c94283e307a249f49318423079a0cc41bf87988cb3097c92783dd250919462a396308b3b167456f42bf94a20afa326c3471ad225d2324c5671cf1187e2b28e788c1b53349c645ff8c8a1f92188c25d062114ce09983691c7d125e9a68e6b0a6511ee75094d527990c8e40d94330529072e30f847a832f0da40cb41c79132559a05ac1c7017e11cc05a41c7816a02fc12d81c708d907263209254838f527405981cd0112072c093804502662f3c4a38c15064623fc46b40b597b207340448127016a0c5c05989472bb502d60e681cb179e02240e380b5092e30c205ac127026602d412e8bd9039a0224059894718e209f414381c90d3a44b42f7c4bf145917b62f79224816b096c02281cb038e07345ec825d179e04cc04481270bda305405a89d08bdb022400389db256a23fcac9937c8bb300bc6cc417d84f60b5a05cc127043605f44a780b91a51171ea2793de8b2f2e8c1a78b928ab3193499a824e8a8b10f421844c58cee231a24dc4691dbd05ee0a5817a845f19dc11743ef8dba194201ec03d0ab10ad601082b4879b108c1744025804a36221e1c3150bfd0dd632a905a868b0d7445642a981122492153c08910ad068615582f680cf019c2338944817b003422a89db07f202f41d085bf085102f61fc81a12b824c341d180bd0855077e1418d8682470da4659410f94ea024453982a7021e297453c838127e22582087c09112c2043c52e8a7314ea0a9c53c8123069625dc5184123a7620a6c50d410f94ba024453a82a714f21b3c05089611bba043c7078a1a821f028408782a714f229d44b0809114e61a3c6e38a1a821f02840488a7314ea286c0ef89608123258452e8215068a0a9c53c8a750246043c1548a7706aa26ac2be8a1b26ba03143a7834b069e0242154ca1b14ba0a9c53c949d07020d4c0918961042a0d1453a935d0aee1952087c96114ba08541a282a714f229d4418810f0f0e5274386838106a6286c3c583e926b9048e52e8345054e29e453a8301021e52741c083530552048c96b8a1a855329741538a79293a0e041a986e5068a29d430a86a710a6561a091ca5d054e29e4180810f293a0e041a9896114ea20c43bf83750d9e0c7415483c30bb2048c254831726f238ac52a42a994ba0a9c53c8301021e52741c0835312c229d410a834526ba286a087c96114ea297441887850ff61e1c38f8783101e0d141538a790d9e21b44378a770afa357c2f184a30d4e17242e385a30b4e09143248a710c0a1a2c3448a310fbe1cac388810f0552163c9e180a50f71043e1c0810f06d204cc2f6434594ea119c4b042a7854e28c41b58be114ee258451b838114ba29d41e68a55068a2df21e6c3cd14620dac337969c879b29dc25e8a72868b1e143fd8a7518fa286a153ca3106d608e60b7869c812308f42cb8a54811b195400b96bb0caa546c72f80170aa2023435686e113a206043b48a7314ba28c47b8834b280a08e41a2408d8caa397ca8d8181102e0d1200cc08d002e00640b78654803305bc04688ef0122154c1d38019002a3a9c98982a7213a0d52153c2850aa64c4c04688ed054e1832048c4730119023e3cb8da6811b02342a98285050e0bc49898381174a27445fb408d8aa6580c32d8285050e4c4c0eb838117ee110cb4589d0807f152c2a3927c801f5a6412f8287001e00fc32c809104b615148f191f9239e455497d83810e5e1ccc96387ef050639b48df403f8cb2023c046951d1cbe126c01f825b23da08de1e591da807f397ca8e803f036a18c437982372709003e1e685410aee00fc32c8da92a3a) (ReplayFast.packedGroup 6 0x69407c8899257d0696470871700921244090928d054503e6248806b11c21c5c16580f9045a06949e782a39c164d2c560422d8036147c12741a5845a01241d38133034a14a42b988de834b06941168537080e5a24ad695e525e2149c57e40f9892230242848c832b661aea035c25101f2094c9a68717024e1244b43812d0b363aa4af2806b0b662bda13cc5510b0903e6190800984aa1952002c0010012450c00280f90caa44fc32090b9224a2384165911f0be600144e0913e81f30014004913f2286190485c816f2282124489d85f105063fcc9c687350fee339c89e4009800a03e414282a3059a0b2c004927d221e47c40ee82db09220ab49384009859a26f41658f3500120ca42f885f304f10ca64de95068013433c00490c285470a8c07c800507d23ce412d8374854703e41518641050a0fa424883290506096c7828fad1f664e342f887350fee339c7d74329800a1f92151d27701f20a8c1f48fb485470a1488782a324ca1244938839324fa03e42ad8049050609ec81f917b271a1cbc1e88cfb24b215d4b17806111b90a8e93e809b050640fa13cc491234d03e6002910b24f6152c07c816f23da26f41ba82cb2352531c16d880310161d5c39c87410fb503e6002927924f6442c13d828322f240ec9c687330fde35ec93940b38c1a339a002c0f9059a0b2c005825f0aee02cc00287eb0c6e124419b802904f20a8c86790b92186441c0b483288547152c9a3929084f33dd47a28f611e720a8c7d64005800a3dd47a28f611f3e3ce478282db006a26e4a9c87da800b09e40028ac10812152c94887350ed61fdc19c816907a63adc8d043398a96531c8c442798c8a129a059c25f23e23ed48a181dd016618dc3f583ba816705a4059842c81f30124248825d01f2003408d825f071a0f0c3f583370c6e2f8c13392e70ba20af43ca841b193e0c9419c85eb04f2100c8bd903f24fa5394963872f2596443a201c40323d61f2c8844403880647bc3e5910c8807150c673875d101642f439c9340878703e42a8840317c60f0c2c2440381f2097412f8e6b001a046c0248c9909220e349a682bd0f2a0ce42f5840325ce02dc52d841b04f1100e43783d324b21f2c87c438d82b60e3420184a790de3dd2201c4031e8a10261e991388807100c7d683d324a1100e20183291ec20f4c8d044039f6a0eee1e99258871b00343f5833721e6099c97385d107f6180c14f432985b6191419487d1061503e612e828301f10d262c08267069109e67ba8fb31f6a3ebc7d68f510c8a1f8207cc049092215dc1a5825f050a09ec00680f9042609e41dd887d097e038a1a4c15318d509e62a885770fd609e418884a7112a3fa446f8b8926e6100c20486a084f32a1444181d481f303e4436850917b22e9434b834884df162c6ba40f5825a0dd2059c0f5092249c2022c27918b60b0a000c00122c609f413d826f2472350c19280b320460e340229200871b042c92190ef0002458c13e9023271a1cd43bd827b06b24802059c00122c609ec08580b3248509be085924321de00048b1827d2046026c91f416184be43bc9228f950216490c000916304f64d0c39a87f704ba472432292452486480434585148217000413f916280030004921810b050a4802004c0091006531a085c0012486042c1439022821743bc9228de50e6e1c1401a85f8808b06fc91f4001a1de01140859201248a162c2a3838d258e09bc000816125210e3639786f08217011487785470506408c085933a82c34c2439940b3a4021a3c91f4045a1de151c192863f204620543218045016648f4a7c92bc816743bc922908f0ffa1cd43fb81612391011692290ef0c86472440a83250b16151c1128e4901f60114a2694ff058a0b2c1c685eb24020cb434586f124aa1cbc39987ef0c7216aa022c81501f618fc8118045248a43bc32191c9064a223c54785eb03c602cc669814d0b8e270412a9240911f491487786f10e6a1fdc16592010d1647248b7924490ef19140b4830a8c87205431f9023064a190c07d82c9111e0c54a264643a11e491440a863f064a190c91e92bd29fe0b1cabf4643a1de1ff439a87f7204638f432148158c7e408c8cb83270c870a0c90046399cb618e231fc815248918e631c863f0c86139a40ad0ef006a151c45f929082c3205443b816104be250245fc7330fde35ec91f47bd94761ef456248ad810a2f7474148a19a12514c9a246ef8a121bbc285489d802e39e45d28bac9133142428586af2b91224e0309455093115162a2847090c71b3c47c4441817e15720b6cdd904be115a095c2872006432413f914f050a46dc0958de523a504ae39b8705006a4c3c8e6406b830201ac4de865528e22382035c06b04c6238c4e889db001a05b42b986a90b361804095849112960ff405b843082db276c4e8800d1cee04aa035c2631cd6238c4ed89d100d6378c228409782e62274a0b889906d60a0c449800d26e6025c22a87b7085d025e03c817704be19540b6837508e2025c21884910956218a04bc173008205dc0068097088203da44ec89906d605dc12f86550a1a11cc4e8905a91331a74449c17704be195403c8041024e0a142e0827f0bc204b4470849d1201194e370865281c72f4c50f80e2911f02d4adf488d9f0e3ce47da86111f65222e55c89fb06062ad2353c6dd018a1a9a441d35d0965)))) (q (q (ReplayFast.packedGroup 6 0x39439a876b02de4024322830b05b2551c16042ef84ba18c481d83d120550aee0ce86b5284207ac05d42b7841652c2116c215018a19c41c44205825a39720f3c0c5079213c43aa82df103506660068c8326a621942f44183a8f615b41f08e6682a7239c7cf83d11f61051697d8233054a00d48134141811e1bd417f8018826f1acc232846717f5023e04783a30031023e142855304fe023c22a9687030604dc12f863104a606f42e18c870c9904de142855304fe0e9c0a08455011e5aecb4385b91a8a196c006816f028a054c1e78e850e2e04dc63a82bf177631541a24153801a01945c08bba828b05bcb44864904c5050622a808f0aa60e9cb5d96871a8a196c006816f02821d643cb827f04c615cc6d393cf072a2224a9e408f93a216e41d189db0cb6003422a855302de023c3ac88db034604dc1b28bcb2a1a4c9c15d914a803b00740a983be811f154c32d89d10746276c006845502de0a140478e412222122c15d8874811f154c32d89d10746023c006819913a2196c0b7826304ce05120ccc16f0ae6369c9e786a9072a0abc15b892a811f11544ed89d1001a05bc3cb82630dce06649e786a9011e276c00688c11b4e0abc94a41999cee08b40cc418394fe35142fe9294828b003422a83a306c2276a09bc14b0aa64c4c20d8145252a01245ec8ed90a1614245dd81c1026e07b43578025264d05160b781448297052c2e080188297052c0bac4210031052e6a2816f05a60a140eb814b02ea4a545fb89731586085c5648ac5252a05bc2d18ab9153a19fc2e688f12746136c00841758296351414281d702de0b4c0ba8bf7158a25cc55c827f21762a74478867e82eb35140eb85a3177605d44d4899d12e63d244c2847d26ea173460b417583ae168c233801917b62e8c5628857163a1b4c1a99375179a036c529414b8cb605bc169814b252a5a1c3ac8bba829705bc169825f06e9051e4d689a709ba26920a2c28505a1035e0a2821b03d20814b47839d001a041402481750caa099c879857725ce04b4248811b0ca6348c26b814b08aa12141d493cf17c6060c1778319196e0e4c06b879b0f3a1c6c3c481c3031e30d47508c8e81af269c1dd8c3917d630bc61e8c350c460fac1bc81470d9e063c32f80d703ce01645a143bb8776325c6458c8107d6035c24f43bb8dba4d7467c818f16d50e4e56e8aff26ba2ab218cc6210a0a1f743c4831909622afa18cc31909623a845ce431989622f220c1c14502ea1954b4780490296124430992e721e607a426b800d0ca604b40b9821b03060c647844183828a05d432a804925ce04b4248814b2d1e184c87981e909ae0034329821b03060c6669182ee8307403482090470be21f2c7f2414b825a5a3c1ce92950009051619083192d1e052c2398471082a0e4c00686550aa212440a28d23030638d20a5c14b0092010c0c0414bad1e195497383bb04ce052c39343bb801a008400e924686330c8418c80fb00925a3c248865504ce348c2a8919f029612140c1c5670e91052e024839d001a001412f89db0306052c497431f8a96207a18cc31907260c7c9804393acda06021c6c54b0ca10d961d08fde869302fc0e843398c320f12194d4431c26338216dd4dd00010ab69e781ce85470d944a8422d82de2ea20d2cb030bc505e62bb8eb481eb05bc84e40898b021952013c5f119cd0026315949e800b00140008003800600240138089243e40643448d4524450226035868d1a8a40e2013c009000608b405080270d1a47ac248864513910026001922524ee01ac6a28019207e106c0df9265010e22d48874003809200242a98d45074e124420d8089244a49dc81f927124ca06fc26484eb0f8e1f3c29f870700061a6a044c0090092154c1d3841b0922351411680f5137a022207cc1bd0f4d022628a880310121ecc3e68089207240d481b84c90be211dc25884e481131454405873910121f346f2808881eb00240248553074e106c2488d45045a097c07c81790c8a1454404880b0f9a1ce40448f6b1bca3c12044d1072212440c9498ca2801308b40048027837a124407c4009845a009c004927b07d20f447da925901ea18c2004c02724fa49dc11691f10012450c34e825f1f6a05a4044910f147e00fc7f79629024e5a1c65b8ac9174e1b140df86928113002c0968133207e06fc50840278d3a08b401381a504be223404486370c8a21c2044c049045a1a7401381a504be1244973888d0112145440587391ed644241e990f90fd60cdc13396bb0692174409c8c9f024e04b49498ac8804f08b400485770c8219541f483d10112012464d89f718862dec1f785190f1617340628c790e124ecc99785ff052a099413182d1051603ec17483c1004e107446d422d82de08b4035825b04ba1244116816f100a00fc15193410e6a1fdc1f4927b24e65b1493742a39f6a3ec47d685f1039108b60de825d0f4d069693d910b0c2249e2035c8a30f210026128849100121c5c07a806b0b361adc39041799eea433c8f891e90bb247aa07ccf8721c246ec912921d0be21f2a035c0f900122384099871704a612442cd8acf18e201ac985869d1a6501ae099849101120e847068ad72bd605e4a51894315fa093428588610a6d0016000806b000903e631b8717137901ae128806b04aa26f2035c06b04a20022035c25300d6094424888e10596) (ReplayFast.packedGroup 6 0x124c1008494855b05bc210841708d64d9472a41d382de00240b78e790c3e03bc2b482fd03d6074ca0b89ba83a739e40b7856910da192401186d9082e3952071c09702de16e42df85c108ee074c2bb82551156510c9ef81f303d607ec4948c8304ce1f244ed8e4b01c5074e04b85bf0b7206640e9824b2b524b7415682dd82de0504210837483a705bc131819982de074c12f86551196074c04b85c102de097c32a86e726a616fc2dc828505ae161402080610331074e0b782870aba0a1404b85c104fe097c129807903a60d9c23888ef082e190c24c84930bbe0b7437e8e2711e20d82321c16f050a02c21b3c0b106e9074e0b78287012e0a1422a814110ea10ac1b3929482170a140e940cf8b82025e0b7809713a20a1423986510caa097c12a810b019e17440b785a31c9a1a1a067c923019d042e14284730032274408582870c85194604b8473050a2eb4143827f0b76006455b809702de27442398bad050e0a1413f85bb06ea03d400c8651025a5152328c10b00c2591204bc473012d16f685a891a8b6f1bb432386452501025e0b785b70b7a025c3708356812f006404b825f0c9248c204bc019156e16f44e8816f050a0dd416b85b70032094c1d78097195226ac84d46438bfa0e04a6e9293221118fe25f94d28c73009c86d440b881637e418c40c184b6097c31c81050caa030231cc25f1379188e35889c4884b0dec06284248c43172c22c8d5e8baf08544be403d8b9a19ba01dc5d7007a00ea15dc0390305003600682ba8c3700343bb4365801a0d9207bc00d01ed011600680448c1b003460645ff801a1cb22fcc00d0f7d0e0e006838283b700340ed4367801a0d9a2f6c00d0f6d0eae00683aa8bd3003441345df801a1f9a298c00d0a6115be006856e84ef003413b45d9801a30c22ccc00d0b31174600687628b8f003438045c3801a1b1a097c00d025d16d600686c281cf003407345b3801a2bd22d8c00d215d16ae00688588b0b003484a456d801a2fb22b5c00d120914fe00689368a6f003446f452d801a367a294c00d11b1149e0068c148a3300347044515801a31d2288c00d110d141600692b489e3003449744eb801a23fa272c00d1395135e00689ce899300344a144a7801a225224fc00d1a71122e0068c5888ef003448b4447801a2312216c00d11a50d5e0068356881300344244407801a346a1cac00d0729100e006894a853f003414f43eb801a24ea1e7c00d12190f2600688fa878b003447b43c3801a56821e0c00d0ebd0eee00694208747003443f4393801a219218cc00d0a6d060e664885a81cb0f2c78d404b8746012a05cd303095502ce00685290a5e0efc6b6844708a500b607281831f0200b40ba8f8e805b060c7c083191dfa02e404380e50a763e2c05984151f0a16240168f910d1216c43f68491259233047c4402d86320ae4016937501ca060c7c080b3082a3e142c48efd1f16540c38387f5104a3e42059c3191dfa3e2c05c808703063e043dd8f910c8212447c485f101663cc218cc0b9010e039418c8f8117ce32747c88f850c820a1c7c790a31f150c661438f8f0bbe3cc205ccf3101ca060c05c8f808307537479840e59e620394a6e8f8081cb3e1c1c98f910632039415c87fd0e6e060c7c543199f0e05047c783191f0e3e441dd8e5281cb0c64072825d1ed90eee2a3841d1f163e1434492d10fe61fd43e687390ffa0ae42488f890a061324ab0439382823e3a18cd15d1f0d060e70b8efc8173204436c86a51dfa3e3c05c8f8a81cb3cc47c584911f223e2432286890be24952047c085178237bc2da808f0cb6039456781bf1af222d2042c421120e249caba8183010a226a177c16f04c503ceaab80f28387537486a4027804e43a40e181bd1e62009c87486d905430fa40434027837a3cc417790e307ca0f4c1f482a121c243740438fd90fd6327431b833721be439421a955f0f461fdc01390ea85df0bbc24882b885df168c0de8f31020a058c87590e50d3a1a2415081d7217e28441f4818104ba021a150c1bd1e620f941f490e11022021a0e1c14121c102e604d8f84810f021c8df816f245602e40e192050a9a439a0e1c0b90142021c8df816f01f2070c20a856a83870a8405c80a1010e46fc0b781c285430ae405c80a1063102e680e8087237e0a8407c841907260ae417781bd02a23e340b180b9021d0e4e05a964e85430a8490281bd010e46fc0b7922b1f1a439c0179219244e55449164345842a069218cd0a70a59021e02f83011059017e873805f0386021ca6e920480bf0a1c18083191f1a439c017922b0a8e4a4439a87f7244e48b4480805e83ff058c15c4087868a06f48738f8d0032106c21092192442021c06d827f03fd0d861688828868b0a1c80e4319837a0bbe90282a1a9ba439a0e1d01d020a439c91580f908aa070c15081bd193a31ec7c640f981f2389491042a18a9a48120e1d38d0e661fbc39b87050e5e4b242a380352432026c043858901e6540caaf92fd0b625a44104818f0b96070c38e92b281ef01ec10f807901ed01ae03585ec84c33f84a6e80e5a04600147e780e502b605940b1900905de3c12072d03f2046039431b86410c8a40ec80482610fd6186a072c0e5207a00147e7903f1fc21ff439a87f70a2a1a2481c40e5800a3f3c81f8fe10ffa0a8481b87370e2a14440758ffb0c02)) (q (ReplayFast.packedGroup 6 0x50400285090d5e3f4c00d806107863594356850b03d21364af141f386962f0a02bc35300ad02f605e89d083c309f4246410d806604320edc1eb04ed07660bd85c283831a1429e41b58f6a275a0ccc52f0bd105860fa85b2800f097408b821b024e0d2423989d104b64d445248153000e07449458153008e06d20a5c36904d104d642587f081a7035c13c40cf819e034c087811388d61422069c95f019e119c1228a630dc61b945358a690afa034c50084e1021e11ac939881d02c2537488440d38dd22f62067c0cf0dca034c53440cf94be172c4af824514c64e2c500811314d61b3c32f813514d2033cb08847525ba18f452183a909e61eb46e041358c5256dc517411383562e94a0b846d03d60bfc0698a690c5259a41f88db7093205bcab886cd0d39034e52f80d30afa297c4af8461075237043d487f9109d034e7388a4306f218f423a85cb12be031c230824514c6034c1038a01031e044c98a81eb2cd212b453486150afa1b543108bb309ce214c3fc84cb07a610ea089c24514c61b2c37186e514d629a432f80cf2c21034e7388a4306f2172c4af8461048a298cabe949d271629ac53486cb0cbe15f43c640cf8b96257c3e1877d0f5a37041d48e7114860de419c409786f60b84171887a811f008c047809704fe0a1c2dc85bf0332135c09a80cf072a120ca9e814b2b59033e0cc82870046033c1778097026a023c13f85732d0a14640a5841b03b5033e04b8023033204d42df85b9050a0a1c13f808f02de0b5c06785630ace252429b840903f612443f89230819f0e542dd953d02960782047c023050a05bc04782d7038203ec04b85b9050e09fc0ec89770162088406786490ace24f4339829e819f0a140b7808f05ae070407d8097033204d406784eb0b7e17fc3e482671d09033e0cc89db08e231a4002839d1ec5023e0cc8097050a0a1c13f80cf03b205bc13193cf01a6276c23881db073a196c08580051a2a023c0894135826a012a0edc4711781034e0b7828503b6034c06a84c905ad076e0b7819904c64f3c04b82850f9256c40588c8283a7562c0e941d9812e05bc13f8287050a16e42df8023033255ec0ec81db04c64f3c15382a903e6144415684d3213e0702156c1f5012e1ae419f9121021610aa154c38309b10a9e04b841b082e2f020edc0970b7216fc0ec81990b020704ad4844708360fe420b8c69246107666418023033251c20e9c9830bae1de20e0c16f02db0a141688022829707cc9de839281ff188c23384631385038e07189f508b631da071c46708b22782042c1c3239d008e0718097010a153c0b7819901fe56ec324861f004644840fd8e6b2c35008e04280ff0c92008c071809702160664918410b873a05040a58421000903fe0b78089021602142a780e302de43cc04b826703b609fc12a8023270e06642d1852f06ae0a14365834301fe4a540b689a7133626a44c2899d135a08641a792c082db05bc07182870b4605b45ed8b1b17262f4c5d18b87018a380412c87bc82db02142bb85a30bc620043c4816d163e2c341218b0e82db168c04285770bc61ffc386816f018a20640b688f1051228b20b6c5a325ca173404285770bc61fe40b7890b0cfe2dfc5d38b8d05c212a2085c0e3072a025a071c023010a153c071816f293e189c312839502da0b3c08594d70932006c2da949d0381042e01180850a9e038c0b7949f0c4e18941ca810b02db4c4c0a5410b810a038c0b7949f0c4e097c312840304fe1b94142800904ce43cc33d8373293a23c2071c08504aa008c0b78e790c92187c17c80e3175a22740b6850d1711038e011816f010a095430f82f904be192413f82850b82038c98a86ad068603fc22b83731712174447840ff8282052c210800281c702143248e7903d6087cb429682810b0a14011816f06c209fc14380e3012e066494a826306ea1aa404240e382de038c07f810b092e098c0b3cda7039d042e13f802302de0d8407f807b022e01e4153850d11e103fe0b7865511c2130c5178959147623f450940e3804605bc0a0814b1f4e0dd2011c0e303b203fc16082bd0bf6059c12a80231192042c0f982dd09564f3c12981ce8047008c0b380e301fe0b04295816f03a6087c2ac402381c603fc0b782c102ce095432a8199057a008c641934d0217148c295810a8047059c0718da70045059e07180ff058214ac291827f057a0a14154816703b208020e9c0e303b255f4100416781c603fc16085fb0a4614bc29582bd03b205bc2728167293e087c73c874904c6039c291827f050a19320b3c0e301fe0b0415e85230a5605bc0cc934d02170a1413f897481ff03ec98080e382de038c0e982ad02ce03fc085824b058605042a983752c06141c47a42c381c6074c15680ff043a0b0c14284790217038c142844502ce092c20140ff81c6505c1b380e302ce0bcc15681d3119203fc0b782851c0a20b207fc10b01fd0d9e07182c302ce0bcc15681d304960a141b388c9088b19a4b4e4367850a4c2c2018ab7039e577c236844501fe3812161c25302cf0ab4071816f03a6059c23b86af05fa4f7c0aa826328aa2bec24c4167855a0d9c464816f01c6074c0f481eb03da0bf435b826302ce0b0c13f8285068d11de98a80e286cf038ca0b816f03d60bf4317863308050ab6071816f055a2f64b43886d0402180412583948403) (q (ReplayFast.packedGroup 6 0x3d02040c3d31f71013e007825f02e9003e0288175219209ac049812b23a202040d5800f200647340df91b704f6453c2c593c50d12474a007c27d0506003c8a791b70832471c8e6879f0d1e00dc488905d0e86013c8e59187064a131c07e94ff0c02094ca21848e810301440ba80930102400c14191b704fa453c09591d1219209ac8e791cd0d1e0fcc8c38253224602641998419238a0ba401b839f2b364a9c19291cb0e5e1d6ca7f4099a36e47448e6868f2192471c96887f50e720a92040c051239a026413d91b700a2024c09591d10d1e432401a845504d6473c97f949b0e6e1cd439987050ef61fbc05788790102176c9d9835a8133432401a812b23a259748a7409380a21cf2033c4d7078501460ba817300a203dc049806701321074b4c8bd913a1026606b89d104be0f8c1e584c323b6043c3cc80991069035e033825f07c60f2c25b84bd21aa476c0fc863108ce5a1c4ed89e307f60ec41b2406784be019c6c985bd02ee3aca033c25f01ae2744021810b13b6236c0d18759017e06d41df85b700ce174c1b2406793b6113cb5481f5080e1354245937300cd06d62ef844c81af18dcb438bd9174a142c28481e90d5a09f414181bd068e2ca2049c17502e606d412f809307c6478a049c17502e6014404980d7036e07e612f83e3201e47cc01a883923f5035e0db854704be042c2ee900f0732140c1e5846723b6526c31891932d0e035c4f7409382e605d4021825f083a5a6404982a70c6207e42ee823683f310740468c60836f097c0db41b584be06d40dbc3e321a906d612f83e302ee403c8fd86110d7905de2a3882081ef097c8f891ed0a76433c32091eb0d12590a028c17504be0144021865501ee105464e8575092217b425384a281ef05d412f825300a205cc07b90d521b2434c85990cd044e156c14090d081ef05d40288173079a097c129822501ee403c7f69013200e40342ad82810922402a07bc175021605cc12f827708aa4e3439792c902ee47cc2db91e1086e0f44389889101ee557a0bbd38d0e661fbc39a87f7013627fc8f3868909e905ce0ba810b02e647940da80510bda05da0dac175021647bc12f83e323f105ce0ba825f021647e40b983e323dd05ce0ba810b21ae01441e69011006a47d413483af08aa097c8fc85410086094ca4391290ab605dc0b9807907a2531497f8e37112246343978731036e237496486eb012a15fc8ab85132a4905de12f810b23f218c41e891dc82eb205c7b781771eea06d40ba8f7c836b3cbc0da8f7b0a8e168c7bf8e470c82590a0dac1771eea205c7b78811002e3bec0bb8f75102e3dbc20a8f7901363dca0bbc1b504f605da0dac1b51df60a0c0bb41b59e5e205c7b781411efa3d1c2c58f7f1c8e4f120c8c1bb006653aa0bbcf7f102e3dbc0a08f7d02ee3dcc7bc802d1e5e1e7c01b86f709223dda0bbc02d102e3dbc0bb841d1ef23bec0df88171ede05047be868f1efe140c27687cf0e72379479741779ef2205c7b781411efa00b43478455011a3dfc34e89d70c1606d462385dd1ef61fac37740f78412144a073c5d30b41026604c812d1d125a3c5d584b711c1026604c864b02ee087c2ef936e813305dc0fa80f70132039c41f8117025a008c145850d06e104ee09d8c25032212dc60e41b18b02189c32b413b82765a3c0c88c1d0972043a0c8c13b137e06c40fc819105820c5c0878ae5167e308c27c8723018a097c2fb881883f306c431a89bf184a4e0476984f9047a2cfc062874f184506c661184f9036204ec28682c1270106c60d88629027656dc05441b1827630940d88be50c322b946138b3f0b9a0de432f857d09cd06c61228c1e831303140c4413b8276043c25f8c20831306340c48322827704ec6108c230db626dc25e84b1184a307416087110ec20654aaa8381020a38140fc413b936e308c61089bf00de11cc59f81b104b615f461283dd011a0002054c21b174226740548ab904122e8c09d85cb08c2031c15e8ba709c61284afd421b82762e8c2e5899d018e086c5d3850d145e0b0417c421b81522ae410d84e1173e091416e421b84360b765ce82dd11c25a3c25c8a2e85bb12dc5ce421b82762e8c4ce80a9157209145cf818f0436238416e8a2f295a4dac0a783a90d5e12ac6e084750f821eaa16ecba305ba267210dc99d01522ae41048ba302761184b47948f145e07ac03a96690752144a054cb99043652745d082ef066202a400688548663086ca4e8ba1133a04ec21a8023174622841f680bf09ed086e10d8a2f02762e8c2e5899d018e0be65f488e085df55f415e42e386c6136a09dcb9b05c62e8c16082ef04365a3c09d42ef85de1b940898b9885df28bc25f8ba085c72e6c4708ba3133a2c3c9b38a2f097a2e849b68b988437045c5d08007024e086c419885485bb4d9c58742bd97420af4161c4bd11c104ee5878ab9174226742348ba71d3a1f5c3fd84e30db613341f494a88187138c9a287d5100e1c6c3e9876d0fba11a436883771d2e3b140c68a570cc21dd405186910be604ec21280c308bd0b0611c82bc8187030c45642bd80461b849b9966b0c9e19a4335829e84730dac0edc2390dc217e434c403d8dba00f20acc15903b507668a581d8855b0d7420542a982de0a2a153c127085909de2d192a2833314840cc426986623f0a085c08f11de2bec0858043073a) (ReplayFast.packedGroup 6 0xfb420093db11ba0994b2482491c9a36c204bc097020e0a42061c3ed07f2049a00fc1d1017e007c0ef960c812f4d143ea871b042e030c084937e80b35a343e9932f0fb21f742e693a315b61b6c6e384cd2692206c0158cc706560cb42128059012e057c31d830b2556556a11bc085041a082405c968d035602a4a0280530696076c7a488e911ca1c2c72c4209a52a02a4104820f85860212104c2091476021410793b10f0e1f6411b82c117b508de4d4821729223a745e68ac5176208a60ce8680841f0d2c0ed8bdb06a6165c1a08ac4841312fc04242018c7e02120a6c19d029a075a0e1c4bd09622384aaa8bc8829b13542488430824f25cc5628d091579021604283010402269c5e980b9010a0c0409390b1163203142e6814d11c202a410a942b18fa15f45d987f926ba01bc997834b18e632dc9a6940e824f269c054821517a602e409385d50aee4d7458c41278696076c65b8341225902160428bd30172269c05486dd041e4eca042c08517a602e44d3807514720c8447080a90afa0854114408597a602e44d38085163217340548215106255143bf8577265e16a440d4085810a070c0938201840228e2042cbd311c215f4037804f073a097c04241c3841201bc02783dd0386097c104c03702ea06040b18a38824f02a432a89a717a602e42bb812715860824114ca1f2a8908064d380a917a61b7405c8201170a0964107c0c51631080658c89a717a602e405484c311c20b0403a820f0b9a1e2c0f393ff254a08f43c294bf276a07ac65b9451172107be104837e81734a5405c96cd11c102e623380b9096e268a05cc467252a115400c89ad0c6e5a1c12280a92bfa2f644d285090a1625cc35781eb0171079e012968f034f02a45d78bb527e20a6c121838106822e3a012c10f004a12fc5d7402581521b7400c810f018a119c40c92a50f0a597ca4e8e04804322e424a4019804a008c5d28021004a1b8c1b5846d00325ae458392a125c2069a0e5c59d140259e44fc41a7a62a1a7c0f59338804b1b8c34a86690cd6009414f9252804b1b8c98a81ed03d62e940d386950cd219ac34e964b03de36ec9b9853500421434abe828304f6072c0128eb9002e079c21e863104c60f6c11b8200804b1b8c98a81ed03d607a45d2850d2afa081c34e834b26e6008422a84ad07620ecc012843d0a52027c68283a50b2615520e5c251039608a425683b31256093a114d3cf03cf114c208862d150612520e5c51f067a15cc8cf862d08a5069e010846d174900865d286e305fe11ac0d380210b8250b41418412834f0bfc24c942d174a11ac17f850d0dc655f42e0836b2b7e2a0c209418b9ace587c630418989c2199c1bb95a509a217c43078803258e1ecc72d87df101a502c66d876f01da072c1e3415d811e592a06fc0df14d212e40ae40df987e2c7461585cb138e045c57082090312310c36780c701be302c0c68661048a4dac61986ad19fa51045f783150b69062661f8b1d1856271c0c483ed1a121ec43878c2b0a1a271c0638c3f08c2206453441898b8208fc17f929682bb091461940df984a3abc61281a70cf213641f6832518863e4c0c48ae1126a580406f82d926f1037e4e38209187e1b3c5a380c502762c7461584611a12214c0ae96592c921ec43d4955b0e1e1fe439f80df2cea4aa4a724189938e30fc1328b4726921d4c3d78d0918562c7409d41438e4a17344ad80c506f6050c384870d265e1ffc14b85e7077a0b8431d8bee8287256c0628818812f1734062837b012e079a052cacb040e1c942e6895b018a0dec180867514d2290c435886702861864279818b09d24a943a885a501be0384052818882871c942e6895b06f629a4521861903cd028e47c8a4b2b7101c60388f93135501c60328b890e4a1e3c2e6895b018a0c041038acb13563abc051829504ca2bcc03880a105be063c4998c3719260d4ca5c40a3840e17340628753265e1c343fc881901c2357c03792370cfe29a2038c95b15960bbc05180a513563abc103806517120d7419287250f1e1734062837b0ce60a2c2d182a7072a11ac2ab88b305ee1ffc3fc870d0f5e4cbc3dc93fb284a0a5414b8071071e16449a7822903121d14191845f2562050c12342f78e4a17342f2961910c50bbe4d58eaf1596081c03283250e4a1e3c2e6895b018a2e2406f82610e1211ac99787a911660a54a128265269e2bcc3a582df0f4a063ca8542df8b9a03141bd847f01be1c24386932f0ffe0a5c6af82df17f22fbc2c78c0085bb10a41f58432857b00dc32283f4854f023c5d28281004605bc04782852d0e5aec2858bd90a1207a4356827f068e0a9c4368253049639e45949626854f0b44144d4ff09250a06011816f050a0e7400282d68183098c0608005073a0a02060c0c120ad0a0612f8e228477369411d40398d1200e4292851b15d909de347868d04d103e685480f90d1a1a3c942426b8612043a11bc2c70f41001e0038288844f3b149bf82992b21089602883d323a904a60c081290791086e29895ea83f3004c00d8079079101ce29d8073178d07d61f28174836f119c23189ee836b0cdc3f541a38d16021a0bbc50b1c6614220b9c689104a146c92a412b85e25ada07ec21d288902661d182f681030264040925a81ef085406e80df1dd601d40638a1c81af09144b2409987d20f447d0409387d2))))) (q (q (q (ReplayFast.packedGroup 6 0x12dc0678a60820f172c95940ed86d20032070c1230019035e1b5800c812f0634367846909c6025a068cfbd03763c3a066c31b0019031e2a2847281870b4400640bb8266003205cc07514d2596c53e40a9836e325423289f2814f2c745af408b88420504140408585a60032039d2c92ab9015e16b800c804b043c00680251c1a25ba012c95f004a01cc4b3895500ae3a82039c00d0116145c042896f004a25544af8ea10efe4cbc4ab807312ba2bcc1328aef12c62c740874073810a25bc012895512be3a84045896b12ae173403996cd12d9022e4b5808512de1b3c4ab85cd098e00944aa883d1082029c4b4800d12be081c1a98ea125ae4d743c3877f0b4e16943d7932f0eda043c58e896301a22bbca12826501162bcc21c895d0cba12a42fa8334814f02144b7802512aa014c4af4085803225a4047866d2cd612f44b640738efe25ac36784a90c2e035a019c19d01760eea012c00d06d232cc087401f9ab208742e394ab17b20ecc2364011816a0734168400d815200cc470800d293a009436e8011017201cc0428075003e596cb2f87870e1a112a00fc08502b601cc00f803311c200440128353157a221425c888b0a1e029a042c00d00662384372936b00e60094008800d003228cc0fe965a80e701cc042401f810a00cc470800d0032007c41d8bbe803f0044012803311c2003400c968f147e007c03a86dd01720854063965b0972144c12c8bc9075239c40fb408580662384012800d003200440f38b1080e70034019883b11c100ce01986370022009426180731466221425b830117124d9451a4073810a00cc012800d022e01cc008800d0032030c442965b060a07da061c4b7014e15f400880b9042a00345c188d511a22af4182881306a63a8488c95450c0a181c34487870b4a1724122872b264a2ee43d2955f08f501ce0068117004a02140198073096e029e0088bb7108a2afa042c0330c6e0044012800d00322efc2618885096e28fc4398073179100ce31b8011004a02e410a800d003200cc261857d147e045c042840d0b9a59e4aa2806f0602125c4394085806600942be8025002202e40068019042a4d7458f4033804a1b7400880332cbe1e143fd84c30afa31f45098011004a085405c808509fd00ce1a98011004a02e410a800d0032130c2be8033022e10342e696792a8a01bc1808305092e2ad2019c353001a00644fd8a2d1f260242012c02511c200cc2618a3a80670094470800d006601cc25b8bc4810b4db40064073862a087c96e8e8926ca24ac0fc840700f616ac4264033801a00645ed8117158a0d4c0ad88e10da6004410a8b87070e1e1c3c0871f0efa201c25b8bc5048a2f3432f93cd09c2063cb08945b253a4f0c0e280ed25fa00cc1b64025801a5a3c006801917b6007c5628353002228ec03a86d3042a2c6c062965f0f0e1c34b6680e0803f52740064011933e007c006949d0021007e00680a9003e084400c8f49135226b436783890f0e1ebc008800d003e1b944d480b90226523c4d081eb0972268cb3483a927f6261200fc011001a5a3c4ac4011802202a423e800d00323d2447089a9017215f49ae89848023003408b895909862382006c20f002201cc4b9802501421f144cf801f028e5834006401f803e021410c80a8803f0824008807312e626142e687c5135a009405080b9010a5a349d18adb015a1f4c2d286ff265e4b1c39d81d10152256400f882326b60c0c14a8293019a4aea039c0a9010a0b0c0088085041202e402989ad011e076c0cf834b1162269202cc5cd041a2b6c0df9356804b02141618011004a25cc02c89ad010a082405c805301510166008802512e6082405c8085011e076c0cf80a9069626943798dac804b004410480b9010a083c3e289ad004a0d04054899b069e50144cf8229028d00961048011041e1f144d680b9010a023c054899f017e00940068146804b4114a02401f80221f144d68209017202141a79405028e267c006c00d1bc10046008801f0582238200fc4bd0109004604282c3003e082404280a900224fc458f823709be070c5e8401f84120214054801127e212fc51f40118022007c01240118152021410b82090db602e454e8ac90536597c4188e0511e201643478011297a1a8c3ff87af0185007e0428209003e0c042208b11034e0b0a00fc0a9041202e4042801f104500960128073014e2a72039c209015220c43c287fb0f0e1c3405c80850db6518c14d849b0f1652f436f8073147d029e0548209017202144118b1f1426137426084b516222c5c05388e0804b02a40428209060200942e285cb0b9a2c4c0c98b1f153a284c1818b0b0c56380c0838ee506960d3c58682b5162217640cd81d702c2149c1fe95e6820f021426e8b17162206749ee80bf278e0fe4244861b25c6107c2294025810a08240128a9d159227ec4458169096a133455f943500210096083834b0049041e0548085042e082436d80b91dca4ed43c387850e1a1fec2f3864711c2041c14d878b02d228fa083c085163e284c26e84b516222c5c053c00d1629009618080a9004a064c58f8a13069e0c0c5888b0d161602fc0eb862b1c9a4a64098811f1c06029c947813d046209541af4025810a085c10480b900b202142f78209020e00941aa4107841202e40478201017e075c098830118de4ee40a682e32af6) (ReplayFast.packedGroup 6 0x4e404b8ab3097e033c514409796f2265c08f834d1dca137c5b784bf096228a4aaa8b6880db047c09c814b00da264c45b88bb155e11942e7406d930604e4036846902aa22944548aa306a2025c2718e9d143200343e987d506421db438d822682ab4fc40aa84dd155612fc4fc955502c312c4554406d931201b44b84155869e3b920a5c0cf01c212fc087411f897a047a09cc139167612f459b814b1542045c2618a168297261c59c814b167a2cb4597835302aa04e459d84bd166e057459a8b1d2cb62cc20aecea10f0e1df438f83532786198cb08415582962cf42708b3502722cec25e8b37048a12dc599414b82722cec00c84bd166d050e1b49612827304e459b82c1167a00340a18a171672261c0cb8aa127e22cb20a1c139097e2cda09cc019167a04e4a4e8aa082732cb459c898706a62cbcb2d883b1661047e0198b7a8117005400d82710bc1001e068808b15620dbc003408b81a2022c1a5816081172d1c0458b7708d25014b2d84b109be2d545af8b6716da0fe4a0040e586d60064069c08f0d39034606884bf144d034600684c11c1a043a045c00d0066265c280815c806700cc4ca808b09820092045c03313160034045814b12e1022e019898900db138c1a9806d280900ce25e808b00660d245aa4033897a2d5428084b3097a289c5a38b7708d2022c0198b6d09ba208c0918dde819f065c006408b811612f4558408b81162d1405cc46500a5022e9f884bd168d01b623189928053002c7ad80c30b42574a00ec20714022d8c506401794d2283c54d936114b1002e00b825d04ce43cc00e80570aa2002c37296bb06ae1a9436c84fc8017007412f825d001a002c943805706ba005c11c8021011e099c00e825f030218dc12a82d9297e510c0fd815529ae00a4560845113b61da40368549027101b611987350ed60c2c0cf40298d4a53ba00bc00d04be007412e805705064a1c13d8285069606043f5808b01a6047c11987330fde03441e9806d0d4a005c014811b08d605a405c917122da19140b940b9804a0f9499e8f55017219fc067406d81a20f941e9825f003a097402b8283250e047c3f5828504f6022c0698085053215dc8b5925900da425a068c11f0fd6097c12e801d00ae0a14141827b0116034c9438085053215dc06880e502860f2c3328f4c82873d440368fb481cb039478f40d1823e1fac12f825d003a015c142828304f6003404580d31d324a1c0428299030215dc35280d11e42026c78e40d182ea059401281cb037603440368f52823f1fac12f825d003a015c142828304f6003404580d31d3206042bb86f915820094352811f02ea281c0e5411f87a6046c88090fb0eca43da069c01d04be034c7ee83d31de9034e06983d31e1e3c2401c8ef281a73f3481980392059022e12f801d1502291c0458f0d07a640c2045c25f01163ecc1e992568117097c35291770ac222d2036c54b25221cdc382872f258e0aec7aa933d29ca53ac44086851d8a1dc43fd94a8803b095412f839d003a01b412e80d30116001443696870dde18240fa408b827a034ca8d88110d4a115400c8551003a01b4077825d1d0a022c024825f073a15dc08f81431156127c28a81fb1c4e09ec0f08b29005a18e41e9814c828700645c4878f0e4a028c038830702661b3c0f98661040e4d74052c1430149047e0ba811b844a0f4c8ec90052196026c8ee40d38aa2124400e806d01de14dcadd804901a6121408d8c8281a71544248801d00da03bc29b95bb04be0e7400289db0b32320a036c25d003a546c13383f101a6047c036800c823f546c045801d00920e740cc86a5090a131407d8121023e0dc40614199800a06644ed40d384ce15442488049073a0f3c1ab829f293e302407d8159090a225c002401d8aa212443f58337003a14b4a8d808b04ba030c8798603053e0fec27e401d8ace034c3f5801d2a36067405f800b2b7d06762b380d304ba1fac0ce80490d2e546c045828b020200342a887eb2a36022c145856700da30b4014842e82b31214282406d8922546c3728113036a523c0f581ed04be0564264825500d90566b5d88110d4a1544a4781ed03d2027c372825d04ea0d5a014c6d90d4a154412e84710052021406180490922048429684850fd643cc30184fd053d00a623886a50aa2095412e80290fd609e46e495bb026a15940fd80d505fa12b428e8158805311c400686d90d4a154412a825d0b0243cc1338029026a114c0fd80d51156069c0acc4c9092900a640884710052097436c883721e6160400686a50aa20e740ce81a709a61254096804901f60b2c099822100e624f419d891880e718dc8798435001a34341d5815900fe0c642f582b3033618e411994c30e5e48bc039921a834f124479380e72b51067e1e9808f08ae21bc8ee90cb0d4a20448ea91d901364012059c56d030100fe31b825d04ce160c12a825f05b20c44a5f9387001206740fd8155011e0034157829f016611c44ed928b15820e7401f8005046a1da439a876b061621bc0ba419d84aa097c18894bf00d24642022c6d707de29b461d40138516004c00a8045049d066e11184bf15a5064e35f84f082c304f4066805682bf097402b414da422482480b809b2419051e150802c827b04b4006413193e626044f78c672d19049eac18a96806700cc0ce81eb283504261ae800c819f)) (q (ReplayFast.packedGroup 6 0x18c442894f9004251ac103825f09321954003806f00a2006405280650e4a028c4ad8acb00e209842e686cf0cea031403c81af1766037c6198bef127233f2052c0210123094c436408995ae163456a9367044501f622a801915ca04ec087807d0612318411689d480fb01bc01940798e4a028c183895b0d9e198411680a480a701845e04021a9f200844e884732536008402994fb0a723a6416b81d306d60d741a580850a4601bc02889d108e6097c003807d02b6195403c407d808636bc9a98631058a0c4caed4053804211cc4e882da804312641298053082a184c16b817d06ba023c02183a10a7e008202dc04300fa1afcad8882e80a7016c0ad825f011e014c129806d0caa01bc0288007071a0b5ca7c8e9906960dac94d81d300f301144de806f061a0e243c387d90e1a1e2c098405b80a6512c02d805d0c624d4c6d7825f0caa0b5c74c835d0442080c22e81a880db01bc028804313b603fc32a80a906120c1428b813700f23b4c041819280a7014c6d7808f04be2f0403082dc80a70b6c257825304be03fc03780a917820e1409b8305006753740274007800e00cc0298089168201b431495b7001901b6003805300da2d1a029c13d00a5022600384b9143101b62618a1880a7001c01980532d1e2d1a029c007006612dc5a080cd106900ce0298033019e047a019c053000e00cc160806d06ba2c3a019c0530066001c25f8a188067014c0448033001a0c840584089800e034c5a440539686001e029800d0122022418d80072c7a0342003c091001a014c0038089097a029c556831b01620d7409c936105325a5a053c00d032e022604880a700a602245114091814e003408380b913f2048c04840b9814e041c0128215003228a406e80b90dba3a840878dd3143a11ac065847b07da05da083c0dd0032003408b831b025a20d40898107096e2da2089c4b71551041e06e800d025a0c6c41a8107096e263a083c20b01ba0034096831b106a51c403780b91d421e1c38687b9096e2d349b68b5881bb00640538053144e2dec08b8ab106a60372053c0a7020e006402984c316f5041e0298106814f014c083821101721b7408a80a70cbe044c750835309c2063c23d858f0f0e10fca038cf907221624050877d0a86130c270865f031e133c0828353001a014c05c86dd117a0c7c0c490bf06ba04e2089c00d00a6130c558812316a9029e05384c30241029e02980a709862db2053c11501723a8410880530dba130c6e980a7022504860068053156214cc5b6411580a6130c4ca411380a6130c5aa41078986001a06ec01900a602e44ca8ab116f62d5406e8b5f163a2db4270815c81bb1b74b2f87850ff61e1c3d7870d042a11846e092df07aa041a003cb73000e047a068c11f16e90226068811e80a7014c090800c80a70224280808f01ba0a8c029811309ba137c5594113811203740898aab10860582089c0890a02023c06e82a300a6044c05c93f116de210c2588b688227265c271897080a70224280808f01ba0a8c05c84630226265c02989708227044c04482190172118cb4687dd0f12140404780dd05463b94418834b081a109c0a18a9f15560c0c33c84db022a27e20a1c0dd084e02e40448501011e0a8c9f88b2b16de0c0c33c84db14520456af582b10c1a0652089c089043202e4231968d0faa1c6c06e8501011e0a8c006835d063a022405c80b105ae041408984bf14524fc44fc4113932e58844b840dd81120b040364089811203740708b5081bb5274044c115042a044c05c800d063a02240478b51155a0d4c750965b0f0e1dfc5ad871f0eda099c32a90f30016037409c940b044e0994270897b09262dac243829e81bb003418e835d084e02c48638b270606288a044c11301120e04750877f0eda0d4c372831d01e2203c0d883190286502c09c8df906ba109c13981e91646453406e8303021d050e18e81b1101e0c6408a80b902260d4cb2d8b4b1d421e1c3be8467042a09946a893cd169e0e0c20280e70b4605e40d24089811204a618e86e50362203c15681e9291d022605c8115022604e41a796bb08d60224b2d8aa6822b044c05c899113160034a4e89710252009410f811501ba0222094c31d059e12e44c74121863a050a089c2c1022602e44cb8b7516ae596c41d8b60822702e41a581db132e2dd4372968f14522d5ca4e840d15660d3409c842716560c0c442811316c1039675a800c817302e45bc80cf81ca003205cc00d01722abc0918b52817302e451280cf097e2dc2067cea10f0e1c3405c8a25132608540678b7700ea2d4c4c996bb08aa11ac96f8b5c819f033c05cc67d0172047c5bb8b71001a0c6c102814f096e2d9205cd68f0171037619081190436183409440b98cfa0374557899301722dc206ec341022e01b45b840cf89862892065d687163a130c510408982721b4c15b87850ff61e1c3d7936104561dfc330846f069e11542358089108e26342e58107172e12a42bc857b0b4a17d43f1874d25524f44065826c811304e41a7965b08d6115409c866108de09949b08299019e1b94006831d01e2203c16790f30112099c0428357072a04841ff85a0819f22bc09c86d3056e1e143fd87870e1a19842379361069e2d7c261857d1abe28741a285c9001a087ca38812d0b4e01bc56380dd164a0a7487a409798320032036c06d1692) (q (ReplayFast.packedGroup 6 0x383405b8423083a0e8424a81030c0253fc28e8bcb00aa0e4c051856f2d09028e01082ad063207a42c3850b13b60bac0358aed0b5a49d204ac3ef071501f606280c90155012e01b8063055205bc187831b063a0944164807d2c9612542fe851d0096019e010810f012a0272025d4ff04e609c4009802100960e846bf8067076e56a204ec1ff0059025608784c31a6501f601b82c9092a01f4ab38481094501f6164849502de592c6a182b1056602742cf83ed04ca001c009800b0042012c1d08415004601f403390ed091e142405e815280fb34142b783b502de01f40359649036501f60b780e307c603e2031c01300c605041538fa701e9018e009800b0042098c03180a3012a01f408e800b0042098c6d380a52a3a093c28f9312814b002c21188a680fb004c005802104c602546d380a301f6018c01b828b020201f4145827100a21244264824d055a0df40e3811a812b004c00580a30092018c0108263006e0aac12482f505e60bec04a827d023a02dc005838d00a200bc24e88f32382060c8a6409580163ad4010828b01520254b1d81330441028e01b82d680c7004c010803701460b5c05280b100c6029ca388070814f0084050800728e202ca031c013006e028c16b80a501620124005802104c60a2c13888dd00c604cc05880a7043e01c2058c00b0042098c0038a510a5614bc127801b172a04749f48e0d2c76022403240a58026002c01b80a305ae0124010826305320aac12482f505e60bec0528019092e02a408e80b7093a00b44808169002d02a601084970032002c13180070516350c04a821d0922166c044802d010e0f540a640a58092002c010826304920bec054811d014a0e6a054c04900160084131824905f60a2c04a8133014f0084052d4710441028e00980918016195203eca51180614ac69d4037850a0b1c165828306ba0dac1b4807d00420604009800b0caa0a64028803702c6009400b85bd01b626f40d6840f0b6d01f614182c700420b2c0c0836906d60d74009800b071a08d439987ef0e6e0a6403e891d02d2059426183f502e63c8203ec655002e0af42de810d0b6d01e628b80ff061202a2032c06500f1004e006801305921262009c00d002604cc048402382020ab46014013801a01b4058801300da01f40528023050e029c1444023814a01f4011801300da028c05c827f014f01c405340b9804216ec038856708ad02ce0108ecb12b6243c39280c50db619da052c08f00fa008c2bb8013000e01b405280a7804205d40c282350e661fbc39a87f707be47448db84ef23a5029610380211d96256c48787251596031436d84bf097a1734ac485f714d2061cac340a380da3a1415f407d8122004c07d826700fa1b9409486c080fb0244009826700461604879880f00da023c052827d0052028c159821b053e45844bd807c8147023c0c282350e6a1fdc03681db0c6e028a052c013011e061411a87350fee008c2c0806d03b6203c31b828b02020ab4051c2bf033617ac30794dd240d01f64ed82da80470084131816700270034009806d1d82001c010807d0032125c00480230c9202241b940238042125c00c80070112008a03ec0b1011e3b04011819b1c1a1272011c185046a1cd43b582d9004200b4a6e90c710ee481a009c02104c6092c04880fb000e01b403e84970146008cadf8cd30aaa004a051c06d1d82008424b80190caa0224aef407d811e028c00685550042098c179824900da3b0428880b304ea0a2c05b849d00f9028e04785550042098c125809101f601b405195bf0026334a051c221011e1554010826305e60924048806d0a2213241cd8148812301b402b407d8042577a036c49900bf0b2c0064041808240a2027c19122d1010601c90248067008477f8f191f3a103c7cb4021801a00840968041004200cc12d804f04a6014e12f865500de0e740288631021651541749353075e53ec099852100a6115405c8c1103420b2c5ca4053800a1bbc221404d827601f457289d518c234cc116403384b601bc019804104be008412d804f2cda014c099845505d20514397873b000e51541d7801904a602e416c8c1103420b2c0264053804251540308396809f013c0108041073a11cc4e88004809f010412f802128aa11cc029404184a6096c12f802100da115404884af008204cc03780b900650106257809100320084a2a83af26a6001c129825b04be010416c8c111c06078c0d082cb0c660e541c682350e5e1cec099804d80425154026806f29ba013c044805f037a4aec895409184be096c129806d26a636bc0109455095e0244099800704b601bc70694dd009e028c392895b121e1fa4565409188e2023c1d7825304b60104608856b03420b2c20c83fb172901b6010945500c20ebc0379645000a013c03680190caa01945e08c111c06068416586af0cb206f2036d645004200140368bc08043096c010407d84d604ea021c1f1150a0754522822c80431264010807d043e010ca7d8523241d010e048849908461054010807d0932010c0be83c51cb90246010968700fb008424c825f1b5e001c32a80a529f6148c16b9547069601f404840a584be008424c865504a601bc028946b014a115405c9443014d02e6003801900e2022403c40a78932029401080431b5e4d4c1e081e30d5e1adc98a81e92992227a052c0210932) (ReplayFast.packedGroup 6 0x2732017c00120b2058c1f39056804304ec4e68381007a0d4c4eb40139a6600b2008c0010021001600080051de9004679f86411e8500160008fc51fd63f5495c8fe6800300440028021005e002c7668011000205d400994dd1eba3e7432294c4805f004401780110026008401986a904c500ce010800100661154008802100020034009861d05a200d47058039290e53147b4403b811a0132019c15307960f8c7d1400180020044017c01302d90016006801305060b42000c005006609540008013002200bc0c292910e6a1daca6e91d1233a44dc01d924e8067000401086c8800b004c008800b0002008413186a924bd000600080110026030a000c283000a0d2c01795730e6a1dac39b8705002209ec00380330aee095400084550082011c2a6801322d2446c8a4803b229d011e01795730e6e1c1403e837b0e661fbc397873b258e151ca7294eb25ee060c1208661031a173495986cf01b21fe4273932f0eda0a5ca4c832f0abe5172020c02f2ae61cd43b587370f26151c00892f9002640a47f890031ff200ee32281691d6d0006010803b008215340004041a67e2a4a01dc3e504c100ce00880130042098c35481ce800b00440058033005e003400982d1000a115401cc0110042098c11e95730e661fbc39b870500260a0c00386a91c161874040883902e601f43a74005873a0f9400240338022004c0424011a9ba05bc01c802100223e6c12e83e924950046a6e8021007200440068033059a00b43088f9c8023537412e803b005e0104019800d002600447ad800d2ae61ccc3f78033059a00e401093892bbe029c0234041801a010418d810f063a01d426189d4808f16bc91d4041801a00cc1668039007605bc00980210862073c21e8d8d055100ee01c83e5000100ce009803302220032019d4dd007600e40108eff1e32004c7ae80eb006600b40dc92da8077011c01c8021007655cc397873b259200cc12e8251008200cc01c804b0026480c8cc8df718fd012e01080390076233cab940478072008401d95730e5e1cec964803304ba094402087350ef6405415490251bfa1a3c3cf8359218a4082020c0130572419c7e5909300ee018c1f3804b07aa419498e908b2abe423421e8d8c806700cca6e825d0082008401c803b2ae61cbc3ab80131e96466c926932b04ba00e4006924d0026466c1289135204e55cc39b87050a8e0c6c0b7827b10d2001c8b3820700fa060c3428054808300e4849854d1fa100ce0208047004200e401d95730e6e1e4c22480328083011c006830f06ba0bb418d827b02de21a4103800704a2008401c803b2ae61cdc382872f0eae004c1f08041009e103c8cc913300ce4caa027c04f2491019e03e85470026103c8cc91650be64ccc17382e5030653ac14781c106fd018e65683e120bd011e13d8039004200ecab987330fde011a025c02107b1011e01086fb07ea0f848328d7b212100e6005800d02de004c01080390096011c016806304fa00441c68151046a1cbc39a8733258e1fdc3f7807f00ce01aa03fc01300423da47d487031ead019e0a88021005a004c03f8ef100ce026a03fc01300423eac7af826f1e9d011e009800d0072012c005816f005e0fa4043807f04fa00441c689e502a21cbc39992c70fde01ac8bf84fb008d01ae009806b235a4a04137917c80d71a3c42d92d122e9019e21185952d6d018e006801305a9012e01c800b02de004c0108063005a012c7b38fbf0a8e1bc439a87f721423f02025c02102de00e40318013054a1cdc39a87050ef6012ca9a8f0d1ed200b47dd81bf0d3609dc7d48359064a0c9c6a18f56809705bc01c8063001a0a9439987ef0e6a1fdc187831b063a0c04035807f020a0084016808b006a019c2ed80a3014a012c053d3070d16146c0e440a5882a026a051c13b021e08440c587830e3205ac0f2813f276626c204dc01300423d847d782571f69022e01a85dd00cd01fe006801300720b52035c0630026008477c82a50e6a1fdc78482571e1d019e010823b10f23ef2031c03904a200340b78021005e0fa411987370e0a018c0059049010e49fc34d9267037e02b405780db00fe49e464e84150702075c905812e80c7002c1f48039010e00bc11987350fee01ac2a387330fde004c1d683e5011613bc8c0806300cd022e00991a924e6095c93d406b8026410c7fe82572095019e940809b24d1018e20a8daa80730a0c01c800d00160b34010806300720034005816f059a008494389e50e6a1fdc39b806700d60fd470b8fbc80d70034166800b02de008494389e50e6a1fdc01c806700d6103c6dc801300423d92035c01300423c4c32094c480cf004c0108f0f1b723be2031cf231e163f042078fb880730034005816f059a008494389e50e6e1c54009803907d246c441590aa807300341668013007207742b883f480730fa4006800b02de0b34010928713ca1cdc38a803910561cd43fb800b04ae429201cc00b002641ac01c91ac80ab0a3c197404b804209a47878fbd01363eaa023d34f24cd004e009800c806f108c5ec40138096018c187831b063a00dc13e804700264b4c291805505e204ac6d4808b0589015601b827d008e004c0b7800b071a08d439a877b0592008402a81ab092a53fc19280fd08e6274403583590f4d015601b827d008e0b2403340478026011c164816f017e)))) (q (q (ReplayFast.packedGroup 5 0x32029c0530019022e094800c80b7016c006400180020302043c0010e51020e156800c810321a400640278002009a03fc329001901f60008e2280ef566400640758002364a035d6130019019e08c800c80c72944006405580021aaa027d5470019012e0008920808f000448f40458002217a021cac700190106041800c807b25dc006403981e2003201ad481001900ce0009414805f00049f3402b80024322012c00121a9008600090b8803f000482b401d800243e200bc0450085004e0008d931d822b5a008c0010df2021414c8016800b096c0068005059a0c04008815b04a20c740a380130426560c4cc8c8302662ffc074878706a61c3400e80a118ba02dc70684c910ba055c4ed80f6803b001c145826528c621747068c5c8027003400282cd028e00440ad831d05920c0400c801304fa02d48a38b288027051c09980010032056c59494f1045e004c35584c309720124ab284910b62322448140138516001c6d5801d09860fa4009401d8002462c7f391131e7e007c882802b01e6036c0194011859a0c04008831d0636009428b8999000e00f409384bd152100461668019003a02d418e831b028e0044087401d80320b34180828b04ca001c18e831b003a007c0a3813314ce15f491b401f8002444c0d19114803b009454c946314d50016002800d003a306405f80a1024a001c18e8369060200bc01a8473003204ec10880950f0e1c34775801f097500760068005024a306405f810e800b0034066831d00420014141801d000200bc01a84230d5500760a38e0d00230004012923714ce1aac233857d0846442a002c021019a003418e8301000a0a2c13280111c1a0274003802f006a0074074958313320d4ca31885c803b000482c800708d60fa47888ef50372130c1e8931d15e100461458265000e0c3c18e83010072051a002c00d019a001c187831d04a2081c18082c706d609ec1ae80050022000482c83e900023d047888f431e563ca479680eb0be62a1c146957703820152008c001000a001c01280410022007406d880480830094062837b141e005c54b8a4f153629a452c8b8b0b9a1b3c17382e503dd00761a58011000211541f48d3f003900be00083e320b10086066800706020104087809d004200d44e88019005d008604e845508e600640104041819a003418e8251058e09ec08780012316416404984c307d23d0c7958f291e5a531c2f9855b100624b467d40399c1a00041bd8025007248dc53381711c76176c2e69463269229ac52187510d0618641fb4039804a2804a318a0c806b00045458f38806704ec4e6803d13ad00be000810f005e3d0479f8f390bba) (ReplayFast.packedGroup 4 0x51c0e78ab7279e369c23980770d3a03840444015800600040098005021203b406b80150016007402f801180ea004200ac01301da035c084834b000600040038005002a0954017802100ca01b4252401580020152001c003000a43cc000808f101e039400585810066099c02b8473002a09f405f8028802b000400180e5001600cc0028057018603ec0178471087a004c01f8581101e023c14580310202330c0118083002a006ca6b806b00ae030c07d81db011e066c03983df0059000e0478003050600140008017001600bc0638032802f098c6d380868007001401f8654800312bc00b82530026097c0378005001e01e4012807d0002000c00f8097008a03a200bc4af01ae03b4084827b05060d2c129801304be01bc0478007000a003c03c806500fe005a012c0250057224c023402588e6105402d4013827a004a010c17507be00aa00ec2630d52021a009c00500ae001400981090302097c129801c801f00941ee800e803b01d424c8085030201ec037815b00a2399416c80411da60e14185860d0d7e1d9c0ac81350e76276c01089b90039004e002821f02f620d4141827b0302452c3a381d900ce05fc021825f00f6027c0098047194201f41eb804a8027004c291804e80273f4c20a83a6800b05bc12e8004801b004c00640238046)) (q (ReplayFast.packedGroup 3 0x4c5424a81e9091e532401d40038002001c00980050036007c02a802f0066008402b800901de005432494d718d2035403480030ee630a404040098036001400080c3001200e404582be803f097c023806128aa015a00dc0010032001c0098005069609ec142810901da006c02a802f0066008400f806500060ee200fc2cf21e600e4634829f087a039a00dc25f00550056742831100e2018a001c01908aa11ac02640018002001400a80030016005e13180870b36124402b4003802a000c00080070026001400b857702be00cc01084550036256c4878725133202ec4fe80590d4d006e00980030622320a00bc08f04c6) (q (ReplayFast.packedGroup 2 0x3401b803c801b006400680710111002600280070002000c048800b0032004c1a5810901da0024024805f003a01bc1299353001e026403240098122002c00c801106960244005801900de094ca25800f00ba019401a80192896002c037800f00ca017417e86b70d5e510c436800b00de003c6d7801908aa) (ReplayFast.packedGroup 1 0x1800b000a002400b80030012009c002800700020244005801300de094c007805700a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33600 : (runProg 6 (evenMask 217) (s33600,get4 s33600 0) p33600).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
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
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h38 h44 h82 h84 h86 h88 h106 h108 h110 h122
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u100 := (R u36 Z1818 36)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33600 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3832,Z6971,(R u1 Z4 1)⟩,⟨(R u79 Z754 79),(R Z4910 u96 96),Z7690,(R u79 Z754 79)⟩,⟨Z1906,Z5652,Z1906,Z1906⟩,⟨(R u113 Z2958 113),(R Z6436 u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4114,Z7120,(R u1 Z195 1)⟩,⟨(R u86 Z1112 86),Z5042,(R (R Z7850 u110 110) u122 122),(R u86 Z1112 86)⟩,⟨(R u106 Z2110 106),(R Z5857 u120 120),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3185,Z6591,Z3185,Z3185⟩⟩,⟨⟨(R u65 Z449 65),(R Z4478 u38 38),(R (R Z7264 u82 82) u122 122),(R u65 Z449 65)⟩,⟨Z1394,Z5188,Z1394,Z1394⟩,⟨Z2454,Z6043,Z2454,Z2454⟩,⟨Z3375,Z6722,Z3375,Z3375⟩⟩,⟨⟨(R Z615 u108 108),(R Z4766 u72 72),(R Z7487 u122 122),(R Z615 u108 108)⟩,⟨Z1619,(R (R Z5512 u26 26) u38 38),Z1619,Z1619⟩,⟨(R u84 Z2682 84),(R Z6202 u82 82),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3615,Z6829,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3880,Z6993,(R u65 Z28 65)⟩,⟨(R (R Z810 u72 72) u96 96),(R Z4961 u87 87),Z7715,(R (R Z810 u72 72) u96 96)⟩,⟨Z1962,(R (R Z5721 u38 38) u96 96),Z1962,Z1962⟩,⟨(R u63 Z3036 63),Z6486,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z247,(R Z4318 u87 87),Z7155,Z247⟩,⟨(R Z1256 u26 26),(R Z5090 u87 87),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u44 Z2197 44),(R Z5938 u110 110),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u63 Z3232 63),Z6624,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4550 u96 96),Z7332,(R u106 Z495 106)⟩,⟨(R u84 Z1440 84),(R (R Z5432 u87 87) u96 96),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2526 113),(R Z6087 u110 110),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3458,(R Z6744 u110 110),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4818 u26 26) u72 72),Z7598,(R u79 Z657 79)⟩,⟨(R u106 Z1755 106),(R (R Z5538 u26 26) u96 96),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2750,(R (R Z6230 u82 82) u122 122),Z2750,Z2750⟩,⟨Z3665,(R Z6852 u110 110),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3975 u72 72),(R Z7023 u110 110),(R u65 Z63 65)⟩,⟨Z935,Z4979,Z7751,Z935⟩,⟨Z2007,(R (R Z5751 u96 96) u120 120),Z2007,Z2007⟩,⟨(R u44 Z3085 44),Z6536,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4366 u87 87),(R Z7218 u82 82),(R Z295 u72 72)⟩,⟨Z1285,(R Z5110 u26 26),Z1285,Z1285⟩,⟨(R u44 Z2261 44),Z5986,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3258 127),(R Z6660 u110 110),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4698 u120 120),Z7381,(R u15 Z519 15)⟩,⟨Z1494,(R (R Z5458 u87 87) u96 96),Z1494,Z1494⟩,⟨(R u49 Z2545 49),Z6131,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3506,(R Z6762 u82 82),Z3506,Z3506⟩⟩,⟨⟨Z692,(R (R Z4853 u72 72) u96 96),Z7641,Z692⟩,⟨Z1817,(R Z5572 u26 26),Z1817,Z1817⟩,⟨(R u86 Z2799 86),Z6272,(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3735,(R Z6882 u122 122),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4062 u87 87),Z7070,(R u65 Z118 65)⟩,⟨(R u84 Z1016 84),(R Z5006 u96 96),(R Z7795 u122 122),(R u84 Z1016 84)⟩,⟨Z2040,(R (R Z5814 u38 38) u120 120),Z2040,Z2040⟩,⟨(R u63 Z3128 63),Z6562,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4413 u26 26),(R Z7241 u82 82),(R Z378 u24 24)⟩,⟨Z1350,(R Z5146 u96 96),Z1350,Z1350⟩,⟨Z2358,(R Z6016 u110 110),Z2358,Z2358⟩,⟨(R u127 Z3291 127),Z6702,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z579,(R (R Z4742 u38 38) u72 72),Z7444,Z579⟩,⟨Z1533,(R Z5487 u87 87),Z1533,Z1533⟩,⟨(R u49 Z2610 49),(R Z6174 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3575,Z6811,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z732 15),(R Z4882 u72 72),(R Z7663 u110 110),(R u15 Z732 15)⟩,⟨(R u36 Z1834 36),(R Z5589 u38 38),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2881 u24 24),Z6316,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3767,(R Z6910 u82 82),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3848,Z6975,(R u1 Z9 1)⟩,⟨(R u15 Z760 15),Z4916,Z7697,(R u15 Z760 15)⟩,⟨Z1917,(R (R Z5660 u96 96) u120 120),Z1917,Z1917⟩,⟨(R Z2986 u42 42),Z6451,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u1 Z211 1),Z4138,Z7126,(R u1 Z211 1)⟩,⟨(R u86 Z1122 86),Z5046,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u106 Z2116 106),Z5862,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3194,Z6596,Z3194,Z3194⟩⟩,⟨⟨Z470,Z4498,(R (R Z7274 u82 82) u110 110),Z470⟩,⟨Z1413,Z5192,Z1413,Z1413⟩,⟨(R (R Z2501 u108 108) u110 110),Z6056,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3392,(R Z6727 u110 110),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z619 15),(R (R (R Z4802 u72 72) u87 87) u96 96),Z7571,(R u15 Z619 15)⟩,⟨(R Z1630 u24 24),(R Z5519 u26 26),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2706 49),(R Z6208 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3619,Z6833,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z35,Z3885,(R Z7000 u122 122),Z35⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4965 u87 87),(R Z7728 u110 110),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1971 u110 110),(R Z5726 u96 96),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u127 Z3050 127),Z6495,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4327 u87 87) u96 96),(R (R Z7169 u110 110) u122 122),(R Z269 u38 38)⟩,⟨Z1261,(R Z5096 u87 87),Z1261,Z1261⟩,⟨(R Z2237 u108 108),Z5956,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3244 63),(R Z6640 u110 110),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z499,(R (R Z4610 u38 38) u120 120),Z7341,Z499⟩,⟨Z1454,(R Z5441 u87 87),Z1454,Z1454⟩,⟨(R u113 Z2530 113),Z6092,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3464,(R Z6748 u82 82),Z3464,Z3464⟩⟩,⟨⟨Z669,(R (R (R Z4823 u26 26) u72 72) u120 120),Z7615,Z669⟩,⟨Z1765,(R (R Z5551 u26 26) u38 38),Z1765,Z1765⟩,⟨(R Z2774 u38 38),Z6242,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3680,Z6861,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3994 u26 26) u72 72),Z7034,(R u65 Z70 65)⟩,⟨(R u84 Z951 84),Z4986,(R (R Z7765 u110 110) u122 122),(R u84 Z951 84)⟩,⟨Z2016,(R Z5802 u38 38),Z2016,Z2016⟩,⟨Z3093,Z6541,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z314 15),(R Z4375 u26 26),(R Z7228 u82 82),(R u15 Z314 15)⟩,⟨Z1317,(R Z5114 u26 26),Z1317,Z1317⟩,⟨Z2300,Z5994,Z2300,Z2300⟩,⟨(R u127 Z3263 127),Z6667,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4710 u120 120),Z7413,(R u79 Z539 79)⟩,⟨Z1499,(R (R Z5463 u87 87) u96 96),Z1499,Z1499⟩,⟨(R u49 Z2549 49),Z6142,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3522,Z6782,Z3522,Z3522⟩⟩,⟨⟨Z703,(R (R Z4858 u72 72) u96 96),Z7645,Z703⟩,⟨(R u36 Z1822 36),(R Z5576 u26 26),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u63 Z2811 63),Z6282,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3745,Z6890,Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4078 u96 96),Z7098,(R u65 Z129 65)⟩,⟨Z1038,(R Z5010 u96 96),(R Z7816 u122 122),Z1038⟩,⟨Z2050,Z5824,Z2050,Z2050⟩,⟨(R u127 Z3151 127),(R Z6567 u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4419 u26 26),(R Z7246 u82 82),(R u1 Z411 1)⟩,⟨Z1357,(R (R Z5162 u38 38) u120 120),Z1357,Z1357⟩,⟨(R Z2371 u42 42),Z6022,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3317,(R Z6707 u122 122),Z3317,Z3317⟩⟩,⟨⟨(R u44 Z585 44),(R Z4747 u72 72),(R Z7452 u122 122),(R u44 Z585 44)⟩,⟨(R u86 Z1543 86),(R Z5498 u87 87),(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u113 Z2624 113),(R Z6184 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3582,Z6816,Z3582,Z3582⟩⟩,⟨⟨(R u79 Z742 79),(R Z4894 u72 72),Z7667,(R u79 Z742 79)⟩,⟨(R u44 (R u36 Z1838 36) 44),(R Z5603 u96 96),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R Z2885 u24 24),(R Z6335 u110 110),(R Z2885 u24 24),(R Z2885 u24 24)⟩,⟨Z3774,(R Z6915 u82 82),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,Z6980,(R u1 Z18 1)⟩,⟨(R u15 Z764 15),Z4920,Z7703,(R u15 Z764 15)⟩,⟨Z1922,(R Z5678 u38 38),Z1922,Z1922⟩,⟨(R (R Z2990 u26 26) u42 42),Z6466,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4154 u38 38),(R Z7133 u110 110),(R u65 Z226 65)⟩,⟨Z1145,(R Z5051 u120 120),Z1145,Z1145⟩,⟨(R u106 Z2171 106),(R Z5867 u120 120),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3200,Z6603,Z3200,Z3200⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R (R Z4518 u38 38) u96 96),(R (R Z7287 u82 82) u110 110),(R (R Z483 u26 26) u42 42)⟩,⟨Z1423,(R (R (R Z5422 u26 26) u38 38) u87 87),Z1423,Z1423⟩,⟨(R u49 Z2509 49),Z6066,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3412,(R Z6731 u82 82),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4809 u72 72) u87 87),Z7581,(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5528 u26 26),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2719 49),(R (R Z6219 u82 82) u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3637,(R Z6838 u122 122),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3915 u87 87),Z7007,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4970 u26 26) u38 38),Z7734,(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1975 u110 110),(R (R Z5740 u96 96) u120 120),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u127 Z3061 127),Z6507,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4346 u87 87),(R Z7175 u82 82),(R (R Z273 u22 22) u38 38)⟩,⟨Z1267,(R Z5100 u87 87),Z1267,Z1267⟩,⟨(R u44 (R u36 Z2247 36) 44),(R Z5963 u82 82),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R u127 Z3250 127),Z6646,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u106 Z503 106),Z4634,Z7351,(R u106 Z503 106)⟩,⟨Z1465,(R Z5446 u87 87),Z1465,Z1465⟩,⟨(R u113 Z2536 113),(R Z6099 u122 122),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3489,(R Z6753 u82 82),Z3489,Z3489⟩⟩,⟨⟨Z682,(R (R Z4829 u38 38) u72 72),Z7630,Z682⟩,⟨Z1808,(R (R (R Z5556 u26 26) u38 38) u120 120),Z1808,Z1808⟩,⟨(R (R Z2778 u22 22) u38 38),Z6251,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3688,Z6866,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4014 u38 38) u72 72),(R Z7042 u82 82),(R u1 Z100 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4990,Z7776,(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2028,(R Z5806 u38 38),Z2028,Z2028⟩,⟨(R Z3119 u122 122),Z6547,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4389 u26 26),(R Z7232 u82 82),(R u15 Z320 15)⟩,⟨(R (R Z1336 u82 82) u122 122),(R Z5129 u38 38),(R (R Z1336 u82 82) u122 122),(R (R Z1336 u82 82) u122 122)⟩,⟨Z2319,Z5999,Z2319,Z2319⟩,⟨(R u63 Z3267 63),(R Z6691 u110 110),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4726 u120 120),Z7427,(R u79 Z550 79)⟩,⟨Z1510,(R (R Z5477 u38 38) u87 87),Z1510,Z1510⟩,⟨(R u113 Z2570 113),(R Z6156 u110 110),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3540,Z6786,Z3540,Z3540⟩⟩,⟨⟨(R Z719 u110 110),(R (R Z4872 u38 38) u72 72),Z7650,(R Z719 u110 110)⟩,⟨(R u44 (R u36 Z1826 36) 44),(R Z5580 u26 26),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u63 Z2826 63),(R Z6291 u122 122),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3756,Z6898,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4090,Z7109,(R u36 Z148 36)⟩,⟨(R u86 Z1057 86),(R Z5024 u38 38),(R Z7822 u122 122),(R u86 Z1057 86)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u120 120),Z5833,(R (R (R Z2081 u72 72) u100 100) u120 120),(R (R (R Z2081 u72 72) u100 100) u120 120)⟩,⟨(R u127 Z3162 127),Z6572,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4438,(R Z7254 u82 82),(R u1 Z423 1)⟩,⟨Z1371,Z5170,Z1371,Z1371⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6028 u122 122),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3324,(R Z6712 u122 122),Z3324,Z3324⟩⟩,⟨⟨Z599,(R (R Z4753 u72 72) u87 87),(R Z7460 u122 122),Z599⟩,⟨(R Z1549 u96 96),(R (R Z5503 u87 87) u120 120),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2635 113),(R Z6191 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3594,Z6820,Z3594,Z3594⟩⟩,⟨⟨(R u79 Z746 79),(R Z4900 u72 72),(R Z7672 u122 122),(R u79 Z746 79)⟩,⟨(R Z1893 u38 38),(R Z5607 u96 96),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2920 49),Z6344,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3814,Z6922,Z3814,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3873,Z6985,(R u65 Z22 65)⟩,⟨(R u15 Z768 15),(R (R Z4955 u87 87) u96 96),Z7709,(R u15 Z768 15)⟩,⟨Z1954,(R Z5706 u120 120),Z1954,Z1954⟩,⟨(R u63 Z3025 63),(R Z6477 u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z237 65),Z4174,Z7143,(R u65 Z237 65)⟩,⟨Z1235,(R Z5055 u120 120),Z1235,Z1235⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z5871,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨(R (R Z3226 u110 110) u122 122),Z6618,(R (R Z3226 u110 110) u122 122),(R (R Z3226 u110 110) u122 122)⟩⟩,⟨⟨Z488,(R Z4534 u96 96),Z7296,Z488⟩,⟨Z1430,(R (R Z5427 u26 26) u87 87),Z1430,Z1430⟩,⟨(R u49 Z2515 49),Z6074,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3434,Z6738,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4813 u26 26) u72 72),(R Z7593 u110 110),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5533 u26 26) u38 38) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2738 113),(R Z6224 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3651,Z6845,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3963 u120 120),(R Z7018 u110 110),(R u1 Z43 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4975 u26 26),Z7741,(R (R Z888 u20 20) u26 26)⟩,⟨Z2001,(R (R Z5747 u96 96) u120 120),Z2001,Z2001⟩,⟨Z3075,(R Z6531 u122 122),Z3075,Z3075⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4358 u87 87) u120 120),(R Z7181 u82 82),(R u86 Z290 86)⟩,⟨Z1277,(R (R Z5104 u26 26) u96 96),Z1277,Z1277⟩,⟨(R u44 (R u36 Z2251 36) 44),Z5970,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u127 Z3254 127),(R Z6651 u122 122),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z512,Z4678,Z7363,Z512⟩,⟨Z1478,(R (R Z5451 u87 87) u120 120),Z1478,Z1478⟩,⟨Z2541,(R Z6104 u82 82),Z2541,Z2541⟩,⟨Z3496,(R Z6757 u82 82),Z3496,Z3496⟩⟩,⟨⟨Z688,(R (R Z4838 u72 72) u96 96),Z7635,Z688⟩,⟨(R Z1812 u100 100),(R Z5561 u26 26),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u86 Z2789 86),Z6262,(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3704,(R Z6878 u110 110),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4034 u72 72),(R Z7050 u82 82),(R u1 Z104 1)⟩,⟨(R u84 Z1006 84),Z5000,(R Z7781 u122 122),(R u84 Z1006 84)⟩,⟨(R u36 Z2036 36),(R Z5810 u38 38),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z6556 u110 110),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨Z364,(R Z4402 u26 26),(R (R Z7237 u82 82) u122 122),Z364⟩,⟨Z1341,(R (R Z5139 u38 38) u96 96),Z1341,Z1341⟩,⟨(R Z2345 u110 110),Z6007,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3271 63),(R Z6696 u110 110),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4737 u26 26) u72 72),(R Z7433 u122 122),(R u79 Z557 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5482 u87 87),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2597 49),Z6163,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3555,Z6806,Z3555,Z3555⟩⟩,⟨⟨(R Z723 u110 110),(R Z4877 u72 72),(R Z7656 u110 110),(R Z723 u110 110)⟩,⟨(R u36 Z1830 36),(R (R Z5584 u26 26) u120 120),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2860,Z6310,Z2860,Z2860⟩,⟨Z3762,(R Z6906 u82 82),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4104,Z7115,(R u84 Z175 84)⟩,⟨(R Z1075 u87 87),(R Z5028 u38 38),Z7830,(R Z1075 u87 87)⟩,⟨(R Z2105 u42 42),Z5837,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3166 127),(R Z6586 u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4458 u120 120),(R Z7258 u82 82),(R u65 Z437 65)⟩,⟨Z1389,Z5181,Z1389,Z1389⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6036 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3328,Z6718,Z3328,Z3328⟩⟩,⟨⟨Z608,(R (R Z4759 u38 38) u72 72),Z7471,Z608⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5507 u87 87) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u36 Z2653 36),(R Z6196 u82 82),(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3601,(R Z6825 u110 110),Z3601,Z3601⟩⟩,⟨⟨(R u79 Z750 79),(R Z4906 u87 87),Z7685,(R u79 Z750 79)⟩,⟨Z1899,Z5645,Z1899,Z1899⟩,⟨(R u113 Z2952 113),Z6407,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3826,Z6961,Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3842,Z6972,(R u1 Z5 1)⟩,⟨(R u79 Z757 79),(R Z4912 u38 38),(R Z7693 u110 110),(R u79 Z757 79)⟩,⟨Z1907,(R (R Z5654 u38 38) u96 96),Z1907,Z1907⟩,⟨(R Z2961 u122 122),Z6440,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u1 Z199 1),Z4118,Z7121,(R u1 Z199 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),Z5043,(R (R Z7851 u110 110) u122 122),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u106 Z2112 106),Z5858,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3186,Z6592,Z3186,Z3186⟩⟩,⟨⟨(R u65 Z452 65),Z4482,(R Z7265 u82 82),(R u65 Z452 65)⟩,⟨Z1400,Z5189,Z1400,Z1400⟩,⟨(R u44 Z2465 44),Z6050,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3376,Z6723,Z3376,Z3376⟩⟩,⟨⟨(R Z616 u108 108),(R Z4767 u72 72),(R Z7488 u122 122),(R Z616 u108 108)⟩,⟨(R Z1627 u24 24),(R Z5513 u26 26),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u84 Z2688 84),(R Z6203 u82 82),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3616,Z6830,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3881,Z6994,(R u65 Z29 65)⟩,⟨Z811,(R Z4962 u87 87),Z7716,Z811⟩,⟨Z1963,(R (R (R Z5722 u38 38) u96 96) u120 120),Z1963,Z1963⟩,⟨(R u63 Z3037 63),(R Z6490 u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z249,(R Z4322 u87 87),(R Z7157 u122 122),Z249⟩,⟨(R Z1257 u26 26),(R (R Z5091 u87 87) u96 96),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2230,Z5942,Z2230,Z2230⟩,⟨(R u63 Z3234 63),(R Z6627 u122 122),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z496,(R Z4590 u38 38),Z7333,Z496⟩,⟨(R Z1443 u96 96),(R (R Z5434 u38 38) u87 87),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u113 Z2527 113),(R Z6088 u110 110),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3460,Z6745,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4820 u26 26) u72 72),(R Z7604 u122 122),(R u79 Z658 79)⟩,⟨(R u106 Z1756 106),(R (R (R Z5539 u26 26) u96 96) u120 120),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2753,(R (R Z6231 u82 82) u122 122),Z2753,Z2753⟩,⟨Z3666,Z6853,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3978 u72 72),(R Z7031 u110 110),(R u65 Z65 65)⟩,⟨Z937,(R Z4980 u96 96),Z7752,Z937⟩,⟨Z2009,(R Z5752 u96 96),Z2009,Z2009⟩,⟨Z3086,Z6538,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z305 15),(R Z4370 u26 26),(R Z7220 u82 82),(R u15 Z305 15)⟩,⟨Z1286,(R Z5111 u26 26),Z1286,Z1286⟩,⟨(R u44 (R u36 Z2262 36) 44),Z5990,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨(R u127 Z3259 127),Z6663,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4702,(R Z7382 u122 122),(R u15 Z524 15)⟩,⟨Z1495,(R (R Z5460 u87 87) u96 96),Z1495,Z1495⟩,⟨(R u49 Z2546 49),Z6134,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3517,(R (R Z6763 u82 82) u122 122),Z3517,Z3517⟩⟩,⟨⟨Z694,(R (R Z4855 u72 72) u96 96),(R Z7642 u122 122),Z694⟩,⟨(R u36 Z1819 36),(R Z5573 u26 26),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2800 u120 120),(R Z6278 u110 110),(R Z2800 u120 120),(R Z2800 u120 120)⟩,⟨Z3738,(R Z6883 u122 122),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4066 u26 26),Z7071,(R u65 Z126 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R Z5007 u96 96),(R Z7796 u122 122),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R u36 Z2047 36),(R (R Z5815 u38 38) u120 120),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u63 Z3137 63),Z6563,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4415 u26 26),(R Z7242 u82 82),(R Z379 u24 24)⟩,⟨Z1351,(R Z5159 u38 38),Z1351,Z1351⟩,⟨Z2364,Z6018,Z2364,Z2364⟩,⟨(R u127 Z3293 127),Z6703,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4743 u72 72),Z7446,(R u44 Z580 44)⟩,⟨(R u86 Z1534 86),(R Z5495 u87 87),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2621 113),(R Z6175 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3578,Z6812,Z3578,Z3578⟩⟩,⟨⟨(R u15 Z734 15),(R Z4890 u72 72),Z7664,(R u15 Z734 15)⟩,⟨(R u44 (R u36 Z1835 36) 44),Z5596,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R Z2882 u24 24),Z6323,(R Z2882 u24 24),(R Z2882 u24 24)⟩,⟨Z3769,(R Z6911 u82 82),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3849,Z6976,(R u1 Z12 1)⟩,⟨(R u15 Z761 15),Z4917,Z7698,(R u15 Z761 15)⟩,⟨Z1918,(R Z5661 u96 96),Z1918,Z1918⟩,⟨(R Z2987 u26 26),Z6454,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u1 Z213 1),Z4142,Z7128,(R u1 Z213 1)⟩,⟨(R u86 (R Z1127 u82 82) 86),Z5047,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u106 Z2119 106),(R Z5863 u120 120),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3195,(R Z6599 u122 122),Z3195,Z3195⟩⟩,⟨⟨(R Z480 u26 26),(R Z4502 u120 120),(R Z7275 u82 82),(R Z480 u26 26)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z5418 u26 26) u87 87),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R (R Z2502 u108 108) u110 110),Z6059,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3395,Z6728,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z620 15),(R (R (R Z4804 u38 38) u72 72) u87 87),Z7575,(R u15 Z620 15)⟩,⟨(R Z1631 u24 24),(R Z5520 u26 26),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2707 49),(R Z6210 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3620,(R Z6835 u110 110),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3886,Z7002,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4966 u26 26),Z7730,(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1972 u110 110),(R Z5730 u96 96),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u127 Z3051 127),Z6496,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4334 u38 38) u87 87),Z7170,(R (R Z270 u22 22) u38 38)⟩,⟨Z1262,(R Z5097 u87 87),Z1262,Z1262⟩,⟨(R Z2238 u108 108),Z5958,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3247 63),Z6642,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4614 u38 38),Z7343,(R u106 Z500 106)⟩,⟨Z1455,(R Z5442 u87 87),Z1455,Z1455⟩,⟨(R u113 Z2531 113),Z6094,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3465,(R Z6749 u82 82),Z3465,Z3465⟩⟩,⟨⟨Z671,(R (R Z4824 u26 26) u72 72),(R Z7617 u122 122),Z671⟩,⟨Z1782,(R (R Z5553 u26 26) u38 38),Z1782,Z1782⟩,⟨(R Z2775 u22 22),Z6246,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3682,(R Z6862 u122 122),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z3998 u72 72),(R Z7035 u122 122),(R Z87 u82 82)⟩,⟨(R u84 Z952 84),Z4987,Z7766,(R u84 Z952 84)⟩,⟨Z2024,(R Z5803 u38 38),Z2024,Z2024⟩,⟨Z3106,Z6543,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4378 u26 26) u96 96),(R Z7229 u82 82),(R u15 Z315 15)⟩,⟨Z1320,(R Z5116 u96 96),Z1320,Z1320⟩,⟨Z2303,Z5995,Z2303,Z2303⟩,⟨Z3264,Z6668,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z543 79),Z4714,(R Z7422 u122 122),(R u79 Z543 79)⟩,⟨Z1500,(R (R Z5473 u38 38) u87 87),Z1500,Z1500⟩,⟨(R u49 Z2550 49),Z6146,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3524,Z6783,Z3524,Z3524⟩⟩,⟨⟨Z708,(R (R Z4868 u38 38) u72 72),Z7646,Z708⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z5577 u26 26),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u63 Z2814 63),Z6284,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3746,Z6891,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4079 u96 96),Z7104,(R u65 Z130 65)⟩,⟨(R Z1044 u22 22),(R Z5011 u96 96),(R Z7817 u122 122),(R Z1044 u22 22)⟩,⟨Z2058,(R Z5825 u120 120),Z2058,Z2058⟩,⟨(R u127 Z3152 127),(R Z6568 u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4422,(R (R Z7247 u82 82) u122 122),(R u1 Z414 1)⟩,⟨Z1361,(R Z5163 u38 38),Z1361,Z1361⟩,⟨(R (R Z2373 u38 38) u42 42),Z6023,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3320,(R Z6708 u122 122),Z3320,Z3320⟩⟩,⟨⟨Z586,(R (R Z4748 u72 72) u120 120),Z7454,Z586⟩,⟨(R u86 Z1544 86),(R Z5499 u87 87),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u113 Z2632 113),(R Z6186 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3585,(R Z6817 u122 122),Z3585,Z3585⟩⟩,⟨⟨(R u79 Z743 79),(R Z4897 u72 72),(R Z7669 u110 110),(R u79 Z743 79)⟩,⟨(R u36 Z1841 36),(R Z5604 u96 96),(R u36 Z1841 36),(R u36 Z1841 36)⟩,⟨Z2912,(R Z6336 u110 110),Z2912,Z2912⟩,⟨Z3794,(R (R Z6916 u82 82) u122 122),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3864,(R Z6981 u122 122),(R u65 Z19 65)⟩,⟨(R u15 Z765 15),(R (R Z4952 u26 26) u87 87),(R Z7704 u122 122),(R u15 Z765 15)⟩,⟨Z1923,(R Z5679 u38 38),Z1923,Z1923⟩,⟨(R (R Z2991 u26 26) u42 42),Z6468,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4155 u38 38),Z7134,(R u65 Z227 65)⟩,⟨(R Z1151 u24 24),Z5052,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z5868,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3201,Z6607,Z3201,Z3201⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R Z4520 u38 38) u96 96),(R Z7290 u82 82),(R (R Z484 u26 26) u42 42)⟩,⟨Z1424,(R (R Z5423 u26 26) u87 87),Z1424,Z1424⟩,⟨(R u49 Z2510 49),Z6067,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3417,Z6735,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z632 15),(R (R (R Z4810 u72 72) u87 87) u120 120),Z7585,(R u15 Z632 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5529 u26 26) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2727 113),(R (R Z6220 u82 82) u110 110),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3639,Z6839,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3931 u96 96),(R Z7008 u122 122),(R u1 Z40 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z4971 u26 26),(R Z7737 u110 110),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R Z1976 u110 110),(R Z5741 u96 96),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u127 Z3062 127),Z6508,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4350 u87 87),(R Z7176 u82 82),(R u86 Z281 86)⟩,⟨Z1268,(R Z5101 u87 87),Z1268,Z1268⟩,⟨(R u44 Z2248 44),(R Z5964 u82 82),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3251 127),Z6647,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u106 Z504 106),Z4636,(R Z7358 u110 110),(R u106 Z504 106)⟩,⟨Z1467,(R Z5448 u87 87),Z1467,Z1467⟩,⟨(R u113 Z2537 113),(R Z6100 u122 122),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3491,(R Z6754 u82 82),Z3491,Z3491⟩⟩,⟨⟨Z684,(R Z4834 u72 72),(R Z7631 u122 122),Z684⟩,⟨Z1809,(R (R Z5557 u26 26) u38 38),Z1809,Z1809⟩,⟨(R (R Z2779 u22 22) u38 38),Z6254,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3697,Z6867,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4018 u72 72),(R Z7043 u82 82),(R u1 Z101 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4991 u96 96),(R Z7778 u110 110),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2029,(R Z5807 u38 38),Z2029,Z2029⟩,⟨(R (R Z3120 u108 108) u122 122),Z6548,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4390 u26 26),(R (R Z7234 u82 82) u110 110),(R u79 Z341 79)⟩,⟨(R (R Z1338 u82 82) u122 122),Z5134,(R (R Z1338 u82 82) u122 122),(R (R Z1338 u82 82) u122 122)⟩,⟨(R Z2342 u110 110),Z6000,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3268 63),(R Z6692 u110 110),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4730,(R Z7430 u110 110),(R u79 Z551 79)⟩,⟨Z1516,(R (R (R Z5478 u38 38) u87 87) u120 120),Z1516,Z1516⟩,⟨(R u113 Z2573 113),Z6159,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3542,(R Z6789 u110 110),Z3542,Z3542⟩⟩,⟨⟨(R Z720 u110 110),(R (R (R Z4873 u38 38) u72 72) u120 120),(R Z7651 u122 122),(R Z720 u110 110)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R (R Z5581 u26 26) u120 120),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u127 Z2846 127),(R Z6292 u122 122),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3758,(R Z6900 u122 122),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z152,Z4098,Z7110,Z152⟩,⟨(R u86 Z1058 86),(R Z5025 u38 38),(R Z7827 u110 110),(R u86 Z1058 86)⟩,⟨(R (R (R Z2082 u72 72) u100 100) u120 120),Z5834,(R (R (R Z2082 u72 72) u100 100) u120 120),(R (R (R Z2082 u72 72) u100 100) u120 120)⟩,⟨(R u127 Z3163 127),Z6574,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4446,(R Z7255 u82 82),(R u1 Z424 1)⟩,⟨Z1381,Z5178,Z1381,Z1381⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6030,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3325,Z6713,Z3325,Z3325⟩⟩,⟨⟨Z602,(R (R Z4754 u26 26) u72 72),Z7461,Z602⟩,⟨Z1553,(R Z5504 u87 87),Z1553,Z1553⟩,⟨(R u113 Z2636 113),(R Z6192 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3595,Z6821,Z3595,Z3595⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4901 u72 72) u120 120),(R Z7682 u110 110),(R u79 Z747 79)⟩,⟨(R Z1894 u38 38),(R Z5623 u38 38),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2921 49),(R Z6347 u122 122),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3816,Z6925,Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3874,(R Z6988 u110 110),(R u65 Z24 65)⟩,⟨(R u79 Z785 79),(R (R Z4957 u38 38) u87 87),(R Z7711 u122 122),(R u79 Z785 79)⟩,⟨Z1956,Z5707,Z1956,Z1956⟩,⟨(R u63 Z3030 63),(R Z6478 u110 110),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4178 u120 120),(R Z7144 u122 122),(R u65 Z238 65)⟩,⟨Z1247,Z5056,Z1247,Z1247⟩,⟨Z2189,(R Z5872 u120 120),Z2189,Z2189⟩,⟨(R Z3227 u110 110),Z6619,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4538 u96 96),Z7297,(R u106 Z489 106)⟩,⟨(R u84 Z1434 84),(R (R (R Z5428 u26 26) u87 87) u120 120),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u49 Z2518 49),Z6075,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3452,Z6739,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4814 u26 26) u72 72),Z7594,(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5534 u26 26) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2743 113),(R Z6226 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3653,Z6846,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3971,Z7019,(R u1 Z44 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z4976 u26 26) u120 120),Z7745,(R (R Z889 u22 22) u26 26)⟩,⟨Z2002,(R Z5748 u96 96),Z2002,Z2002⟩,⟨Z3080,(R Z6532 u122 122),Z3080,Z3080⟩⟩,⟨⟨Z291,(R (R Z4359 u87 87) u120 120),(R Z7191 u82 82),Z291⟩,⟨Z1280,(R (R Z5106 u26 26) u38 38),Z1280,Z1280⟩,⟨(R u44 Z2252 44),Z5978,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3255 127),(R Z6652 u122 122),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4682 u120 120),Z7377,(R u15 Z513 15)⟩,⟨Z1479,(R Z5452 u87 87),Z1479,Z1479⟩,⟨(R u49 Z2542 49),Z6106,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3498,(R Z6758 u82 82),Z3498,Z3498⟩⟩,⟨⟨Z689,(R (R Z4846 u72 72) u120 120),Z7636,Z689⟩,⟨(R Z1813 u100 100),(R (R Z5563 u26 26) u120 120),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2796,Z6264,Z2796,Z2796⟩,⟨Z3706,(R Z6879 u110 110),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4038 u72 72) u120 120),(R Z7051 u82 82),(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z5001,(R Z7791 u110 110),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u36 Z2037 36),(R (R Z5811 u38 38) u120 120),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z3124,Z6558,Z3124,Z3124⟩⟩,⟨⟨Z366,(R Z4406 u26 26),(R Z7238 u82 82),Z366⟩,⟨Z1343,(R Z5142 u96 96),Z1343,Z1343⟩,⟨Z2347,Z6008,Z2347,Z2347⟩,⟨(R u63 Z3272 63),(R (R Z6698 u110 110) u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z565,(R Z4738 u72 72),Z7437,Z565⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5484 u87 87),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2598 49),(R Z6166 u122 122),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3557,Z6807,Z3557,Z3557⟩⟩,⟨⟨(R u15 Z726 15),(R Z4879 u72 72),Z7657,(R u15 Z726 15)⟩,⟨(R u36 Z1831 36),(R (R Z5585 u26 26) u120 120),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2870,Z6311,Z2870,Z2870⟩,⟨Z3763,(R Z6907 u82 82),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4106,Z7116,(R u84 Z181 84)⟩,⟨(R u88 (R u86 Z1104 86) 88),Z5030,(R Z7831 u122 122),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R Z2107 u42 42),Z5853,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3175,(R Z6587 u110 110),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z440 65),Z4462,(R (R Z7261 u82 82) u110 110),(R u65 Z440 65)⟩,⟨Z1390,(R Z5184 u120 120),Z1390,Z1390⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6038,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3352,Z6719,Z3352,Z3352⟩⟩,⟨⟨Z612,(R Z4763 u72 72),(R Z7473 u122 122),Z612⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5508 u87 87),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u36 Z2659 36),(R Z6198 u82 82),(R u36 Z2659 36),(R u36 Z2659 36)⟩,⟨Z3602,Z6826,Z3602,Z3602⟩⟩,⟨⟨(R u79 Z751 79),(R Z4907 u26 26),(R Z7686 u122 122),(R u79 Z751 79)⟩,⟨Z1900,(R Z5647 u120 120),Z1900,Z1900⟩,⟨(R u113 Z2953 113),Z6410,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3829,Z6964,Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3845,Z6973,(R u1 Z6 1)⟩,⟨Z758,Z4913,Z7694,Z758⟩,⟨Z1911,(R Z5658 u96 96),Z1911,Z1911⟩,⟨Z2966,Z6444,Z2966,Z2966⟩⟩,⟨⟨(R u1 Z200 1),(R Z4130 u87 87),(R Z7124 u110 110),(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z5044 u120 120),(R Z7852 u122 122),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u106 Z2113 106),Z5859,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3188,Z6594,Z3188,Z3188⟩⟩,⟨⟨Z459,Z4490,(R Z7269 u82 82),Z459⟩,⟨Z1401,(R Z5190 u120 120),Z1401,Z1401⟩,⟨Z2478,Z6052,Z2478,Z2478⟩,⟨Z3378,Z6724,Z3378,Z3378⟩⟩,⟨⟨(R Z617 u108 108),(R (R (R Z4799 u26 26) u72 72) u87 87),Z7567,(R Z617 u108 108)⟩,⟨(R Z1628 u24 24),(R Z5517 u26 26),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2694 u100 100) u120 120),(R Z6206 u82 82),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3617,Z6831,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3882,(R Z6997 u110 110),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4963 u87 87) u120 120),(R Z7717 u122 122),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1966,(R (R Z5723 u38 38) u96 96),Z1966,Z1966⟩,⟨(R u127 Z3045 127),(R Z6492 u122 122),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z258,(R (R Z4325 u87 87) u96 96),(R Z7167 u110 110),Z258⟩,⟨(R Z1259 u26 26),(R (R Z5093 u38 38) u87 87),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2235,Z5954,Z2235,Z2235⟩,⟨(R u63 Z3238 63),(R Z6638 u110 110),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z497,(R Z4598 u38 38),Z7336,Z497⟩,⟨Z1447,(R Z5435 u87 87),Z1447,Z1447⟩,⟨(R u113 Z2528 113),Z6090,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3462,Z6746,Z3462,Z3462⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4821 u26 26) u72 72),(R Z7611 u122 122),(R u79 Z659 79)⟩,⟨(R u106 Z1758 106),(R (R Z5540 u26 26) u96 96),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2755,(R (R Z6232 u82 82) u122 122),Z2755,Z2755⟩,⟨Z3668,Z6854,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3990 u72 72) u87 87),(R Z7032 u110 110),(R u65 Z66 65)⟩,⟨(R Z940 u20 20),(R Z4982 u38 38),(R Z7753 u122 122),(R Z940 u20 20)⟩,⟨Z2010,(R (R Z5793 u38 38) u120 120),Z2010,Z2010⟩,⟨(R u44 Z3087 44),Z6539,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4371 u26 26),(R (R Z7226 u82 82) u122 122),(R u15 Z308 15)⟩,⟨Z1287,(R (R Z5112 u26 26) u120 120),Z1287,Z1287⟩,⟨(R u44 (R Z2265 u42 42) 44),Z5991,(R u44 (R Z2265 u42 42) 44),(R u44 (R Z2265 u42 42) 44)⟩,⟨(R u127 Z3260 127),Z6664,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z529 15),Z4704,(R Z7397 u122 122),(R u15 Z529 15)⟩,⟨Z1496,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1496,Z1496⟩,⟨(R u49 Z2547 49),Z6136,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3519,Z6772,Z3519,Z3519⟩⟩,⟨⟨Z695,(R (R (R Z4856 u72 72) u96 96) u120 120),Z7643,Z695⟩,⟨(R u44 (R u36 Z1820 36) 44),(R (R Z5574 u26 26) u120 120),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨Z2806,(R Z6279 u110 110),Z2806,Z2806⟩,⟨Z3739,(R Z6884 u82 82),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4074,Z7072,(R u65 Z127 65)⟩,⟨Z1023,(R Z5008 u96 96),(R Z7802 u122 122),Z1023⟩,⟨(R u36 Z2048 36),(R Z5816 u38 38),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u63 Z3139 63),Z6564,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z406,(R Z4417 u26 26),(R (R Z7244 u82 82) u110 110),Z406⟩,⟨Z1355,(R Z5160 u38 38),Z1355,Z1355⟩,⟨(R (R Z2369 u38 38) u42 42),Z6019,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3296 127),Z6704,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4745 u72 72),(R Z7449 u110 110),(R u44 Z581 44)⟩,⟨(R u86 Z1535 86),(R (R Z5496 u87 87) u120 120),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2622 113),(R Z6176 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3579,(R Z6814 u110 110),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4891 u72 72) u120 120),Z7665,(R u15 Z735 15)⟩,⟨(R u44 (R u36 Z1836 36) 44),(R (R Z5599 u38 38) u96 96),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R Z2883 u24 24),Z6324,(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3771,(R (R Z6913 u82 82) u110 110),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R Z6978 u110 110),(R u1 Z15 1)⟩,⟨(R u15 Z762 15),(R Z4918 u120 120),(R Z7701 u110 110),(R u15 Z762 15)⟩,⟨Z1919,(R Z5676 u38 38),Z1919,Z1919⟩,⟨(R (R Z2988 u26 26) u42 42),Z6456,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4146 u96 96),Z7129,(R u65 Z221 65)⟩,⟨Z1141,Z5049,Z1141,Z1141⟩,⟨Z2121,Z5864,Z2121,Z2121⟩,⟨Z3196,(R Z6600 u122 122),Z3196,Z3196⟩⟩,⟨⟨(R Z481 u42 42),Z4506,(R Z7276 u82 82),(R Z481 u42 42)⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R Z5419 u26 26) u87 87),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R (R Z2503 u108 108) u110 110),Z6062,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3397,Z6729,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4805 u72 72) u87 87),Z7576,(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5521 u26 26) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2713 49),(R Z6212 u82 82),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3632,Z6836,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3895 u72 72),(R Z7005 u110 110),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4967 u26 26),(R Z7731 u122 122),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1973,(R Z5738 u96 96),Z1973,Z1973⟩,⟨(R u127 Z3056 127),Z6503,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4338 u87 87),(R Z7171 u122 122),(R (R Z271 u22 22) u38 38)⟩,⟨Z1264,(R Z5098 u87 87),Z1264,Z1264⟩,⟨(R Z2240 u108 108),Z5960,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3248 127),Z6643,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4615 u38 38),Z7345,(R u106 Z501 106)⟩,⟨Z1456,(R (R Z5443 u87 87) u96 96),Z1456,Z1456⟩,⟨(R u113 Z2533 113),Z6095,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3467,(R Z6751 u82 82),Z3467,Z3467⟩⟩,⟨⟨Z676,(R (R Z4825 u26 26) u72 72),(R Z7627 u110 110),Z676⟩,⟨Z1783,(R (R Z5554 u26 26) u38 38),Z1783,Z1783⟩,⟨(R (R Z2776 u22 22) u38 38),Z6248,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3684,Z6863,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z88,(R Z4002 u72 72),(R Z7036 u122 122),Z88⟩,⟨(R u84 Z953 84),(R Z4988 u120 120),(R Z7767 u122 122),(R u84 Z953 84)⟩,⟨Z2025,(R (R Z5804 u38 38) u120 120),Z2025,Z2025⟩,⟨Z3115,Z6544,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4379 u26 26) u96 96),(R Z7230 u82 82),(R u15 Z317 15)⟩,⟨Z1326,(R Z5118 u38 38),Z1326,Z1326⟩,⟨Z2304,Z5996,Z2304,Z2304⟩,⟨(R u63 Z3265 63),(R Z6672 u122 122),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4718,Z7423,(R u79 Z544 79)⟩,⟨Z1503,(R (R Z5475 u38 38) u87 87),Z1503,Z1503⟩,⟨(R u49 Z2551 49),(R Z6154 u110 110),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3525,Z6784,Z3525,Z3525⟩⟩,⟨⟨Z714,(R (R Z4870 u38 38) u72 72),(R Z7648 u110 110),Z714⟩,⟨(R u36 Z1824 36),(R (R Z5578 u26 26) u120 120),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u63 Z2815 63),Z6286,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3747,Z6892,Z3747,Z3747⟩⟩⟩,⟨⟨⟨Z139,(R Z4085 u38 38),Z7107,Z139⟩,⟨(R Z1046 u22 22),(R Z5021 u38 38),(R Z7819 u110 110),(R Z1046 u22 22)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u120 120),Z5827,(R (R (R Z2079 u72 72) u100 100) u120 120),(R (R (R Z2079 u72 72) u100 100) u120 120)⟩,⟨(R u127 Z3153 127),Z6570,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4426 u96 96),(R Z7248 u82 82),(R u1 Z415 1)⟩,⟨Z1364,(R Z5164 u38 38),Z1364,Z1364⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z6026 u122 122),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3321,(R Z6710 u122 122),Z3321,Z3321⟩⟩,⟨⟨Z593,(R Z4749 u72 72),(R Z7457 u110 110),Z593⟩,⟨Z1545,(R Z5501 u87 87),Z1545,Z1545⟩,⟨(R u113 Z2633 113),(R Z6188 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3589,Z6818,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4898 u72 72) u120 120),Z7670,(R u79 Z744 79)⟩,⟨Z1871,(R (R Z5605 u96 96) u120 120),Z1871,Z1871⟩,⟨(R u49 Z2914 49),Z6338,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3810,Z6920,Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,Z6982,(R u65 Z20 65)⟩,⟨(R u15 Z766 15),(R Z4953 u87 87),Z7705,(R u15 Z766 15)⟩,⟨Z1951,Z5683,Z1951,Z1951⟩,⟨Z3018,Z6470,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z232 65),Z4158,(R Z7136 u122 122),(R u65 Z232 65)⟩,⟨(R Z1153 u24 24),Z5053,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R Z5869 u120 120),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨(R (R Z3224 u110 110) u122 122),(R Z6615 u110 110),(R (R Z3224 u110 110) u122 122),(R (R Z3224 u110 110) u122 122)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z4522 u96 96),(R (R Z7291 u82 82) u122 122),(R (R Z485 u26 26) u42 42)⟩,⟨(R u84 Z1428 84),(R (R Z5425 u26 26) u87 87),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u49 Z2511 49),Z6068,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3418,Z6736,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4811 u72 72) u87 87),Z7586,(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5530 u26 26),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2731 113),(R Z6222 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3641,Z6841,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3939 u38 38),Z7009,(R u1 Z41 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z4973 u26 26),Z7738,(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z1977,(R Z5743 u96 96),Z1977,Z1977⟩,⟨(R u127 Z3063 127),(R Z6518 u110 110),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z282,(R Z4354 u87 87),(R Z7177 u82 82),Z282⟩,⟨Z1273,(R Z5102 u26 26),Z1273,Z1273⟩,⟨(R u44 Z2249 44),Z5966,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3252 127),Z6648,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4638 u120 120),Z7359,(R u106 Z505 106)⟩,⟨Z1470,(R Z5449 u87 87),Z1470,Z1470⟩,⟨(R u113 Z2538 113),(R Z6102 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3493,(R Z6755 u82 82),Z3493,Z3493⟩⟩,⟨⟨Z685,(R (R Z4835 u72 72) u120 120),(R Z7632 u122 122),Z685⟩,⟨Z1810,(R (R Z5558 u26 26) u38 38),Z1810,Z1810⟩,⟨Z2787,Z6256,Z2787,Z2787⟩,⟨Z3701,(R Z6868 u122 122),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4026 u72 72),(R Z7044 u82 82),(R u1 Z102 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4993 u38 38),Z7779,(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2030,(R (R Z5808 u38 38) u120 120),Z2030,Z2030⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z6554 u110 110),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4391 u26 26),(R Z7235 u82 82),(R u79 Z344 79)⟩,⟨(R (R Z1339 u82 82) u122 122),(R Z5135 u120 120),(R (R Z1339 u82 82) u122 122),(R (R Z1339 u82 82) u122 122)⟩,⟨(R Z2343 u110 110),Z6002,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u63 Z3269 63),(R Z6694 u110 110),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4733 u72 72),Z7431,(R u79 Z555 79)⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R Z5479 u38 38) u87 87),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R (R Z2593 u82 82) u122 122),Z6160,(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,⟨Z3543,Z6790,Z3543,Z3543⟩⟩,⟨⟨(R Z721 u110 110),(R (R Z4874 u38 38) u72 72),Z7652,(R Z721 u110 110)⟩,⟨(R u36 Z1828 36),(R Z5582 u26 26),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u127 Z2849 127),Z6302,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3759,(R Z6904 u82 82),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4100,Z7111,(R u36 Z159 36)⟩,⟨(R u86 Z1059 86),(R (R Z5026 u38 38) u120 120),(R Z7828 u110 110),(R u86 Z1059 86)⟩,⟨Z2083,(R Z5835 u120 120),Z2083,Z2083⟩,⟨(R u127 Z3164 127),Z6579,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4450,(R (R Z7256 u82 82) u122 122),(R u1 Z426 1)⟩,⟨Z1382,Z5179,Z1382,Z1382⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6034 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3326,(R Z6714 u82 82),Z3326,Z3326⟩⟩,⟨⟨Z603,(R Z4756 u72 72),Z7465,Z603⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5505 u87 87),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2645,(R Z6194 u82 82),Z2645,Z2645⟩,⟨Z3596,Z6822,Z3596,Z3596⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4902 u72 72) u120 120),(R Z7683 u110 110),(R u79 Z748 79)⟩,⟨(R Z1896 u38 38),(R Z5624 u38 38),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2927 49),(R Z6348 u122 122),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3817,Z6934,Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,Z6989,(R u65 Z25 65)⟩,⟨(R u79 Z788 79),(R Z4958 u87 87),Z7712,(R u79 Z788 79)⟩,⟨Z1957,(R (R Z5719 u38 38) u96 96),Z1957,Z1957⟩,⟨(R u63 Z3031 63),Z6482,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z239 65),Z4186,(R Z7151 u122 122),(R u65 Z239 65)⟩,⟨Z1248,(R (R Z5088 u26 26) u87 87),Z1248,Z1248⟩,⟨(R u44 Z2191 44),Z5915,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R (R Z3228 u110 110) u122 122),Z6620,(R (R Z3228 u110 110) u122 122),(R (R Z3228 u110 110) u122 122)⟩⟩,⟨⟨Z491,(R (R Z4542 u96 96) u120 120),Z7321,Z491⟩,⟨(R u84 Z1435 84),(R (R Z5429 u26 26) u87 87),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u49 Z2524 49),Z6078,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3455,Z6740,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4815 u26 26) u72 72) u96 96),Z7595,(R u79 Z648 79)⟩,⟨Z1712,(R (R Z5536 u26 26) u96 96),Z1712,Z1712⟩,⟨(R u113 Z2744 113),(R Z6227 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3660,(R Z6847 u122 122),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3973 u72 72),Z7020,(R u1 Z45 1)⟩,⟨Z917,(R Z4977 u26 26),Z7748,Z917⟩,⟨Z2004,(R Z5749 u96 96),Z2004,Z2004⟩,⟨Z3082,Z6534,Z3082,Z3082⟩⟩,⟨⟨(R u86 Z292 86),(R Z4361 u87 87),(R Z7195 u82 82),(R u86 Z292 86)⟩,⟨Z1282,(R Z5107 u26 26),Z1282,Z1282⟩,⟨(R u44 (R u36 Z2259 36) 44),Z5982,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨(R u127 Z3256 127),(R Z6658 u110 110),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4686,(R Z7379 u110 110),(R u15 Z517 15)⟩,⟨Z1490,(R Z5453 u87 87),Z1490,Z1490⟩,⟨(R u49 Z2543 49),Z6110,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3500,(R (R Z6760 u82 82) u110 110),Z3500,Z3500⟩⟩,⟨⟨Z690,(R Z4848 u72 72),(R Z7639 u110 110),Z690⟩,⟨(R Z1814 u100 100),(R Z5564 u26 26),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u86 Z2797 86),Z6266,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3730,(R (R Z6880 u110 110) u122 122),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4042 u72 72),(R (R Z7052 u82 82) u122 122),(R u65 Z116 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R Z5003 u38 38) u96 96),(R Z7792 u110 110),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2038,(R Z5812 u38 38),Z2038,Z2038⟩,⟨(R u63 Z3125 63),Z6559,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z376 u24 24),(R (R Z4410 u26 26) u120 120),(R Z7239 u82 82),(R Z376 u24 24)⟩,⟨Z1344,(R Z5144 u96 96),Z1344,Z1344⟩,⟨Z2351,(R Z6014 u110 110),Z2351,Z2351⟩,⟨(R u63 Z3273 63),(R (R Z6699 u110 110) u122 122),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u44 Z569 44),(R Z4739 u72 72),(R Z7440 u110 110),(R u44 Z569 44)⟩,⟨(R u86 Z1531 86),(R (R Z5485 u87 87) u120 120),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u49 Z2608 49),(R Z6170 u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3559,Z6808,Z3559,Z3559⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4880 u72 72) u120 120),Z7658,(R u15 Z728 15)⟩,⟨(R u44 (R u36 Z1832 36) 44),(R Z5586 u26 26),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨Z2871,Z6312,Z2871,Z2871⟩,⟨Z3764,(R Z6908 u82 82),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z4108,Z7118,(R (R Z189 u72 72) u100 100)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z5034,(R Z7832 u122 122),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z2108 u42 42),(R Z5854 u120 120),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3177,(R Z6588 u110 110),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z441 65),Z4466,(R Z7262 u82 82),(R u65 Z441 65)⟩,⟨Z1392,Z5185,Z1392,Z1392⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6040,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3357,Z6720,Z3357,Z3357⟩⟩,⟨⟨(R Z613 u108 108),(R Z4764 u72 72),(R Z7483 u110 110),(R Z613 u108 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5509 u26 26),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u36 Z2664 36),(R Z6199 u82 82),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3613,Z6827,Z3613,Z3613⟩⟩,⟨⟨(R u79 Z752 79),Z4908,(R Z7687 u122 122),(R u79 Z752 79)⟩,⟨Z1901,Z5648,Z1901,Z1901⟩,⟨(R u113 Z2955 113),Z6412,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3830,Z6968,Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3847,Z6974,(R u1 Z7 1)⟩,⟨(R u15 Z759 15),Z4915,(R Z7696 u122 122),(R u15 Z759 15)⟩,⟨Z1913,(R Z5659 u96 96),Z1913,Z1913⟩,⟨Z2976,Z6450,Z2976,Z2976⟩⟩,⟨⟨(R u1 Z201 1),(R Z4134 u26 26),Z7125,(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z5045,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u106 Z2115 106),(R Z5860 u120 120),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3190,Z6595,Z3190,Z3190⟩⟩,⟨⟨Z460,Z4494,(R Z7272 u82 82),Z460⟩,⟨Z1404,(R Z5191 u120 120),Z1404,Z1404⟩,⟨Z2500,Z6054,Z2500,Z2500⟩,⟨Z3380,Z6725,Z3380,Z3380⟩⟩,⟨⟨Z618,(R (R Z4801 u72 72) u87 87),Z7568,Z618⟩,⟨Z1629,(R (R Z5518 u26 26) u120 120),Z1629,Z1629⟩,⟨Z2700,(R Z6207 u82 82),Z2700,Z2700⟩,⟨Z3618,Z6832,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3884,Z6998,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4964 u87 87),(R Z7727 u110 110),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1969,(R (R Z5724 u38 38) u96 96),Z1969,Z1969⟩,⟨(R u127 Z3049 127),Z6494,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4326 u87 87) u96 96),(R Z7168 u110 110),(R Z268 u22 22)⟩,⟨(R Z1260 u26 26),(R Z5094 u87 87),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2236 u108 108),Z5955,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3241 63),(R Z6639 u110 110),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4606 u38 38),(R Z7339 u110 110),(R u106 Z498 106)⟩,⟨Z1452,(R Z5439 u87 87),Z1452,Z1452⟩,⟨(R u113 Z2529 113),Z6091,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3463,(R Z6747 u122 122),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4822 u26 26) u72 72),Z7612,(R u79 Z660 79)⟩,⟨(R Z1761 u100 100),(R (R Z5541 u26 26) u96 96),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2764,Z6234,Z2764,Z2764⟩,⟨Z3670,(R Z6855 u122 122),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3991 u72 72) u87 87),(R (R Z7033 u110 110) u122 122),(R u65 Z68 65)⟩,⟨(R Z941 u20 20),Z4983,(R Z7763 u110 110),(R Z941 u20 20)⟩,⟨Z2015,(R Z5795 u38 38),Z2015,Z2015⟩,⟨(R u44 Z3091 44),Z6540,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4374 u26 26),(R Z7227 u82 82),(R u15 Z309 15)⟩,⟨Z1315,(R Z5113 u26 26),Z1315,Z1315⟩,⟨Z2295,Z5992,Z2295,Z2295⟩,⟨(R u127 Z3261 127),Z6666,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4706,Z7412,(R u15 Z531 15)⟩,⟨Z1497,(R (R Z5462 u87 87) u96 96),Z1497,Z1497⟩,⟨(R u49 Z2548 49),Z6139,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3521,Z6781,Z3521,Z3521⟩⟩,⟨⟨Z702,(R (R Z4857 u72 72) u96 96),Z7644,Z702⟩,⟨(R u36 Z1821 36),(R Z5575 u26 26),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u63 Z2808 63),(R Z6280 u110 110),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3742,Z6889,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4077 u96 96),Z7097,(R u65 Z128 65)⟩,⟨Z1037,(R (R Z5009 u96 96) u120 120),Z7815,Z1037⟩,⟨(R u36 Z2049 36),Z5823,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u63 Z3140 63),(R Z6566 u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4418 u26 26),(R Z7245 u82 82),(R u1 Z408 1)⟩,⟨Z1356,(R Z5161 u38 38),Z1356,Z1356⟩,⟨(R (R Z2370 u38 38) u42 42),Z6020,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R (R Z3316 u96 96) u120 120),(R Z6706 u122 122),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u44 Z584 44),(R Z4746 u72 72),Z7450,(R u44 Z584 44)⟩,⟨Z1536,(R Z5497 u87 87),Z1536,Z1536⟩,⟨(R u113 Z2623 113),(R Z6182 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3581,Z6815,Z3581,Z3581⟩⟩,⟨⟨(R u15 Z741 15),(R Z4892 u72 72),(R Z7666 u122 122),(R u15 Z741 15)⟩,⟨(R u36 Z1837 36),(R Z5600 u96 96),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R Z2884 u24 24),Z6328,(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3773,(R Z6914 u82 82),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3860,Z6979,(R u1 Z16 1)⟩,⟨(R u15 Z763 15),Z4919,Z7702,(R u15 Z763 15)⟩,⟨Z1920,(R (R Z5677 u38 38) u120 120),Z1920,Z1920⟩,⟨(R (R Z2989 u26 26) u42 42),Z6460,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4153 u38 38),Z7130,(R u65 Z225 65)⟩,⟨Z1142,Z5050,Z1142,Z1142⟩,⟨Z2135,Z5865,Z2135,Z2135⟩,⟨Z3197,Z6602,Z3197,Z3197⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4510,(R (R Z7277 u82 82) u122 122),(R (R Z482 u26 26) u42 42)⟩,⟨(R u84 Z1422 84),(R (R (R Z5420 u26 26) u87 87) u96 96),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2505 u108 108),Z6063,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3399,(R Z6730 u122 122),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4807 u72 72) u87 87),Z7579,(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5523 u26 26) u38 38),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2718 49),(R (R Z6218 u82 82) u110 110),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3635,Z6837,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3903,Z7006,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4968 u26 26) u96 96),(R Z7732 u122 122),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1974 u110 110),(R Z5739 u96 96),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u127 Z3057 127),Z6506,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4339 u87 87),(R Z7172 u122 122),(R (R Z272 u22 22) u38 38)⟩,⟨Z1265,(R (R Z5099 u87 87) u120 120),Z1265,Z1265⟩,⟨Z2241,(R Z5962 u82 82),Z2241,Z2241⟩,⟨(R u127 Z3249 127),Z6644,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z502,(R Z4618 u38 38),(R Z7349 u110 110),Z502⟩,⟨Z1464,(R (R Z5445 u38 38) u87 87),Z1464,Z1464⟩,⟨(R u113 Z2534 113),(R Z6098 u122 122),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3488,(R Z6752 u82 82),Z3488,Z3488⟩⟩,⟨⟨Z679,(R (R Z4827 u72 72) u96 96),(R (R Z7629 u110 110) u122 122),Z679⟩,⟨Z1791,(R (R Z5555 u26 26) u38 38),Z1791,Z1791⟩,⟨(R (R Z2777 u22 22) u38 38),Z6250,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3686,(R Z6865 u110 110),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4006 u72 72) u96 96),(R Z7041 u82 82),(R u1 Z91 1)⟩,⟨(R Z969 u87 87),Z4989,(R Z7768 u122 122),(R Z969 u87 87)⟩,⟨Z2027,(R Z5805 u38 38),Z2027,Z2027⟩,⟨(R (R Z3118 u108 108) u122 122),Z6546,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4386 u26 26) u38 38),(R Z7231 u82 82),(R u15 Z318 15)⟩,⟨(R Z1335 u82 82),Z5125,(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2318,Z5998,Z2318,Z2318⟩,⟨(R u63 Z3266 63),(R Z6690 u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4722 u120 120),Z7424,(R u79 Z545 79)⟩,⟨Z1504,(R (R Z5476 u38 38) u87 87),Z1504,Z1504⟩,⟨(R u113 Z2568 113),(R Z6155 u110 110),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3536,Z6785,Z3536,Z3536⟩⟩,⟨⟨Z718,(R (R Z4871 u38 38) u72 72),Z7649,Z718⟩,⟨(R u36 Z1825 36),(R Z5579 u26 26),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u63 Z2824 63),(R Z6290 u122 122),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3749,Z6894,Z3749,Z3749⟩⟩⟩,⟨⟨⟨Z141,(R Z4087 u38 38),Z7108,Z141⟩,⟨(R Z1048 u22 22),(R Z5023 u38 38),Z7820,(R Z1048 u22 22)⟩,⟨(R (R Z2080 u72 72) u120 120),(R Z5832 u120 120),(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨(R u127 Z3154 127),Z6571,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4434 u38 38),(R Z7250 u82 82),(R u1 Z420 1)⟩,⟨Z1366,Z5166,Z1366,Z1366⟩,⟨Z2401,(R Z6027 u122 122),Z2401,Z2401⟩,⟨Z3323,(R Z6711 u122 122),Z3323,Z3323⟩⟩,⟨⟨Z594,(R Z4750 u72 72),Z7458,Z594⟩,⟨(R u86 Z1546 86),(R Z5502 u87 87),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2634 113),(R Z6190 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3591,Z6819,Z3591,Z3591⟩⟩,⟨⟨(R u79 Z745 79),(R Z4899 u72 72),Z7671,(R u79 Z745 79)⟩,⟨(R Z1892 u38 38),(R Z5606 u96 96),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2917 49),Z6340,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3813,Z6921,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,Z6983,(R u65 Z21 65)⟩,⟨(R u15 Z767 15),(R Z4954 u87 87),(R Z7708 u110 110),(R u15 Z767 15)⟩,⟨Z1953,Z5704,Z1953,Z1953⟩,⟨(R u63 Z3024 63),Z6472,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4170,Z7138,(R u65 Z233 65)⟩,⟨(R Z1154 u24 24),(R Z5054 u120 120),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5870 u120 120),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R Z3225 u122 122),(R Z6616 u110 110),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨Z486,(R Z4530 u96 96),(R (R Z7292 u82 82) u122 122),Z486⟩,⟨(R u84 Z1429 84),(R (R Z5426 u26 26) u87 87),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2514 49),Z6071,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3420,Z6737,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4812 u72 72) u87 87),Z7590,(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5531 u26 26),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2732 113),(R Z6223 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3649,(R Z6844 u110 110),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3943,Z7016,(R u1 Z42 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4974 u26 26),(R Z7740 u122 122),(R (R Z887 u20 20) u22 22)⟩,⟨Z1978,(R Z5745 u96 96),Z1978,Z1978⟩,⟨Z3071,(R Z6520 u110 110),Z3071,Z3071⟩⟩,⟨⟨(R u86 Z283 86),(R (R Z4357 u87 87) u120 120),(R Z7179 u82 82),(R u86 Z283 86)⟩,⟨Z1274,(R Z5103 u26 26),Z1274,Z1274⟩,⟨(R u44 (R u36 Z2250 36) 44),Z5968,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R u127 Z3253 127),(R Z6650 u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z506,Z4646,Z7360,Z506⟩,⟨Z1471,(R Z5450 u87 87),Z1471,Z1471⟩,⟨(R u113 Z2540 113),(R Z6103 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3495,(R Z6756 u82 82),Z3495,Z3495⟩⟩,⟨⟨Z686,(R Z4836 u72 72),Z7633,Z686⟩,⟨Z1811,(R Z5560 u26 26),Z1811,Z1811⟩,⟨(R u86 Z2788 86),Z6260,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3703,(R Z6873 u122 122),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4030 u72 72),(R Z7046 u82 82),(R u1 Z103 1)⟩,⟨(R u84 Z1004 84),(R Z4999 u120 120),Z7780,(R u84 Z1004 84)⟩,⟨(R u36 Z2035 36),(R Z5809 u38 38),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R Z3122 u108 108),(R Z6555 u110 110),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z354,(R Z4398 u26 26),(R Z7236 u82 82),Z354⟩,⟨(R (R Z1340 u82 82) u122 122),Z5136,(R (R Z1340 u82 82) u122 122),(R (R Z1340 u82 82) u122 122)⟩,⟨(R Z2344 u110 110),Z6006,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3270 63),(R Z6695 u110 110),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4736 u72 72) u87 87),Z7432,(R u79 Z556 79)⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z5480 u38 38) u87 87),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2594,Z6162,Z2594,Z2594⟩,⟨Z3553,Z6791,Z3553,Z3553⟩⟩,⟨⟨(R Z722 u110 110),(R (R Z4875 u38 38) u72 72),Z7653,(R Z722 u110 110)⟩,⟨(R u44 (R u36 Z1829 36) 44),(R Z5583 u26 26),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R (R Z2855 u87 87) u120 120),Z6307,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3761,(R Z6905 u82 82),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4102,(R Z7114 u110 110),(R Z162 u20 20)⟩,⟨Z1069,(R Z5027 u38 38),(R (R Z7829 u110 110) u122 122),Z1069⟩,⟨(R Z2104 u42 42),(R Z5836 u120 120),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3165 127),Z6580,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4454,(R Z7257 u82 82),(R u65 Z434 65)⟩,⟨Z1388,(R Z5180 u120 120),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6035 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3327,Z6716,Z3327,Z3327⟩⟩,⟨⟨Z605,(R (R Z4757 u72 72) u96 96),Z7466,Z605⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5506 u87 87) u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2647,(R Z6195 u82 82),Z2647,Z2647⟩,⟨Z3598,Z6823,Z3598,Z3598⟩⟩,⟨⟨(R u79 Z749 79),(R Z4903 u72 72),(R (R Z7684 u110 110) u122 122),(R u79 Z749 79)⟩,⟨Z1897,Z5630,Z1897,Z1897⟩,⟨(R u49 Z2932 49),Z6404,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3823,Z6960,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3879,Z6992,(R u65 Z26 65)⟩,⟨(R u79 Z791 79),(R Z4960 u87 87),(R Z7714 u110 110),(R u79 Z791 79)⟩,⟨Z1960,(R (R Z5720 u38 38) u96 96),Z1960,Z1960⟩,⟨(R u63 Z3035 63),Z6484,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z244,(R (R Z4314 u26 26) u87 87),(R Z7154 u110 110),Z244⟩,⟨Z1254,(R Z5089 u87 87),Z1254,Z1254⟩,⟨(R u44 Z2193 44),Z5927,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R (R Z3229 u110 110) u122 122),Z6623,(R (R Z3229 u110 110) u122 122),(R (R Z3229 u110 110) u122 122)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4546 u96 96),Z7325,(R u106 Z492 106)⟩,⟨Z1436,(R (R Z5430 u26 26) u87 87),Z1436,Z1436⟩,⟨(R u113 Z2525 113),(R Z6086 u110 110),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3456,Z6741,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4817 u26 26) u38 38) u72 72),(R Z7596 u122 122),(R u79 Z656 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5537 u26 26) u96 96),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2745 113),(R Z6228 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3661,Z6849,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3974 u72 72),(R Z7021 u122 122),(R u65 Z62 65)⟩,⟨Z934,(R Z4978 u26 26),(R Z7750 u110 110),Z934⟩,⟨Z2006,(R (R Z5750 u96 96) u120 120),Z2006,Z2006⟩,⟨Z3084,Z6535,Z3084,Z3084⟩⟩,⟨⟨(R u86 Z293 86),(R Z4362 u87 87),(R Z7216 u82 82),(R u86 Z293 86)⟩,⟨Z1283,(R Z5109 u26 26),Z1283,Z1283⟩,⟨(R u44 (R u36 Z2260 36) 44),Z5984,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨(R u127 Z3257 127),(R Z6659 u110 110),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4694,Z7380,(R u15 Z518 15)⟩,⟨Z1492,(R (R (R Z5455 u38 38) u87 87) u96 96),Z1492,Z1492⟩,⟨(R u49 Z2544 49),Z6130,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3501,(R Z6761 u82 82),Z3501,Z3501⟩⟩,⟨⟨Z691,(R (R (R Z4850 u38 38) u72 72) u96 96),Z7640,Z691⟩,⟨(R Z1815 u100 100),(R Z5565 u26 26),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u86 Z2798 86),Z6270,(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3733,Z6881,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4046 u72 72),Z7058,(R u65 Z117 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z5004 u96 96),Z7794,(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2039,(R Z5813 u38 38),Z2039,Z2039⟩,⟨(R u63 Z3127 63),Z6560,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4411 u26 26) u120 120),(R Z7240 u82 82),(R Z377 u24 24)⟩,⟨Z1349,(R (R Z5145 u96 96) u120 120),Z1349,Z1349⟩,⟨Z2352,(R Z6015 u110 110),Z2352,Z2352⟩,⟨(R u63 Z3274 63),(R (R Z6700 u110 110) u122 122),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z573,(R (R Z4740 u72 72) u96 96),Z7441,Z573⟩,⟨Z1532,(R Z5486 u87 87),Z1532,Z1532⟩,⟨(R u49 Z2609 49),(R Z6172 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3561,Z6810,Z3561,Z3561⟩⟩,⟨⟨(R u15 Z731 15),(R Z4881 u72 72),Z7660,(R u15 Z731 15)⟩,⟨(R u44 (R u36 Z1833 36) 44),(R Z5587 u96 96),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨Z2880,Z6314,Z2880,Z2880⟩,⟨Z3765,(R Z6909 u82 82),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z194,(R Z4110 u120 120),Z7119,Z194⟩,⟨(R u88 (R u86 Z1106 86) 88),Z5035,(R Z7849 u110 110),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2109,Z5855,Z2109,Z2109⟩,⟨Z3182,Z6590,Z3182,Z3182⟩⟩,⟨⟨(R u65 Z446 65),(R Z4470 u96 96),(R Z7263 u82 82),(R u65 Z446 65)⟩,⟨Z1393,(R Z5187 u120 120),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6042,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3372,Z6721,Z3372,Z3372⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4765 u72 72) u120 120),Z7486,(R Z614 u108 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5510 u26 26) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2669 u20 20),(R Z6200 u82 82),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3614,(R Z6828 u122 122),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z753 79),Z4909,Z7688,(R u79 Z753 79)⟩,⟨Z1905,(R Z5650 u120 120),Z1905,Z1905⟩,⟨(R u113 Z2956 113),Z6414,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3831,(R Z6970 u122 122),Z3831,Z3831⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33600 ok33600)
