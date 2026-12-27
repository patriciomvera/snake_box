import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s12468 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 120957419880486) (lf 90117) (lf 90117)) (lf 1466419) (lf 1892515) (lf 589840)) (node (node (lf 92369178402950) (lf 134153036005436) (lf 92369178402950) (lf 92369178402950)) (lf 103366643826842) (lf 206716307144760) (lf 116559910174766)) (node (lf 14295408773) (lf 129207314800843) (lf 3391803) (lf 90167202013220)) (node (lf 6509830161) (lf 134705007206611) (lf 3416479) (lf 7453151215494289850380))) (node (node (node (lf 7158066364012550996100) (lf 945857082320945200) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 12013838485) (lf 1876133) (lf 113256140750864)) (node (node (lf 9887580933094851559428) (lf 13556875338) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 11806208975238779502624) (lf 3252619) (lf 786504)) (node (lf 10330428900450345598984) (lf 44535388872717) (lf 3342661) (lf 120953527591004)) (node (lf 1026913085091496068) (lf 14430126230) (lf 13087473688) (lf 891789699281633292))) (node (node (node (lf 10000375941) (lf 16375513136) (lf 10000375941) (lf 10000375941)) (lf 31339772796967) (lf 8255266891) (lf 10201563160)) (node (lf 26939175837705) (lf 97926681115941660810297348) (lf 3490073) (lf 6443073600)) (node (lf 15944730714125) (lf 53331750412361) (lf 3318163) (lf 7231889363602151653384)) (node (lf 26940786647049) (lf 68725987057749) (lf 1597560) (lf 7453367392674450538516))) (node (node (node (lf 11208351879) (lf 12348686392) (lf 11208351879) (lf 11208351879)) (lf 66524816023593) (lf 16309182643) (lf 85768350007324)) (node (lf 46731190509587) (lf 1035941177349128326) (lf 3162411) (lf 8053850188)) (node (lf 778263) (lf 133605092925651) (lf 3285391) (lf 9002857859474782650376)) (node (lf 8633913991695749628042) (lf 1585320401457250336) (lf 119859854442586) (lf 111061680865316)))) (node (node (node (node (lf 77978150488493595035746308) (lf 6936804527508742930474) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 11289920815357025861650) (lf 1990851) (lf 983056)) (node (node (lf 5033271307) (lf 13153992772) (lf 5033271307) (lf 5033271307)) (lf 68723839311931) (lf 68727732084845) (lf 12214403126)) (node (lf 5838675991) (lf 1053955576127045770) (lf 3277117) (lf 12617244732)) (node (lf 319523) (lf 134704470319253) (lf 3383707) (lf 828739301008605196))) (node (node (node (lf 2483101701) (lf 945863679390810160) (lf 2483101701) (lf 2483101701)) (lf 12416491669) (lf 6912794663) (lf 119853210615824)) (node (node (lf 85771370446980) (lf 16375513168) (lf 85771370446980) (lf 85771370446980)) (lf 614467) (lf 3326211) (lf 786508)) (node (lf 6789122479188201341064) (lf 59929625468997) (lf 3260747) (lf 6936606350433440595976)) (node (lf 88859811084653856798556166) (lf 51133398278219) (lf 11275624488) (lf 120955675049996))) (node (node (node (lf 13221666949) (lf 115460666966066) (lf 13221666949) (lf 13221666949)) (lf 93696104730989123407757334) (lf 1639370194860933196) (lf 92369446043676)) (node (lf 82209907429036952849072136) (lf 125357547602052) (lf 3359007) (lf 116553870311496)) (node (lf 51131384569869) (lf 53331750395921) (lf 3490145) (lf 945830694041813000)) (node (lf 12416524455) (lf 68725718491165) (lf 100066497658934) (lf 909808495837659156))) (node (node (node (lf 13356032135) (lf 120958627840056) (lf 13356032135) (lf 13356032135)) (lf 11511308765289750265880) (lf 13724918087124272316500) (lf 102265856147496)) (node (lf 10182981044251920580612) (lf 44535120453641) (lf 3211569) (lf 117655798022230)) (node (lf 1319055) (lf 1744981) (lf 3277173) (lf 882780301003620360)) (node (lf 61026049810471) (lf 942187) (lf 83567178874896) (lf 11006738468)))) (node (node (node (node (lf 1335429) (lf 11409162282) (lf 1335429) (lf 1335429)) (lf 12550824083) (lf 7852630117) (lf 116553870213136)) (node (node (lf 10403029131) (lf 134153572876356) (lf 10403029131) (lf 10403029131)) (lf 12685107357) (lf 68727329235005) (lf 12214796342)) (node (lf 14429659287) (lf 44535388921869) (lf 3506497) (lf 108858899685446)) (node (lf 1368227) (lf 1098999269653364932) (lf 1335312) (lf 76973062094860))) (node (node (node (lf 4630618117) (lf 108858899480624) (lf 4630618117) (lf 4630618117)) (lf 16443023509) (lf 1892521) (lf 92369177608216)) (node (node (lf 10470137988) (lf 134155183489116) (lf 10470137988) (lf 10470137988)) (lf 1663171) (lf 3457297) (lf 14228062292)) (node (lf 828750302635278472) (lf 100949364644900102929432590) (lf 3244369) (lf 76974940848136)) (node (lf 8486285992611741450374) (lf 121510733439179) (lf 1335360) (lf 747678905225494548))) (node (node (node (lf 4764803079) (lf 7231970454783723536440) (lf 4764803079) (lf 4764803079)) (lf 101167352135830) (lf 7449960495) (lf 10469507100)) (node (lf 5570256915) (lf 56630151028807) (lf 3195173) (lf 117654187327560)) (node (lf 121506840682645) (lf 63228026200147) (lf 3228003) (lf 828737103596027912)) (node (lf 12416524425) (lf 14832844956) (lf 10939531340) (lf 9932996628))) (node (node (node (lf 40133852274697) (lf 882808886426894396) (lf 40133852274697) (lf 40133852274697)) (lf 12416524441) (lf 8121147507) (lf 113260972589096)) (node (lf 10268876947) (lf 58829174317131) (lf 3195187) (lf 846751500964691976)) (node (lf 87971266216078) (lf 64327135158341) (lf 3375481) (lf 9127460872)) (node (lf 11745411214) (lf 1892581) (lf 85768349646864) (lf 11140464678)))) (node (node (node (node (lf 1597575) (lf 11945787440) (lf 1597575) (lf 1597575)) (lf 12416606357) (lf 7852564517) (lf 8053653520)) (node (node (lf 13624369291) (lf 120959567364166) (lf 13624369291) (lf 13624369291)) (lf 35738222010417) (lf 1007711) (lf 786496)) (node (lf 14429905047) (lf 59929625469003) (lf 3195205) (lf 115455969452114)) (node (lf 1315106069458231330) (lf 1098999269653250196) (lf 117660831105040) (lf 103363488743436))) (node (node (node (lf 9463472261) (lf 14093533232) (lf 9463472261) (lf 9463472261)) (lf 1098979476094877844) (lf 7449976939) (lf 10201137176)) (node (lf 13892706443) (lf 55531042054213) (lf 3277077) (lf 963870382258569270)) (node (lf 12550643867) (lf 13893157006) (lf 3342675) (lf 8117233999950018412552)) (node (lf 26940786663461) (lf 120410617757850) (lf 1335372) (lf 97866467393556))) (node (node (node (lf 9597689991) (lf 8117450199120411656248) (lf 9597689991) (lf 9597689991)) (lf 35737953558553) (lf 7852679219) (lf 117658213859356)) (node (lf 12013707411) (lf 56629748359175) (lf 3326245) (lf 113256140750924)) (node (lf 8117414155484147122316) (lf 102158438002440724053245970) (lf 3178861) (lf 7453331357280361742344)) (node (lf 10994736874783047434250) (lf 778327) (lf 113262784905294) (lf 11006246948))) (node (node (node (lf 79791760605869320014209028) (lf 108864268189756) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (lf 94905178124558541550600218) (lf 7986667575) (lf 11275305000)) (node (lf 10268876933) (lf 99739700883462732043010058) (lf 3359031) (lf 76973062479884)) (node (lf 2214797329) (lf 51132995510293) (lf 3539321) (lf 134149546344456)) (node (lf 35737416572945) (lf 1876131) (lf 92367298560016) (lf 107763280150566))))) (node (node (node (node (node (lf 155653) (lf 134151559610406) (lf 155653) (lf 155653)) (lf 11289668611578869858322) (lf 1990891) (lf 622608)) (node (node (lf 92369178402948) (lf 990895279363031100) (lf 92369178402948) (lf 92369178402948)) (lf 102816283967642) (lf 8389615707) (lf 11677728814)) (node (lf 7822122132367603810436) (lf 120410416439435) (lf 3440955) (lf 103360468844592)) (node (lf 6510092321) (lf 121510330785941) (lf 3506557) (lf 81373255860236))) (node (node (node (lf 1089541) (lf 12348489776) (lf 1089541) (lf 1089541)) (lf 16443138197) (lf 16443547845) (lf 116554675683344)) (node (node (lf 9887797105876965343236) (lf 134153975529546) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 11806208975238511067168) (lf 3260675) (lf 983112)) (node (lf 84122774184073) (lf 59929625501773) (lf 3424585) (lf 5460866824533992112136)) (node (lf 1368103) (lf 14430027926) (lf 10940022812) (lf 111060070252556))) (node (node (node (lf 11074117765) (lf 103366038880306) (lf 11074117765) (lf 11074117765)) (lf 65424767508503) (lf 7181262891) (lf 83569326686232)) (node (lf 44531361882121) (lf 97926681115943859833552900) (lf 3375389) (lf 116556286296128)) (node (lf 33537050976269) (lf 44535523123217) (lf 3408225) (lf 7453250292487068925960)) (node (lf 31338833158153) (lf 68725987057741) (lf 1335420) (lf 107762072190996))) (node (node (node (lf 13355835527) (lf 990893079265935416) (lf 13355835527) (lf 13355835527)) (lf 66524816023577) (lf 2007157) (lf 981870487116922908)) (node (lf 46731190542357) (lf 1035945575395639430) (lf 3195179) (lf 8322285644)) (node (lf 86441664369572614215221262) (lf 118211795902611) (lf 3482023) (lf 7453367386077380771848)) (node (lf 1433647) (lf 876645) (lf 10939727968) (lf 11006509092)))) (node (node (node (node (lf 1106053) (lf 101166478721066) (lf 1106053) (lf 1106053)) (lf 12550856883) (lf 1990819) (lf 1015824)) (node (node (lf 2885804043) (lf 115461874925636) (lf 2885804043) (lf 2885804043)) (lf 68723570860061) (lf 68727732084797) (lf 12214435894)) (node (lf 10268893331) (lf 1053962173196812426) (lf 3350935) (lf 13153894463)) (node (lf 352291) (lf 134705007206597) (lf 3408255) (lf 882782497342357516))) (node (node (node (lf 4630585349) (lf 13153894448) (lf 4630585349) (lf 4630585349)) (lf 16443187365) (lf 1892551) (lf 8053850128)) (node (node (lf 9463480452) (lf 14093746258) (lf 9463480452) (lf 9463480452)) (lf 680003) (lf 3211529) (lf 983116)) (node (lf 720660063086346376) (lf 51132458639373) (lf 3293515) (lf 7231754255613330292744)) (node (lf 88859811120682653817520134) (lf 50033349713947) (lf 11678277678) (lf 9396125708))) (node (node (node (lf 13221798021) (lf 120958225186866) (lf 13221798021) (lf 13221798021)) (lf 93696104730988573316399126) (lf 1639378441399517260) (lf 95667980976156)) (node (lf 3422724115) (lf 1026937276495052932) (lf 3490079) (lf 6443073608)) (node (lf 85837127663781805736280084) (lf 53331750363153) (lf 3514795) (lf 9127198728)) (node (lf 11342766217) (lf 105181121531399715726983244) (lf 107214866579514) (lf 9932767252))) (node (node (node (lf 13745036271623) (lf 12348915768) (lf 13745036271623) (lf 13745036271623)) (lf 12416639145) (lf 13724936101522781798484) (lf 11274813480)) (node (lf 10182981046450943836164) (lf 44535120437257) (lf 3244337) (lf 117656066457686)) (node (lf 1269911) (lf 51132995625029) (lf 3309941) (lf 108860778528776)) (node (lf 96218744414351) (lf 876579) (lf 954846689523597328) (lf 846767993437683750)))) (node (node (node (node (lf 1597573) (lf 120957688315946) (lf 1597573) (lf 1597573)) (lf 16308986035) (lf 7315693637) (lf 6442975248)) (node (node (lf 11476770955) (lf 111063962566726) (lf 11476770955) (lf 11476770955)) (lf 532543) (lf 14020088513050675347548) (lf 589888)) (node (lf 12282159251) (lf 51132458688581) (lf 3522881) (lf 13556768842)) (node (lf 1400995) (lf 990909030104334484) (lf 10939269136) (lf 828739302619283468))) (node (node (node (lf 2483200005) (lf 13556596784) (lf 2483200005) (lf 2483200005)) (lf 846777896962130068) (lf 1876137) (lf 95667712540696)) (node (node (lf 1140973575) (lf 16375513196) (lf 1140973575) (lf 1140973575)) (lf 1728707) (lf 3490065) (lf 14362083414)) (node (lf 828750302635262088) (lf 113813078204559) (lf 3162451) (lf 8117197971152999383048)) (node (lf 8486322021408760414342) (lf 121510733439131) (lf 1597504) (lf 6567788569145960087572))) (node (node (node (lf 4764852231) (lf 846777890384609336) (lf 4764852231) (lf 4764852231)) (lf 101167352037526) (lf 7449927759) (lf 10469572636)) (node (lf 5570453523) (lf 43435608825863) (lf 3227941) (lf 119853210615880)) (node (lf 121506840682637) (lf 50033483997203) (lf 3260771) (lf 101164197019656)) (node (lf 828755251310133384) (lf 14832795804) (lf 13087014988) (lf 134150351650836))) (node (node (node (lf 40134926016521) (lf 107764756545596) (lf 40134926016521) (lf 40134926016521)) (lf 101717040758936) (lf 8121147495) (lf 117659019165736)) (node (lf 10537312403) (lf 58829979623499) (lf 3227955) (lf 846751503112175624)) (node (lf 2214830105) (lf 46734814781461) (lf 3424633) (lf 945830695786921992)) (node (lf 35737416622121) (lf 1925349) (lf 11274616848) (lf 6936804525309719674918)))) (node (node (node (node (lf 1204363) (lf 846777889042399280) (lf 1204363) (lf 1204363)) (lf 16443187379) (lf 6778560549) (lf 113254932774928)) (node (node (lf 13624500363) (lf 13556645962) (lf 13624500363) (lf 13624500363)) (lf 35737953509409) (lf 974943) (lf 983104)) (node (lf 1253401) (lf 59928551710733) (lf 3227973) (lf 14764728412)) (node (lf 10773348921001831055364) (lf 118211661586583) (lf 10939531280) (lf 846753703007846412))) (node (node (node (lf 10000343173) (lf 115455969345584) (lf 10000343173) (lf 10000343173)) (lf 1098981675118133396) (lf 7315742795) (lf 10201169944)) (node (lf 11745222791) (lf 46734143692805) (lf 3293461) (lf 981884780768084022)) (node (lf 14698127515) (lf 113813011087502) (lf 3391835) (lf 90169080578056)) (node (lf 31338833174565) (lf 1810525) (lf 14362632278) (lf 101165002326036))) (node (node (node (lf 10134560903) (lf 882806689282687032) (lf 10134560903) (lf 10134560903)) (lf 66524816023607) (lf 7718199347) (lf 10469769244)) (node (lf 14161191059) (lf 127008023109831) (lf 3162407) (lf 116554675683404)) (node (lf 8117414157133615890572) (lf 102158438020455122562727954) (lf 3244397) (lf 846751502105542664)) (node (lf 10994736881380117200906) (lf 778319) (lf 981901280086278228) (lf 101166076067876))) (node (node (node (lf 92919001325701) (lf 12617121852) (lf 92919001325701) (lf 92919001325701)) (lf 103916399648939) (lf 206716307161204) (lf 11677466670)) (node (lf 14295441557) (lf 99740291179273090748661770) (lf 3424567) (lf 738671709124853780)) (node (lf 4362346521) (lf 64327672045589) (lf 3187075) (lf 990866692060708872)) (node (lf 1369121227842846736) (lf 1925351) (lf 11677319184) (lf 891803992932794406))))) (node (node (node (node (node (lf 155655) (lf 846770192460939306) (lf 155655) (lf 155655)) (lf 11289920815357227327522) (lf 1925315) (lf 14227767312)) (node (node (lf 1006739467) (lf 108864805060676) (lf 1006739467) (lf 1006739467)) (lf 1548349) (lf 8389615675) (lf 11677925422)) (node (lf 1237015) (lf 129206509461643) (lf 3506491) (lf 11946156082)) (node (lf 10805813401) (lf 134704470319301) (lf 3539325) (lf 666609717912698892))) (node (node (node (lf 872488965) (lf 1098979471933243440) (lf 872488965) (lf 872488965)) (lf 12685090981) (lf 15369543845) (lf 116556286296080)) (node (node (lf 9887797112474035109892) (lf 14764703824) (lf 9887797112474035109892) (lf 9887797112474035109892)) (lf 1597507) (lf 3285391) (lf 1015880)) (node (lf 88520954912905) (lf 51132727140365) (lf 3457353) (lf 6272523563778688778248)) (node (lf 30239724216359) (lf 118211594469526) (lf 837759151358033948) (lf 9395896332))) (node (node (node (lf 13221601413) (lf 107764085456946) (lf 13221601413) (lf 13221601413)) (lf 93696104730989123407855654) (lf 15772246187) (lf 963853889584152600)) (node (lf 44533509398541) (lf 125358554259650) (lf 3391773) (lf 117654187327552)) (node (lf 51129237020685) (lf 53331750395977) (lf 3440993) (lf 765686710691774472)) (node (lf 31339370061833) (lf 68725987057693) (lf 107214061666350) (lf 882786898073387028))) (node (node (node (lf 11208417415) (lf 101162318168120) (lf 11208417415) (lf 11208417415)) (lf 66524279021593) (lf 68727597867093) (lf 95668786282536)) (node (lf 10182728842672787832836) (lf 44535120453701) (lf 3244331) (lf 963886874932985940)) (node (lf 1319067) (lf 8929206034056162730178) (lf 3178869) (lf 7748515291257270468616)) (node (lf 26941189349415) (lf 942181) (lf 10939760736) (lf 115459727441956)))) (node (node (node (node (lf 1138821) (lf 103365502009386) (lf 1138821) (lf 1138821)) (lf 12282388627) (lf 8929278100447367282850) (lf 954863182198259728)) (node (node (lf 5033517067) (lf 120959433146436) (lf 5033517067) (lf 5033517067)) (lf 68723839311901) (lf 68727329366109) (lf 116560447045686)) (node (lf 10268893319) (lf 44535388921925) (lf 3375425) (lf 13154115652)) (node (lf 417827) (lf 121510330671253) (lf 3441023) (lf 76971183046668))) (node (node (node (lf 1409392645) (lf 107759387836464) (lf 1409392645) (lf 1409392645)) (lf 12684927125) (lf 1892519) (lf 8322285584)) (node (node (lf 10470137994) (lf 134154512400466) (lf 10470137994) (lf 10470137994)) (lf 1614019) (lf 3293453) (lf 13825212494)) (node (lf 828750302635278484) (lf 59928551661581) (lf 3342667) (lf 7453115184498247565320)) (node (lf 100617059377319) (lf 104576584825608357357961290) (lf 12215148598) (lf 134149814779916))) (node (node (node (lf 1006706695) (lf 11946262578) (lf 1006706695) (lf 1006706695)) (lf 101717107859607) (lf 13429788191944845590604) (lf 100066027552796)) (node (lf 5570207763) (lf 1630279) (lf 3522847) (lf 113256140750920)) (node (lf 86322065875085) (lf 12396644407632502292552) (lf 3539297) (lf 97865662087176)) (node (lf 12416524453) (lf 121510733455517) (lf 10939531328) (lf 115458653700116))) (node (node (node (lf 40133852209159) (lf 990893080339775544) (lf 40133852209159) (lf 40133852209159)) (lf 12416639129) (lf 16443662549) (lf 11274879016)) (node (lf 10182981046451145187332) (lf 1477224663142154308) (lf 3326257) (lf 119854821277786)) (node (lf 1269903) (lf 64327672045651) (lf 3342709) (lf 111059801817096)) (node (lf 11745444006) (lf 942115) (lf 83569326358544) (lf 882796790993518630)))) (node (node (node (node (lf 1138823) (lf 134151828045866) (lf 1138823) (lf 1138823)) (lf 12685090995) (lf 7315693605) (lf 116553870278672)) (node (node (lf 13624254603) (lf 13288210502) (lf 13624254603) (lf 13624254603)) (lf 516155) (lf 14020088513050675216444) (lf 622656)) (node (lf 14429642899) (lf 59928551710789) (lf 3547567) (lf 111057922941002)) (node (lf 1466531) (lf 1098999269653364884) (lf 10939334672) (lf 101164465455116))) (node (node (node (lf 4630683653) (lf 655408) (lf 4630683653) (lf 4630683653)) (lf 1098981675520901284) (lf 15436906664) (lf 100065759117336)) (node (lf 3154255887) (lf 1613893) (lf 3178773) (lf 954863182198341686)) (node (lf 3959660571) (lf 13893189830) (lf 3277139) (lf 630578721870413832)) (node (lf 8486322024707295297670) (lf 120960977617098) (lf 1335368) (lf 945837291111579668))) (node (node (node (lf 4764917767) (lf 882806687403638840) (lf 4764917767) (lf 4764917767)) (lf 100617260679318) (lf 1990771) (lf 10469605404)) (node (lf 10134659219) (lf 56630687899719) (lf 3260709) (lf 8053850184)) (node (lf 121506572181645) (lf 63227623530515) (lf 3309923) (lf 7231970428395444469768)) (node (lf 1400875) (lf 794719) (lf 13087244364) (lf 990873289130475540))) (node (node (node (lf 40134926082057) (lf 882808888305942588) (lf 40134926082057) (lf 40134926082057)) (lf 1531963) (lf 8121147479) (lf 11275075624)) (node (lf 86321931657349) (lf 58829979607051) (lf 3277107) (lf 9127583752)) (node (lf 2214830097) (lf 64327135158293) (lf 3449251) (lf 120955406614536)) (node (lf 26941189333009) (lf 1990885) (lf 92363272028176) (lf 101166210285606)))) (node (node (node (node (lf 1597579) (lf 882806686598234160) (lf 1597579) (lf 1597579)) (lf 12685041813) (lf 2007269) (lf 116553870311440)) (node (node (lf 42332338626571) (lf 115462277578826) (lf 42332338626571) (lf 42332338626571)) (lf 11806208975238779568176) (lf 14093861976347205419070) (lf 622664)) (node (lf 31337759285257) (lf 51132727140421) (lf 3260741) (lf 884831)) (node (lf 1315106069256880132) (lf 14430126278) (lf 13087244304) (lf 882782498147827724))) (node (node (node (lf 11074084997) (lf 14764703792) (lf 11074084997) (lf 11074084997)) (lf 1098981675520786580) (lf 7315742763) (lf 116558433779736)) (node (lf 13892968591) (lf 97926681115943860034904130) (lf 3326229) (lf 963872581281824826)) (node (lf 14698373275) (lf 44535523156041) (lf 3539291) (lf 91268592222216)) (node (lf 31339370061863) (lf 68725987057755) (lf 1335392) (lf 103364025614356))) (node (node (node (lf 11208302727) (lf 108863999754296) (lf 11208302727) (lf 11208302727)) (lf 66524279136281) (lf 16443662547) (lf 10469965852)) (node (lf 14161436819) (lf 118211393151111) (lf 3211559) (lf 117654187327564)) (node (lf 778273) (lf 102158438020456222074355730) (lf 3260781) (lf 8117414143935113560072)) (node (lf 1053937981793255562) (lf 1585320401457348640) (lf 117660831416406) (lf 107763145932836))) (node (node (node (lf 83572078723204) (lf 120958896275516) (lf 83572078723204) (lf 83572078723204)) (lf 846779546229620890) (lf 1693419988264583224) (lf 11677532206)) (node (lf 10537312389) (lf 99740291233316286277107722) (lf 3277113) (lf 9932890132)) (node (lf 6509830169) (lf 64327135043605) (lf 3219847) (lf 1098953083654602760)) (node (lf 1369129474381430800) (lf 1990887) (lf 12214255632) (lf 11140726822))))) (node (node (node (node (node (lf 155659) (lf 11408900138) (lf 155659) (lf 155659)) (lf 11289920813158002606098) (lf 1925283) (lf 786448)) (node (node (lf 2885787659) (lf 111063828348996) (lf 2885787659) (lf 2885787659)) (lf 35738222026781) (lf 8255332443) (lf 12214337590)) (node (lf 3691192343) (lf 981897982089117834) (lf 3178813) (lf 103360469008444)) (node (lf 303139) (lf 117112149942421) (lf 3359103) (lf 90169349013516))) (node (node (node (lf 1409359877) (lf 107757508788272) (lf 1409359877) (lf 1409359877)) (lf 16443220153) (lf 1892455) (lf 117654187327504)) (node (node (lf 85771370446980) (lf 884816) (lf 85771370446980) (lf 85771370446980)) (lf 565315) (lf 3318163) (lf 14362001484)) (node (lf 101715094446217) (lf 59928820162573) (lf 3162443) (lf 6789032397843495747592)) (node (lf 56628540137479) (lf 1794139) (lf 107212853313564) (lf 115458116829196))) (node (node (node (lf 11074183301) (lf 11946033202) (lf 11074183301) (lf 11074183301)) (lf 93696104730989123407855638) (lf 1639378441399517284) (lf 981868288093667352)) (node (lf 44533509398537) (lf 116561454579844) (lf 3522845) (lf 119853210615872)) (node (lf 51131384569877) (lf 44535388905489) (lf 3473761) (lf 828737101985349640)) (node (lf 11342766245) (lf 68725718556749) (lf 963877534855512118) (lf 111060607123476))) (node (node (node (lf 13355901063) (lf 115461069619256) (lf 13355901063) (lf 13355901063)) (lf 11511056563710617518104) (lf 66528306045013) (lf 100066832859176)) (node (lf 10182981046451145187346) (lf 40136939708425) (lf 3260715) (lf 981902372954128470)) (node (lf 1319063) (lf 8929206032956583854226) (lf 3228021) (lf 107761266884616)) (node (lf 26941189316623) (lf 876647) (lf 10200743952) (lf 120957285662756)))) (node (node (node (node (lf 1204357) (lf 107763548586026) (lf 1204357) (lf 1204357)) (lf 16308953267) (lf 1876069) (lf 100062001020944)) (node (node (lf 9597722763) (lf 13154222148) (lf 9597722763) (lf 9597722763)) (lf 1423205656064114716) (lf 68727329366077) (lf 119858981978166)) (node (lf 12282175639) (lf 59928820162635) (lf 3440961) (lf 13288333382)) (node (lf 1351843) (lf 134704470204565) (lf 3539327) (lf 9395634188))) (node (node (node (lf 2483134469) (lf 13288128560) (lf 2483134469) (lf 2483134469)) (lf 16443220117) (lf 15503777959) (lf 85772107743256)) (node (node (lf 85771370446980) (lf 14764834908) (lf 85771370446980) (lf 85771370446980)) (lf 1630403) (lf 3326221) (lf 14227865684)) (node (lf 828746454143238280) (lf 59929625468941) (lf 3408207) (lf 7748263089678137262088)) (node (lf 8486322024707362447522) (lf 104576584825608357357961242) (lf 12483584058) (lf 990868891083964428))) (node (node (node (lf 2617319431) (lf 134152364916786) (lf 2617319431) (lf 2617319431)) (lf 828762948696850582) (lf 1639378441399468108) (lf 102265050841116)) (node (lf 5570224147) (lf 47834058006599) (lf 3178789) (lf 116554675683400)) (node (lf 88521223348365) (lf 1728595) (lf 3162467) (lf 6936804508817045258248)) (node (lf 11342749833) (lf 14832845012) (lf 117660831105100) (lf 120956211920916))) (node (node (node (lf 22541666230281) (lf 7305793462074738245692) (lf 22541666230281) (lf 22541666230281)) (lf 101717107875993) (lf 134706416615636) (lf 11274911784)) (node (lf 86321931657363) (lf 1477224663142154248) (lf 3162419) (lf 119855089713242)) (node (lf 1237135) (lf 51132995624981) (lf 3252619) (lf 909801898767892488)) (node (lf 11745443982) (lf 106994141370981130044981282) (lf 10469212176) (lf 945847186716229670)))) (node (node (node (node (lf 1204359) (lf 945853783786012720) (lf 1204359) (lf 1204359)) (lf 12416606373) (lf 7852564549) (lf 6443040784)) (node (node (lf 13624270987) (lf 115462009143366) (lf 13624270987) (lf 13624270987)) (lf 516151) (lf 14020088513050138345532) (lf 14227767360)) (node (lf 14429642887) (lf 42336231399437) (lf 3178821) (lf 14093639762)) (node (lf 1315073083908046852) (lf 1098995421161226388) (lf 10939367440) (lf 846753701128798220))) (node (node (node (lf 4630814725) (lf 7248412720) (lf 4630814725) (lf 4630814725)) (lf 1098981675520901268) (lf 1925227) (lf 10201071640)) (node (lf 11745222795) (lf 46734412161093) (lf 3227925) (lf 100062001201206)) (node (lf 6107144219) (lf 13893189774) (lf 3293523) (lf 6936642379230459625480)) (node (lf 1384489) (lf 120960977617050) (lf 1597512) (lf 9932505108))) (node (node (node (lf 4765048839) (lf 107764488110136) (lf 4765048839) (lf 4765048839)) (lf 1515577) (lf 7852679251) (lf 116558702215196)) (node (lf 10403094675) (lf 47833655336967) (lf 3309861) (lf 8322285640)) (node (lf 121508719730829) (lf 102158438020456222141603906) (lf 3342691) (lf 7305757404690416893960)) (node (lf 10994736881380318601250) (lf 778331) (lf 963883583041880142) (lf 846766893926055972))) (node (node (node (lf 79790579942186610048679940) (lf 891816085681651772) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 33539064487979) (lf 8121147447) (lf 11275272232)) (node (lf 10537345173) (lf 99740291233317385855918146) (lf 3309875) (lf 9396019212)) (node (lf 6509830173) (lf 64327672045637) (lf 3506553) (lf 9127690248)) (node (lf 35737416622097) (lf 1876163) (lf 92365419511824) (lf 103365233573926)))) (node (node (node (node (lf 1597587) (lf 101160438923312) (lf 1597587) (lf 1597587)) (lf 16443220147) (lf 1876165) (lf 6443073552)) (node (node (lf 42333143965709) (lf 120959835799626) (lf 42333143965709) (lf 42333143965709)) (lf 11806208975238779568160) (lf 3162371) (lf 13825065032)) (node (lf 10330428900450345598996) (lf 59928820162629) (lf 3293509) (lf 16375513183)) (node (lf 11342749829) (lf 118211594469526) (lf 10939990040) (lf 107761535320076))) (node (node (node (lf 13221568645) (lf 884784) (lf 13221568645) (lf 13221568645)) (lf 1499191) (lf 7449960523) (lf 10201530392)) (node (lf 26939175854093) (lf 97926681079912863791333380) (lf 3424537) (lf 981886979791339578)) (node (lf 1286173) (lf 53331750412365) (lf 3277149) (lf 6936741458422261956616)) (node (lf 31339370061861) (lf 68725718605909) (lf 1335416) (lf 846758101054357524))) (node (node (node (lf 13355786375) (lf 111063023042616) (lf 13355786375) (lf 13355786375)) (lf 35737953443865) (lf 16443662515) (lf 10469998620)) (node (lf 1220629) (lf 963883583311200390) (lf 3260711) (lf 119853210615884)) (node (lf 188431) (lf 120410953392339) (lf 3342701) (lf 846751503984590856)) (node (lf 1053944578863022218) (lf 12986944728738600452128) (lf 119857706958938) (lf 108862657576996))) (node (node (node (lf 92368171745412) (lf 12617351228) (lf 92368171745412) (lf 92368171745412)) (lf 103366643826858) (lf 206716307161144) (lf 11677564974)) (node (lf 14295474325) (lf 99740291233317385788735498) (lf 3359035) (lf 11006631972)) (node (lf 4362346513) (lf 121510330785989) (lf 3391869) (lf 7231790286609372577804)) (node (lf 1369129474381381648) (lf 1892547) (lf 524304) (lf 115459861659686))))))
set_option maxRecDepth 524288 in
private def p12468 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x247e0c0834b07c1247626c84cc92370804231823a923304341d140d58126064c06a44bf84ba12fa27fc571026a0a2c24284fe9227051c0a48782897f041c25f48b7916e2232087c251021e087409644bf82fa12fa480c0bd067113fe27f827891f30d7c1d0412180e2048247bc03b00f923b608c83a28aff24342bf849491cb02dc0f848e3817a07c246cc8e912021522462c1ad03d922d61af88c28a9302f40f745438306152229dc53b0a851e2e21084348a4b04d4292455f82220e8a292c28b0a491446257855e8593144416483e08a8f127c267819c8a4b121413c40f58a4a151a077c0f501de00822c7c18100e212fe1f084bf0241163626c852084a3043c128458b885e0b8a259c4b30a211526150854907bd02be04a80ae8b130c7c3c54587883e0b122c0c5350a3904c60b781308aff15a42a1457d80b2016c0b8457b882e244a053c041014d06ce0c881b28aeb104446c456f852623922b1c32d11f1152e15388f688870a9c47641678886059a2a0c0331189145601a88e28a2700e403f4203831a080a0cbc187032d0a8e14982a283af062c0eb41db8316076a0ecc18b03b10bfe15482fe816b05fc05a43df87aa0f7a124c297049106ae0c481aa835306240d442fb85520bea125c2970495091614b82448333061c0cc4209831a0822102c18d04090d6614988b4853f0a4c14f429d85260a7215fc2a7057d0af615382bc85870a9c16142ab85560d621abc2ab06ad0d76155835c875b0f5c1d644c98a2a1322285c5150a25058e2a581628967152c25940098a160022276c50b09d9136628584d8895f142c25744ad8a8212b229bc5410a6d14962b185248a4715d429145698b0215fa29dc5810a7514062c085008aa716242a944a98b1212a227fc58909fd13e62c484f88ac315842b4453f8ac214fa284c5610a1113f62b084fc8a6315bc29844eb8ade13aa274c57d09d1153e2bd854e893f15ec24f45338af614ca24ec58f0939155e2c5849c8aab163424e45538b0e12721f7c55307dd15462a883ee8a9f153c1f744cd8aae0fba265c55507dd058e2658162899313340b144a98992058a004c4a90011128e2518008893f127c0044279852a09e21d7c3d7075d0cc61ed833085f30aa417c42fd85520bf217bc2a905ed0d6e155835a920f0ab4483490983262422482c2b312090236221808c91cf0ac447348c9854e23220adc2ad02b5130615684c083bb064c0ee48b9856222e2163c2ad058d0b2e15682ca858b0ab4162430785620c1a1b2c2b306c906d60c881b483bf064c0ef42e3855e0b8a0f0c19303c10b8615782e085bf0abc16f430b85620c2a1b3c2b306cd24060c98900808b0114295424d832209321c7c049071d12fe2a2842d8aea12fa0d9c42d0365245e01a82c0922b03ac47982c089f715d427d491388d20b04488c51f0ad5243e065890a817712ec2b540b7817602dc01042c1854e0b020d8c3ff003206c2486c3d507b91d763ae837506e21f0a3aec7cd06fa222a263c14b0a2a131a1f0c3d507c11ce621684348e6f043c12747338a8a15ce2ba85728e471cdc399814702921c8a399c73902861cca39bc7370e5205143ae40b1884a02c2485c2a7006a03a447982c092130ac4222840c920f012c165490581b60d9a481c7e506d61f72103c18d040d06be0c8842d035d2406222809b03bd23fe0c5808703b523f63ca811d0f051c9e393874701861e22393c0c5018e1c9a47dc111074123e601888f6811b062c04681da91ef104c161451f8a82147a47ac57701d112ee2a084ba91e7148425ec50b097902c602580b0917f10bc45f48f1854e0c7c20982be8a331044247844c89df04cc25a4167811a0762099c57b09dd04be09781670265091e14b8246895712ac28c48ef884202c20b2c29302c923b601582be914b222419488a491d7222419687a4898b108402180b08343160426240b1831e0682056c0ad001a02c20d8c191036122fe0c888be91d302f419b48e7812a0c2a472c3d5030605941ef85498a220b262a5854882cb060c15140d580820354010415b80920b220acc15902ca056a471c37d019603aa268c4d1095715f425548e18082055405848df82ae02ba46ec55b09a5236e0aa80a891b31234197844c889310f422440a7814e235e0a6814f02e1235628d855b8ade156a469c48f08d5234602080a8894b12942b4846a919f0464128419d830e0672466c07d1197049409181709193105c01a837d0585231e1ba80cd01d5231620c819c918704641d048c181d615de26a84b98ac212e2250c4d30942156c22444c1808a0b22084c10908ea113e090847f0982152c2bb444b89f216242b840838126029a040c0830016020206bc2b101ad093621681c9049a01940d94309889e0f8c22540d7888a026c18440d581ae03540b84129821e09b409445278af6149a1c7c2ad071d13862bd84e08a6b129429a452b883e139227ac4a509e9137626e857d09e113ce2be84dc89cb0ab4164438f88460e3c16544a7894e14aa26dc57b09b512c6279856f09c9045e2a385630961043608a81170041042e086810b004102d605a81f7019122fe03481b285430a4c15048bd90ae0dac43348bb830a043c098419b830e066a310c13905010cf61a28347067a188245cc045059522de45b87ab065622ba45bc32d06521ea245ac183053d) (q (ReplayFast.packedGroup 6 0x36c01080991199259e1eb83d906e2115c4b3854a879712341e549678b020d5a4b0c31f0e39109621284e485ef0f6c1eb843b05ed1af60e8807e8a63036c01044b387b60f54259442f88b6081a050c09b014101a6034842f05c10fee1fd83f3086912ce15f834d89660d32031c9610856018c03481f0896714c428d449383921ce21dfc483077e124a0afc6eb05121af2090c2a302be143c2168120819305fc25980c8824305e409045b787360b8e03382e28b6b105c28a8459017501764938021016e01740f842a182fe0a822bbc033033615dc07244d18b6a16dc01042c780920b1a164c183059103b620d8373019a24aa03bc0c109a201da073c0ed0006039a469c02d11a5097612e89a480d710544b34025804a01aa4cac7f903761f724a8c66b0c62098c33b430f864e0c3c3d144d189a2065a2c6c9510b1a0afa3fdc45908d515ee415884106fa1eda221c45708d501e6417882b05ce1d2a028c8350e960bac415402b888600ac03c404f80a2013c3fd4461806a0df42bd40dd88c2037212cc2590c6d18d612c86350c7d24f64ca86388f27106c49e424588ee0912164c2c902c91b0e0fb86c286c30d844d547518f2603043a849b180ae06aa4d0c18107c1037606e836692330a342c5c47704b6162a444c181069626323e5c889114e0c5444d42ef8ee21f2c43040f581ea0bba409c03700661f0a081c0db02051f1618b87c49013204c0f288008c37186c4d087708f9704743e547f38d0e2462048c7f303ca2022047c091011e05c2031c06305c1020e021808285230a44109862092d70f8423a896a935f16dc2da840c83731f8c0dc87fc8897112c4c446658cca180a33ec67d0d25083e136820e8c0b1a5c34081f70c09141e283828e935b18cc2f346858d0a1a6a34cc2710d311cce09c829104160a02240c733090106860d0814a93571a1c20649a790d6215c19687948d3f0104081469981f604ba343c2b3055e0e7212cc68704b11a0e0ca82b308c210322d0c59f0b4210322e0c5bf0b821032128c26d04a1083e107825086c30d8447d467d8cfa07dc30045fb8bf6181a33fc32f0f3d19ee1d189a707390d661318358867f1a8434f833f0d39199634a81f70cfd18ce31981f70c6d17ee34c81f70d0507d60fa86650bfe07cc2fd46658be607d633281f903ea19ea4d4c20b119d095608c82548bef05f40bc85f6934f04541b349a5820e091a23fc47704ba11fa4d1c26b0d11113e23b8107089d1db63b6876f062e1cd23b6c3150ed9268644a82e71111267e18a854a933b0464129493789b624da4a2c945099d24f601b893c8d231a4426941a9885206a2255c095015501e625580788b17162c14f499b82fa0f824ccc3150885265e0608602932b1a8c13186928c6b096c31a46718ce2265433640f581ea0f824cac2cf0ce50d660bd83589327060c1acc2c906b126460ab80ac931f03ec11e498d92d60f824c5c1ad04a5262623b847e930f017c4b0496d88ee25b423f46698cd619e41448668930b024c0554983807202aa4c0c05f05c125fe22c80cb041125f60758007014925de0658972927f105449f4971806a25c2469c41111a5043e136810e8b1f0d2c2c749538836254a4b3c02f033525960188966929b00c44b245638826253215fc41b057d154e153856282cf062c0b3403d807a25da1c4c3890aa50afe01b82be8b4b0a2414685a483b3021c21e81d892f70ec4185406b85520224035849e8ed7107c01f413b879a04ea123c477048d1b66049808f03dd04ee1af813b076d186e30d82eb05d2221230dc76b05ca1d9a1a0c06302e10cf619e83410c3e0d0c36c434186960d0430d497992f2030e4bd80c3018e1e3a4bdc731018a1d2a4bcc8350ee203043d24977839e23ba491c92300ed25d622f846e92a700dc4a941df8126077a4b9c459040d23060a280331182066a4b7c57712dd25c61b9896692df00cc0744907884a241a23dc47b12db15cc2aa490d82fa24344b5c73308fd25a609f83d0894b129428e4967862e0b0a4aec95d0a41252601b894892cb0cac161496381d202ee05d846a92af116406582c10a2e148428e8133097a255a16fc05f05bd162e287857308fd0f76034858a87830f541e0846507ba1ccc23e44ef89de08220d4c057035102ce059816291ff082425888fe92c310ac170495f8a6612d22a0c1870a810286222830a80d701ac05043cf879e0f4c09d83b891a7234c0a1856b0976231a4aec4bd01d1256e1f2819c92b30ec448249578ac225561048515051611aa4a4c9490335254e161852109b206724a7c0d3129d254620d80370339253e22d835a929b0c5421d844c9297001c104494989ae147c161455d8ac21572283c1330a0d251e1f9840308dd251626d81a89287006c00780aa926700e449948d386ea115c469494182aa02ba49fc4a1033124f60cd858d057d24ee005801501551a1e12e82630d0d199633281f70cd5243e1be890e9273111404d81e0926f133c0cc4935885e01a40da493380fa005405448e78762239a498c05f05c524be22e846e8d23156c22346858d0a07dc30442598d360964348492d84ee23fe21e88fe925700cc0748577033524a621582e2807f00fc272446988b211a22a9c45d12090a5614a84850aa5249e0c9819103d924960198196924713440cd44b389660a8a490c3bd07bd) (ReplayFast.packedGroup 6 0x1f40f082ad055e0acc127890306d60ddc1bc82b90576225c45687cd073a066c26784db03961ffc02b8429035609041118848849f004c00c837500fe06dc0f082b10566093c44e87e506260c1a127c01300320dd403f81b703c20074158827b0fc2106c01b819b09ae147c12789830f4509ee13d81e0860f106c4a4427b8032004c1ba807d07520c1c15982ad04f50e4e18383910726088c422894f0a7213640cc83a5882a223a183c2b105660ed42ed427b81f60e4a0f0c7e7055a223401b841b055e22641ba8019003a1014009807f036e07440e5819b10d220f440084cf00ae10a406e84db03c620240d581e10482212c13d836310f90afe18388568187174c23185a7050a0ac415985d507a2030c15f84850b950e761ba82b310ce049c3e641b1839606c21c4c01d0026236a188c2ad06c621ca117c373062208bc3c1437586c20ab4157861a86c70a642d94361803a007c00c801309a10d7e2098998869b106c0cd433b88ea1a1c2e74339885226c219bc2ad05660cd63ae88910fa60dcc45640bd855e0ac405e833a85bf07d419a88bf05be09b404042df83ea22fc03482df1352236219ac8e3130d07e630081f90d250cce32881f90bdd0b7e1ee88e305bd035e47180d703d904b60b4812c864b238c06b43118f4e0dc43d6430f882e243a106c20d119d0c364ba8232860f218418f886a860b1fd40f2880a860719bc34a81f90c05076e0ed830d062e1e920edc89b06421e8a039c2771296076a037c06f00e617cc03a85e680e701cc038863080df19b4300806f0c7107ee27184e903f50c060508549060d0bde0e5843485bb0ec41b342db835a07c20d3c13303121164065854f093e069c4b942838082250212cc3fd07ea10d2127c36b08362532123c03b0a61083e14b8107099105960fc826102c9062e069842e82ef18d412c416d91d60c9c18f879e82d705ac187889b06361e920b5c8a70f560c444504161841a093a0afc02d028602920aec415094201aa09dc68b0d2a096c355411182f605fc2f64047808e23ba025c04b0849021e0c58087093d0406066837508ae0d6a06ec9450335030e1e281770afd004600883db07aa1ab201fc111030a04aa008c011083a03741998687018600fc080801102ba0f54237835f027622d447c816d02d60c04484840d032a178c2e685c9050616942c540dd86661a1c061803f020200441ea846f0bca0d7c206830102d9030e0b0825707ae0f641ea86e70186083c35d88cf01ba230a061c3d507ae057c0b080c30bbe17841ec86e704ae004412386470222157c47d82db05ba0e241b18361025a04bc1fd816900f60cdc1828020848f0f541eb82630d8d083e1ea83d702be058412d86c682c30f5c1ea86ef02be091c2bc850b0ae213e41eb815d02c20f54363820f053d091e0088463093611f2107c285051a0a2433186bf0c421ccc10082470d75057e1eb83d50dd904061ea83a5002211740b6810102be0c94008845d02020edc0b583d907aa0e8436e415f88da0042080c01108da004424c815d07b20f5408083d30dd61b9423186e90d8a0a440af834d0b0a142c14f826304b6191410786b882db0cd40b683368203004422e840b08120bdc0b6833706060e84086801102020f4c09f802308ba117c22a83d901fa1c1438b870d0dfa032c1b982ab12be03aa17bc2f706710a064928033019623d209ec13d05010d3624a83c70db90cce1ec83d50d650c96008871b063a0c9438686f7084622e20a8c559089104561fc840b08dd040e20e846e8203108c16240c3883a004201fc2db0665004608183db07aa004436680c3022a00fc38782e90de9030e21583d507b60044366810305c226040614011869a1c7c1ea801102a20d7c08086cf07aa1b5c23286d486670ce40b783a2820300441a6815106be040c08082c5022b1c34172870e82030544008834d06be040c162815105b6040c38682eb0dea10d40e881cb133a0cca008c01102a1030e00584e50e1a0bac37a4011873a0e841a6816f066e0c0c08a82dd055e230c081871f07aa004401080c307661b5436b84650d9e04041cb43b387aa1b2c16284c10276198430b809f0ded030e081834d02ba0f5419982c5098200fc09d80c3068e18ac307862d0be2246430940c38186187a199c71f02ba0f5419986e30d821adc38e848f0b161b82008c10307aa00442e884e506672584386416d82da0ccc1dc434d87ae0f541a686d2874b0f5c36983d507ae0d3631483470dbd0bde0b783a4857f04f41dc42bd80920b2a0a8c3d907aa1b7436883470c4d040e20f870d0e3e040c2108151063e0af428b82bf0dfd0af629982bd06e20eca15ec151063e149c17b83f5081e0d341f882bd079614721f8c36906ee1c6c38b89590e250f2e29f83cb0e361c5c389838312b10d360a8831f08420f6c1ea83f10df60d3446443cb87ae0f541e543f182a20c7c2594151881e054401b858109660c741f8458186e216021f8c321061a0fc22c0c2c10b020eca1f8c3f30e421be438a88e70e310ece1eb83d908ae0d5a0a8c4210e01040e386842107f20fdc1fa840f07e20bac17289610e3a1bd438786ff130e017c01b89670e2e16dc46682c311920da41bb86fd120a1c6c01d80db0766008405c81711196054408148cd80be0fe41fb85170a42149c26c82f70e260ccc2a086fd0076))) (q (ReplayFast.packedGroup 6 0x6541fc840708021cdc2d68591135e16fc12d8477111216f2048c0570322064c048881a8023004438340a38b62015c2d481f30146102c0ca818f07f2101c0c884010326170c2d7808d0fd61c0c3eb8805034a07a40dd85ad053a095428685bb052a11d42e0408d811a16c2051c195032609fa046c2890b5d01fe14482a080af249c2d54037806e247a02ac477020e10b427d8573023e097423e80df1235014e20b82c0806f045c05a401f88ee096c23e401d813e1e7200cc241031613c427983388003000401e8374802709dc10484b10119002620b8411111d000e0b3831509c20542000c3750032004c15981e10002000c00e8009036e01f408d801f10ce1f6c3ca838901da00da00fc1d106e90076001837507ee0ffc00e87db03a210d200ec3750032004c03e800306ea006400982b1003a1af442f401d86ea0064009801d036e01fa00ec08900020c5c00e803106ea0064009834d099e135c26d84ad014601fc138801300320dd403f80030396208c3fa801f035100de0e887ba803b000c1ba801900260abc35e885c80070dd400c8013000601f2003c0cd0aed000e0008003000e046c0f08375055e0acc3ec8839105e106c01b8009036e072c0cd87f1099e135c02b842909b6147c0d58241103203b43db8223071221043c7837112c900261ba8019002601fa003c2b11065000e1b180090006001c1f28009000200dc0df819b099e135c256851f00020d84157801d10f20b9443d401d87ca00040f0801d01660b0a00ec52707da0fa400081e107760d8400e82a500260abc15982b700a6225c46f87a701120bec17e80a501460b4c09b8487075e05d424f853d01c2131a029c2b707d20074009835105fa0224029400980020d8415782b111260b9444d400380060d8c00081e106ea006415282af000e061c20d8037037e066c26784d70a4e153c256851f0012015443c879908521fdc0e5851280ab0154059c01d00260ac446f81da80ab007400982c300a7237c159822f0f4d002600081e107760d8415782b3062e022405280a305fa0bec0ba8343017e04dc16884530662225c29789710341001e0008361055e1f7c17287e2800710ec3f4843b00060acc4554003823606fc000803707c6066c26a84fd000615842678533087e110421d83e706c607841dd83610012001406980d1019e001c15b82f306ae0f642d9829b00a615542ab849d09f615a42648497088611ec134824b03ce0372029c47908ea09a2003c007023600040df803707c6066c26a84fd0006133c293836303c2254c1a982f907b616cc05e80528013046c00081bf01da00dc1f1819b099e14cc1b181e106c20dd402a8953001204940c2833701861ef2004c00106c200dc1f181bf0336133c299805512a60da41b881e109aa13f400485b30536046c001836308120fdc0298687016609a423a846f0b8e043c44040b38a66002421d83eb054a11e4121835d0bba0eac17a83bf093e160c0598598817b1a1c2e7833b08f209a2029c43f088210ec1dd85570ad2125c0294055856e0bcc1ad40538b3a07dc2e280bd0bb20bc42ea401f83ee16ca004c3d907ae0d72001c2970526099a000c1e107760d8415282ad055e0ac4159870d0e162214443888b0fba066410c80df00020eac1a8835300061e7c0178089003e087410d819d0012215c02a805309ae0bcc25680a5014605d425484c310560d8c0a5401f855a0e92004c02f030e086c0ce82d91239000e10c838903c1000610c81e1055a1f740cc8369030e0acc44582b1110e0abc442836106ea007c152888f082a10ec0018009000200bc3cf81550d3e048c1cf81b1049e132c29b84a706ba0b3c17f424f88ae116c13d4009855a0d843ee888f082a08640f08199054a0abc44282b1110e0acc445800308760da41ba801f0012067404484cf0f3e055434f8123073e06c412782b908ae09ee42282231121000e21d8415000e000c1aa819d049e133c168852705fd00260c3827b05a60b3c004849f0a72133c155427b830e0bfc13d852d0a520b5c26c85350557256c1ae427b801214b417f421983320cdc1b4840907ee11ba0d8c2ad055e22141ba82d105aa10a42eb87f9017a06c20ccc2ad0fba0e9415982ad11160864069845b0fba061c1588887055e22141b082a50332204c0ce84cf0a66253c15582d505ae0c442a74199855a066444882af110a0dd41fb83ff043a215c17b87dd0ff2265449b827a83330acc156888b04321f741588887055e22141b0837507ee0a941ff841906d61f0c10e88570576066417b899485770acc156888b06ea0fdc1ff84cf0266062c12082f70ff108761ba80190026049c03e421b830e087210cc2ad054a0d8415788850562221c159888b0fba211410d889106d608643e1421d805e02242a34219855a087410c82ba86d7115c20c81870066150406684cf09b214cc155835b05aa0b5c266831185ea127a10dc2ad0436087c15dc857055a0c44415424f830e105421d891d033907861ba8019055a004c15882b303c201fc0db824f110e222c3ee83a907260acc156888b055e2214009801906ea01fc0db807d06da0dbc44887c3024e22f4111884503961fe413d824109be13d40c542b9830e0acc156888b0562221c152845b0a9e10ec447427b80ae10a40d5824104462112127c01306c200641ba807f036e) (q (ReplayFast.packedGroup 6 0x194401b862f0bde060432f83e10a9a142c0b2864900ba192c0fb807f0322193a02ec26f035a0b6c051805d00f6024201bc65d0306196c01b86590192098c32840c982fa25aa01bc65b0bde046c328865302f601c40648131006e049c08c864b04d6262a05dc459019602ea064c17900e2098c09080c88307196c0bdc655069217ba0b7c8b702de19fc4474171914a229a0b7c32b06521eaa085c10b10561f64028858c82c3071c0e7800280cb07ac03240ed8bfe17f430480ed0bcd054e20c816e826318bc32d864d0cba01c425f41278666192208fc11f1226076a08fc7bd0f32051443e410f8632221a06ec76d01b901e6494807881f70ca40c140d9882e1292052c0a501b103de05280f702f2184a078c5fd0c1211dc07885e681ef029406c864281e3181c486860881bb1da43b1831b0e55023e0568153011d036e0bd817f0bd503660c08160818f1dd406087a8818b0c3411e40c3832a036205cc32501b902ae0d6899c8133036c04c402b805624d2037c381125d01a61b2833480cf0f7446189348057152403481ec803b019c0b8810f01720082001c06f008e06dc0558003033e064c07d80f704620884078822d0e6e0004015867d018a047c0b480c30532194409d8347056e0072062c1fb024e17fc2f7828d0c1500ae07d811b005601440d0402b83f620940d28131103a1d1c30c861508ce00aa061c0c3018a031c394406f800604bc0378002832704bc00141698d1a1ac412d8696817f0d141a38606800705a400180bf02ed059e0b3878282d324f40014131903a05a43a340ab83a6011a001c0030ea604c44114003808e074c021885710d6208c0a580ab10160c1404a800282d30bac40f41318f2a269c4cb41298bfe182413185e68007000c42f40bf933a186c129842b05c502d620981b10581029e0aa823c813f105405a819a81271a440cd406f81ee02b2023c09300de04bc0238131025207bc0fa80a7117602fc2f98649100e20fc3ec809f0f1d02fe03780a7117602b2053c09300de04c40f781f50252029a04fc09f087a0572053c6770cd6199c12d8822812701bc097813102d2064c0208093017e029a0b4c12912f217ca098c169026104a6037812f008e0672037c1b9084201bc3a587530e7204a40cc41b980de06740ccc66d0cea17cc1a586310bee066416680f4833319d431885f30bee19dc4d085450ae611fc33388ed0ce606644b5419d833a06e40ce81c5038507ee3938751103d07ce18a889e83871d2c0e187d8837306e439d41f1865e1dda08bc145022d07a634b856f0d5d079e01a8914827320fc415831f106904de09b813906360cb43e041e192f6100c16e41dd8fb21e4c415413d827a02820edc7a902861f3a0bac1750fc507063d887ed06e61fba070c26301c101de0e08076822300d40884001924e00020d5c37d0b69006e1d8837f07e60c2c00d83f506cd01de01480768007104c001416d82da223c3d58321114d06660cc895083532234448837b0f8504b60d581a881f307c407c812c806f0d2c01b41d983821dc20dec55d088d06ee0dd87910b121e320ddc1bb104e0cb441b41bb864e0c8441641b9837e1d2a0d5c1ab063a0c8c42d41b191aa111a0d5c86510aa0ca443141a990da216418f8862834b207c40e83210f11034e0f280d2817b02f41d041a18d461a4c12d8688833b208c3a981c10fb503f6146899281e703cc07e80208333066434d825f0c7d066613082650c6d06461058250831f00a4491418b863e1e4a0b7c0cb118104b60b7812c830b05bc12681f081df0df40774183862622820bac7dd05ca1f7a094c1c5037a1cf202ec16901f204a2005c015001601720b3c37d0f5905860be85e882a323f4398414b8086261209cc7c50f9104de3bf8785062a1e02095c37d06f62232092c12502561d5c172875482570ba4175886e824f214c3a782eb10a102ee05d80ea81871e5c06280c10eb5017600b805c80cb024c4688093014e053c03280c2824b21dc3ad82e710e1023e04780aa81b30364010412392de249208fc5ff0bfa096c3044117805a12ec256897c816b237405a4099817a0e7a04bc099012e232a08ac1b91069033e07d8236815301040918125011e033c054814d0af903e607880f90121033e02a808f0082033c054406180ca01840b84113882e245a088c37d0a2a23cc029410f80ce0b82086c51b0ab61122085c1d1024e020207fc4190ff503be464803512b903b60bd858a81c305ec227407388b21044247843d08d61594270813300e5037e0e680b080af105c1bb8329091a12942a540558b86015c06f80e10b2e164c02a82850b360f0c2a183450b2903862dc85b100aa0a142de83490786150a06fc59103ee16c2033c0670681037604d844503b903560c280f70255034e0fd81d8819b03341ad400180022392068c001048d0176000805c819f000407740c38002035205fc001021502f6000810c8043000401040b78002103205ac48d061102360bf808c81670cf419f40a583060442051c11302c1024600081e300ae02da046c1f7054501560ca81930b62170c02a808d051a09f409c85a280ab02442d880a308160fe4203840100aa09c42d0405584d6095c0bd829f0a1e16fc0c780550b590246052859f0b8616c40ca818f0b7e098c0488233046a0a3408a80ff0b4502960c885b10816) (ReplayFast.packedGroup 6 0x105c1be804d006a03dc03880750bf100d60e680310116004c0138011004a01341be80cb006a13dc25d851501d20a3403880750be900d6008802509160734210802d0062022c0098027009a0b9c1be8417054e1164065818d04ae25dc4bf828b051203ac09084b7097212ec275856b08d21ce421a842708560fbc388804f032a010c01a88310f42114404e81fc809b0df420b895680870a5c4b6402d8062022c0098025082200442478459004e037c016837d016a047c0d580f705d601c403a85650ada04cc276897f050e07fc41a402d8062022c0128011045608a40ca8411005a1e7a01ac2a70196063424f84a3096a159427a8056805b123c0a1802d012600d40d580d9066a221c051880e806b0c6c0444025839a08ac01280b11121009611588b3002608ac01282eb115100961158031011600440e68413019600940f38143098a1eb2012c035045208ac018808b002600440e682b5004e032c0c680d9066a038c02685170a42010c2578815032a028c3d68025114500d6114822b0062022c0098011039a104c15a80270196242c06c8335006a228c05188150086145c026c8f11151010e21e827709c204cc0eb820303c608fc0d78841024e200a01ac0310116032c209890b045208ac0098011004e0d7c29084bd01ca050c0ca8166802308941158881006a089406f80310116004c008812b10e6116401380cb06fa0cb42a9819901de048428b851d026615844bb897f08d2014c153806d08fe021c27f4035844a21fa008c22510fe0044112887a80230894018808b002600d4008804301c6013406f8072809b0bac0264043844a00c4045803d00d210ac021406980960494187887280a71c24026c459004e014c06484610912013428b403581be00d421e806900e7089443940698822022c22c8031031a0a9c28a84b50a9e109c021c1cd0f1500d6112880d02961e62009c0310116032c01e8225042e08ac12b804b00d2004c3b086f30de204ac3aa837d0086075401a8729027a020c3ac813f062a048201ac37d006a0a9c22c80cb065a06642a980ef0242122428b851d02e60504099856112ee25fc23481070a4a11dc28185050a0213ec0b185570492021421c81a6808700f4025822500261d54034822b0ec200c4095873f00860434464404380d20894009803d00961d5418f875a802700f41158031011601a405d877900961164208848f002600d41be81ab00e600b408f813f0e4a15ac021851f133e02bc3a14013891e1164065874104ee004c47f81470ec61cac09f8192817700f41128229017603740ca813081bb04fc0418722817700f4115877900d2012c045803d00621164208848f01761594235837d0ecd02ee034804b011600f401885330296037439588d301761d9206ec48f08b20df408f81990ace156c2b1872d0142028c1d381010e5d01a6025808b007a00c4112822b0efa1d7c3b480690e8a04440d58515092212d425c877b0a661474464814b01ba028405183a702021dca034c22b007a1df4018804b0ed20df404582250ebe09dc034897f0e6a13dc02184bb0a2a04fc00980af0edd044609f814301061cd205dc0a301ba02243b140b5806a0df4029402d805a050c05d408b807a085c3a682170116012c05a82eb108902d610b88468117037c04582171089022e01880270116085c115884f044a210c1be848f00a60fa405a408b842e2132026c111061e05cc099897f026a25dc065818d006a0a9c0af8279026e0134045849e82bf140c2b9847e828f141c4bf40898876022428c851102bd015e1be8056828b05140a381430f5d05163cd8145110504de107857908fd04ae208841710e903660d4812b06f222c2034c143005a032c22c827709de03aa02bc417019611644aa405381b2014a018c03104521f42018c22b04521f4c0c1848f026e06240c782b5032200c402b8199039a108421a825908560da43e9875d0f9e0ec40344199882211ac4888552831f08a402587c2831308ac11487d3042e062209bc22b04521f4c10b8137031311643dc413784521f1c11582290fa610440c1848f032a063c09b843b089a156c15482170452073421084350e72109c2a88189031a1eca0c8c229032a1e0a0c7c22b04521f4c0c1848f032211640cc843b0fa6241c1b4818e833308a43e34195839a13120c9c043015d064611482170f71063e20881bd08d504f6222813d03bd060e11482250f79006e0fc866c801f006c1bf82cb001a003c0f0417d925600140c740f7819611644b140138196116400940a5814a03da0bdc34b0302248429d8483077a0eb20b2c44b04b900e601c84aa82c31aa4301834b0d3903b6135827101d904c60ac801e824f10f40f2827703ad048601a80eb11e60b0a08fc41708d5046e30a86c906921b3a089c39102b60e52067c04b00f503261be811281470ec40504093925a09dc2738509051d02460f988ae811b12044cd40698cf601a203fc61d06961b6a03dc1cd02c1018e20a809280bb056408f801e806f238c031401f8cb6060c2f7818107c21534285805d0c9a007c3258651006e023200fc65100ba19342f7818107c2153428585450ae613ec00f82c9006f096c32e401f8c9a197c01b862f0bde0604093865d04b611dc00f83c1053e118c32b8285051209c4067898f0c9e0804108819f048a068c000405d8cba)))) (q (q (ReplayFast.packedGroup 5 0xdfc0b689910479001e2c383d302da055c053400580ce186a001c1b7019e000c3b580450866056c29580230b0e0da400384310226001400980251162031c03080ec804b00ac1978197082a1eb426a848d0ac203fc03140138026085442687d10fd222bc3d581531165004e0ac8012800b056c11c8683086e009c015819709a6156c00287d30fa215d43c14005804a00140a8811d065e21aa015c7e9065e1e1a002c1970246135c00284bb00ee039c01587aa804f1f3c4348775115e1f9c063811d082a05f2003c0030b0e1dac34c83690866056c02280cf036e0e1402e8227043e001c3e787750fce212c140811d10d1001e032802500b203041e487ab0f0e05443c180070f4d00960f887308007000c12b81c9004a118c138803501ae19f405f8068804b05bc00181c904ae09ac1388031004a0e6401a80d70cfa1a04020863d0086184430680db0b1605941428026808705e40fb8071089e1ad2020c6c30c4900c602084ab0069000e018801d000605bc0548057126500c60188399004a010c0b8403180ea00c40e5812f08c601e433e80bf00d204a4177863280f323140bb812c806305bc2198431006211b4484803480eb05bc0018039006901ce1d380cc80c7018c1f4843708d61a0c427406d88ae033446383a712d10196301860b0786181a030c48f0c1500ae1e48062804318140d68168803b00740e5802112f205b430140218866056a00ec0ad0866124c218801d029e053403081c70866072c0db805501e6055404a815b006a00b4036401d829a053c0208055004200ac1068119003900ae0158065126900860a7814d00c2015402088ed036a1b6404c802080db01e40ee40698d0a17ec04689ac80b7161c4154051883a24bc0818455106a25d40db883b102e1ed420a80cb0066066c2678133040e161c41d81b71052016c175831f00a21d241838821039609040e0405183a2014202dc83b031620a2003c415000d00960d480d9004a1f3a021c11b00fe0d141a38622806b010c01a40598d4a182c038864080af23dc02d805911ad014e1c382bc809f18140f4404d81661f2a021c0fb021e223a01ac091111900c64a3810303be0a4405640278402009a012c379004900b630180310d1600b412b869d006a1aaa018c031005b1aac016863b0c0605e434e80710d2a00b431d83030cca098c07081090d1602ac353403184d60c0a016c3030cca00b401881d3035a180c34e868b0d5604ec01ac47711121aa2018c303039603e4332402d819e0c0a013c23b002208da012c3770fa5004e00f81450f7e1e140a487d48023037c008802d111d00460e68025002200c400980270116) (q (ReplayFast.packedGroup 4 0x15441f87d9127e10ec21e8833100e026c00381d30216014c02480bc800f00ec3f980bd00be0342002c00d002a025c03e4003800610cc00284c10271001600180cf086606dc41f878f0fb206ec18d832f005e01ac0ad8587106620f426784d70f6e0da4007838b0a6612ec41c806d1081000e001800702d5000e00281c90172000c00381d1036e02fc40888a70ffa25e406987a48007001400183bb0c021a8c12b86a1069206041ef85450ae626244d14007800a072421984c1000e19f447180d70099001e00281d10866130430d8003000a095c0e881c9004a001c01180ad127610cc26083bb019e06dc166803712521a1401f80a50bf602fc1f0898d01ea01a42a2847108ee11cc02c846300121194291804f0fc60bb40cb8397079a061c153826b099e0d3c34780f10a9e0bcc0bd4007815a24ec4a183bb011e0004082867d000e24a41cd803f118617ec078858f0c65001e33e84330982186a002c003019e10cc003801300420e2c0b6838b015a0f3400287cb009a02fc474867c800b00e404a830103a6001433e40218866033c00180070b0e0f3c0b6828313220312009c433019e000c00380250026161c1e78335057e05b401c802103a50096001843311c2056c0b64013872e1dac022812f12f204a430080bf10c1001e03780070706) (ReplayFast.packedGroup 3 0x12c00287b7107e000c21981b70fb200cc260878f02ba01ac1f4843b087a133c41988070a66001c420809f107a003c16280a110720da40394007800620fc0db8433000a13043ec878f00d6135c15a87b700b60da41c58117107900163db807b10561f6400181b7060e0da42bd837300a10006000801d03a6000c0db883f0fb21d2c0858029058e0e3c1c68841013e20f2000c007003a000c2198431036e01540e8803b126220fc3f88823105e00241f48437087610f405b8833100e00140068017000224e413a82131032090419c84dd0409003601d80c301a2206400c8838801320fc49f87d8800f00740018433036e))) (q (ReplayFast.packedGroup 2 0x18c400282728013001c001801103b21f8a003c003010209b4001825703ea061416f83a3000e002c00881b30229001e33585f30cee19d4339817f12d5000e02382df010207d4480855f0ed6000c00d817510c222540df8670800b0d643998668800700f40234001800a000c01680cf00010016001802d000a) (q (ReplayFast.packedGroup 1 0x18041a486a0800702fc0b04001906a0004001801b017e00b2001c1f50006061412b8007001219ac33c867501fa007c06a82570cf219ac07e801f0cee) (ReplayFast.packedGroup 0 0x81610006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12468 : (runProg 6 (evenMask 217) (s12468,get4 s12468 0) p12468).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h72 h86 h88 h90 h100 h102 h108 h116 h120 h128
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u118 := (R u128 (R u120 (R u116 Z2896 116) 120) 128)
  have u104 := (R u128 (R u120 (R u116 Z2902 116) 120) 128)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u120 Z3292 120) 127) 128)
  have u124 := (R u128 (R u127 (R u120 Z3295 120) 127) 128)
  have u112 := (R u128 (R u127 (R u120 Z3298 120) 127) 128)
  have u96 := (R u128 (R u127 (R u120 Z3299 120) 127) 128)
  have good : Claims4 f s12468 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z7388 u44 44) u108 108),(R u1 Z4 1),(R u1 Z4 1)⟩,Z1235,(R u113 Z2533 113),(R (R (R (R Z4789 u22 22) u72 72) u86 86) u100 100)⟩,⟨⟨(R (R Z192 u72 72) u100 100),(R (R Z7726 u44 44) u108 108),(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,(R (R Z1496 u95 95) u125 125),(R (R (R Z3097 u44 44) u52 52) u64 64),(R (R Z5320 u22 22) u86 86)⟩,⟨(R u90 Z505 90),Z1911,Z3591,(R Z6227 u118 118)⟩,⟨(R u15 Z767 15),Z2168,Z3875,Z6893⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z7506 u88 88),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u90 Z1322 90),(R u116 (R u113 Z2571 113) 116),(R (R Z4879 u72 72) u112 112)⟩,⟨⟨(R Z268 u22 22),(R (R (R Z7810 u44 44) u108 108) u118 118),(R Z268 u22 22),(R Z268 u22 22)⟩,(R Z1630 u64 64),Z3322,(R (R (R (R Z5378 u22 22) u86 86) u100 100) u112 112)⟩,⟨(R Z590 u44 44),Z1937,Z3641,(R Z6695 u118 118)⟩,⟨(R Z913 u86 86),(R (R (R Z2238 u108 108) u111 111) u123 123),(R (R Z4060 u22 22) u86 86),(R Z7007 u118 118)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z7560 u44 44) u88 88) u108 108),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1343,(R u49 Z2717 49),(R (R (R Z4951 u22 22) u86 86) u126 126)⟩,⟨Z365,Z1736,Z3437,(R (R (R Z5721 u96 96) u102 102) u112 112)⟩,⟨Z676,Z2035,Z3756,Z6783⟩,⟨Z982,Z2360,(R (R (R Z4308 u22 22) u86 86) u124 124),Z7129⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z7668 u44 44) u104 104) u108 108),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1412,(R u113 Z2958 113),(R (R Z5153 u100 100) u112 112)⟩,⟨Z466,(R Z1814 u100 100),Z3517,(R (R (R Z5812 u102 102) u112 112) u124 124)⟩,⟨(R u15 Z737 15),Z2112,Z3823,Z6838⟩,⟨Z1075,(R (R Z2479 u44 44) u64 64),(R Z4696 u112 112),(R (R Z7267 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z7423,(R u1 Z18 1),(R u1 Z18 1)⟩,(R Z1260 u26 26),(R u113 Z2537 113),(R (R (R (R Z4797 u22 22) u72 72) u86 86) u124 124)⟩,⟨⟨(R u1 Z201 1),(R (R (R Z7749 u44 44) u104 104) u108 108),(R u1 Z201 1),(R u1 Z201 1)⟩,Z1504,Z3182,(R (R (R Z5342 u22 22) u86 86) u100 100)⟩,⟨(R u15 Z519 15),(R Z1920 u102 102),Z3602,(R (R Z6515 u44 44) u108 108)⟩,⟨(R u49 (R u1 Z827 1) 49),Z2172,Z3881,(R Z6947 u88 88)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z7525 u88 88),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u90 Z1328 90),(R u49 Z2610 49),(R (R Z4894 u72 72) u112 112)⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R (R Z7826 u44 44) u104 104) u108 108),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,(R u49 (R u1 Z1678 1) 49),Z3327,(R (R (R (R Z5386 u22 22) u86 86) u102 102) u112 112)⟩,⟨Z612,Z1941,Z3666,Z6720⟩,⟨Z940,Z2300,(R (R Z4190 u22 22) u86 86),(R (R Z7027 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z7618 u44 44) u108 108),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1366,(R (R Z2776 u22 22) u56 56),(R (R Z5057 u22 22) u86 86)⟩,⟨Z378,(R (R Z1761 u100 100) u102 102),Z3460,(R (R Z5754 u100 100) u102 102)⟩,⟨Z691,Z2045,Z3762,(R Z6800 u88 88)⟩,⟨(R u116 Z1005 116),Z2368,(R Z4454 u112 112),(R Z7150 u118 118)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z7678 u44 44) u108 108),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1418 u26 26),(R Z2989 u26 26),(R (R Z5196 u22 22) u86 86)⟩,⟨(R Z483 u26 26),Z1825,Z3546,(R (R Z5858 u112 112) u124 124)⟩,⟨(R u79 Z744 79),Z2136,Z3847,(R Z6846 u118 118)⟩,⟨Z1142,(R u49 Z2518 49),(R (R Z4740 u72 72) u96 96),(R (R (R Z7285 u44 44) u108 108) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z7469 u44 44) u104 104) u108 108),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u90 Z1267 90),(R u49 Z2546 49),(R (R Z4852 u72 72) u96 96)⟩,⟨⟨(R u65 Z225 65),(R (R Z7762 u44 44) u108 108),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u90 Z1532 90),Z3196,(R (R (R Z5350 u22 22) u86 86) u124 124)⟩,⟨(R u79 Z545 79),Z1928,Z3618,(R Z6595 u118 118)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z2183 u108 108),(R (R (R Z3986 u22 22) u72 72) u86 86),(R (R Z6957 u88 88) u118 118)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z7537 u88 88) u118 118),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u90 Z1334 90),(R u120 (R u116 Z2680 116) 120),(R (R Z4921 u22 22) u86 86)⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),(R (R Z7845 u44 44) u108 108),(R (R (R Z299 u72 72) u86 86) u102 102),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,(R u113 (R u65 Z1704 65) 113),Z3395,(R (R (R Z5401 u22 22) u86 86) u124 124)⟩,⟨(R Z616 u108 108),Z2002,Z3691,(R (R Z6726 u44 44) u108 108)⟩,⟨Z966,Z2326,(R (R (R Z4270 u22 22) u86 86) u96 96),(R Z7054 u88 88)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z7633,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1390 u95 95) u123 123),(R u63 Z2821 63),(R (R (R Z5077 u22 22) u86 86) u96 96)⟩,⟨(R u1 Z424 1),Z1771,Z3489,(R (R Z5775 u100 100) u112 112)⟩,⟨Z710,Z2089,Z3769,(R Z6822 u104 104)⟩,⟨(R u116 Z1016 116),(R (R (R Z2398 u102 102) u112 112) u126 126),(R (R Z4606 u102 102) u112 112),(R (R (R Z7165 u44 44) u108 108) u118 118)⟩⟩,⟨⟨⟨Z159,(R Z7690 u104 104),Z159,Z159⟩,(R u90 Z1434 90),(R u63 Z3019 63),(R (R Z5200 u22 22) u86 86)⟩,⟨(R u90 Z488 90),Z1874,Z3555,Z5985⟩,⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z2144,Z3858,(R (R (R Z6864 u44 44) u104 104) u108 108)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R u113 Z2525 113),(R (R Z4764 u72 72) u112 112),(R (R (R Z7315 u44 44) u88 88) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z7496 u44 44) u88 88) u108 108),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u90 Z1317 90),(R u49 Z2550 49),(R (R (R Z4866 u72 72) u100 100) u124 124)⟩,⟨⟨(R u65 Z238 65),(R (R Z7787 u44 44) u108 108),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1617,(R u63 Z3239 63),(R (R (R (R Z5369 u22 22) u86 86) u96 96) u112 112)⟩,⟨(R u79 Z557 79),Z1932,Z3633,(R Z6667 u118 118)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z2188 u108 108),(R Z4028 u72 72),(R (R Z6987 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z7552 u44 44) u88 88) u108 108),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u90 Z1338 90),(R u49 Z2701 49),(R (R (R Z4942 u22 22) u86 86) u100 100)⟩,⟨(R u79 Z341 79),Z1726,Z3417,(R Z5639 u112 112)⟩,⟨(R u79 Z647 79),(R (R (R Z2028 u104 104) u111 111) u119 119),Z3706,Z6744⟩,⟨Z971,(R (R Z2347 u111 111) u125 125),(R (R (R Z4278 u22 22) u86 86) u102 102),(R (R Z7102 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z7648,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1400,(R u49 Z2921 49),(R (R Z5082 u22 22) u86 86)⟩,⟨(R u65 Z440 65),Z1775,Z3496,(R (R Z5792 u102 102) u112 112)⟩,⟨Z722,Z2107,Z3810,Z6831⟩,⟨(R Z1046 u22 22),(R u63 (R u15 Z2420 15) 63),(R Z4648 u126 126),(R (R (R Z7210 u44 44) u88 88) u108 108)⟩⟩,⟨⟨⟨Z167,(R (R Z7700 u44 44) u108 108),Z167,Z167⟩,Z1471,(R u63 Z3037 63),(R (R (R Z5207 u22 22) u86 86) u126 126)⟩,⟨(R u90 Z499 90),Z1893,Z3572,(R Z6095 u118 118)⟩,⟨(R u15 Z763 15),Z2154,Z3864,(R (R Z6877 u44 44) u108 108)⟩,⟨Z1199,(R u113 Z2529 113),(R (R Z4783 u72 72) u126 126),(R (R Z7357 u44 44) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z7391 u44 44) u108 108),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1256 u26 26),(R u113 Z2534 113),(R (R (R (R Z4790 u22 22) u72 72) u86 86) u102 102)⟩,⟨⟨(R (R Z193 u72 72) u100 100),(R Z7728 u118 118),(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,(R (R Z1499 u95 95) u125 125),(R u63 Z3127 63),(R (R (R Z5323 u22 22) u86 86) u112 112)⟩,⟨Z507,Z1912,Z3593,(R Z6359 u88 88)⟩,⟨(R u15 Z768 15),Z2169,Z3878,(R (R Z6896 u44 44) u108 108)⟩⟩,⟨⟨⟨Z35,(R (R (R Z7507 u44 44) u88 88) u108 108),Z35,Z35⟩,(R u90 Z1324 90),(R u113 Z2575 113),(R (R Z4885 u72 72) u112 112)⟩,⟨⟨(R Z270 u22 22),(R (R Z7811 u44 44) u108 108),(R Z270 u22 22),(R Z270 u22 22)⟩,(R Z1631 u64 64),Z3323,(R (R (R (R Z5380 u22 22) u86 86) u100 100) u124 124)⟩,⟨Z593,Z1938,Z3654,Z6713⟩,⟨Z917,(R (R (R Z2240 u108 108) u111 111) u123 123),(R (R Z4126 u22 22) u86 86),(R (R Z7011 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z7583 u44 44) u108 108),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1351,(R u49 Z2719 49),(R (R Z5008 u96 96) u112 112)⟩,⟨Z366,Z1737,Z3451,(R (R Z5736 u96 96) u124 124)⟩,⟨Z688,Z2037,Z3759,Z6785⟩,⟨Z984,Z2362,(R (R (R Z4310 u22 22) u86 86) u126 126),(R (R Z7132 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z7669 u104 104),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1413,Z2965,(R Z5183 u112 112)⟩,⟨Z472,(R Z1815 u100 100),Z3519,(R (R (R Z5813 u102 102) u112 112) u126 126)⟩,⟨(R u15 Z741 15),Z2113,Z3830,Z6840⟩,⟨Z1129,(R u49 Z2510 49),(R (R Z4714 u112 112) u124 124),(R (R (R Z7273 u44 44) u104 104) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7429 u44 44) u108 108),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u90 Z1262 90),(R u113 Z2538 113),(R (R (R (R Z4798 u22 22) u72 72) u86 86) u126 126)⟩,⟨⟨(R u1 Z206 1),(R (R Z7754 u44 44) u108 108),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1510,Z3184,(R (R (R Z5343 u22 22) u86 86) u102 102)⟩,⟨(R u79 Z539 79),(R Z1922 u102 102),Z3613,(R (R Z6549 u44 44) u108 108)⟩,⟨(R u49 (R u1 Z830 1) 49),Z2179,Z3882,(R Z6949 u88 88)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z7526 u44 44) u88 88) u108 108),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u90 Z1329 90),(R u116 (R u113 Z2623 113) 116),(R (R (R Z4899 u72 72) u112 112) u124 124)⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z7835 u44 44) u108 108) u118 118),(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,(R u49 (R u1 Z1679 1) 49),Z3352,(R (R (R (R Z5388 u22 22) u86 86) u102 102) u124 124)⟩,⟨(R Z613 u108 108),Z1942,Z3668,Z6721⟩,⟨Z941,Z2313,(R (R Z4254 u22 22) u86 86),(R (R (R Z7029 u44 44) u108 108) u118 118)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z7623 u44 44) u108 108),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1367,(R (R Z2777 u22 22) u56 56),(R (R Z5073 u22 22) u86 86)⟩,⟨(R u1 Z414 1),(R Z1763 u102 102),Z3465,(R (R (R Z5757 u100 100) u102 102) u112 112)⟩,⟨Z694,Z2048,Z3763,(R (R (R Z6801 u44 44) u88 88) u108 108)⟩,⟨(R u116 Z1006 116),Z2369,(R Z4480 u102 102),(R (R (R Z7153 u44 44) u104 104) u108 108)⟩⟩,⟨⟨⟨Z146,(R (R (R Z7680 u44 44) u108 108) u118 118),Z146,Z146⟩,(R u90 Z1422 90),(R Z2990 u26 26),(R (R (R Z5197 u22 22) u86 86) u96 96)⟩,⟨(R Z484 u26 26),Z1831,Z3547,(R (R Z5859 u112 112) u126 126)⟩,⟨(R u79 Z747 79),Z2141,Z3848,(R (R Z6851 u44 44) u108 108)⟩,⟨Z1167,(R u49 Z2520 49),(R Z4744 u72 72),(R Z7309 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z7479 u44 44) u108 108),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u90 Z1268 90),(R u49 Z2547 49),(R (R (R Z4855 u72 72) u96 96) u112 112)⟩,⟨⟨(R u65 Z226 65),(R (R Z7771 u44 44) u108 108),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u63 (R u15 Z1563 15) 63),(R Z3198 u64 64),(R (R (R (R Z5363 u22 22) u86 86) u96 96) u100 100)⟩,⟨(R u79 Z550 79),Z1929,Z3619,(R (R Z6611 u44 44) u108 108)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z2184 u108 108),(R (R Z4006 u72 72) u96 96),(R Z6975 u104 104)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z7541 u44 44) u88 88) u108 108),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u90 Z1335 90),(R u120 (R u116 Z2686 116) 120),(R (R Z4937 u22 22) u86 86)⟩,⟨⟨(R u15 Z305 15),(R (R (R Z7848 u44 44) u108 108) u118 118),(R u15 Z305 15),(R u15 Z305 15)⟩,(R u113 (R u65 Z1705 65) 113),Z3397,(R (R (R Z5404 u22 22) u86 86) u112 112)⟩,⟨(R Z617 u108 108),Z2016,Z3697,Z6727⟩,⟨Z967,Z2328,(R (R (R Z4272 u22 22) u86 86) u96 96),Z7055⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z7636 u104 104),(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1392 u95 95) u123 123),(R u63 Z2823 63),(R (R (R Z5078 u22 22) u86 86) u100 100)⟩,⟨(R u1 Z426 1),Z1772,Z3491,(R (R Z5779 u100 100) u112 112)⟩,⟨Z712,Z2090,Z3771,(R (R Z6824 u44 44) u108 108)⟩,⟨(R Z1017 u88 88),(R (R (R Z2400 u102 102) u112 112) u126 126),(R (R Z4608 u102 102) u112 112),(R (R Z7166 u44 44) u108 108)⟩⟩,⟨⟨⟨Z160,(R (R Z7692 u44 44) u108 108),Z160,Z160⟩,(R (R Z1445 u96 96) u124 124),(R u63 Z3023 63),(R (R Z5202 u22 22) u86 86)⟩,⟨(R u90 Z491 90),Z1879,Z3557,Z5987⟩,⟨(R u15 Z759 15),Z2145,Z3860,(R Z6872 u118 118)⟩,⟨Z1187,(R u113 Z2526 113),(R (R (R Z4768 u22 22) u72 72) u86 86),Z7332⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7501 u88 88),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u90 Z1318 90),(R u49 Z2551 49),(R (R Z4868 u72 72) u102 102)⟩,⟨⟨(R u65 Z239 65),(R (R (R Z7798 u44 44) u104 104) u108 108),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1623,(R u63 Z3242 63),(R (R (R (R Z5371 u22 22) u86 86) u96 96) u124 124)⟩,⟨Z565,Z1934,Z3635,(R (R Z6675 u44 44) u108 108)⟩,⟨(R Z887 u22 22),Z2230,(R (R Z4034 u72 72) u112 112),(R Z6990 u118 118)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z7555 u88 88) u118 118),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u90 Z1339 90),(R u49 Z2706 49),(R (R (R Z4943 u22 22) u86 86) u102 102)⟩,⟨(R u79 Z343 79),Z1727,Z3418,(R Z5643 u112 112)⟩,⟨(R u79 Z648 79),(R (R Z2029 u111 111) u119 119),Z3735,(R (R Z6759 u44 44) u108 108)⟩,⟨Z972,Z2348,(R (R Z4290 u22 22) u86 86),(R (R Z7113 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z7650 u118 118),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1401,(R u49 Z2932 49),(R (R (R Z5084 u22 22) u86 86) u112 112)⟩,⟨(R u65 Z441 65),Z1808,Z3498,(R (R Z5798 u102 102) u112 112)⟩,⟨Z723,Z2108,Z3813,(R Z6832 u104 104)⟩,⟨(R Z1048 u22 22),(R u63 (R u15 Z2421 15) 63),Z4656,(R (R Z7233 u44 44) u108 108)⟩⟩,⟨⟨⟨Z181,(R (R (R Z7713 u44 44) u104 104) u108 108),Z181,Z181⟩,Z1478,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z5316 u22 22) u86 86) u96 96)⟩,⟨(R u90 Z501 90),Z1894,Z3575,Z6103⟩,⟨(R u15 Z764 15),Z2155,Z3866,(R Z6879 u118 118)⟩,⟨(R (R Z1205 u22 22) u56 56),(R u113 Z2530 113),(R (R (R Z4784 u22 22) u72 72) u86 86),(R Z7368 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z7400 u88 88),(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1257 u26 26),(R u113 Z2535 113),(R (R (R Z4792 u22 22) u72 72) u86 86)⟩,⟨⟨(R u1 Z195 1),(R (R Z7736 u44 44) u108 108),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1500,(R u63 Z3128 63),(R (R (R Z5325 u22 22) u86 86) u124 124)⟩,⟨Z512,Z1913,Z3595,(R (R Z6431 u44 44) u108 108)⟩,⟨(R u79 Z785 79),Z2170,Z3879,(R Z6899 u118 118)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z7511 u88 88),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u90 Z1325 90),(R u113 Z2577 113),(R (R Z4887 u72 72) u124 124)⟩,⟨⟨(R Z272 u22 22),(R (R (R Z7823 u44 44) u104 104) u108 108),(R Z272 u22 22),(R Z272 u22 22)⟩,Z1659,Z3324,(R (R (R (R Z5381 u22 22) u86 86) u100 100) u126 126)⟩,⟨Z602,Z1939,Z3656,Z6716⟩,⟨Z922,(R (R Z2241 u111 111) u123 123),Z4142,(R (R (R Z7017 u44 44) u104 104) u108 108)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z7592 u44 44) u108 108),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1363,(R u113 Z2745 113),(R Z5043 u112 112)⟩,⟨Z369,(R (R Z1759 u100 100) u102 102),Z3452,(R (R Z5739 u96 96) u112 112)⟩,⟨Z689,Z2041,Z3760,(R Z6791 u118 118)⟩,⟨Z987,Z2364,(R Z4368 u126 126),(R Z7135 u118 118)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z7671 u104 104) u118 118),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1414,Z2977,(R (R Z5193 u22 22) u86 86)⟩,⟨(R Z480 u26 26),Z1819,Z3521,(R Z5839 u112 112)⟩,⟨(R u79 Z742 79),Z2130,Z3842,Z6842⟩,⟨Z1130,(R u49 Z2511 49),(R (R Z4718 u112 112) u126 126),(R (R Z7278 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7439 u44 44) u108 108),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u90 Z1264 90),(R u113 Z2540 113),(R Z4831 u72 72)⟩,⟨⟨(R u1 Z213 1),(R (R Z7759 u44 44) u108 108),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1516,Z3194,(R (R Z5345 u22 22) u86 86)⟩,⟨(R u79 Z543 79),Z1925,Z3614,(R (R Z6551 u44 44) u108 108)⟩,⟨(R u49 (R u1 Z831 1) 49),Z2180,Z3883,(R (R Z6952 u88 88) u104 104)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z7529 u88 88) u118 118),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u90 Z1331 90),(R u116 (R u113 Z2624 113) 116),(R (R (R Z4900 u72 72) u112 112) u126 126)⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),(R (R Z7836 u44 44) u108 108),(R (R (R Z297 u72 72) u86 86) u102 102),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,(R u113 (R u65 Z1695 65) 113),Z3378,(R (R (R Z5393 u22 22) u86 86) u112 112)⟩,⟨(R Z614 u108 108),Z1943,Z3670,Z6723⟩,⟨Z948,Z2316,(R (R Z4262 u22 22) u86 86),(R (R Z7030 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z7625 u44 44) u108 108) u118 118),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1375,(R Z2778 u22 22),(R (R Z5075 u22 22) u86 86)⟩,⟨(R u1 Z415 1),Z1765,Z3467,(R (R Z5764 u100 100) u112 112)⟩,⟨Z702,(R Z2051 u56 56),Z3764,(R (R Z6813 u44 44) u108 108)⟩,⟨(R u116 Z1011 116),Z2381,(R (R Z4538 u96 96) u112 112),(R (R Z7158 u44 44) u108 108)⟩⟩,⟨⟨⟨Z150,(R Z7683 u118 118),Z150,Z150⟩,(R u90 Z1423 90),(R u90 Z3001 90),(R (R (R Z5198 u22 22) u86 86) u100 100)⟩,⟨(R Z485 u26 26),(R (R Z1839 u44 44) u52 52),Z3551,(R (R Z5864 u112 112) u124 124)⟩,⟨(R u79 Z748 79),Z2142,Z3849,(R (R Z6858 u44 44) u108 108)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R u49 Z2522 49),(R (R Z4747 u72 72) u112 112),(R Z7310 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7482 u44 44) u108 108),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u90 Z1315 90),(R u49 Z2548 49),(R (R Z4861 u72 72) u100 100)⟩,⟨⟨(R u65 Z227 65),(R (R (R Z7777 u44 44) u104 104) u108 108),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u63 (R u15 Z1569 15) 63),(R Z3200 u64 64),(R (R (R (R Z5364 u22 22) u86 86) u96 96) u102 102)⟩,⟨(R u79 Z551 79),Z1930,Z3620,(R Z6623 u118 118)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z2185 u108 108),(R (R Z4010 u72 72) u100 100),(R (R Z6977 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z7547 u44 44) u88 88) u104 104) u108 108),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u90 Z1336 90),(R (R u116 (R Z2697 u100 100) 116) u124 124),(R (R Z4939 u22 22) u86 86)⟩,⟨(R u15 Z308 15),Z1712,Z3412,(R Z5601 u96 96)⟩,⟨(R u15 Z621 15),(R (R (R Z2024 u104 104) u111 111) u119 119),Z3703,(R Z6729 u118 118)⟩,⟨Z969,(R (R Z2342 u111 111) u125 125),(R (R (R Z4274 u22 22) u86 86) u100 100),(R Z7089 u88 88)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z7645 u104 104),(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1393 u95 95) u123 123),Z2912,(R (R (R Z5079 u22 22) u86 86) u102 102)⟩,⟨(R u65 Z434 65),Z1773,Z3493,(R (R (R Z5784 u100 100) u112 112) u124 124)⟩,⟨Z715,Z2093,Z3773,Z6829⟩,⟨Z1023,(R u63 (R u15 Z2411 15) 63),(R (R Z4620 u102 102) u126 126),(R Z7168 u118 118)⟩⟩,⟨⟨⟨Z161,(R Z7695 u118 118),Z161,Z161⟩,Z1447,(R u63 Z3024 63),(R (R (R Z5204 u22 22) u86 86) u112 112)⟩,⟨Z496,Z1891,Z3559,(R (R Z6011 u44 44) u108 108)⟩,⟨(R u15 Z760 15),Z2146,Z3861,(R (R Z6874 u44 44) u108 108)⟩,⟨Z1188,(R u113 Z2527 113),(R (R Z4773 u72 72) u96 96),(R (R Z7338 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z7502 u88 88),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u90 Z1320 90),(R u116 (R u113 Z2569 113) 116),(R (R Z4869 u72 72) u102 102)⟩,⟨⟨Z251,(R (R Z7803 u44 44) u108 108),Z251,Z251⟩,(R Z1628 u64 64),(R (R u63 Z3247 63) u64 64),(R (R (R (R Z5373 u22 22) u86 86) u100 100) u102 102)⟩,⟨Z579,Z1935,Z3637,(R (R (R Z6683 u44 44) u108 108) u118 118)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R (R Z2236 u108 108) u111 111) u123 123),(R (R Z4048 u72 72) u126 126),(R Z6994 u104 104)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z7557 u44 44) u88 88) u108 108),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u90 Z1340 90),(R u49 Z2707 49),(R (R Z4945 u22 22) u86 86)⟩,⟨(R u79 Z346 79),Z1733,Z3420,(R Z5694 u112 112)⟩,⟨(R u79 Z660 79),Z2031,Z3741,(R (R Z6774 u44 44) u108 108)⟩,⟨Z975,Z2351,(R (R (R Z4298 u22 22) u86 86) u112 112),(R (R Z7123 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7655 u44 44) u108 108),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1404,(R u113 Z2946 113),(R (R (R Z5086 u22 22) u86 86) u124 124)⟩,⟨(R u65 Z452 65),Z1809,Z3500,(R (R Z5803 u102 102) u112 112)⟩,⟨(R u15 Z730 15),Z2109,Z3814,Z6835⟩,⟨(R Z1072 u86 86),(R (R Z2477 u44 44) u64 64),(R Z4692 u126 126),(R (R Z7252 u44 44) u108 108)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),(R (R Z7723 u44 44) u108 108),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,(R Z1494 u95 95),(R (R Z3094 u44 44) u64 64),(R (R (R Z5317 u22 22) u86 86) u100 100)⟩,⟨(R u90 Z502 90),Z1896,Z3585,(R (R Z6151 u44 44) u108 108)⟩,⟨(R u15 Z765 15),Z2156,Z3868,(R Z6883 u118 118)⟩,⟨(R (R Z1206 u22 22) u56 56),(R u113 Z2531 113),(R (R (R Z4786 u22 22) u72 72) u86 86),(R (R (R Z7378 u44 44) u104 104) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z7406 u44 44) u88 88) u108 108),(R u1 Z12 1),(R u1 Z12 1)⟩,(R Z1259 u26 26),(R u113 Z2536 113),(R (R (R (R Z4795 u22 22) u72 72) u86 86) u112 112)⟩,⟨⟨(R u1 Z200 1),(R (R Z7743 u44 44) u108 108),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1503,(R u63 Z3136 63),(R (R (R Z5341 u22 22) u86 86) u96 96)⟩,⟨(R u15 Z518 15),(R Z1919 u102 102),Z3598,(R Z6507 u104 104)⟩,⟨(R u49 (R u1 Z821 1) 49),Z2171,Z3880,(R (R Z6912 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z7524 u88 88) u104 104),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u90 Z1327 90),Z2594,(R (R Z4890 u72 72) u112 112)⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R (R (R (R Z7825 u44 44) u104 104) u108 108) u118 118),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,(R u49 (R u1 Z1669 1) 49),Z3326,(R (R (R Z5384 u22 22) u86 86) u102 102)⟩,⟨Z605,Z1940,Z3661,Z6719⟩,⟨Z937,Z2295,(R Z4156 u102 102),(R (R Z7022 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z7613 u44 44) u104 104) u108 108),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1364,(R (R Z2775 u22 22) u56 56),(R Z5047 u112 112)⟩,⟨Z372,(R (R Z1760 u100 100) u102 102),Z3458,(R (R Z5743 u96 96) u112 112)⟩,⟨Z690,Z2043,Z3761,(R Z6794 u88 88)⟩,⟨(R u116 Z1000 116),Z2365,Z4448,(R (R Z7147 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z7673 u44 44) u108 108),(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1415 u26 26),Z2979,(R (R Z5195 u22 22) u86 86)⟩,⟨(R Z482 u26 26),Z1822,Z3522,(R Z5853 u112 112)⟩,⟨(R u79 Z743 79),Z2134,Z3845,(R (R Z6843 u44 44) u108 108)⟩,⟨Z1135,(R u49 Z2514 49),(R (R (R Z4735 u22 22) u72 72) u86 86),(R (R Z7283 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7448 u44 44) u108 108),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u90 Z1265 90),Z2541,(R (R Z4834 u72 72) u112 112)⟩,⟨⟨(R u65 Z221 65),(R (R (R Z7761 u44 44) u108 108) u118 118),(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1525 u22 22) u26 26),Z3195,(R (R Z5347 u22 22) u86 86)⟩,⟨(R u79 Z544 79),Z1927,Z3616,(R (R Z6583 u44 44) u108 108)⟩,⟨(R u113 (R u65 Z847 65) 113),Z2182,Z3886,(R (R (R Z6954 u44 44) u88 88) u108 108)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z7534 u44 44) u88 88) u108 108),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u90 Z1333 90),(R u113 Z2636 113),(R (R Z4905 u22 22) u86 86)⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R (R Z7844 u44 44) u108 108) u118 118),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,(R u113 (R u65 Z1701 65) 113),Z3380,(R (R (R Z5399 u22 22) u86 86) u112 112)⟩,⟨(R Z615 u108 108),Z1944,Z3682,Z6725⟩,⟨Z965,Z2318,(R (R Z4266 u22 22) u86 86),(R Z7032 u118 118)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z7626 u44 44) u108 108),(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1388 u95 95),(R (R Z2779 u22 22) u56 56),(R (R Z5076 u22 22) u86 86)⟩,⟨(R u1 Z421 1),Z1770,Z3488,(R (R Z5770 u100 100) u112 112)⟩,⟨Z708,Z2083,Z3765,Z6818⟩,⟨(R u116 Z1012 116),(R (R (R Z2395 u102 102) u112 112) u126 126),(R Z4600 u102 102),(R (R Z7163 u44 44) u108 108)⟩⟩,⟨⟨⟨Z158,Z7688,Z158,Z158⟩,Z1428,(R (R Z3012 u124 124) u126 126),(R (R (R Z5199 u22 22) u86 86) u102 102)⟩,⟨Z486,(R (R Z1843 u44 44) u52 52),Z3553,(R (R Z5865 u112 112) u126 126)⟩,⟨(R u79 Z751 79),Z2143,Z3854,(R Z6861 u118 118)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R u49 Z2524 49),(R (R (R Z4752 u22 22) u72 72) u86 86),(R Z7314 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7495 u88 88),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u90 Z1316 90),(R u49 Z2549 49),(R (R (R Z4864 u72 72) u100 100) u112 112)⟩,⟨⟨(R u65 Z233 65),(R (R Z7782 u44 44) u108 108),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u63 (R u15 Z1572 15) 63),(R Z3201 u64 64),(R (R (R Z5366 u22 22) u86 86) u96 96)⟩,⟨(R u79 Z556 79),Z1931,Z3632,(R (R Z6655 u44 44) u108 108)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z2186 u108 108),(R (R Z4014 u72 72) u102 102),(R Z6985 u104 104)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z7550 u88 88) u104 104) u118 118),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u90 Z1337 90),Z2700,(R (R (R Z4941 u22 22) u86 86) u96 96)⟩,⟨(R u79 Z340 79),Z1723,Z3415,(R (R Z5621 u102 102) u112 112)⟩,⟨(R u15 Z622 15),(R (R (R Z2027 u104 104) u111 111) u119 119),Z3704,Z6737⟩,⟨Z970,(R (R Z2344 u111 111) u125 125),(R (R (R Z4276 u22 22) u86 86) u100 100),(R (R (R Z7090 u44 44) u88 88) u108 108)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z7647 u44 44) u108 108),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1394,(R u49 Z2920 49),(R (R Z5081 u22 22) u86 86)⟩,⟨(R u65 Z437 65),Z1774,Z3495,(R (R (R Z5785 u100 100) u112 112) u126 126)⟩,⟨Z717,Z2104,Z3774,Z6830⟩,⟨(R Z1045 u22 22),(R u63 (R u15 Z2417 15) 63),Z4628,(R Z7204 u88 88)⟩⟩,⟨⟨⟨Z162,(R Z7698 u104 104),Z162,Z162⟩,Z1452,(R u63 Z3025 63),(R (R (R Z5206 u22 22) u86 86) u124 124)⟩,⟨(R u90 Z497 90),Z1892,Z3560,(R (R Z6083 u44 44) u108 108)⟩,⟨(R u15 Z762 15),Z2153,Z3863,(R (R (R Z6876 u44 44) u108 108) u118 118)⟩,⟨Z1190,(R u113 Z2528 113),(R (R Z4780 u72 72) u112 112),(R (R Z7348 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z7505 u88 88) u104 104),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u90 Z1321 90),(R u116 (R u113 Z2570 113) 116),(R (R (R Z4872 u72 72) u102 102) u112 112)⟩,⟨⟨Z262,(R (R Z7808 u44 44) u108 108),Z262,Z262⟩,(R Z1629 u64 64),Z3317,(R (R (R Z5374 u22 22) u86 86) u100 100)⟩,⟨(R Z588 u44 44),Z1936,Z3639,(R (R Z6687 u44 44) u108 108)⟩,⟨(R u90 Z904 90),(R (R Z2237 u108 108) u111 111),(R (R Z4058 u22 22) u86 86),(R (R Z6996 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z7559 u44 44) u88 88) u108 108) u118 118),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1341,(R u49 Z2712 49),(R (R (R Z4950 u22 22) u86 86) u124 124)⟩,⟨Z356,Z1735,Z3434,(R Z5698 u112 112)⟩,⟨Z671,Z2032,Z3746,Z6782⟩,⟨Z981,Z2354,(R (R (R Z4306 u22 22) u86 86) u124 124),(R Z7126 u118 118)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z7662 u44 44) u108 108),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1411,(R u113 Z2947 113),(R (R (R Z5087 u22 22) u86 86) u126 126)⟩,⟨Z459,(R Z1813 u100 100),Z3503,(R (R Z5807 u102 102) u112 112)⟩,⟨(R u15 Z735 15),Z2110,Z3817,(R Z6837 u118 118)⟩,⟨(R Z1074 u86 86),(R Z2478 u64 64),(R Z4694 u112 112),(R (R Z7260 u44 44) u108 108)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R (R (R Z7725 u44 44) u108 108) u118 118),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,(R (R Z1495 u95 95) u125 125),(R (R (R Z3096 u44 44) u52 52) u64 64),(R (R (R Z5318 u22 22) u86 86) u102 102)⟩,⟨(R u90 Z504 90),Z1897,Z3589,(R (R Z6215 u44 44) u108 108)⟩,⟨(R u15 Z766 15),Z2167,Z3874,Z6891⟩,⟨(R (R Z1208 u22 22) u56 56),(R u113 Z2532 113),(R (R (R (R Z4788 u22 22) u72 72) u86 86) u96 96),(R (R Z7383 u44 44) u108 108)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12468 ok12468)
