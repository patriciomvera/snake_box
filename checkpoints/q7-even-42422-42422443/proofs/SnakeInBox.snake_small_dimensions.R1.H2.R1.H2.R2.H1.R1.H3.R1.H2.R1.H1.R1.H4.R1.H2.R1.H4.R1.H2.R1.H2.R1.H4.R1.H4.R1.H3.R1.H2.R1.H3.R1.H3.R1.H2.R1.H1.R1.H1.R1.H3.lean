import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s29865 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539297) (lf 1098981670956892220) (lf 57349)) (node (lf 15302295684) (lf 963856087936303132) (lf 15302295684) (lf 15302295684)) (node (lf 121509793849485) (lf 136353133035596) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175194319) (lf 9002776796880513089548) (lf 16175194319) (lf 16175194319))) (node (node (lf 15944059559947) (lf 13087506460) (lf 990910672257384536) (lf 15944059559947)) (node (lf 33538930286643) (lf 112155823800364) (lf 33538930286643) (lf 33538930286643)) (node (lf 102762974726248130400518164) (lf 1004423673115541524) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9150697582724241866934) (lf 97866467393556) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 46731190509573) (lf 85771570872336) (lf 46731190509573) (lf 46731190509573)) (node (lf 33539064438813) (lf 8265069185507607035956) (lf 33539064438813) (lf 33539064438813)) (node (lf 51133398229021) (lf 14765514844) (lf 51133398229021) (lf 51133398229021)) (node (lf 17248821441) (lf 1098986069003108390) (lf 17248821441) (lf 17248821441))) (node (node (lf 86322065875085) (lf 8855446040869469945872) (lf 86322065875085) (lf 86322065875085)) (node (lf 127008023060679) (lf 8855355995265201438784) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676933) (lf 115454224302088) (lf 15906676933) (lf 15906676933)) (node (lf 3326265) (lf 103361072824376) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1597579) (lf 3309933) (lf 8117513256112264724548) (lf 1597579)) (node (lf 128655344099466) (lf 819750793317302316) (lf 128655344099466) (lf 128655344099466)) (node (lf 12322920488879339913230) (lf 1117010363385823316) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 17248952557) (lf 7231970430594467725324) (lf 17248952557) (lf 17248952557))) (node (node (lf 112710479126669) (lf 900827139535339566) (lf 112710479126669) (lf 112710479126669)) (node (lf 12685058197) (lf 1117012562409111596) (lf 12685058197) (lf 12685058197)) (node (lf 9076798002144061571222) (lf 14966669354) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905708437720) (lf 7969840197942238478356) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1237015) (lf 7379508356586416799760) (lf 1237015) (lf 1237015)) (node (lf 516155) (lf 8855301946572114755638) (lf 516155) (lf 516155)) (node (lf 121510666272924) (lf 120959097700444) (lf 121510666272924) (lf 121510666272924)) (node (lf 3244301) (lf 11408965674) (lf 3244301) (lf 3244301))) (node (node (lf 8117414157133615939732) (lf 95667980976156) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 57730333745221) (lf 8855446067257749012544) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129454227529) (lf 972885277557686280) (lf 62129454227529) (lf 62129454227529)) (node (lf 3260741) (lf 14093533240) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1105927) (lf 3277175) (lf 120959567364166) (lf 1105927)) (node (lf 131403384971407) (lf 918834384642424876) (lf 131403384971407) (lf 131403384971407)) (node (lf 102158438020456222141603906) (lf 136354072559706) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16309182643) (lf 8707745985290935238668) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956871) (lf 12885450816) (lf 9731956871) (lf 9731956871)) (node (lf 66524816023607) (lf 9150485876150976970798) (lf 66524816023607) (lf 66524816023607)) (node (lf 123709622509769) (lf 778296) (lf 123709622509769) (lf 123709622509769)) (node (lf 1007735) (lf 134150351650836) (lf 1007735) (lf 1007735))) (node (node (lf 118757994446996) (lf 7379562399781945344016) (lf 118757994446996) (lf 118757994446996)) (node (lf 1597507) (lf 7379562422871689527354) (lf 1597507) (lf 1597507)) (node (lf 141302345474265) (lf 76972793364488) (lf 141302345474265) (lf 141302345474265)) (node (lf 3359007) (lf 9003074050948594499626) (lf 3359007) (lf 3359007))) (node (node (lf 1564833) (lf 7527109337371195686940) (lf 1564833) (lf 1564833)) (node (lf 99740291179273090748661770) (lf 113263120072776) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726059) (lf 118754235842568) (lf 15906726059) (lf 15906726059)) (node (lf 3440975) (lf 1099008059235991608) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1188989885118226436) (lf 107212047745040) (lf 120960775323736) (lf 1188989885118226436)) (node (lf 92487031301390908245950482) (lf 927847081589604396) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327672045651) (lf 1826824) (lf 64327672045651) (lf 64327672045651)) (node (lf 136355885383860) (lf 9002983962463372509196) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 3422724115) (lf 981902379597906006) (lf 3422724115) (lf 3422724115)) (node (lf 138001394393267) (lf 7527136372163099492404) (lf 138001394393267) (lf 138001394393267)) (node (lf 138003542139091) (lf 13154115652) (lf 138003542139091) (lf 138003542139091)) (node (lf 2023615) (lf 103358120001574) (lf 2023615) (lf 2023615))) (node (node (lf 14698111123) (lf 8265060158517142978576) (lf 14698111123) (lf 14698111123)) (node (lf 125907840344261) (lf 8855446063959214129210) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876163) (lf 134148203528200) (lf 1876163) (lf 1876163)) (node (lf 3506477) (lf 108863597101106) (lf 3506477) (lf 3506477))) (node (node (lf 6510092321) (lf 900805693018800156) (lf 6510092321) (lf 6510092321)) (node (lf 51132458688581) (lf 131954818023496) (lf 51132458688581) (lf 51132458688581)) (node (lf 132507057823949) (lf 9002677717688710758412) (lf 132507057823949) (lf 132507057823949)) (node (lf 3277145) (lf 9002920938456868274236) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 548869) (lf 3260771) (lf 7748524331441874059332) (lf 548869)) (node (lf 1400875) (lf 8043744272225569259548) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 1117005965339295822) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911055) (lf 8117369110137863028748) (lf 16040911055) (lf 16040911055))) (node (node (lf 24740152582149) (lf 109955995164716) (lf 9003074076237361938520) (lf 24740152582149)) (node (lf 64325524299827) (lf 113255335444524) (lf 64325524299827) (lf 64325524299827)) (node (lf 103366625961301253300994070) (lf 122609103093798) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 66528306077785) (lf 8707664924895688933396) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10182981059645553156114) (lf 864770297587662864) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 33538661785629) (lf 12080283700) (lf 33538661785629) (lf 33538661785629)) (node (lf 51132995575837) (lf 852063) (lf 51132995575837) (lf 51132995575837)) (node (lf 3195139) (lf 14764703782) (lf 3195139) (lf 3195139))) (node (node (lf 121506572230797) (lf 131951059927056) (lf 121506572230797) (lf 121506572230797)) (node (lf 8486466157489772093634) (lf 9150512907644345892928) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1876165) (lf 882808885621522440) (lf 1876165) (lf 1876165)) (node (lf 3522875) (lf 13153894456) (lf 3522875) (lf 3522875)))) (node (node (node (lf 872488965) (lf 3441009) (lf 972885278631592004) (lf 872488965)) (node (lf 59926403964941) (lf 1008901980485435436) (lf 59926403964941) (lf 59926403964941)) (node (lf 999912930287337614) (lf 14630469716) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7852679219) (lf 7969840193544191967244) (lf 7852679219) (lf 7852679219))) (node (node (lf 918813498284261508) (lf 13087653934) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1098981675319574676) (lf 1117024657037197356) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 53332287348821) (lf 1004423674591936554) (lf 53332287348821) (lf 53332287348821)) (node (lf 8255332411) (lf 7748515297854340235284) (lf 8255332411) (lf 8255332411))) (node (node (lf 1237139) (lf 8264952072126085890064) (lf 1237139) (lf 1237139)) (node (lf 1564859) (lf 900819986669961270) (lf 1564859) (lf 1564859)) (node (lf 778327) (lf 666609712007053320) (lf 778327) (lf 778327)) (node (lf 3490065) (lf 8117414162626811232298) (lf 3490065) (lf 3490065))) (node (node (lf 270363) (lf 810733700471226396) (lf 270363) (lf 270363)) (node (lf 119310502125765) (lf 131954281152576) (lf 119310502125765) (lf 119310502125765)) (node (lf 13282196222757368004680) (lf 13288128520) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3211591) (lf 15838576696) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2617368583) (lf 3506553) (lf 972886378143219782) (lf 2617368583)) (node (lf 1974447) (lf 1116992771199516716) (lf 1974447) (lf 1974447)) (node (lf 133605092909203) (lf 136355548954736) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528305913909) (lf 111060070252556) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 13892706443) (lf 963880284506996808) (lf 13892706443) (lf 13892706443)) (node (lf 1405189058732695606) (lf 11677630510) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 16711885015) (lf 134155384815672) (lf 16711885015) (lf 16711885015)) (node (lf 115457138689183988937637950) (lf 8117540251321749930004) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14496825492) (lf 7896071233846752313360) (lf 14496825492) (lf 14496825492)) (node (lf 680003) (lf 8855301948771138011194) (lf 680003) (lf 680003)) (node (lf 9445746397716005191840) (lf 846758097832804360) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3211559) (lf 990889780730855474) (lf 3211559) (lf 3211559))) (node (node (lf 1564827) (lf 102265050841116) (lf 1564827) (lf 1564827)) (node (lf 129206509478091) (lf 1080973869248577608) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846250155) (lf 129749620686856) (lf 16846250155) (lf 16846250155)) (node (lf 3162451) (lf 7748515319844572790844) (lf 3162451) (lf 3162451)))) (node (node (node (lf 5033517067) (lf 900827137522073616) (lf 14764802140) (lf 5033517067)) (node (lf 133602945179827) (lf 1008911876090232876) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327135158293) (lf 1004384090159480844) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986896951) (lf 1062926485121990668) (lf 7986896951) (lf 7986896951))) (node (node (lf 10134659219) (lf 14631329882) (lf 10134659219) (lf 10134659219)) (node (lf 138001260109995) (lf 105565196386356) (lf 138001260109995) (lf 138001260109995)) (node (lf 138003407790235) (lf 1004423676336767044) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105473) (lf 134148203675686) (lf 2105473) (lf 2105473))) (node (node (lf 8043618171440365453450) (lf 8265069165716397735952) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8412634141899923931268) (lf 136351925076026) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990891) (lf 97860293378056) (lf 1990891) (lf 1990891)) (node (lf 3522863) (lf 120958225186866) (lf 3522863) (lf 3522863))) (node (node (lf 15100813469) (lf 109961632350236) (lf 15100813469) (lf 15100813469)) (node (lf 51132458688525) (lf 963882476215369804) (lf 51132458688525) (lf 51132458688525)) (node (lf 130307833233612) (lf 882782497342275596) (lf 130307833233612) (lf 130307833233612)) (node (lf 3490139) (lf 134153036005436) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1106053) (lf 3211625) (lf 8707773037675025088580) (lf 1106053)) (node (lf 90068884532266470469812234) (lf 8265123215508996046876) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1062962225558880396) (lf 8265123242996786741326) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1974385) (lf 882782497342423052) (lf 1974385) (lf 1974385))) (node (node (lf 24740957888517) (lf 117660831105068) (lf 1099008059235991656) (lf 24740957888517)) (node (lf 64325255864341) (lf 117653516222508) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804250415315) (lf 122609640030246) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955258445950812216) (lf 9932570644) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10537312403) (lf 963849490866208784) (lf 10537312403) (lf 10537312403)) (node (lf 106115557138589) (lf 123157382692916) (lf 106115557138589) (lf 106115557138589)) (node (lf 12839366271999003951132) (lf 16375513151) (lf 12839366271999003951132) (lf 12839366271999003951132)) (node (lf 3318163) (lf 1098993765584617510) (lf 3318163) (lf 3318163))) (node (node (lf 103914654638221) (lf 927827290380140572) (lf 103914654638221) (lf 103914654638221)) (node (lf 8486466157489704943750) (lf 1008911876090396736) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047274535) (lf 972880879511109640) (lf 7047274535) (lf 7047274535)) (node (lf 3440961) (lf 107759119401016) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630618117) (lf 3539313) (lf 8707854102468317904964) (lf 4630618117)) (node (lf 1351139264859291660) (lf 900818886352863276) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 1728595) (lf 16107044948) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 9002857861673805905932) (lf 16577896691) (lf 16577896691))) (node (node (lf 1171471) (lf 927848737836482614) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 98967723868206) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526963769431) (lf 1004410480989077554) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846250203) (lf 9002893894868871446548) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282159251) (lf 7379517363785671557136) (lf 12282159251) (lf 12282159251)) (node (lf 70922862567481) (lf 1008906378532257846) (lf 70922862567481) (lf 70922862567481)) (node (lf 1827031) (lf 76969572139016) (lf 1827031) (lf 1827031)) (node (lf 3195157) (lf 9002893906963499352106) (lf 3195157) (lf 3195157))) (node (node (lf 221207) (lf 98966515908636) (lf 221207) (lf 221207)) (node (lf 118760746303684) (lf 7896125307828606435400) (lf 118760746303684) (lf 118760746303684)) (node (lf 7315742795) (lf 14496235528) (lf 7315742795) (lf 7315742795)) (node (lf 3195211) (lf 1098993765584617528) (lf 3195211) (lf 3195211)))) (node (node (node (lf 108861718642823) (lf 3416479) (lf 129755928952906) (lf 108861718642823)) (node (lf 1974465) (lf 918836583665713196) (lf 1974465) (lf 1974465)) (node (lf 1089988771729391762) (lf 14965735432) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13724904574675183108148) (lf 118756651761676) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7600842263877932630150) (lf 13423370312) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 67624059232307) (lf 7379517383576880857140) (lf 67624059232307) (lf 67624059232307)) (node (lf 16711885001) (lf 1004418178241675324) (lf 16711885001) (lf 16711885001)) (node (lf 2105567) (lf 1062930883168501780) (lf 2105567) (lf 2105567))) (node (node (lf 6107144219) (lf 9150449830861283524624) (lf 6107144219) (lf 6107144219)) (node (lf 1728707) (lf 9150485882748046737466) (lf 1728707) (lf 1728707)) (node (lf 876645) (lf 945837291111350280) (lf 876645) (lf 876645)) (node (lf 3326247) (lf 7969840214434912895026) (lf 3326247) (lf 3326247))) (node (node (lf 1826967) (lf 864776895999770652) (lf 1826967) (lf 1826967)) (node (lf 120410416439435) (lf 9150548940839411433544) (lf 120410416439435) (lf 120410416439435)) (node (lf 62129722712109) (lf 6567707499954620760076) (lf 62129722712109) (lf 62129722712109)) (node (lf 3391829) (lf 8707746011679214305340) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13624254603) (lf 1008885487811190800) (lf 16375513192) (lf 13624254603)) (node (lf 133603213631667) (lf 918844280247222316) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327403610181) (lf 14966423564) (lf 64327403610181) (lf 64327403610181)) (node (lf 16712130791) (lf 882786895388786708) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013723795) (lf 16107724912) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150619963546) (lf 7896107282434980642868) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029609626) (lf 14966931530) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8657969249) (lf 972880879511109670) (lf 8657969249) (lf 8657969249))) (node (node (lf 51131384569877) (lf 1080943082922999824) (lf 51131384569877) (lf 51131384569877)) (node (lf 47834058006599) (lf 7896107289032050409536) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876069) (lf 11945787400) (lf 1876069) (lf 1876069)) (node (lf 3309875) (lf 9002956961756329164850) (lf 3309875) (lf 3309875))) (node (node (lf 15100813457) (lf 8265060165114212745244) (lf 15100813457) (lf 15100813457)) (node (lf 59928551661581) (lf 1117004865827668044) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584211047) (lf 990868890009780236) (lf 7584211047) (lf 7584211047)) (node (lf 3293533) (lf 8117540273311982485564) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 1138823) (lf 3178861) (lf 13154189380) (lf 1138823)) (node (lf 129204361715851) (lf 123155772080156) (lf 129204361715851) (lf 129204361715851)) (node (lf 1695823) (lf 9150666037728258162766) (lf 1695823) (lf 1695823)) (node (lf 1657395039200723052) (lf 990868890009927692) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 112709673787531) (lf 136352529055788) (lf 112709673787531) (lf 112709673787531)) (node (lf 134702859460787) (lf 688172) (lf 134702859460787) (lf 134702859460787)) (node (lf 135804116164807) (lf 1004410480452206634) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554777) (lf 1098959680723943444) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12147990677) (lf 9664036880) (lf 12147990677) (lf 12147990677)) (node (lf 105565801365660) (lf 7379562420672666271798) (lf 105565801365660) (lf 105565801365660)) (node (lf 123709890863261) (lf 1004421478253002834) (lf 123709890863261) (lf 123709890863261)) (node (lf 3211529) (lf 7748434245155675324458) (lf 3211529) (lf 3211529))) (node (node (lf 121508719730837) (lf 1116978477548273692) (lf 121508719730837) (lf 121508719730837)) (node (lf 40136939708425) (lf 9150548936441364922432) (lf 40136939708425) (lf 40136939708425)) (node (lf 135255904018630) (lf 1098981670956531720) (lf 135255904018630) (lf 135255904018630)) (node (lf 3547567) (lf 1098987168514752568) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 3277173) (lf 9003074065242245660740) (lf 13221601413)) (node (lf 11142328850567594852366) (lf 1080962874132037676) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 50033483997203) (lf 123159664394326) (lf 50033483997203) (lf 50033483997203)) (node (lf 16577880275) (lf 7748515293456293724172) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301739535) (lf 900827140743299136) (lf 5301739535) (lf 5301739535)) (node (lf 1107989974220161174) (lf 7527136368864564609070) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 66526426865737) (lf 1099000916571226162) (lf 66526426865737) (lf 66526426865737)) (node (lf 1056891) (lf 115458653700116) (lf 1056891) (lf 1056891))) (node (node (lf 14429905047) (lf 100065222246416) (lf 14429905047) (lf 14429905047)) (node (lf 11806492703664705568800) (lf 9150593966940080570422) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 12986944728738600517664) (lf 9395339272) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3375389) (lf 11409358890) (lf 3375389) (lf 3375389))) (node (node (lf 86441664369572614215221262) (lf 8264961085922410414108) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 50033081294923) (lf 9150503904843137646664) (lf 50033081294923) (lf 50033081294923)) (node (lf 7181262891) (lf 16375513096) (lf 7181262891) (lf 7181262891)) (node (lf 3342667) (lf 1062970465587003448) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9740205138888510980100) (lf 3506559) (lf 120960372670546) (lf 9740205138888510980100)) (node (lf 1466419) (lf 1116994970222805036) (lf 1466419) (lf 1466419)) (node (lf 48933972369477) (lf 122608834625544) (lf 48933972369477) (lf 48933972369477)) (node (lf 1117027414004498612) (lf 134149814779916) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1224996691971784712) (lf 123158389325908) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 94905178124558541550665754) (lf 100067638165556) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104575551798932480008470554) (lf 1098983325056270396) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2056415) (lf 11408850982) (lf 2056415) (lf 2056415))) (node (node (lf 10537361547) (lf 8265042144118633463824) (lf 10537361547) (lf 10537361547)) (node (lf 97926090784102505085681668) (lf 113262180548666) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 106994141370981130044981282) (lf 1098959680723648520) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309867) (lf 107764085456946) (lf 3309867) (lf 3309867))) (node (node (lf 4362346525) (lf 9150449837458353291292) (lf 4362346525) (lf 4362346525)) (node (lf 8634004080183119200394) (lf 119860189937736) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13429734148749316948012) (lf 81373255860236) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3490135) (lf 891816087292264508) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13624369291) (lf 864776894657355804) (lf 990907373722501202) (lf 13624369291)) (node (lf 1089971177462849682) (lf 1008916274136809516) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 51132995510293) (lf 122605479067668) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880247) (lf 6567806583544469602324) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161436819) (lf 7379400270195359711248) (lf 14161436819) (lf 14161436819)) (node (lf 35738222026797) (lf 8265060178308352278580) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332555817037) (lf 14094426194) (lf 53332555817037) (lf 53332555817037)) (node (lf 17249018081) (lf 13153894438) (lf 17249018081) (lf 17249018081))) (node (node (lf 85837127663781805736280084) (lf 9150548910053085855760) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 98531217821732469624815622) (lf 9150485886046581620800) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852630117) (lf 1098976173398310920) (lf 7852630117) (lf 7852630117)) (node (lf 3522871) (lf 12616958008) (lf 3522871) (lf 3522871))) (node (node (lf 417827) (lf 8043708243428550230044) (lf 417827) (lf 417827)) (node (lf 121509793849541) (lf 119860458373196) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449927759) (lf 765688906225369100) (lf 7449927759) (lf 7449927759)) (node (lf 3440993) (lf 990895279094595644) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 90117) (lf 3162467) (lf 9003074060844199149628) (lf 90117)) (node (lf 10846928735012479320070) (lf 1008892084881096732) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 130305886871693) (lf 981897974504915022) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175194287) (lf 6936777489418304241676) (lf 16175194287) (lf 16175194287))) (node (node (lf 24740152582155) (lf 107214061027372) (lf 9003002018643323879512) (lf 24740152582155)) (node (lf 31339638579221) (lf 981896874993221676) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761367) (lf 1099000914557960212) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 7748434233061047418900) (lf 2039929) (lf 2039929))) (node (node (lf 46732801187861) (lf 783705503087034384) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738221977645) (lf 113261777895476) (lf 35738221977645) (lf 35738221977645)) (node (lf 53332555767885) (lf 14764728412) (lf 53332555767885) (lf 53332555767885)) (node (lf 1157561459784024256) (lf 13288128550) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 103914386186389) (lf 9150593946049359642640) (lf 103914386186389) (lf 103914386186389)) (node (lf 118210990497927) (lf 9150503900445091135552) (lf 118210990497927) (lf 118210990497927)) (node (lf 1941733) (lf 120952453529608) (lf 1941733) (lf 1941733)) (node (lf 3359035) (lf 1062952873400696888) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597587) (lf 3342701) (lf 945863680867319876) (lf 1597587)) (node (lf 1053944579064422538) (lf 900815587817930796) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 131405532717255) (lf 14362001492) (lf 131405532717255) (lf 131405532717255)) (node (lf 140753663541484) (lf 7453331359479384997900) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 112710479093893) (lf 927848737299611694) (lf 112710479093893) (lf 112710479093893)) (node (lf 16443220149) (lf 14630469676) (lf 16443220149) (lf 16443220149)) (node (lf 9076798002144061472918) (lf 945860936517435434) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140754200477912) (lf 9002857866071852417044) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 3691175955) (lf 7527082309176361648144) (lf 3691175955) (lf 3691175955)) (node (lf 516151) (lf 9150449851752004452406) (lf 516151) (lf 516151)) (node (lf 123160135041180) (lf 1062970471157170268) (lf 123160135041180) (lf 123160135041180)) (node (lf 3326221) (lf 1062942977796014122) (lf 3326221) (lf 3326221))) (node (node (lf 8117414157133615939724) (lf 7084360458003596869660) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 48933166948361) (lf 9150593972437638709312) (lf 48933166948361) (lf 48933166948361)) (node (lf 66528037642313) (lf 990899676335603720) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293509) (lf 14496235576) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1543577607) (lf 3375481) (lf 13288407110) (lf 1543577607)) (node (lf 1071961176664260750) (lf 927841584031383596) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102157552558725185994768402) (lf 9150666047623862812768) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9224480056519836713138) (lf 9002893890470824935436) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745239183) (lf 13087801408) (lf 11745239183) (lf 11745239183)) (node (lf 66524816023605) (lf 109962840309806) (lf 66524816023605) (lf 66524816023605)) (node (lf 15101272279) (lf 1826872) (lf 15101272279) (lf 15101272279)) (node (lf 1007727) (lf 8117513229723985657876) (lf 1007727) (lf 1007727))) (node (node (lf 118757994446996) (lf 7527136352371890192400) (lf 118757994446996) (lf 118757994446996)) (node (lf 565315) (lf 7527136375461634375738) (lf 565315) (lf 565315)) (node (lf 123709890961569) (lf 1062926485121237000) (lf 123709890961569) (lf 123709890961569)) (node (lf 3473695) (lf 846774590507515954) (lf 3473695) (lf 3473695))) (node (node (lf 1826977) (lf 7600896313666168111132) (lf 1826977) (lf 1826977)) (node (lf 99740291233316286277107722) (lf 963880277192114248) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943819) (lf 1062968266563715080) (lf 16040943819) (lf 16040943819)) (node (lf 3457359) (lf 7305793462074738245692) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1138699) (lf 864770297587589136) (lf 14496366680) (lf 1138699)) (node (lf 92487031319405306755432466) (lf 105558753935404) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51132995624981) (lf 12818645000) (lf 51132995624981) (lf 51132995624981)) (node (lf 2023543) (lf 990868890815528972) (lf 2023543) (lf 2023543))) (node (node (lf 5570207763) (lf 1008923977362178134) (lf 5570207763) (lf 5570207763)) (node (lf 103916399583387) (lf 864790090139303988) (lf 103916399583387) (lf 103916399583387)) (node (lf 138003542139083) (lf 14966882372) (lf 138003542139083) (lf 138003542139083)) (node (lf 1958111) (lf 458790) (lf 1958111) (lf 1958111))) (node (node (lf 12550627467) (lf 9150503874056812068880) (lf 12550627467) (lf 12550627467)) (node (lf 112713432342661) (lf 123157785346106) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925351) (lf 93462246801416) (lf 1925351) (lf 1925351)) (node (lf 3359023) (lf 891810589734125618) (lf 3359023) (lf 3359023))) (node (node (lf 1319069) (lf 8043681221830785957916) (lf 1319069) (lf 1319069)) (node (lf 59928551710789) (lf 136352864600136) (lf 59928551710789) (lf 59928551710789)) (node (lf 1080994218402152652) (lf 801717702841647116) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3359067) (lf 120958896275516) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 155655) (lf 3309923) (lf 7969885260326791331908) (lf 155655)) (node (lf 32438747504683) (lf 8265105201110486532124) (lf 32438747504683) (lf 32438747504683)) (node (lf 130306960629901) (lf 13825114190) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040911023) (lf 801717706465624076) (lf 16040911023) (lf 16040911023))) (node (node (lf 24740957921293) (lf 109964249595948) (lf 1062970465587101788) (lf 24740957921293)) (node (lf 64324987412501) (lf 1080977167783411756) (lf 64324987412501) (lf 64324987412501)) (node (lf 103367511432038939215151126) (lf 1564710) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528306077753) (lf 9002812830075578630164) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10182981059645083369476) (lf 900799095143497744) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 106115557187765) (lf 8265105214304626065460) (lf 106115557187765) (lf 106115557187765)) (node (lf 12839366271999406669900) (lf 1826920) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 3219847) (lf 852006) (lf 3219847) (lf 3219847))) (node (node (lf 88521223348365) (lf 136349106503696) (lf 88521223348365) (lf 88521223348365)) (node (lf 7896134315035445444742) (lf 113262583201856) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892455) (lf 891816085010481160) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 945863679390810168) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3457393) (lf 8707836088069808390212) (lf 1409359877)) (node (lf 59927477723149) (lf 11677319212) (lf 59927477723149) (lf 59927477723149)) (node (lf 1071978770998050958) (lf 1117015860944044116) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7986896947) (lf 8117414146134136815628) (lf 7986896947) (lf 7986896947))) (node (node (lf 918820095555379338) (lf 12080021539) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1499191) (lf 16107044908) (lf 1499191) (lf 1499191)) (node (lf 48934106603593) (lf 1062954526829281322) (lf 48934106603593) (lf 48934106603593)) (node (lf 8255135803) (lf 8117450179329202356244) (lf 8255135803) (lf 8255135803))) (node (node (lf 1237127) (lf 8855247882485865283600) (lf 1237127) (lf 1237127)) (node (lf 1564855) (lf 9150485880549023481910) (lf 1564855) (lf 1564855)) (node (lf 778319) (lf 76968364179464) (lf 778319) (lf 778319)) (node (lf 3522833) (lf 846770195413827626) (lf 3522833) (lf 3522833))) (node (node (lf 270359) (lf 8043591149838238384156) (lf 270359) (lf 270359)) (node (lf 118760746303684) (lf 136352327729216) (lf 118760746303684) (lf 118760746303684)) (node (lf 13282196226605860044872) (lf 972886377069330440) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3227975) (lf 16375513144) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4765048839) (lf 3539321) (lf 115462277578826) (lf 4765048839)) (node (lf 12953444497) (lf 12214255660) (lf 12953444497) (lf 12953444497)) (node (lf 133605361344659) (lf 122604941836296) (lf 133605361344659) (lf 133605361344659)) (node (lf 13724918087124272316500) (lf 8117477196528920117260) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 11745222791) (lf 1008916280780783688) (lf 11745222791) (lf 11745222791)) (node (lf 1405189058732695604) (lf 123156980039726) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 136904298930377) (lf 12819333180) (lf 136904298930377) (lf 136904298930377)) (node (lf 2105595) (lf 990873288862040084) (lf 2105595) (lf 2105595))) (node (node (lf 1269787) (lf 8043645186436697161744) (lf 1269787) (lf 1269787)) (node (lf 1614019) (lf 9150449853951027707962) (lf 1614019) (lf 1614019)) (node (lf 1153045214564941984) (lf 882786895388639240) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3227943) (lf 97863514652722) (lf 3227943) (lf 3227943))) (node (node (lf 1826971) (lf 7379562406379015110684) (lf 1826971) (lf 1826971)) (node (lf 113813212455051) (lf 1117002666804412488) (lf 113813212455051) (lf 113813212455051)) (node (lf 15772246187) (lf 134148204068872) (lf 15772246187) (lf 15772246187)) (node (lf 3195219) (lf 7969876248729490063420) (lf 3195219) (lf 3195219)))) (node (node (node (lf 9597722763) (lf 927848735286345744) (lf 129757136912476) (lf 9597722763)) (node (lf 102816485367955) (lf 1080969471201902636) (lf 102816485367955) (lf 102816485367955)) (node (lf 51133264076869) (lf 122604942049292) (lf 51133264076869) (lf 51133264076869)) (node (lf 7986667575) (lf 1098955282677825548) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403094675) (lf 1117015865977405536) (lf 10403094675) (lf 10403094675)) (node (lf 7010609527555859234970) (lf 7527172400960118521908) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9224371956933029675210) (lf 1099000917779185732) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658034801) (lf 882808885621522470) (lf 8658034801) (lf 8658034801))) (node (node (lf 1286173) (lf 9150512881256066826256) (lf 1286173) (lf 1286173)) (node (lf 1026930679425286276) (lf 7527172407557188288576) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925315) (lf 846774590507466760) (lf 1925315) (lf 1925315)) (node (lf 3162419) (lf 11946229810) (lf 3162419) (lf 3162419))) (node (node (lf 1319057) (lf 918820091528314908) (lf 1319057) (lf 1319057)) (node (lf 59928551710733) (lf 981896874993287244) (lf 59928551710733) (lf 59928551710733)) (node (lf 131957302001868) (lf 891789696731234316) (lf 131957302001868) (lf 131957302001868)) (node (lf 3178845) (lf 8117513251714218213436) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1138821) (lf 3260777) (lf 115461874925636) (lf 1138821)) (node (lf 90068884532267569981440010) (lf 119857237147676) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1062970472097464460) (lf 8855419053356566134862) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 70926084186217) (lf 909804095509299212) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 42334217805837) (lf 123158389325868) (lf 42334217805837) (lf 42334217805837)) (node (lf 64325524299797) (lf 123151745450028) (lf 64325524299797) (lf 64325524299797)) (node (lf 119311441748119) (lf 122610311200806) (lf 119311441748119) (lf 119311441748119)) (node (lf 113643491687329514818043960) (lf 945837291111645204) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12147925139) (lf 1008885487811002384) (lf 12147925139) (lf 12147925139)) (node (lf 864795044787683484) (lf 131953475846196) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 123709890977997) (lf 16376127604) (lf 123709890977997) (lf 123709890977997)) (node (lf 3326211) (lf 134148204068902) (lf 3326211) (lf 3326211))) (node (node (lf 121506840682637) (lf 85767544471580) (lf 121506840682637) (lf 121506840682637)) (node (lf 1646665) (lf 1080969471202066496) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 990895278289027080) (lf 6912794663) (lf 6912794663)) (node (lf 3473729) (lf 1062957271447273528) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630683653) (lf 3424627) (lf 9003002007648207601732) (lf 4630683653)) (node (lf 1351139265865949196) (lf 918833285130780716) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 50033618231379) (lf 16643981396) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846332147) (lf 7305793435686459179020) (lf 16846332147) (lf 16846332147))) (node (node (lf 1140973579) (lf 13087719478) (lf 1140973579) (lf 1140973579)) (node (lf 135801968418967) (lf 100067235512366) (lf 135801968418967) (lf 135801968418967)) (node (lf 66526426882121) (lf 11946156082) (lf 66526426882121) (lf 66526426882121)) (node (lf 16846250171) (lf 108861583835156) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429642899) (lf 819734302656217104) (lf 14429642899) (lf 14429642899)) (node (lf 11806208975238779568160) (lf 1116992771199762486) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1827023) (lf 846753699786227720) (lf 1827023) (lf 1827023)) (node (lf 3227925) (lf 108863060230186) (lf 3227925) (lf 3227925))) (node (node (lf 221199) (lf 7084369465202851627036) (lf 221199) (lf 221199)) (node (lf 14497161414) (lf 8043699260418551283784) (lf 14497161414) (lf 14497161414)) (node (lf 7315742763) (lf 14764703752) (lf 7315742763) (lf 7315742763)) (node (lf 3244363) (lf 990910671452045368) (lf 3244363) (lf 3244363)))) (node (node (node (lf 40133315338247) (lf 3359103) (lf 134153975529546) (lf 40133315338247)) (node (lf 1974417) (lf 927843783054671916) (lf 1974417) (lf 1974417)) (node (lf 1089990970752647314) (lf 105015977410568) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136905641320629) (lf 120955675049996) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1187857) (lf 13691805772) (lf 1187857) (lf 1187857)) (node (lf 67624059232299) (lf 819754093865517108) (lf 67624059232299) (lf 67624059232299)) (node (lf 1117015867454570696) (lf 990896933999181884) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2105535) (lf 1098959680724336660) (lf 2105535) (lf 2105535))) (node (node (lf 3959644179) (lf 105562780467216) (lf 3959644179) (lf 3959644179)) (node (lf 1613893) (lf 109963645616186) (lf 1613893) (lf 1613893)) (node (lf 942181) (lf 990873288056143880) (lf 942181) (lf 942181)) (node (lf 3162411) (lf 8117414167024857743410) (lf 3162411) (lf 3162411))) (node (node (lf 1564815) (lf 7896071240443822080028) (lf 1564815) (lf 1564815)) (node (lf 129206509461643) (lf 117661166649416) (lf 129206509461643) (lf 129206509461643)) (node (lf 62129722662957) (lf 6936642381429482881036) (lf 62129722662957) (lf 62129722662957)) (node (lf 3408215) (lf 9002893916859104002108) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11476787339) (lf 9663963152) (lf 134156257230956) (lf 11476787339)) (node (lf 133603213598867) (lf 109956800512044) (lf 133603213598867) (lf 133603213598867)) (node (lf 48933972254741) (lf 1062972117002059788) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130775) (lf 9932423188) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161207443) (lf 16644595832) (lf 14161207443) (lf 14161207443)) (node (lf 9224227823600260169882) (lf 8265042163909842763828) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956382669815962) (lf 1004418179181199434) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8657969217) (lf 990895278289027110) (lf 8657969217) (lf 8657969217))) (node (node (lf 51131384569869) (lf 1116971880478834704) (lf 51131384569869) (lf 51131384569869)) (node (lf 56630687948871) (lf 8043681241621995257920) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315726437) (lf 945853783786012680) (lf 7315726437) (lf 7315726437)) (node (lf 3326259) (lf 8707854092572713254962) (lf 3326259) (lf 3326259))) (node (node (lf 15101075617) (lf 112160655638556) (lf 15101075617) (lf 15101075617)) (node (lf 59929625468941) (lf 13690896460) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584211023) (lf 76972793577484) (lf 7584211023) (lf 7584211023)) (node (lf 3318163) (lf 972880880585080892) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204359) (lf 3195245) (lf 129755526299716) (lf 1204359)) (node (lf 102266259726474) (lf 9150666010240467468316) (lf 102266259726474) (lf 102266259726474)) (node (lf 61028197556295) (lf 131955220676686) (lf 61028197556295) (lf 61028197556295)) (node (lf 1657395039200723048) (lf 76972793724940) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 112710479093899) (lf 360483) (lf 112710479093899) (lf 112710479093899)) (node (lf 12148170901) (lf 1080981565829988396) (lf 12148170901) (lf 12148170901)) (node (lf 135804116164759) (lf 1004411579963850794) (lf 135804116164759) (lf 135804116164759)) (node (lf 141303956283609) (lf 7453331363877431509012) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12147925125) (lf 95667175669776) (lf 12147925125) (lf 12147925125)) (node (lf 103916332548252) (lf 7527136373262611120182) (lf 103916332548252) (lf 103916332548252)) (node (lf 123160135155916) (lf 1004423677276291154) (lf 123160135155916) (lf 123160135155916)) (node (lf 3227913) (lf 9002812842170206535722) (lf 3227913) (lf 3227913))) (node (node (lf 121508719730829) (lf 10469343260) (lf 121508719730829) (lf 121508719730829)) (node (lf 57730333745223) (lf 117660629778496) (lf 57730333745223) (lf 57730333745223)) (node (lf 66528037642343) (lf 891820483057057800) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178821) (lf 13556596792) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1220741) (lf 3309941) (lf 111063962566726) (lf 1220741)) (node (lf 11142328850567594819598) (lf 12080021548) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 63227623530515) (lf 9150666042126304673878) (lf 63227623530515) (lf 63227623530515)) (node (lf 16577880243) (lf 7969876222341210996748) (lf 16577880243) (lf 16577880243))) (node (node (lf 3154239499) (lf 927848738507571264) (lf 3154239499) (lf 3154239499)) (node (lf 135252682399894) (lf 105564793733166) (lf 135252682399894) (lf 135252682399894)) (node (lf 66526963769417) (lf 105015977410616) (lf 66526963769417) (lf 66526963769417)) (node (lf 1056887) (lf 120956211920916) (lf 1056887) (lf 1056887))) (node (node (lf 14563860629) (lf 7084387473004291375120) (lf 14563860629) (lf 14563860629)) (node (lf 12953559201) (lf 123157516910646) (lf 12953559201) (lf 12953559201)) (node (lf 106390194929471084095537184) (lf 945832893064773640) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3391773) (lf 129753781469226) (lf 3391773) (lf 3391773))) (node (node (lf 1319067) (lf 8855256896282189807644) (lf 1319067) (lf 1319067)) (node (lf 58829979639883) (lf 112163608428616) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040960235) (lf 990907372917112840) (lf 16040960235) (lf 16040960235)) (node (lf 3391821) (lf 1098999263142838328) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9740205138888510980100) (lf 3539327) (lf 14093713490) (lf 9740205138888510980100)) (node (lf 32439284441139) (lf 12482723884) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327403610195) (lf 122609103093768) (lf 64327403610195) (lf 64327403610195)) (node (lf 136355885498548) (lf 8117513225325939146764) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 1224996691971768328) (lf 131954482479188) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 94905178124558541550600218) (lf 837768492375031860) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825608357357961242) (lf 1099000917242314812) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056383) (lf 97860293378086) (lf 2056383) (lf 2056383))) (node (node (lf 12550643867) (lf 9150485859658302554128) (lf 12550643867) (lf 12550643867)) (node (lf 97926681079912863791333380) (lf 12482936890) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 103358119854088) (lf 1892581) (lf 1892581)) (node (lf 3326251) (lf 882803390479368242) (lf 3326251) (lf 3326251))) (node (node (lf 6509830173) (lf 105563585773596) (lf 6509830173) (lf 6509830173)) (node (lf 8634058123378647646346) (lf 9150593976835685220424) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13429720636300764741676) (lf 7748299120674179547148) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3539287) (lf 111063291478076) (lf 3539287) (lf 3539287)))) (node (node (node (lf 13624500363) (lf 864776894858919964) (lf 9003002015344788996178) (lf 13624500363)) (node (lf 1089973376486105234) (lf 1080973869248479276) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 64327672045589) (lf 1004406080929234964) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577781975) (lf 93468420816916) (lf 16577781975) (lf 16577781975))) (node (node (lf 7748434236364146507923) (lf 702640712344371216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738222026781) (lf 112162266251316) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555816989) (lf 14093639762) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249018049) (lf 945863679390810150) (lf 17249018049) (lf 17249018049))) (node (node (lf 85837127663781805736280076) (lf 117657408552976) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 118211393167559) (lf 109964048269376) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315693637) (lf 103358120001544) (lf 7315693637) (lf 7315693637)) (node (lf 3178809) (lf 945859281344233528) (lf 3178809) (lf 3178809))) (node (node (lf 1482885) (lf 8265069172313467502620) (lf 1482885) (lf 1482885)) (node (lf 130305886871749) (lf 9150593979034708475980) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449731119) (lf 7231889365801174908940) (lf 7449731119) (lf 7449731119)) (node (lf 3473761) (lf 8707854098070271393852) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 155653) (lf 3195235) (lf 7453376426261984362564) (lf 155653)) (node (lf 10847144907794593103878) (lf 1116978477548601372) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130306960629957) (lf 1008919572671791182) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943823) (lf 7231925394598193938444) (lf 16040943823) (lf 16040943823))) (node (node (lf 24740957888523) (lf 107214597963820) (lf 1062968266563846232) (lf 24740957888523)) (node (lf 64325255864371) (lf 1117004865827602476) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426915254343) (lf 14965735462) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528440295513) (lf 8117369114535909539860) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10182836931262867980292) (lf 810727101253910544) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35738221977629) (lf 981883680853753908) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332555767837) (lf 14967079004) (lf 53332555767837) (lf 53332555767837)) (node (lf 3162371) (lf 13556596774) (lf 3162371) (lf 3162371))) (node (node (lf 121506572230805) (lf 123154966773776) (lf 121506572230805) (lf 121506572230805)) (node (lf 127007083520135) (lf 112163071557696) (lf 127007083520135) (lf 127007083520135)) (node (lf 16443547845) (lf 129749620293640) (lf 16443547845) (lf 16443547845)) (node (lf 3391803) (lf 1098981670956531768) (lf 3391803) (lf 3391803)))) (node (node (node (lf 873778601320824964) (lf 3285391) (lf 9002956971651933814852) (lf 873778601320824964)) (node (lf 33538124898317) (lf 95663149137964) (lf 33538124898317) (lf 33538124898317)) (node (lf 113813078204559) (lf 1008926169741606996) (lf 113813078204559) (lf 113813078204559)) (node (lf 1990771) (lf 103363488743436) (lf 1990771) (lf 1990771))) (node (node (lf 702640716170477700) (lf 11677319203) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 134702859460757) (lf 1117015860944044076) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076798001593970114710) (lf 1004418177033715754) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140754200461528) (lf 7305793440084505690132) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 5838659603) (lf 810727103401459728) (lf 5838659603) (lf 5838659603)) (node (lf 516143) (lf 105565330604086) (lf 516143) (lf 516143)) (node (lf 794719) (lf 1099000919389798492) (lf 794719) (lf 794719)) (node (lf 3375377) (lf 7231970447087142141994) (lf 3375377) (lf 3375377))) (node (node (lf 8117414155484147122316) (lf 7379508363183486566428) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57729259970569) (lf 123158187999296) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196226605860044900) (lf 1062957271447273480) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3342661) (lf 14764703800) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617319431) (lf 3424633) (lf 129755660517446) (lf 2617319431)) (node (lf 1581231) (lf 100061195714604) (lf 1581231) (lf 1581231)) (node (lf 102158438020456222074355730) (lf 131956428636256) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66528306159701) (lf 108861046964236) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 13892722831) (lf 927851487487967304) (lf 13892722831) (lf 13892722831)) (node (lf 1405158271937331252) (lf 8265060175009817395246) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 136903762043081) (lf 122609640030264) (lf 136903762043081) (lf 136903762043081)) (node (lf 974959) (lf 945837292588253204) (lf 974959) (lf 974959))) (node (node (lf 14496743572) (lf 7600923328666862616592) (lf 14496743572) (lf 14496743572)) (node (lf 581699) (lf 7600923351756606799930) (lf 581699) (lf 581699)) (node (lf 1153045214564942040) (lf 1098955282677071880) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3490079) (lf 882803388063350834) (lf 3490079) (lf 3490079))) (node (node (lf 1269911) (lf 8855274910680699322396) (lf 1269911) (lf 1269911)) (node (lf 99740291233317385788735498) (lf 981894675970031688) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943787) (lf 1098997064119549960) (lf 16040943787) (lf 16040943787)) (node (lf 3490127) (lf 7453367414664683094076) (lf 3490127) (lf 3490127)))) (node (node (node (lf 2885787659) (lf 864770297789153296) (lf 129756868477016) (lf 2885787659)) (node (lf 102816619602099) (lf 963875879145439276) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327135158341) (lf 134153237331976) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147479) (lf 8707854071681992327180) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570453523) (lf 1117010368419266646) (lf 5570453523) (lf 5570453523)) (node (lf 138001394393259) (lf 8265006135112823734324) (lf 138001394393259) (lf 138001394393259)) (node (lf 121510733373595) (lf 1004418178778546244) (lf 121510733373595) (lf 121510733373595)) (node (lf 1958079) (lf 120952453529638) (lf 1958079) (lf 1958079))) (node (node (lf 14698111115) (lf 112159850332176) (lf 14698111115) (lf 14698111115)) (node (lf 1026932878649893058) (lf 9150666026733141884986) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1990887) (lf 846770192460890120) (lf 1990887) (lf 1990887)) (node (lf 3408175) (lf 111062620389426) (lf 3408175) (lf 3408175))) (node (node (lf 10805813393) (lf 8265042150715703230492) (lf 10805813393) (lf 10805813393)) (node (lf 42336231399437) (lf 927853679062138956) (lf 42336231399437) (lf 42336231399437)) (node (lf 131957302051044) (lf 76969572352012) (lf 131957302051044) (lf 131957302051044)) (node (lf 3391835) (lf 12617318460) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 155659) (lf 3342691) (lf 111063828348996) (lf 155659)) (node (lf 32438747488267) (lf 8855401011470265925660) (lf 32438747488267) (lf 32438747488267)) (node (lf 1062970472097464516) (lf 8043744299713359953998) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040714415) (lf 8707664920497642422284) (lf 16040714415) (lf 16040714415))) (node (node (lf 42333143965709) (lf 113262784528428) (lf 1098999263142936668) (lf 42333143965709)) (node (lf 33538930286613) (lf 1117005965339246636) (lf 33538930286613) (lf 33538930286613)) (node (lf 103367511432038939215052822) (lf 778278) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528305946681) (lf 846758097833099284) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 83418980840616371454885892) (lf 927820693310373904) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 106115557187741) (lf 117659824472116) (lf 106115557187741) (lf 106115557187741)) (node (lf 105180088500219139439820828) (lf 15838576735) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3285391) (lf 15838576678) (lf 3285391) (lf 3285391))) (node (node (lf 103914654638229) (lf 900805692213264412) (lf 103914654638229) (lf 103914654638229)) (node (lf 8486430125394151096454) (lf 963875879145603136) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7986815079) (lf 12616957960) (lf 7986815079) (lf 7986815079)) (node (lf 3375425) (lf 972885277557686328) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630585349) (lf 3482023) (lf 9002983993249698086980) (lf 4630585349)) (node (lf 1351112876580225036) (lf 819754091852234796) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 1071978770998018190) (lf 15033172052) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7718199347) (lf 846753702739410956) (lf 7718199347) (lf 7718199347))) (node (node (lf 918820095354028164) (lf 12080144436) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 31339772796967) (lf 16643981356) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526426882133) (lf 1099000916034355242) (lf 66526426882133) (lf 66526426882133)) (node (lf 16846315739) (lf 882786897804951572) (lf 16846315739) (lf 16846315739))) (node (node (lf 1499287) (lf 98965710602256) (lf 1499287) (lf 1499287)) (node (lf 1564847) (lf 109963377180726) (lf 1564847) (lf 1564847)) (node (lf 1843423) (lf 765688905285599240) (lf 1843423) (lf 1843423)) (node (lf 3522835) (lf 9002857878166480322602) (lf 3522835) (lf 3522835))) (node (node (lf 270351) (lf 8264952078723155656732) (lf 270351) (lf 270351)) (node (lf 118760746303684) (lf 7600977402648716738632) (lf 118760746303684) (lf 118760746303684)) (node (lf 13282196226605860028488) (lf 13556596744) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3293511) (lf 972892974139195448) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355835527) (lf 3187075) (lf 120959835799626) (lf 13355835527)) (node (lf 16174669969) (lf 864793387331960876) (lf 16174669969) (lf 16174669969)) (node (lf 1089990970954113218) (lf 122606955347976) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13724918087124272316468) (lf 8707773006888699510796) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 13892706439) (lf 1080973874818842696) (lf 13892706439) (lf 13892706439)) (node (lf 1531963) (lf 131953073193006) (lf 1531963) (lf 1531963)) (node (lf 15101272265) (lf 12617244732) (lf 15101272265) (lf 15101272265)) (node (lf 2105591) (lf 8707854076080038838292) (lf 2105591) (lf 2105591))) (node (node (lf 1946378251) (lf 8265006115321614434320) (lf 1946378251) (lf 1946378251)) (node (lf 1630403) (lf 105565599039546) (lf 1630403) (lf 1630403)) (node (lf 1153045214564909216) (lf 891794094777597960) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3260711) (lf 7231970451485188653106) (lf 3260711) (lf 3260711))) (node (node (lf 1237135) (lf 7527136358968959959068) (lf 1237135) (lf 1237135)) (node (lf 120410282221707) (lf 13422461000) (lf 120410282221707) (lf 120410282221707)) (node (lf 9224444023324234301610) (lf 1099008059235991560) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3227987) (lf 8117450201319434911804) (lf 3227987) (lf 3227987)))) (node (node (node (lf 10403029131) (lf 963877532305375248) (lf 134155183489116) (lf 10403029131)) (node (lf 133603213615283) (lf 1116998268757737516) (lf 133603213615283) (lf 133603213615283)) (node (lf 64327672078421) (lf 1004410478438940684) (lf 64327672078421) (lf 64327672078421)) (node (lf 113038991888536552793096246) (lf 9003074034455920082956) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 12013707411) (lf 15033983072) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150620029098) (lf 7600959377255090946100) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8191345281055680184474) (lf 13288333382) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658034785) (lf 12616957990) (lf 8658034785) (lf 8658034785))) (node (node (lf 33537050976269) (lf 113259361976336) (lf 33537050976269) (lf 33537050976269)) (node (lf 1026932878448541828) (lf 7600959383852160712768) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990851) (lf 882803388063301640) (lf 1990851) (lf 1990851)) (node (lf 3195187) (lf 129754318340146) (lf 3195187) (lf 3195187))) (node (node (lf 1581217) (lf 7896125283639350624284) (lf 1581217) (lf 1581217)) (node (lf 59929625468997) (lf 1008918473160163404) (lf 59929625468997) (lf 59929625468997)) (node (lf 1957999) (lf 9395552268) (lf 1957999) (lf 1957999)) (node (lf 3244381) (lf 945859282820808764) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 118760409858116) (lf 1204357)) (node (lf 102816082649227) (lf 8855446047466539712540) (lf 102816082649227) (lf 102816082649227)) (node (lf 8707854107422429315212) (lf 8855446074954330406990) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13577380161132323242088) (lf 9395699724) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 81000834017453136196747268) (lf 131954482479148) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11363716799950764785684) (lf 131948912214060) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 135804250415303) (lf 134155384815654) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643749955258445145505848) (lf 990873288056438804) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 99516339626131) (lf 1080943082922672144) (lf 99516339626131) (lf 99516339626131)) (node (lf 105565801365684) (lf 136351522422836) (lf 105565801365684) (lf 105565801365684)) (node (lf 123709890977949) (lf 16375513183) (lf 123709890977949) (lf 123709890977949)) (node (lf 3350935) (lf 7231925411090868355114) (lf 3350935) (lf 3350935))) (node (node (lf 103914386137229) (lf 1008892084880769052) (lf 103914386137229) (lf 103914386137229)) (node (lf 48933166964805) (lf 1116998268757901376) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911047) (lf 103361072824328) (lf 16040911047) (lf 16040911047)) (node (lf 3506497) (lf 1098986069003108408) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000375941) (lf 3178869) (lf 1062957271447568452) (lf 10000375941)) (node (lf 1433647) (lf 98961684070444) (lf 1433647) (lf 1433647)) (node (lf 47834460741651) (lf 8265123247394833252438) (lf 47834460741651) (lf 47834460741651)) (node (lf 16443662547) (lf 7453367388276404027404) (lf 16443662547) (lf 16443662547))) (node (node (lf 1140973575) (lf 927848738104918074) (lf 1140973575) (lf 1140973575)) (node (lf 104465887019158) (lf 102266258800686) (lf 104465887019158) (lf 104465887019158)) (node (lf 53332287332425) (lf 1004418177570586674) (lf 53332287332425) (lf 53332287332425)) (node (lf 16846119099) (lf 891794097059708948) (lf 16846119099) (lf 16846119099))) (node (node (lf 12282159239) (lf 8264961079325340647440) (lf 12282159239) (lf 12282159239)) (node (lf 96718788228421268288241696) (lf 12214501430) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1843297) (lf 882782497342062600) (lf 1843297) (lf 1843297)) (node (lf 3293461) (lf 115460130095146) (lf 3293461) (lf 3293461))) (node (node (lf 188431) (lf 7379517370382741323804) (lf 188431) (lf 188431)) (node (lf 14497161412) (lf 8265060189303468556360) (lf 14497161412) (lf 14497161412)) (node (lf 7449960523) (lf 851976) (lf 7449960523) (lf 7449960523)) (node (lf 3260747) (lf 1098997064119550008) (lf 3260747) (lf 3260747)))) (node (node (node (lf 40133315338245) (lf 3383707) (lf 8707854105766852788298) (lf 40133315338245)) (node (lf 16174817425) (lf 102260219002924) (lf 16174817425) (lf 16174817425)) (node (lf 8929206034056095482002) (lf 122608163454984) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905641205941) (lf 9396092940) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1224988445433233416) (lf 13826023502) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 67623924883483) (lf 8264961099116549947444) (lf 67623924883483) (lf 67623924883483)) (node (lf 51133398278219) (lf 105015977771068) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056439) (lf 93462246801446) (lf 2056439) (lf 2056439))) (node (node (lf 6107389979) (lf 7527172381168909221904) (lf 6107389979) (lf 6107389979)) (node (lf 46734412161093) (lf 8265060181606887161914) (lf 46734412161093) (lf 46734412161093)) (node (lf 942183) (lf 81370839941128) (lf 942183) (lf 942183)) (node (lf 3195179) (lf 9002857882564526833714) (lf 3195179) (lf 3195179))) (node (node (lf 8191210140627507527822) (lf 8265006121918684200988) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8634058124478226456770) (lf 8265123239698251857992) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 62129722466349) (lf 7231790286609372577804) (lf 62129722466349) (lf 62129722466349)) (node (lf 3424599) (lf 108864268189756) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13624270987) (lf 9664225296) (lf 8117540285406610391122) (lf 13624270987)) (node (lf 837769598330101906) (lf 963880277192015916) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 64327403610133) (lf 1004396185324437524) (lf 64327403610133) (lf 64327403610133)) (node (lf 16712130743) (lf 945837291111497748) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013756563) (lf 6641530507245635469328) (lf 12013756563) (lf 12013756563)) (node (lf 1548349) (lf 8855337974269622157364) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 1004421477716131914) (lf 1810525) (lf 1810525)) (node (lf 8657838145) (lf 1062952873400696870) (lf 8657838145) (lf 8657838145))) (node (node (lf 85835946946058649289785356) (lf 9664364560) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 98531217821735768226848834) (lf 8265042170506912530496) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852597349) (lf 97863514603528) (lf 7852597349) (lf 7852597349)) (node (lf 3424565) (lf 882808885621522488) (lf 3424565) (lf 3424565))) (node (node (lf 319523) (lf 927827290783072284) (lf 319523) (lf 319523)) (node (lf 12249124504285601153036) (lf 8265105227498765598796) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7584210991) (lf 1062926485121449996) (lf 7584210991) (lf 7584210991)) (node (lf 3375457) (lf 8707836083671761879100) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597575) (lf 3244397) (lf 134153572876356) (lf 1597575)) (node (lf 128655344124075) (lf 131951865233436) (lf 128655344124075) (lf 128655344124075)) (node (lf 12322848423038629232654) (lf 981902372551442516) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1657395039200706664) (lf 1062926485121597452) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 86321394720901) (lf 548908) (lf 86321394720901) (lf 86321394720901)) (node (lf 16443154611) (lf 1117010363385823276) (lf 16443154611) (lf 16443154611)) (node (lf 135804116066455) (lf 1004413778987139114) (lf 135804116066455) (lf 135804116066455)) (node (lf 140754200477940) (lf 103364025614356) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 99516339626117) (lf 6715425569931664982032) (lf 99516339626117) (lf 99516339626117)) (node (lf 105565801316508) (lf 864791189650931766) (lf 105565801316508) (lf 105565801316508)) (node (lf 1008927827197264028) (lf 1099000918718709842) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3293449) (lf 846770192461004842) (lf 3293449) (lf 3293449))) (node (node (lf 6936696433977169445004) (lf 7379481341585722294300) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 48933166964745) (lf 9150566950839874437184) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129454243913) (lf 13153894408) (lf 62129454243913) (lf 62129454243913)) (node (lf 3195205) (lf 990902974870536248) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221666949) (lf 3342709) (lf 115462009143366) (lf 13221666949)) (node (lf 11745452175) (lf 864791188308672556) (lf 11745452175) (lf 11745452175)) (node (lf 50033618214931) (lf 123159932829786) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846315731) (lf 8117450174931155845132) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301985295) (lf 963877535526600768) (lf 5301985295) (lf 5301985295)) (node (lf 35737953558581) (lf 7527172397661583638574) (lf 35737953558581) (lf 35737953558581)) (node (lf 103972048137830297584173128) (lf 122608700391480) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 1056879) (lf 9932963860) (lf 1056879) (lf 1056879))) (node (node (lf 14563942549) (lf 8264979093723850162192) (lf 14563942549) (lf 14563942549)) (node (lf 17248559293) (lf 9150666024534118629430) (lf 17248559293) (lf 17248559293)) (node (lf 12987084341976450695200) (lf 972854491231649800) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3490077) (lf 134151828045866) (lf 3490077) (lf 3490077))) (node (node (lf 1319063) (lf 7084387479601361141788) (lf 1319063) (lf 1319063)) (node (lf 99740291233317385855918146) (lf 927851480038883400) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16846266603) (lf 1062964968028782600) (lf 16846266603) (lf 16846266603)) (node (lf 3359055) (lf 129749620686904) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1188989884648439812) (lf 13086588963) (lf 129756465823826) (lf 1188989884648439812)) (node (lf 32439284424723) (lf 900825483422728236) (lf 32439284424723) (lf 32439284424723)) (node (lf 48933972369429) (lf 1564680) (lf 48933972369429) (lf 48933972369429)) (node (lf 1117027414004498612) (lf 9002956940865608237068) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 9731956877) (lf 136352529055828) (lf 9731956877) (lf 9731956877)) (node (lf 103916399648939) (lf 102266661453876) (lf 103916399648939) (lf 103916399648939)) (node (lf 104576584825608357357895706) (lf 1004413780731969604) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2023663) (lf 846774590507466790) (lf 2023663) (lf 2023663))) (node (node (lf 14698127515) (lf 109960827043856) (lf 14698127515) (lf 14698127515)) (node (lf 97926681115941660810297348) (lf 117660227125306) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 311304) (lf 1925349) (lf 1925349)) (node (lf 3391789) (lf 8707746006181656166450) (lf 3391789) (lf 3391789))) (node (node (lf 4362346513) (lf 7527172387765978988572) (lf 4362346513) (lf 4362346513)) (node (lf 8634058124478159274122) (lf 123158724870216) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429734148748914294828) (lf 666609717644263436) (lf 13429734148748914294828) (lf 13429734148748914294828)) (node (lf 3178841) (lf 7748542341442337062972) (lf 3178841) (lf 3178841)))) (node (node (node (lf 7453250302387237781643) (lf 1008892084880695324) (lf 1098993765584797778) (lf 7453250302387237781643)) (node (lf 1089973376620322962) (lf 1117002666804314156) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 64327135043605) (lf 9932890132) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781943) (lf 6936777493816350752788) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 8264843985735028801552) (lf 1220629) (lf 1220629)) (node (lf 33539064504365) (lf 927840484922605620) (lf 33539064504365) (lf 33539064504365)) (node (lf 51133398294605) (lf 14966997074) (lf 51133398294605) (lf 51133398294605)) (node (lf 17248952545) (lf 107759119400998) (lf 17248952545) (lf 17248952545))) (node (node (lf 85837127663780156267462668) (lf 9150566924451595370512) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 127007486189767) (lf 918839882737614912) (lf 127007486189767) (lf 127007486189767)) (node (lf 7852564549) (lf 107756703383560) (lf 7852564549) (lf 7852564549)) (node (lf 3277113) (lf 972880879511109688) (lf 3277113) (lf 3277113))) (node (node (lf 1876149) (lf 9150512887853136592924) (lf 1876149) (lf 1876149)) (node (lf 112713566560397) (lf 123158993305676) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194347) (lf 93467883945996) (lf 16175194347) (lf 16175194347)) (node (lf 3490145) (lf 9003002003250161090620) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 286725) (lf 3228003) (lf 108864805060676) (lf 286725)) (node (lf 10847144912192639614982) (lf 10469670940) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 121509793800333) (lf 1080977167783460942) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943791) (lf 97865930522636) (lf 16040943791) (lf 16040943791))) (node (node (lf 15944059559941) (lf 107215269134380) (lf 1098997064119681112) (lf 15944059559941)) (node (lf 33538661834773) (lf 13690830892) (lf 33538661834773) (lf 33538661834773)) (node (lf 103367511432038939215151174) (lf 122608700391462) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66528440295481) (lf 801722104512135188) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10182981046450943836164) (lf 819734300642869264) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35738221912093) (lf 1080962874132299828) (lf 35738221912093) (lf 35738221912093)) (node (lf 53332555702301) (lf 1564776) (lf 53332555702301) (lf 53332555702301)) (node (lf 3187075) (lf 14496235558) (lf 3187075) (lf 3187075))) (node (node (lf 103914386186381) (lf 9150666003643397701648) (lf 103914386186381) (lf 103914386186381)) (node (lf 118211393151111) (lf 927847081992372288) (lf 118211393151111) (lf 118211393151111)) (node (lf 2007269) (lf 134148203675656) (lf 2007269) (lf 2007269)) (node (lf 3506491) (lf 909834881834975288) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1089541) (lf 3375473) (lf 8117540277710028996676) (lf 1089541)) (node (lf 59927477723179) (lf 963865983540641836) (lf 59927477723179) (lf 59927477723179)) (node (lf 1071978770998051014) (lf 1117012562409111636) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7852679251) (lf 7748479264659274694668) (lf 7852679251) (lf 7852679251))) (node (node (lf 7526974222789667537028) (lf 11677491246) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16443154581) (lf 15033172012) (lf 16443154581) (lf 16443154581)) (node (lf 1777753) (lf 990896932791222314) (lf 1777753) (lf 1777753)) (node (lf 2056315) (lf 107762072190996) (lf 2056315) (lf 2056315))) (node (node (lf 5838921751) (lf 8043591143241168617488) (lf 5838921751) (lf 5838921751)) (node (lf 1581247) (lf 7527172402059630149686) (lf 1581247) (lf 1581247)) (node (lf 778331) (lf 1099008064269221996) (lf 778331) (lf 778331)) (node (lf 3457297) (lf 103365502009386) (lf 3457297) (lf 3457297))) (node (node (lf 8117414157133615890572) (lf 7600869292068403839004) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 57730333745161) (lf 9150666030031676768320) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282160193960349040712) (lf 1098986069003108360) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3162439) (lf 852024) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4764803079) (lf 3449251) (lf 134153707094086) (lf 4764803079)) (node (lf 1433745) (lf 1008906378532012076) (lf 1433745) (lf 1433745)) (node (lf 120410953375891) (lf 136354475212896) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528306045013) (lf 891789699013197836) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 11745222795) (lf 109964249694280) (lf 11745222795) (lf 11745222795)) (node (lf 1405189058262908980) (lf 9150512897748741242926) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 14564384969) (lf 122610311200824) (lf 14564384969) (lf 14564384969)) (node (lf 909407) (lf 9002956945263654748180) (lf 909407) (lf 909407))) (node (node (lf 14496825494) (lf 864770298930003984) (lf 14496825494) (lf 14496825494)) (node (lf 614467) (lf 864793388674187322) (lf 614467) (lf 614467)) (node (lf 1013431976714764448) (lf 801722100888010760) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3162407) (lf 11945836594) (lf 3162407) (lf 3162407))) (node (node (lf 1269903) (lf 9150422815860589019164) (lf 1269903) (lf 1269903)) (node (lf 120410416455883) (lf 1008916274136907848) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846250187) (lf 1098999263142838280) (lf 16846250187) (lf 16846250187)) (node (lf 3539279) (lf 107764756545596) (lf 3539279) (lf 3539279)))) (node (node (node (lf 5033271307) (lf 878307490117713936) (lf 134154915053656) (lf 5033271307)) (node (lf 100617462112403) (lf 981890277923356716) (lf 100617462112403) (lf 100617462112403)) (node (lf 46734814781461) (lf 134155384815624) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147447) (lf 9003001976861882023948) (lf 8121147447) (lf 8121147447))) (node (node (lf 82814444134824463330082835) (lf 14362894422) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 102816351084699) (lf 8855301945472603127860) (lf 102816351084699) (lf 102816351084699)) (node (lf 120410684874907) (lf 1004421477313478724) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445859000902036996286) (lf 129749620293670) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698373275) (lf 8043708236831480463376) (lf 14698373275) (lf 14698373275)) (node (lf 918844288368394372) (lf 131953878499386) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892547) (lf 11408850952) (lf 1892547) (lf 1892547)) (node (lf 3506479) (lf 115460666966066) (lf 3506479) (lf 3506479))) (node (node (lf 12953329821) (lf 9150485866255372320796) (lf 12953329821) (lf 12953329821)) (node (lf 59929625469003) (lf 113263388508236) (lf 59929625469003) (lf 59929625469003)) (node (lf 131957302051020) (lf 846753699786440716) (lf 131957302051020) (lf 131957302051020)) (node (lf 3440987) (lf 129754989428796) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178857) (lf 8117477227315245695044) (lf 77978150488493595035746308)) (node (lf 90068884478223274941366282) (lf 117658213859356) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 990904631520952460) (lf 8265105228598277226574) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8855513644349823500462) (lf 846753699786588172) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 42334217707533) (lf 13086916652) (lf 9003074078436385194076) (lf 42334217707533)) (node (lf 64325524332597) (lf 13825065004) (lf 64325524332597) (lf 64325524332597)) (node (lf 119311441748167) (lf 1826854) (lf 119311441748167) (lf 119311441748167)) (node (lf 66527500640313) (lf 882786895388934164) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10182981059645553156100) (lf 79170474704912) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 103916399665309) (lf 119858847760436) (lf 103916399665309) (lf 103916399665309)) (node (lf 12839352759550854397980) (lf 15839518828) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 3293443) (lf 16375513126) (lf 3293443) (lf 3293443))) (node (node (lf 121506840682645) (lf 918820090991181852) (lf 121506840682645) (lf 121506840682645)) (node (lf 8486466154191170060422) (lf 981890277923520576) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274567) (lf 945859281344233480) (lf 7047274567) (lf 7047274567)) (node (lf 3408193) (lf 990899676335603768) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409392645) (lf 3506545) (lf 990899677141106756) (lf 1409392645)) (node (lf 1351139265865949226) (lf 864790088797028396) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 8781650092016033906830) (lf 1117024657037197396) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 111830139851395719213236274) (lf 8707709956493916209164) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 918820095555379332) (lf 13087703092) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 65424633258007) (lf 7379508373079091216430) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332287348809) (lf 860290894866645042) (lf 53332287348809) (lf 53332287348809)) (node (lf 16846315707) (lf 8707745989688981749780) (lf 16846315707) (lf 16846315707))) (node (node (lf 1761431) (lf 7084369458605781860368) (lf 1761431) (lf 1761431)) (node (lf 1581121) (lf 8855355989767643299894) (lf 1581121) (lf 1581121)) (node (lf 1827035) (lf 801717702841434120) (lf 1827035) (lf 1827035)) (node (lf 3178773) (lf 107763548586026) (lf 3178773) (lf 3178773))) (node (node (lf 778273) (lf 8855247889082935050268) (lf 778273) (lf 778273)) (node (lf 13490503876) (lf 918844280784126024) (lf 13490503876) (lf 13490503876)) (node (lf 1925227) (lf 14093533192) (lf 1925227) (lf 1925227)) (node (lf 3162443) (lf 990907372917112888) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13355901063) (lf 3219847) (lf 13556842570) (lf 13355901063)) (node (lf 1581201) (lf 900822184887795756) (lf 1581201) (lf 1581201)) (node (lf 981902380672499858) (lf 12818251784) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 112434528969722038816768052) (lf 115458116829196) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 13892968591) (lf 1117002671837872200) (lf 13892968591) (lf 13892968591)) (node (lf 33539064487979) (lf 136351119769646) (lf 33539064487979) (lf 33539064487979)) (node (lf 16711950553) (lf 14966816828) (lf 16711950553) (lf 16711950553)) (node (lf 2105583) (lf 9003001981259928535060) (lf 2105583) (lf 2105583))) (node (node (lf 3959660571) (lf 8855301925681393827856) (lf 3959660571) (lf 3959660571)) (node (lf 1663171) (lf 900822185693216826) (lf 1663171) (lf 1663171)) (node (lf 843877) (lf 9932275720) (lf 843877) (lf 843877)) (node (lf 3309863) (lf 103366038880306) (lf 3309863) (lf 3309863))) (node (node (lf 1564823) (lf 7600923335263932383260) (lf 1564823) (lf 1564823)) (node (lf 129207314800843) (lf 8265105225299742343240) (lf 129207314800843) (lf 129207314800843)) (node (lf 1941613) (lf 666609713215078412) (lf 1941613) (lf 1941613)) (node (lf 3277139) (lf 882808888037507132) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11476770955) (lf 1008885487810928656) (lf 15838576744) (lf 11476770955)) (node (lf 102816619585683) (lf 12885426220) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133264076821) (lf 9396019212) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712130803) (lf 801722100888158228) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161191059) (lf 1117024662070427760) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150620029082) (lf 900818887158333492) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675162) (lf 13556768842) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658034753) (lf 945859281344233510) (lf 8658034753) (lf 8658034753))) (node (node (lf 51129237020685) (lf 1008885487811330064) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630279) (lf 900825484228100160) (lf 1630279) (lf 1630279)) (node (lf 1089999768121016514) (lf 891810587452260360) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3227955) (lf 134152364916786) (lf 3227955) (lf 3227955))) (node (node (lf 1843361) (lf 8043699236229295472668) (lf 1843361) (lf 1843361)) (node (lf 51132458639373) (lf 1080976068271833164) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584211051) (lf 972854491231862796) (lf 7584211051) (lf 7584211051)) (node (lf 3277149) (lf 9002956967253887303740) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1597573) (lf 3342697) (lf 120959433146436) (lf 1597573)) (node (lf 129205167055019) (lf 9150593952646429409308) (lf 129205167055019) (lf 129205167055019)) (node (lf 1062970472097415308) (lf 9150593980134220103758) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1657386792662171752) (lf 972854491232010252) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 86321394720907) (lf 136347495268387) (lf 86321394720907) (lf 86321394720907)) (node (lf 12685058227) (lf 136347495596076) (lf 12685058227) (lf 12685058227)) (node (lf 119311441649815) (lf 122606955462698) (lf 119311441649815) (lf 119311441649815)) (node (lf 113643749955257345633878072) (lf 81370840236052) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10537312389) (lf 1116971880478507024) (lf 10537312389) (lf 10537312389)) (node (lf 864795044787683484) (lf 7379535399074901999670) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 121510733389981) (lf 16376389748) (lf 121510733389981) (lf 121510733389981)) (node (lf 3178761) (lf 97867943788586) (lf 3178761) (lf 3178761))) (node (node (lf 121506572181645) (lf 1080949679992438812) (lf 121506572181645) (lf 121506572181645)) (node (lf 57729259987013) (lf 12885590080) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781959) (lf 1062952873400696840) (lf 16577781959) (lf 16577781959)) (node (lf 3522881) (lf 13288128568) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1155205) (lf 3195253) (lf 1098986069003403332) (lf 1155205)) (node (lf 11142328850567594852390) (lf 963869282075574316) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 63228026200147) (lf 9150593984532266614870) (lf 63228026200147) (lf 63228026200147)) (node (lf 16443662515) (lf 107761535320076) (lf 16443662515) (lf 16443662515))) (node (node (lf 3154255887) (lf 13087752250) (lf 3154255887) (lf 3154255887)) (node (lf 135252682399922) (lf 7379562416274619760686) (lf 135252682399922) (lf 135252682399922)) (node (lf 66526963769429) (lf 1004423675128807474) (lf 66526963769429) (lf 66526963769429)) (node (lf 1130536563082215610) (lf 111060607123476) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 14429642887) (lf 9150404794865009737744) (lf 14429642887) (lf 14429642887)) (node (lf 11806492703664705601568) (lf 119858981978166) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 12987084341976450695256) (lf 891789696731021320) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3326229) (lf 120957688315946) (lf 3326229) (lf 3326229))) (node (node (lf 778255) (lf 819740899725983772) (lf 778255) (lf 778255)) (node (lf 1663051) (lf 8855355999663247949896) (lf 1663051) (lf 1663051)) (node (lf 8255266891) (lf 15838576648) (lf 8255266891) (lf 8255266891)) (node (lf 3293515) (lf 120953259130936) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1188959098322862084) (lf 3408255) (lf 118761349382226) (lf 1188959098322862084)) (node (lf 131954281660560) (lf 1080966172666970156) (lf 131954281660560) (lf 131954281660560)) (node (lf 51133264076883) (lf 122608700391432) (lf 51133264076883) (lf 51133264076883)) (node (lf 136355885498596) (lf 129751768203276) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1224996691971784716) (lf 117660831105108) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 94902964506261946789871642) (lf 8855256909476329340980) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 67626072694859) (lf 1062954528037240892) (lf 67626072694859) (lf 67626072694859)) (node (lf 2056431) (lf 846770192460890150) (lf 2056431) (lf 2056431))) (node (node (lf 10537361555) (lf 900799095949033488) (lf 10537361555) (lf 10537361555)) (node (lf 97926681115943860034904130) (lf 112162668904506) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 942187) (lf 1062930883167813640) (lf 942187) (lf 942187)) (node (lf 3244331) (lf 7305793456577180106802) (lf 3244331) (lf 3244331))) (node (node (lf 2214830097) (lf 8855301932278463594524) (lf 2214830097) (lf 2214830097)) (node (lf 8043708269824413548682) (lf 9150566955237920948296) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 110016382146554406048989228) (lf 7305577262904345001996) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3473751) (lf 7969885255928744820796) (lf 3473751) (lf 3473751)))) (node (node (node (lf 11476885643) (lf 13087408144) (lf 9002984000946279481426) (lf 11476885643)) (node (lf 1089973376620331187) (lf 981894675969933356) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 64327672045637) (lf 1004400583371014164) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880279) (lf 1098959680723795988) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161240211) (lf 7084252365015470014480) (lf 14161240211) (lf 14161240211)) (node (lf 35738222026805) (lf 109963242962996) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332555817045) (lf 1099000918181838922) (lf 53332555817045) (lf 53332555817045)) (node (lf 17249018097) (lf 1098981670956531750) (lf 17249018097) (lf 17249018097))) (node (node (lf 85837127537679366701088780) (lf 8265105194513416765456) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 98530627489893313900199942) (lf 8855337980866691924032) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047258181) (lf 1062947375842476040) (lf 7047258181) (lf 7047258181)) (node (lf 3359031) (lf 909830483788398648) (lf 3359031) (lf 3359031))) (node (node (lf 352291) (lf 7896134290838605381660) (lf 352291) (lf 352291)) (node (lf 12249124504285601103884) (lf 9150548943038434689100) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7449960527) (lf 1098955282677284876) (lf 7449960527) (lf 7449960527)) (node (lf 3408225) (lf 9002983988851651575868) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204363) (lf 3260781) (lf 7969939303522319876164) (lf 1204363)) (node (lf 128654538793098) (lf 136349911810076) (lf 128654538793098) (lf 128654538793098)) (node (lf 12322920488879339945998) (lf 1008923970718318676) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194349) (lf 1098955282677432332) (lf 16175194349) (lf 16175194349))) (node (node (lf 112709673787525) (lf 1597484) (lf 112709673787525) (lf 112709673787525)) (node (lf 134702322573461) (lf 14362001452) (lf 134702322573461) (lf 134702322573461)) (node (lf 8191327264458147414166) (lf 11409285162) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153058410315284696) (lf 7748479269057321205780) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 810733704834072708) (lf 7084360451406527102992) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 532543) (lf 8265006136212335362102) (lf 532543) (lf 532543)) (node (lf 123160135155868) (lf 1099000919121363032) (lf 123160135155868) (lf 123160135155868)) (node (lf 3326217) (lf 882798990016839722) (lf 3326217) (lf 3326217))) (node (node (lf 8117288054694580748428) (lf 9150368772665060474908) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 57729259986953) (lf 119859653066816) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642341) (lf 945863679390810120) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227973) (lf 1062960569982206008) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1613957) (lf 3252619) (lf 118760544075846) (lf 1613957)) (node (lf 16040452267) (lf 900819985864507436) (lf 16040452267) (lf 16040452267)) (node (lf 63228026183699) (lf 9150666044325327929434) (lf 63228026183699) (lf 63228026183699)) (node (lf 16846315699) (lf 882782499758440460) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956875) (lf 12885426211) (lf 9731956875) (lf 9731956875)) (node (lf 66524279136309) (lf 900815588623450158) (lf 66524279136309) (lf 66524279136309)) (node (lf 12691792317210438565960) (lf 122609103093816) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1056863) (lf 129752305074196) (lf 1056863) (lf 1056863))) (node (node (lf 10738647188) (lf 102264245534736) (lf 10738647188) (lf 10738647188)) (node (lf 1153027620231151776) (lf 136351656640566) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 12987084341976450662432) (lf 990868890009567240) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3522845) (lf 9003001993354556440618) (lf 3522845) (lf 3522845))) (node (node (lf 1319055) (lf 7379535384781250838556) (lf 1319055) (lf 1319055)) (node (lf 99739700883462732043010058) (lf 9150512912042392404040) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906726091) (lf 1098993765584617480) (lf 15906726091) (lf 15906726091)) (node (lf 3408207) (lf 134148204068920) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1188989885118226438) (lf 1597475) (lf 134154512400466) (lf 1188989885118226438)) (node (lf 63225878437907) (lf 918839882200645676) (lf 63225878437907) (lf 63225878437907)) (node (lf 51132995625029) (lf 778248) (lf 51132995625029) (lf 51132995625029)) (node (lf 134706416615604) (lf 972854492306014220) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 87970662170764) (lf 1597524) (lf 87970662170764) (lf 87970662170764)) (node (lf 103916399648923) (lf 7379562419573154644020) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510733439179) (lf 13154902084) (lf 121510733439179) (lf 121510733439179)) (node (lf 2023647) (lf 11945787430) (lf 2023647) (lf 2023647))) (node (node (lf 12550627475) (lf 918813494458548240) (lf 12550627475) (lf 12550627475)) (node (lf 97926681115943859833552900) (lf 119859250413626) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990885) (lf 129749620146184) (lf 1990885) (lf 1990885)) (node (lf 3457325) (lf 9002893911361545863218) (lf 3457325) (lf 3457325))) (node (node (lf 6509830161) (lf 7600959364060951412764) (lf 6509830161) (lf 6509830161)) (node (lf 1679437) (lf 9150666034429723279432) (lf 1679437) (lf 1679437)) (node (lf 132507057873101) (lf 8707529812508821061644) (lf 132507057873101) (lf 132507057873101)) (node (lf 3211609) (lf 8707773033276978577468) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1155085) (lf 1008892084880957468) (lf 9003074072938827055186) (lf 1155085)) (node (lf 1482805) (lf 13422362668) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 14966489108) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577650871) (lf 7231925398996240449556) (lf 16577650871) (lf 16577650871))) (node (node (lf 46731190509587) (lf 9150287701274697891856) (lf 46731190509587) (lf 46731190509587)) (node (lf 33539064504349) (lf 8043708256622689763380) (lf 33539064504349) (lf 33539064504349)) (node (lf 51133398294557) (lf 14496292952) (lf 51133398294557) (lf 51133398294557)) (node (lf 17248952513) (lf 1062957271447273510) (lf 17248952513) (lf 17248952513))) (node (node (lf 85837127663781805736230924) (lf 119856431841296) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 113812943986823) (lf 8265060184905422045248) (lf 113812943986823) (lf 113812943986823)) (node (lf 16443613413) (lf 458760) (lf 16443613413) (lf 16443613413)) (node (lf 3309881) (lf 990895278289027128) (lf 3309881) (lf 3309881))) (node (node (lf 1876101) (lf 113260167282716) (lf 1876101) (lf 1876101)) (node (lf 130306960629963) (lf 9150666036628746534988) (lf 130306960629963) (lf 130306960629963)) (node (lf 16175194343) (lf 765688909446594572) (lf 16175194343) (lf 16175194343)) (node (lf 3514795) (lf 1062952873401057340) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p29865 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19a60ef86f10a4a17d419280b7059a1fd43fd8855105a1d043b188530e4e20ac8a2823b01ae036430c861b041216440228065005216cc2b982110eb21d5c3f9883f0e1e201c3a5800f0ab2081c091866903721b240a586a705e145162fa8325016e08e28a1c5250de214f28a0c5790bb544fe3b5872ea27b0d342998531072144de3809136a27711d4085476b909a1daa89ccaa70baa2ff289bc52d03e6153289ac0c501bd44c6898901b226715f483951318af215ec80e4149a02e15f48364145828a06f40a442b186460ac2897c02d06b6016602c912d8e321e72895c02d005238da884c31f221144a6016835aa24f40541f88e50888f111c601512590aa1d8a891c1c103a6037a890c5250a7a05dc88fc7f70e77214439d511d83da44060978146815f44043de40ab8156004c057511b80e20f6288bd0512036445c8065051a0a20f941f18e56a0a341441f88e48a23306cc06b511787d60f8c71b43678a66033c1b3511580e20f6a889cd9d1b6e0fc469c5111a222406c1f78e56a2230fb41f98e36a21f394c83583f1202d443629281e1221214f4885c7950ffb1ffc3fe510983c20ce2883c03501d20092882c12d220707b40a350ff8d56055416c50fd86521acc2fe86e6a1f714bc19486b50dcd069e32080f904f106960d281bb034d434e2ac90d30bb543de145847d01c2043287ac59300960de238cc84f0e3143c601a8195023d1a96023805c8d431a9436686a0a1df066c05650dd87e6176a86bc7a70f35434e40c884d1005432623d86508baf16cc11485d6a17b078c0a14f05814a06040c581d49dfb0b8c0ea4e8d86b6176c705c79f103b20fc40e47539c161d4a3d7c7af1c1721343cd4df38afa00cc23e835e8f9f15b42af87b7880e0db2388c5c10ade0084110470b80de02922eec52d0a9917661a7870a8aa317742a885d88e17172c03d83d88e0f15d438c871d0e161c4441b88150c9e15542d442039d1a0a8c74c40eb8d660bb2074c0eb01d20752003c055016e001c10187068e93127434042038056009c101858921ba102475f820120de3ea413f829b054e3db483987491e19080e016802b004e080c753901b0b063e24100827f054e0a6c80e8f590e923be23aac76b109a20d23a4c68b21911d1e85e8746840700b4869802d0056009c7568efd04051c1e7058df30b1200a40158027040237641538e591bda15d487b4007816e015405c80d3000e43d21b3c60d085500261a58366800f00ac00387cf0e0e1d241ef83fd1d6e002487f8e728e93009c054806f00e239cc75b85b10eaa39ea383c589004e43bc10083df07fa09fc14d82a70e0e15cc7878ee31e0a3b7c34580090c521edc326871110751c1e2b9859121e21d1c3a487070e16203c3d885a90012414c3458f9a8013002400190d68f9f00b401587cf1d4d439e096813e8eab15cc00480030b2243c43a387490e0e1c2c40787550f62169c87385d507811f3e01680270f9e0804153901d21f63be23e7c587005a407401687cf21f715cc2c890f10e8e1c1c40785a90d163e223a8c5330855080e1018201054e40da101c587206d001e0158ebd21f6162486e83df07fa009c100829b0012001c00180011e16413c7d382031ed51c5638a8750a1bb009c87747ad8fe61eb277ec20105363bf47c84203855a16c41e090fd04053bf6013820104fe001c00280011eb6437477e50fb805a406287ac0b700aa43ec87a50d9a1b21d4a880c855104d43ee2c480290056009c6f9820121f639641538dd8a1ff43c487ec749109e1ec287dc0290ae643dc6f650f9909a1eba87bc59121e21d1c383880f0b521a2c70a50f580aa382e01680291c1637ca879c34b06d91e9e38387a6a1e3001c0008591040943be1a5858906d943b63d390bd909a203a705d0bd1bd137ce7058df2a1a30d2c86850eb909a1d4a874c01f023d439e00380030b66083a872c12f03a91f3e0168ef88f031c543c0477b8ef60b1a386c70d0f9d438e202836ca1c316a4408c70b1021437e2d485550c9537ce0148df28f531c2c3d450d78b620f0285ec001000e164410287470e0e203c01680290056009c6ea8e1121be080413f90d7054e42f486450df8ae2161c2d490bd8d16390a1b5c34b06d5382e014802d0056009c00380050002382c85e827f1bba0a9c70d8e6b21bb0ab4314820304c21d24427876ca1b7176c3d790d9909a206286bcdd50536381286ac84f0e91434e2c48583206943462c2836c9c1742f4705829b1bb9433e076811ea19b1c443db50cb8e92213c3aa50c9800e000415682c7218a080a863c84d0e8d43163a3884d0ef51dbe3b790c3907e1d5a860c5910b5142fe077811ea17b08042c48e3ea177036c85cc7fb216f20b439345eb826604dc01245e78bd615742f350b5826a04c401250b3825604a401246618a5e0f1c2154337863e0cda32dc6610abe196a858c2fd168d42be31b8278a15b06f40e281a2a157078c854c12d028d429e36886cf069a0d3c21750a5a14a3e7c1f88f86a14b0fac1f28f929f8b0fc47e250a3a14642947a382891f55429614782811edd428e7a78f79050a3fa2850c1bf038e068a84fc47708be3ec284ed09d1c5e0fbc7fd509d87e20fb47154dab872e0e941d08daaa1371b4c365815b05dd425601c9094a13300d408f509788b211ac761509587fa0db2849c1e10669) (ReplayFast.packedGroup 6 0x1ffe1a1914a8fe70d0c89447e9806643da19cc31f067108e61928238842307dc108421383ee084a107c1f7041d0f161a383c48a7b149429e4375868a0dd21bcc34506f1081e0fa8206840b07d410243c1868e0f0211bc325046d098e0fc82628f330c7c8494335863e0cd2199c31f06650d6e1a1835a86af0d0c1ab435f86860d7a1bbc34506ed11061a48440888b0d2422244438692110a26ec52709b9107e295841e81cf1e6407347978f321e5a3c4c7990f111de63cc87788ed31e643b4472b8f321caa0dcc7ff03711cf63ff873c8f8b1ffc3e2478b8ffe1fa2394c7ff0e51003e3c5800e8e471e2c391471f8f161c7a3b9c78b0ee51c3e3f9870e8fe31fcc3f84825905a20aa3e1c82d0f851d7e416875e8c5f211c3174775908e1dd23eac8470fa91f9642887e48fa321443e847bb90a21eea3c2c8510f091d76428875c900b2154402471390aa1c4a3f1c8550fc51ef642a87bc8f0721543c1477790aa1dda336c8250cd9203641288388fdf20943f747e1904a1f823bec8250ef91fb641f87ec8f6720fc3d94721907e1c823efc84f0fbd1d1642687448e0b213438247c9909a1f22364c85b0d91202e42b86c890132164364480590a61b22336c8410cd918be419862e8ab320242ac4803900a15623a2c8030ab11d0e40685588e83202c2ac41b98e8a06e2396c74303711c4e3a081b881cf1cb4073400f8e26003a387c70f001d1c26384800e8e0b1c1400751b3807a43ca16bc32105ad0b6619082d885b70c8416d44db8a4e136a243c529090d122e294848a891314a4244448d8a52123220ec52b083910862958420877f0d1c1df43c3868e0f0a1dec347077914ee292853a8a6f149429b45398a4a14e284bc473212d438e1a590e29ceb078473a454d8a5a15328bec52d22f91ede1a587b6a2f30d2c8bc517586a245d28d8c1df2285442637a9108a29b16e48a65115869e44526f9c3431be543fe19090fea2370d3c88d50f5868a43d23e7c0390f9d03ae19480ea84870cb4121442f8a6610ba84ac34f21290da61a5836889d714bc275436586960d921eec34f07b90f5e1a783d687ab0d3c1ea44298a6610a2213c533084d10b6299842c856f0cac15b42bb86560aea226c35108990bce19482f285db0ca417642eb86520baa22ac35108a9113e1a8844e871f0d341c744a58a621292251c5310945128629884a0856b0cac15a4391869a0e421c6c34d07190e261a6838887170d341c543d9869e0f621edc34f07b5114e1a88452893f14c424f433f864e0cfa2a4c52d0a9145ce300866089e714bc27944ef8a5e13ba276c52f09d913c629784f08a8f14b42a345458a5a15122a5c52d0a953c062638f009dcf0d448b94ed59bca3b9c1148ed4a35f060c0ea51ad80660d7232cc5650cb11f663ff87d8a357056c0ce4f118f4620ea73bc0e11e2139c67388e76a3533bd476b82291bcd469e11e91a580e6087a8d1c7351075438e2c090e29df7032c063802486bb0d0c1ae42b9865619d409682b89ceb149437a853a88a30d442284e719ce239d423e8efa9ce311a42328e70a3430c1c8cfc50523113c060978f00a33b076417d814f02f1466e2349020a33311f423490228ec71bb4294919508661f8c3f2885510a21fd43e987630356122a8cbc6ed096e14146a9873f83b620040bc87990e7d46260f09188a32b0554355843309b544660f5813e82ef022c88c8176a327085c176453f8a4a14fa8c8c5310a5a134a8c7c5ff0bfa15ba8c6c32b025a0ad28c5c7f9108b211c4224d538a4a076c282853a9a9335246a9817102e634a26a9cd5302da34fa6a4cd491a6605bc6c9516f9d9e40cc233907a9e230d0c019810b1b460d72228c64108a1271e8b789d9138e0be44cc4f018a6219ec1c084a29cef39dc78884671e013fbe7518fef08ce3f4a228c0f908a1374e7138dd308ce38828c4c5250dea14ec885833689b3054421984d8a30f0d3c2e5856ea2df45bc53682fb14b1461601a870a8f6f00e43db42ef86520bba8c1c1bb2303071409f517f88a6113409984c7094545f626681ef0a911d6e3c5875a86db0fe41b6517b8386074409f5179807e0db28bbd17103c607140d0517581de114a8b9c52f0a621132130c1f904c145c60f1813ea2df0c041838b4aa2db2a742198aa0a2d70d440778450a2d30d4422851678b1e011c2d4916580ba205640a871d8fe61c728b1c1eb028d08ee05b823a85e30ca4178516182b6068a8afc5cb00f608828aec587053a08028adc5770b51412630586070add0d661a18358a05307dc03282108a9b1bf42a6500b92aa27740458a709ccb3994814839f20151d4e11487529ccb0e941cc90489c97260c0458a169c6b38d47258e3d07c63992725ce351c960f847204e4d874a15dc1ae4e4b87ce38d67268e4b07da38d28acc6d50d961a8a8abc3290c6618dc179503187d20f9481851558062452a8a9c1bb22a307140a0514f865218cc31b82eca29b07dc0348210a29715ec1af475387e215ec2d9834303ee019401882110ea60d7a3d1c7f30f4545260dd81c5028d451e2c386588e6b1fcc39a4dc7806e08026ddc57f0cb1368e3d287378f161cda403cdbb1b8e11946d147d78ac6159435b4763896e14ea215c52d018a10aa3acc3270e0207cc19f47578a521ef43e18855105a1c943eb80d703561232393c7010a95)) (q (ReplayFast.packedGroup 6 0xfb43ff53178aba4c562b48656a567038401992b28e2b1c543d253138aaa0982988c7a50e6e042a987c27504ee00542af8200a61b20d4326530b8582292a984c015003e02a2983c01901514c1600f80aca60711a4980c6270ca14ba6246836f0859344e2af92e899f333e42328d12a5ff011402e52fd808a4bee1d2805ca5f31bac90f52f788ca193a97ac68b0c9d211e2d98846a5e720542d352f18d1e16a295cc6e50da64ae2977c63522d10166016805906b94b7601692dc9a4f161c15382009a47349c23b8d22a5db158c2f452eb8e3a1a922f1c55b0ac6178a974c5690bd14b9e2bf8656a5cb137c2264e778da61b8434e4c6588fa39da627cc650d16313a971c68b16294b86341865aa5bf0d6c96ec7a50e3e017296cc5b90781213e070828b25b2468c42752d98aea0a2c31492d8a47748ec0bc43758b1e0dd296dc2fb16b54b6634484750c9d1ede2c287b6a5af102487952d58c6a195a969c0f90c8209f2968c5bf0bc54b3e0e781c1027d4b36194832d257d4b2e194832d24314ace13092b30ee14b2608591a30c9d4b1e2c18dc6a58b019404a52c3832e4262960c6350cbd4afe037821aa57b1604202836486f30e7c2c7804706f14aee1cb858f22b54ae631192b7865a0c9c12b52b5891e45aa959c73502154ac6314864ea55f42e494e52ad8de647260ee91c888931124252522d8c7e48b28ebc6fd23ad4aae03a806b08210d66022802d00ba44b41ac52a982ce1ad427752a7817e0304012472783e61c9a952c4f907724132951c1f10bb94a8637a929ca53f077c91c529d83be14fa883c06f220d4a6e27f8c2ca533076c0a884fb223f447c29d5139a2723112848d2991f7a1a3484852998d121a3c7e05297954613ec4cd52958272129282ac6650d21403e71a8833201e0fc482a529381ee03cc0ea52918baa2ab2947c50709f2284a946c5070a06281a945c15b061e0672944c32902b60752943c5150a954a160ad82f0a50713341b5528183ca028406080dea4af087c3029256a4ff1834067842ca3ab03248ea5263824e498a93ec29b244949ee03792798b82087a8e1c1e1238549de35581550f060b6a93ac2bd126d1e163558784904f20144135273a172035a396c72d01ad49c60228206a4df157c6e3526d8b9208823e1c7c30ff549ae0768274958f02e405b8ac6a4d30d441a784ec8f0b082c8a2878505b5499e1059144a4cb056c0d052638cd60ac21e6c3cd02ca13c2930c3c724c1484690887c0a4c31b2c36784f1038e1d423c2c7850ec9497e01a80a4a4bb04bc8494803838e13c216cc8111005054e0a982d8a4b720443ce521b83d2486a92cc30702f5495e2e58750a4ab165c1c752538dfa45fa928c37f0851493e2669136a49b04b40a151ef843e086c2e591eea497094c2f352498b060802923c1e3034149163ea87f8a487100c2f347cf9d7e41cc23e84692036417401c87cf0012130422652418dae188a91fc7e50fed48f60f48519243505ee19b817b24771cf43ca52398172035a91bc12f094918ee31d8680a46b055c0ac8024a46718d48b5472da16e1cb23dfc7e50f7d209e4138618a44f17d405b87f50ff6449485b8825228a489c06b52318e46208a917c6770dcd107e1dc85fb083d48b631d86e6a45717ec11c522983ce4582913c2290c31489601d8200a4471e543fe853ea4431acc178521f816e17d486e521d816e035a90dc6fd0a9548662e0821ca42f0d5480652158b0a0daa872c53121c947ae08b91eaa427082c16d52118faa1232907c4c3220148360f091bca2cf459c30c520b83de152a40dc811103548260459202a40f00e40045205a17214fa901c0b70416035c8a291250e4948060e6813ea3ff1aac1dc84dca3fb42d415d51fb817a10828fcc6b509e547060ed808b236247043fd81b3216e035a8fbc66b024e12328ddc5f3237547d62af8278a3e702dc8e4c3372392035a139c6af02be09cc17951f1834e0bca8f7c16709e147b60aa86ab05b547ae088802484df09bc15a51e9837e07340a051e7825a0aea8f2c6030c45478e2c08364a3c307a428c854aa3bf057427851dd8be6107a8edc469202547660e380dea3af07c42a551c183b647028eac3cb00f9474e1e38366a3a30f1c8e7c1670d6a13c230ec37b0851185e30e86bd0c2d47360ec91cb8de60cda8e4c7290f29471e0f086f5066e1e3c3ae822d045e0fcc8de51c58ebe1e4a8e1c6f5066d47068d8911fa23e05ea8dfc7fd0ecd46f637a8337221614f28ddc0b9083d46e6412861aa36f01c405651b58be646561b88420a3271e5c418517f83de13342ee5167a27614fa8aac3710c3602bc210514b8a7a44ee3fe882ea25f1ef4392472b8e56186a894c70d0f4144860e68146a22342e406c510f8f461d02886c41708220f1c28f50f780e601ec3a850bb83be023c85d853ca1bf1c3c3a050dd81ae1864395c72b106143263008622a1270dec251503181720362782c78910013a36008801b023d19a6194866882ef075c0bb4e4d806a3c1242dc35122fd21661a18e8c90af15d486f47638cca1d8a42ac39f22cd214e0ed912090a30d0c89744d98a4e1362427c02b227521362bc90c8908f15e486e431f863e4432420d111221d20fe293919490730cb48c9483387d640c2416c3f122a920ae0168e4c86db0d3c1b6423b864a08ea393c52d0e4d) (ReplayFast.packedGroup 6 0x1a9402e8587054e197464d804122791c161f880310ae633cc114806507e200c4382464b8ae6192c9bd8cac8ea7496c8ad464ba6da32941a18465105a1e84406864a8e87068c6858573272a21643a18ca919320d0c9b68ca508be20b43d0879d101a20443a986270c951d4e9ca8d0b18aa456c95d83932706326a3a1c1a31a164db43a18d191a16068c9b6874318aa15cc5508c270c4a4dec68e845f0c5a1d4c65c82cd01da0a6c13d4c559a1616449bd8c94984f0fc41a185b3045207dc8694aa1a6f634923a1c5b303ee15cc55083430e864ec468d84650c4e443c4164aa18b6608a40fb857319ca4ee45508ce890b3068c6858573272a4db49bd8859193233949dc8ce919d607dc11485b315430d241f9862721a521669ca8a9d10b232b43458c96953b0e4c1cb83a52706316242cc5b304520fc4018857310b11d0e1a18477108e382c41641a3a6f64db49ca807f1a161b6429681c3039614bc9c7938907be319c13f82a105360bc40d18743194207dc11485b3153a334468d8cb5059e2d7a54ec5730692189c8a0881f21a620349d884610ca11d0e6568d1d19b632e431680e50e851c3e2c8870e912f1924618482180522152382c52d0a5e32222aac3a50fe510f663f843d26f6316c6138c7f0aaa3154687806726da208421e8c5707e2347c68585730a5a14bc6448704887b31fc2aa8c55104200ec68f8d0f26da342c630834700ce16c466e8ce51a4e10f23a1c2cf269d10f668593b90ae61b4429886df0a5e33ac3138cbd0d3a1a2c54e8aa1112e10f43a1800f008a321a66ecd0b18aa309c2aa8d0f07d6019c68f85730a5a14bc1d287f319131e943918cfd012931862b98cdd07e20e943f987a50e3e4bfc64448219a3e343c6858c6119e200ec2c490f307be15cc2d885db10421c7401d858906d60e4c97f8c8e9a3f00a46304cbf8aee33ca62ac55518aa343a64ec52d0a5e147a648c045277531561158c7f18aa333c642c2a118cf16249124c5598fe309c2aa822b00fe14b42978ccf08224e5a387c81b0b4d155663f8c27273e327467a8d0b273e347c9b686d903961b7c387803b26c6160c9b28d2724fa09fc382864305de1e6c3d0879d218e20344088555199232e464a8c6718a30ab499a45559a164e7c68f936d0aaa33143458465197e321462883e50e230e941ac45559a161c4462a83a522b615542c8864f08ca324262acc55044a3132388cd0b0dc614c436f85330b821c44110858b0b3200642d48393071533de2c885a68ee314b429793668e1f4e7c9b68cdd068e019c672858324fa32c467b8c8718ae07e40728771008a1c3a64ecc2718fe4e7c6858cf5193a347e2bb85751a334dec6754cf5806200a462b4c9d984e31fc9d9939f26da33d43cd876b19ee32741f28cf0993b309c63f8cf50f4a1c8c9d986d90a5a072c297936305de327467ec16b0a3d331668e868b1989327604a92c500c6019c64e85c1044133de6728cb101ca18b49b2827f197a09841568c8699eb14b42978cf507be146a67ad39f1a16338c679c35b074a3182382ccf50e0a33cc2328cf68e0b342c36886df0d3a1c1267ad39b19e11c161f28cf506b61c141c9919099eb0f941d0835a99cf078437a8339221639d2382cce719ea347c68c8465273510fe382843f0e89309e63f936d19fa4ebc6828c2708c2345a613d3af1a0a33c426a8c27275e342c68b868b19854eee1d292dca40b02e40ef920501b14ee62c88c86a76f0dbc1d750e1a1c220da613c6d10dbe1a742978c26a76b03b413d53b38b0649f29d8c59119254ebe9bd8c7ea75b17042f253aba27618629d4c4d10cb54e9e2c382a304014e9631b80ed053e09ea9d1c3ff26bd4b5e01c858125ad44f62b2913c8787462c34a400387c616c43e6870d0f661e841e180030ffd4e862d883e709aa0ef2976c55b25d94e7e202939d8b0246ca9cdc3e506bd4e662b28278908f08a44235397833214729cac52f0a664e4e03d85cb07b94e4631b827aa71f0fe49c4538d805e038c1a48467020e20b29c5c01901494e26297853307ae0f54009855d21e54e1e2c38dc6a70b0b7418a53838a6214bc29983890716158c00c83dca7030fbc1af51a3a34619429bfc6370cbd48ae05e922aa6fb0fa40b789eca6f700ec6935379823248929bbc1db26e214f29bac4bf0fbf1f7c3ce53738de246c49b8d13b0c3546e68dc8792a6df2034409536d8a6214bc9b4536b8c6a3b9a9b4c0ef089d4d9e0cc851ea6cb160c91253638b064d861509224a6bf14bc299935d8b7e0f529adc3a518954d6635a816705e14d5e37b86a2a27f0384314828b021644fc1315355a4b6169a9a9d29322d147660dd91d8a6a3012c102534f84c61dbc99b534d8ad208829a5c6dd0c454d2616e8220a68f13545f553458b8217a29a1c5cb07b54d0628d815d0a454cfe28d8523267b0574279533b8b220114102533985ba09ea997c0670b624cba99bc5b3045240a299ac59124e14cce2c7839f0b514cc686a8708a65f0fac1e0532d825e127a995c3f106b54a5633f9294a1b7019c2d883eb21b60f02982c035260a047a994c4df22e94c9e3779325866a4c74348417b83b205ea991c57f0cbd4c860708104801b0034131531f8b7e17a298ec79710952d7e5af8b6309f6272298dc2630ee61d0a39bc6ef0d22212c3cb8338820f1e9439b8106a633))) (q (q (ReplayFast.packedGroup 6 0x4ebe14b82f2a74b04648bb53a3830202b269ec3a51a794e6e4d1864913a14e5e14b831ca3e31a2c84151efa55247bc8f853958b8a08729c7c5d515f53c160ed814f24b63c1416b538b806e1c2a68cc30f04da34629c4c7c50f294e0e07692c2a703044c09f53738aca15a4307536d8a5632e4355880a99b70bb466d82eea6d716ec2f253678b8a192a405c7e5101531a63048c689fbf09b41774cf59fbe33d47e8535f802e0084056535b8b4634729aac6cf0dba194c34e4893912615ba68ec2c11a391a5e13482b68d271a5c35d8692a6a705740cf484381a207523bbc1db11ed0f0e3338d1d04b60f0c42181ab0eee0ac29a8c503150d4d3e8b484f2a68f2f8c5e6864915ed1efe600864915f5107e65c87bf083d02f605e8421824e0dc43358420a6731bb429f5303811a263297ac4c10a994b7679c83a51e5d4aee093848aa5371b3c36e869c8e7f1cfc29e52879caa1a2c72c52119a723954639c3a51c6d1eb63d691f488434844210471998e6407202dc05b0e131c64384526189e213ac0b09168a4b71bc429f52598de214da732c1b5084136867328da0a3ff47fc6db50a5818a01b40388533221e10a2709d0a51c3a38441f18e12a41f059c0af8452827304e415d4f3588ca3cd28ffd01b073241128fac59326a10e767c48d7f07323e5a16fcf2f1e660e646b341a9873a410a0bfc0f505bd05f60be81a902fd47ce279851e923f24bc15f891ea37b0a6499c51919f7a36141d28f92a1eb01b487a518b833610328bcc6ed078544f62ea8bbaa25b059c1794dc1a25a01823a3c7470b4d36ae19a931d0d2936866e08dab1b41446e0b3815d0635443e0278497071d0b7e16f827a9c4700449c54a499c46292415e8a6ca1eb061c05247ad8e9e1eb487a50898d9e1b7432a869c9dcf0b8c1104e23857e0b0c51e4d2783c212ec6934e0b81da09e26ddc19b0155366e73a910b0f31349e37a92230f31349634590889a3f007c05243c389760f0c29f4d1d8cce1a5268dd18b0a7d34660ad82ee9a2f100488d4d0f908a20a2685c7a30aa9341653782f714b533f671183e31c4133d61f28e2e99e701bc0544cf18c922ab2675c0f104f133a6178928502c602b2672c02d074a011499d86df00b5338e9aa835a99bb038459b4cdb80ee087a668d36b26a5216e773885a999f15d497a4cc985264c0a663c1dd23e51d8e2588762993711c464d4c5b83be316a662c0312735330e0189380997f13ec94d4cbd83da04fa20fc0bd083d32e60aa91fe996f077490e4cb583be46f226cc4ff09b1083e114820e996304d415d4cad860e4732224c677089132a60f49286994b07bc90748398d6620e2416c343105920ae1a1882a8f331bd43cc41a381fa068a650c58f0b223c0a64ec315063a056c17945558aee1552107c0650b66083a64dc57d07460d7264cc4df07b5325e01d81990542047a64ac0e9023d324e1e580c908510ac633382b0991314f43e18420990f05742774c8383d2151a640c04f071531fe0e281bd033d31ee2e183dc98f3145c2294c778b2a0e3263ac04d03a9107605c841c83cb079406081d498e311dc23e8eca98db31d46368c71073e4062636cc6d1b3931d663a8c6d1b3531d6638900698e7411c1cb907098e30e941cc904298db36d41cb8da88a6714cc06281d4984f12c46134c6b8fda1f32634c6050add319e28983c724c2152c0dd81bf09e2318636b875098b702dc93991b098b3076c37a9258863f1bd418f4c57817217cc2104c5580f213941ed4c4d80de0882625c1e7067d31062f99372984f1bb482a4b5f8b1245e259bc62904c12a862bf93ac953b15fc6dd85690bc9216601586a483a3162401f81d08ee30e4c1b54743803609e2398c7190e611b7e86387168da301142d487470409192e037821e887b117c1f0934685b300e41b541c385b2169a0d1c1a30386065c64e41a3834631c20e8c3a906d5070e325803b087a068c68586d10dbe349c34e81c31a4a331c3458cc703a21b7c15d8c93167e0ab465b872381da0a6c0e5d1f524f9070e36f803b1a1607440e182a1244a15c42af85890576072c6398c6d18d6312c1f6935b0e0b011436cd2dd0fe5072e36c81cb032a0c7418d824f24be1c2c00f852f84f20bca0e1c6d10dbe00ec693869d1a1614b40e1936d198614bc6628c4709ee30ca297cd0b1a2e1a2c2308c328387070c368833f0076349c2978c41173e4db4662870519921184614470583a21b7c29782c105762cda325cc810c96320c3688d0b0dbe1c1439184f718f21a743458c328e47320c68586d10dbe14bc63c869d0d163102382cc831a161b4429686df18f21a743458c468c97068c634803719021b6429681c3039614bc9c3915d054631dc17781a118f62d7c1678c7500de086c123870a887b068c63f864b054e10f2325d3631a161b6436881c303961b7c63892c70536333c68b8cc305de0cfc34e868b16d22ab417c8baa887b4b1c63841a3887a4e540d1935f07f631fc67a8ca10a5e14cc2df83dd00c64d7c1fd83df2746342c6828ce326c632fc66787a50e4608940b98094834731fc6858d0f087a068c3a1936d272a192c3b888590e0a329242cd3950c4e4dec3828cac8ee34db436c81cb19ca189c3168ceb19621dc417893a48c97338c2b9939500620fc4382864b0d062a741ad8c4d192e1e94345871f195a) (ReplayFast.packedGroup 6 0x3ae2443c887121a3aa423d82a320492436230846305463ac2443ceab204211a4442c2a322dd2186296923d0146026c050944b099e095c726851910c2221443088871d5211ec32d9024910f1184231865b1d612216755902108d22212430c51910c2221c2328884910f218428c8ec308fa221632d916e90c311dc23c845f0cb63b1a349c52d247a028c04d80a12896133c26682571c9a0cb426184a700fe14640f4890d10c206840ad815d02ae113c9d28899110a1a4c48a8a6b15362a5452b8a3903ba1bbc332864905860bdc992469381421bac3498a3114ba293c4858a7514e6192416182f703ba415498e8332910b2a5c58a8a6d22da296417b8e9f1fd611e47e446938142168c4428a91122228dc53286490586077434948858b4602843328885110d226604d80a30a3207a41b5855d0a9608843678242910b168c28c88851d5a40bc2319022910f28d4531890f14aa0b0c0ee8daa910b168c28c8c710cb63b4a430c4a705ea061c0ea8129025a04ac4458a7b2166221c4308899110a07742d193e294f72254859490d8162071c06781a105ea243448a8a6b15161af453d490da88e242448589171222243437985a30be64552a23d2ad14da299452e8a610cca511a726c32d022204ec7268efb0ac24de2a28c0b9288d513e3e28e64a62b15fc98a85e4a32b0d3c1a5856b0ac2179420646bd817207748e480d70d7a1bbc3928c3b0f7a4652858c63508992b6e17a8303274a2c1a52ad0b115b628d417b8a5495b70c0c17c8adaa163298c8588ae2a88f0dc4a23544d9da640daa25c5191905512653f8af706062deaa23c7572369464e2f99192919b21a445c92ad1199222e4458024a88b156c2b185e4a8870d448595441a78e0e24640838b0ac601349448221048550fe1c4838f009a1d42a1ec03d00110f562e383d4a87716f42f254398622312aa08c6eb282150de0f784cf021f1be42ee4109821e001408453f186920f043dc90cd001e10ec3a053778de24dda9e9cf8907423e9a664c57919911d8e27b8762a6371bb49f851fb853a451a68cc6eb27a5326e2fd91fa8d2f00b464d467f8cf21a5a224c6af1a3104e633f8138826704cc224443f869210fa5e7c1f926352f0e5e18bcf17b612a45e854359f5238541f88f88a8671bb429d543187de38525e7cbc3096e2f3a5e1cbc7179612c45e151b7880246da528c5c307a9263e52f8a51131d0e561ca9007073640621cac3950742410aa17d15f081d50b6285879f8fda1e7a724c3e11c91140628085071849389e71384651c6138e62348e38a0fb2df418389ea9da741f42338ed2a85701c420180aca7571bc49d59258a2971bc48a58618a7fb29e49068a5ca7a34ff45d253cfa7a24f3a8c9d193239550a669883a51c21502669b83971a81464e8c99408a5b301a496c5427932e29aa4c9ca6313260bec52a542588ee117c6df5423a1664462749ce8f1d3211947494d739ae611f42338fb09ae73e542348f8a9ab3189c3148d729aa3508c6a58d5108ca3562a11d42308fa119c6df54239b4e11a46cf46518c5219425e7c4ad179d48de91b84d2a8330beca0c54219f1235fc1d28fa6a5bb4b746b3541f9b1a3f941d28fc6a83b42cc0a34dc18fe600b46e0541b871e013c0a3491f8c82247a8e6c047008a3c0a4c6c98d139629741808b40a3731bcc8dc91cc97d7131c88049bf89f62faa4c6c98d060e0bec527498d931a0be44df5419829e05eaa0bc4d3229150560fd8024a82704fc0a2812f09a53cee72b8fe7044a3cea528c2fb060e2942349c6ef0d260ce2840c30116852716949844e932f42044cb82f91389504692d85a326e1503e2d1861aa81b3b0c2328eaaa8171bcc19c54098de61862a03d259227744ec30b5223a446442211bc20b046d391e1cc8e46a2cf0ab416b4d0f8de2459a30acd0f0c2950160f094038dea14fc88591c2a3e3464c8e55081860e0bec52b4fb39f6647c48405401837a073406f4b5596aa082c56253ff869a0d2c1d653fd96c60bec50c53fb943e0bec5b4501187ca3e6a807d33d0a35346e37684b11a36309a71ac1c5039a01f485948339c6a403c41983f307de4042349d31d0d25012e0258206a7f313ec4bf53f785fe276a9fac51523bd4fce7ba8f8307c63dda9f8c6ef17494fbe280850918514fb698e9054a7d73e9c3448faaa0c73e8c833868b20c54fa657482bf164949d60f0853ea4bb131c92e491f81f2114a48ec91d123e254248ed27505860b0448e5275a4ea2c529f3c11922e14f9628f840ca7c7199c1608daaa7c319244ba53df870e01429eec1e90bb94f6e1bf8050a7b31bbc19a53d78b2a0e429eac0c508514f4e37686ef174136ae3778daaa07f03040284db19b6240fc1cf9062a7a34f441d083a71b114f467e783a31b294f3e7f98fcb074a36429e6c4fb0a0a2f129e5cdb1202a0e9483153c9803e09ea9e3c5950711183e2ad860ea78b006400890b500a14ec617b830513912cae1618b2a971b2e349d884b3095a2dba5b8c4bb09622dc2307c55d0c1d4f0e2bd885096472de45cc8b8908422c8a9e0c5c307b1451e31b9146a77f01b403581d49dfb00e405246e38dca1b8c9ca91a51df94ef6026838c9ccb19941b88e6509194eee2e2821ea7730ebc1da84c707214ece03b81d4a7632de42558b94971b2e645b884b917194e0685993810049)) (q (ReplayFast.packedGroup 6 0x11946628f1126013a0e7b88e8b08ca3a0a7b8c47d08ce3dc23f2c58125a11aee45d910b28151ae635d86b90866122c26d87d38fca1f4aa28c32d0c161b9a936c2a50285447e0ed911e8a8f0c443ac45458b0a151c2a281bb0df24b5427786cb0a8905960b2926ca89f04bc85e544783c6067a3cfc79f0a19510e14e82eea883161432b540f87524c0a9f6c427248a1d429a1c16722da11449a153e382ce4d0e35a82eea64b07b419f531d80720df41b553038b0a0d92477c6cf0d9a23ba936c161004931860e281cd18c213ca922c1c7084a13ca2a6c1ef0a9948e61be8609085917760f785dc894b109c21486dd039a1292911c1c709e547e636a86cb0d39200e21384290dae200a8b6c16723f1455635686b10add454e3008750818b03142165129807a0daa612c4c3184943de14b8200a12700dc05250558fde1432811c5bd0b7e13aa7f6c7a906e93f2601883bf0f5e0d6a2dcc61f0dcd01a6295852700d216e41e24fb58a56149c2948525186a0dec6084c1b877a306c2854fad8dee188a5eac5270a4a145c28c8bd48aa308ac2a84f8d88063b4e03880a8877f14ac29383be8a17149c292850a9d87149c2948627088131ae29385290c4e11847618c6b08813b0e293852508c2142a74fc01b22d11ffe293852908ca189c3ff912908813996294852508ba12fc63887c90fb9393603580710ea10ef629585270b620ef21bac52b0a520dd26d5c7e1097d0efe03383be9b1f05bc2864c718a4e14a40718442987f0efc60dd0f90fd5306620480aa86ef011c1bb4c07807a16041fd90f297af065c8db4bd18c5a09825cec03f0b1208025ccc5f30a0a4dda5c9d25b248a12325c4c60121ee49e25a5c32b0cea1b9a591c07b26852b6e0f78546953719cc34e4a8b8dfa18042a581bf085929ee047930294b30b949364a57a45a09da51cc8df11e619244574a378c7a18e43734a358c6618c4373433983ba1bbc9f6833892fb161c32f4979822a047477d497188da11d40be496b83c2488a4a8c6710cde15ba49bc5c11899245637d9438922317cc30c490d9f5a3ed42328f8c91df0dec84981cd0859233633a91e6917b095c433c0cf0c1a219a45dc6f1253922e61bd927e88971b1430d40618ce6128a02fc44b09e50006030800100bd22d61519386916315f43f48629234522661879284912f1be42658544910f158c2b4845300360e32442c5bf07b921b61c493c710d7165c3734869a2a6067a430c413081e16041b548298b120daa210c4b30841152637c84cf0a91198e08b8111065a3bec0ea815923d5055e33182450a3207a42a586cf2896198c0ab923d232a21844144867910a0d9a430c4cd09860cb40f4852d022204ec08b8efb251207540ac802500a2090ca20915f06cd20a60d2819f18fe056c9f383148f8f01341c5466382ae146491e81e90f8e198c94091d901be067c05f91ea8f8f146491e872704ad1f060ee83368d7b2dec17b8b528d271baca074663869e0d2c2b585610bca10520abc5190e4e055a210c5f30dd6168c30d8829105e1f54a27415782ae14b491e80a301360284a2582571c9a07a4859813e82af055c35e81e9247a028c04d944b099a14b405082571c9a1a4c26184a700fe14641a783670842198c43588c503ba168c3e093e321ce22c23e0c2f505f206840ad88b48cc7198c43480b9119a0bd48bb46638be61bac2d1861b105220bc3ea87290f8a399443681dd2471108645c88bd10ce22ec332945082af512c26784cd02ae233c0d5c34b069a31b20abc09b014642cc0d586bd0d2614b491e80a301360284a2584cf099a095c72684c300fe14644ad8b7903ba221c8e587950f16055c05892ac82af2f445e5832d03d214b40ea9289030e05740ab8b5117ae113c44c883f08663f2423c8e9e83571af40f4923d2896133c266852d0142095c349832d0986129c03f8519035625445ca8b9908420754944818702ba055c5a593a5173a113c44c8b1508660bf446d4421973202c40678b890be651445918663057506ae35e81e9247a512c26784cd0a5a028412b8693065a130c25385190de6221c4308979112e061c0ea80b1019e25ac2f98371236a10843e087c7126e1f543cb82bb066e198c0d5848c912f512c26184cf014225e44b981e90146026c266852d1c9a14640d081c702b605740ab897d089e225a46dcfc91fda0e946c7488785ea0c0c9d28b1490c30cb403f81e90a5a4ab405881d52512061c44c941e8d7b07a491e80a30136512c26784cd0a5a028412b8e4d0d26130c03f8519110e21845ef8c3b174e261c47790b30d7a071c0c3815b02ba055c5b28c3f089e0be444bc4331fda363c1d288991f911af619681a103aa0bd406786bd1831218644388610d2648f405082572896133426184cf00fe14641fe836717522f844c4889705ea0c0c9d28b12912f1af460d48878d2648f405082572896133426184cf0136028c03f851903d214b446d8bc912e22e4c8598adb0d7a301c067860d06ce4a24442d15f04852186296923d0146026c050944b099e133412b84c303d2218444288872882196c5f08719112e2c4a443c32d0a5a319c06789c4910b510c9f348618a5a48f4051809b0142512c12b8e4d23062184296923d0146026c050944b04ae393428c81e90342221c486891108ca2212488cec308fa2212486c47908be) (ReplayFast.packedGroup 6 0x23cc7d888df24d2053c0b582cd0046008429688e110161bac37788f1298e230ca5a91d703e6144c0b488e929aa0c9c1d5801d00421ae4090825491c30d3c1a886a70d5623a428984ea901723cc1908fb111be49a4472834d069e0d448a688d520ea52d463388a911e2129447088e90bea202c473514d91e63ec446f926911ca053c8a688f123ae144c47491b51152531c12682fb10ee435444f51b58a560c842fd88090f16535a8a6c52b11e60c847d888df24d223942f988090f1646d443b914d0a2623a4a6bc83f29ab532447351b58a5623cc47283210be620243e280b92992239c8da94bda97a2342934c34f06a213d427f850511d223b493484eb03761b2c2a554c383de439a1b8c04700b50d56a6488e706960d34a5a925311aa23441aa8371200d3ec6469816b1f611c26384805c9017202c41f52f79c6e4bdc727536d8be64db2a5fc433257543b68769332a92f0eac29b53ff82324ffaa2cc34b06a2404c23e905ea3af475ca5f53ff86a23ae29afc37120794bde2328e5891cb0d341a8866511c94ab612888f1065e531c45483ab0eb2093c476889f10ee49960ef9458a4774a143658c4aa223077c888519591aa41d44545151861e4992470c5290a4e23828a6d1d723293ec61ef85610ad60d2c1a785e926bd23ae37683ab069a0d443488c2711cb199ca6a48e385d60bb40dd86cb067d237622e902091b3115c75448cf81724722465d49708e211647d8476f8c5a1dba464c1e322a20672463c5ed084d0eae46384a706960d3446483ab119e232a464c8c9095e12a491d48d78de6186a467c8eb11b1231e25393ff1192231c25584b311b9231e46384ad286e233a464c4a7229a4ab447188d7094e4ffc46484b9286e2392956c8d7094e12d49ff88c89fc30f947f0523ba476231a46ed43711b948ee25393fe908748ec3e0425584aa210a8a6c34d06a24cb286ac08b02f532de152831c8ee715f43148bd10ee620f497b476d855a2f443b690d500951dbe07282cf04c61dbc8a648c582b60baa451d4c31175111629485270889228600787b90789005e1a5834d1b42005a446c265056e0ad436a92ac802f005c9ff888d054e0512446c6a120c6233a2aacc910aa9005e2b080170401012e2c9804a9117077c37a853f10021e5c3fd90b70fea4494a6994b50dea00842b5834b069a092410f87c11116228c44688c5196e089416f488b86960d3494f8c6d00460074010801711162284112922aa9ab22cc94a88e6a9a70d341a583aea9a3094446153d5869a0d3c9ea54cf83be035a939c1df24e614f2a66c1df2295532e28c94b2a99304bca64535fa6be445aa5ac34d069e52d2a64c34d06a2130c24f54c7848a230aa62c5f31a1d530e3fd90b7253d5306115929ea97f48f4010834b002e0d3c052840ea97b0d2c1a684cd076152ee28a94b8a82312eca084435824a10d4245454983de1522841c517297141d6306834d069e033c2175027a0ea409c232908291d70d4425a84b9095623aca4088e2a973057493454b789fa23a2a5ac601084d52ce91e9194a963078c08c81a09d1715f474554afa40e50f40cf4f7383ce0c440d04ecd9d9a3dcc145908ea95b078c944535383c64d4aa55c12f0992050aa54c6550d41447e282911ea94f3b04233905ea94b01e41ee54a38bf63222a50c5bb0b7a1b9aa4fc3071201527626f851ea9370f8c7cd53dd8df24f72a4cc6dd0d9e1a8a1e9c0c907a534966929084a8bb1beca2e54979f16116c7ca5495854625f2a49c587054e197aa48c2a30cb5523e9bd86a0a8a7514c72a548d80660d6aa45c06b0ea152262be85771f7d521e3148262a90b00c4671c5770b22338a006c2cf001a08421e9c3d30ea1520e30093d6a90304bc33984c9094151fe05c84af236a1f0c45d547d83b613ec29e533983be4ce2a3dc629050a09823a9c3a50ea61552a3cc4df123d51de0f690e68787168c1e154758d660bca978c59125e129ee53d890aa8e7171c27183daa8e301ec2e5821ea8df28dc229546d8b0a197aa35c63528d3137c22954678b0e195aa32c4d10289518e231848aa15307bc85445db844e176c86c914ca7ef1bec99253b18aba15a432f49bd93624ec49fb89bca5932b7457482f914754a8e20391b2a45f11dc6614f4384b63d0a298c531245d46be916827c85af053c16b442b8c4e038c96441f1893a0e420d6c0e9023e04ec8d740db83e201c421586cf0dca182485292a281ab03540d680da88971bac3c88793108a20942258694878712ec37883c2a55b071417744818a7612043e887f6a47f02e495644dd8a7a48fc26e4fdf8d5e3f7aa30c55b0aca197a89dd13b23613cb680182291e59517e37d8c4aa767086c03993b2a8bb19d4351545b8bea4dc63789371117551663789227117548260eb92089d2713842264d739ae63a4aa2ad4551cb11efe3df8bf297a303945e854578ee6205aa2ad01d07e241caa29d01907e241ba998c5bf07b5404670a90111f1122162078885082d4a4654382f916ad44ce2bd9132a2f71754618510ba52231227b8c55b071d099e13382b49e2313340a24009807e0022102d3310409297e0e781c1028d0256017816d012929065208a5f05822a1205ec5fb0179333e2d985da8b530d5c7888cce84c3164415685a9101e431c3b58207001609820d1c1a322f520a601f88289d17)))) (q (q (q (ReplayFast.packedGroup 6 0x17e0b0805e87a718141e946b9802e3bea353c1db0e7d17ee2e286e28bf31bbc9ad45f78c6a3342280c5090a01168606693da8b3b05543c2456d811e175486e456b85ee0af47a1456789ae0f622b0c6f10be61cac94f452d83ba502a26bc51307b911fe0e68242883f07748c9441b8de650621ddc7d3107d0ee61568e0c8757181c1214395802e07ac08b91eb254e025c06f43738c1a4f02025c399005a0ab402592eb0e9d0d5617782eb06a31724325434f8d321a6c373434d8ce21662083c03301c6041c1ae431f95e60c7c56f434b872a36821a0cd591af218b46df433988e2116c810433588da11ac22b9024864713fc2828c3c85b738947f1816f1d390b4e0ed81d903ae25320d5c52309d9036606c8d89073e3f3a06cc399072e365206bc57d06b9015637a896a803b19aca5f40178356227c00e801707560d3c1a888ed03c20b4c0f59403116e0bd4183830322da2204457815b023252c40ce80a10a35007644f805503560b6c00e83ab06a25204476887711ce23c4a3f92652329015612981ab002e0eac476888b10ed005e461824f00aa005c43b4055a9a223c200bd4c7002e06ac1d588ed24ca22a200bc01d06a25204a6894c705b60eac2b685610ad60d2c2b3834d069e005c441889510ba224426785f5016e223c449945b03be22ec687947f0b3a16843fa87fb224a42dc11d914501b2035c02285b300ca01541d2839f201240141f593f085b7534c46842d385f2500a168c6fb0dee095a12ac675057507a61868c4a83871924161833882f311fc3e88764803b0d441a7801d116e45b447488df0386239c219817911da09541a6935f2979070e0bc94c911d905e60e1853511be15b42b08657003a23cc1d5834d069e0d4445b916d11d213dc0f487f9108a23ac0bc88af057e0b0c45988c3252a4ab4473830d0866147c83d4179838623cc1d588df06a20d3c00e88b722da23a427b81e90ff22114475856d0ac2195c1a682d111664a540bc88e685a30b04461830b2559070e47986ed0a6a095429588df003a0eac1a5834d069e0d4432486470c8a28e445b88e522da23a427b81e90ff21ff43ea81c307760b44459832305a6119426b900708362022169c351069e007445b916d11be15b42b0865720b251649ff851e85a30d441a788b722da23a41d58341069a4a5413288e7086640f42458f6706e604945e7427d8b46516a12ac8df0ada158432b801d06a2095482f834d069e0d4445b88d522da1294474843311cd09560d588df003a23cc1d5834d069e0d4432381c3116e2354476916d20ea4f54a5a842711d222a443b88f10bda13dc9328c5b03be436c8a541ab835652f2126c6cf22fd07a6376853683870d2c1a78351201a119482541798866417a011cfcd08ca3faa010ce831ebd007600e88f3069a0d4446f888100464a54473802111a6532c4768763210623a2010c34d06a2008c94a88e70a520074440802111e6239446f8321069e05e40e188e90ec620fc476878b06aa23c4375824d1012231c46a41c3803a22041a88023069e4cf436a91e682f313d4a5c94b68047007444088df004623b4a5d81c311a652dc00e8881004623b4a5d88e911e60c8446f8021116605e446a81c311a60ee40f488e507560d2c1a78cb90fce1f54a5f88e7049a23c497a921711a1093619086eb26d9070e00e88810046055c47641798a4e23941d5834d069e0d4483a94b5115223c412a86eb10121f64a5f84a511cd008e0bc801d1102008447988e511be0c841a6834f0a4a1bb40e188e909ee008c3fa88050bda093421388d4849b17ec45494c705f2227a0e1c8f30dda14d429288b3003a220401088e511be217c19083ab06820d341a78351267a52e412686d509ea235429b87f90fea211440285fb0be617dc2fc88a9298e0b0468e801711d648dc32386450726070a0bcc8b3003a220401088f311ca0c841d58179297652e447684f50a4a1bb412688d50a6e1fd440088050f2e17ec13e88a8849b0074440834f06a24cf436b834d084d05e6459801d1102237c47988e902f223b412684f509fa52cc469424d91d2093437586ef11e2531c91e94b51152234c20f88d4849b0934454825502aa149c01088e506421b243c482db0416227a126c8e5064241d4a6388d505820b443c6833503ba21dc126815711e24db446942d18a4e008419087e3100a32e42f988d3247a23c20bcc8e90a4e22cc00e8881004223cc47288df06421bb427b80230fea200440281790f2e09f6a6382c10f3105e612a88a880471bb4a4b4021869e0d4435386ab267a23a200ec56d0ac2195c16688f30756008c010856b069e0d440a788df24d2007447686ed03b614ec3fa87f710021cec3cb852d0d4e1aac47484f3038a1ae4a6388c30446238413e82d102f203f465e42d186960d4416982d11e2a3c6c2328f1891c31ae4a6388a9118623cc00e88ed03b60eac37688df24d214ec3fa88010f2e14b4353834f06a21aac47484f3038e06ec89288e105ea0b4c19f90a724562352470c6b9118623cc46f9269003a23b40ed83ab0dda14ec3fb873b029e05e4405c0fd28ed1ae6479801d11da076c1d586ed11be49a429d87f510021e5c29686a7069e0d4435588e909e61fdc39d919d01fa460a296c1db0dda14944728321100a095445494c705f60cda12ac5fb0bea2354a5a88f0803b) (ReplayFast.packedGroup 6 0x4a945cf4e339c6638fc1cf8d34a7b711e475453d59d5211f48b753c58b7a4f06357856e8a6314c433d856e945f28bc5d14935926a0b044a649339266251a36fc6df00b924ce4b982c112654efe01b8cf2a76725fc27b8974a763102c29143798d160de2139c27305e61ace359856ea6bb158c9ae4ed1a0e61a2c8374d25a1223492757ced11d5e0e946ab53a38822145c9c94e5d88ce11f472e5381946e37867f591689bb737546f084651bb5385e70b86891c353ad693f93929d4b148ca4e84108407080c752847908f63e52752cf8f08fa3eea101c2031d1e11dc74a4d558b2a0e326a5cd4b1d5a35541cc8eb49a97352c1d283971a99352e6a5839f1d494db633e86790add0cb6196821505c620fc0ea535f802e059427845c78b8e1b9a93bd2770fe94d762b48680a6b71a04373535785c60752988c63f0d6d37ee1d28dfa9c8339046a183a51cd12c6658c82bf16f1480671692011c414c1e0df81cd0d6204fa97ac60710be1124110449d809e12725a4c9d706022d22956d2ad25ea40043468ff2a5eb1a2c3478ff6a347078c0ce4ea1a12e3fc423c8ea0821b468c08652eb8dee3164960c8b70d3923e6049808f11f13f0e04589ca9b1704ec09e81d481b303646c58fc29c774a1c70a4d3d9cbe34f471d52bba852386a956cf851f021a247be52a78d1615d4a3d5295a16a17a224bc3af092e0ed27a1c2f10d663d0a949c5d9222d4a3e075918ea51301b405252758d0242d2934c58327594956a3284d1291d490604589cca46b527c4a9522f8356147242bc8571f8d3d0e0fe8f42a45b2dec18389e8a447064c0c481d4a42f2e5c1838a068b5701bc2e5915f0b560f72909c57f0bd1362e7ec83a51b1548061d28d3290af3f8c1f08fda8d2f1a2423888570d2d47f624b838aa3d7412405451e1a6ae1a842bf88b68d83230c0ea448981da0092243c7f90fea1f543f1848709121b040d884daa3af16149604b1f838e073407d49319262256c1608940945f0afc58f4a2d949228b451791bd85822c52483c909120e0b0448b51b580fa00928d7c01709d51b6e36d84f0a35b408413c4cab844a32aa274c4e90b8e0f722edc5b30bb502f654f8a7f151e28ac55380bd14952c2e00b84f095e32bc425d84b3161546760b18024a32b12ec4e3449d893a49528c9c07907b5463e0fe85e8a2ff0be4a0248839106037a8b1c1bf24014556195812d03a908de2fa82368d63044c08d86b8885f0f3c3589223085d453642f914b8d72090a89ec047073e21aa860c27f17393b3e2ba90c09d8f46346d1c13908a133762be91ac8fd30a2c66e40d788fa1fa46d180d69d6332540c081d49d533b3c7588ec708ee3aa2758c45f08c23ac2767d40d1d9d441e03b81d4a1fb19d434e50ed83ce056c186819ca1c729fc89e8be0a1c30f641eb85c709dd23a62bf9323276218c431985b90bc9068e0d188e88b2b068c2ca45b9834616e21a7c1a3069d295e0d18a56a16b068ca5050b3834651ba853c1a3295906b60d181aca107068c9d95075834646ba825c1a328a127160d189c48cc7068c331504983464efa51bc1a3146d28d60d18a3490db068c4364b4b83462d2a64ac1a3192907960d181e4a043068c916500983464a2243bc1a310ed3fae0d192929f93068c87e40e9834603a2373c1a30dcd07560d181d490d3078c4344fb186ce495a7b3c1a311d20e32327c57521c2193a4dfd28f137d3d7e31b91bc95e32bcc2588af0984312bc61045938b261d12632c57d18c93d0e7ef856e9e37192c2ae8dc69e3300fc871482b992220aa78ac2791df700541004c6585163192741c0e11d052f461568bd091630a2c4584ec987160d32749c57700660d7a741cdf300664c4271ac36f076536fe1918a129b4313dc27f8a189b1315741004c1f8966307a6bcc4b118652a8e27b8aa29ab3094418a4d1d88f20d6268bcbfd19a32fcc27b8bf893df2ff44dfc9ef0a0a26fa4f7c9ef09ee27aa65cc011260d323e25b8d52991719ac95d45b98c4216e263ac5df0bc215ba634c2a32885316632a86530add0de68768378979f0a4421548578f421e74406881110ad28e62008dba92f3059c35a935905de51c44b5c1a722d9254611c86c3242523ce1c78c6c91e307a412b43c3857e0f0a477cec9212e3aaa476c251063923ae38091e091d3013c63a48e782ce1ad4954845105dd2396268935691c3022c8e448df9186067a46bc6cb248123560f191830339234e066802491a3025c04e883e918f014401245ad80da4e8a2d5d2a91a2e45b21cac1110729153e2d6854f0b5521ae015805c8b2b165443543bb8776007200bc01722a9059600b81649187005c91a48b7802e2542459c01712f1198e00b8662915f005c8fe48a9802e507244fc0172845225600b8e349127005ca0a4891802e4f12447c0172701222e00b8c689107005c9534881802e47aa43bc017220d217e00b904890bb005c8c74845802e42d241fc017216517ae00b85ea804b005c012456f802e15ba3f3c8ef22fd1f961ff935c8fb319cca5584c9054a1a7a3e9c4fb18b11f466458c8f03a90ce623683388f1717d446b478587ca3f2235dc1e10d75032e06580508bf708fc2fd40bd895e02f23b2c6f524e907c62cb81f08ec718f4749473f899a42a2395c57d245d1b8e095916284cf04c413346c987f61f920b0c40b1b75)) (q (ReplayFast.packedGroup 6 0x2bda5ecc4f717b14f6e2088417294a15042e352dba5b6281a724d3db1c9254daaa8c85f0485553e35c83aa8a031404501554d8f1a1e0c5b191ed1879552e2288ea8aa930b9418a504da0b23cdc826876f1ed1551e90b8a98aa8b1bc46164eab9d5638f40b88dd49d5705cc0b68eaaaa871f5c2ca53d78c1a4f5aaa0cb2306cd39261f78e48a84f18842f094ec87930df41e4856ea7ab177c35b85b8a2df48b453f502582ca13ca139c15f04e52d2600b84ee830f06440c381d48cb3156c32c40f181e24f524cbc9971692509a754d16f1d5211ec81246f98df2196aa34cc990ad251a2a9fd0af0c6e539e07a80f129ce09daa9ed3731469171e2e185c6aa77137c2275539a0a60f9472c55379c6e0fa4806552fa03254bc8275535991e54ce1838ae8aa5754aca3852a586564a928dac8c3236954c67f18e5302da3aeaa97c3e51ca951cea3986e69d0711f4741552d8b920d3aa95d27f0bb1545628289e8a93b1b74a4e54bb8dba1b5c321888a89af135c20b507788be41daa4ec6d70c85510e2af85e4a51b222c2164697874a1a5a741c28b1d05238618388e0979f11a45e741c3895a070a083c467020d44860df91208cc7078c33149fd8a0e27f2647d4bb2a291d262cb87489163073ca2147e784a64daa06bc03301ad1abe23e88b08acf172c2b346058d5e4a32217c6eb293909be302842e826304c413746ad8dda323a0f8c4c10fcd032e09580ca809f013c0f8405f8d5a017a9e4c4df07f215741ed801f0abe114a949c29705ba157c2ae93c9044122861a388a09087075c421420583ea08122d4c57d0b5110ae234842aa4770c3491d50d5860e4352893c3df252541968939064a937526c7d444d789ae10422b3c07b0acd54a67c48e9108fa3eaaa6bd4d708214f6e8268e5307ca405a812c46327b64092595d16b09e52c6658c82bd16552c6e16182bf163552867d48f8907da3e927cec3e31f394f5607a81d4a51b09b41764c1f89622fb2297cc1f1855058e00f81630a5d27f62848c2c933f267c64d89fca33728dc8d7485d90ba52828b7d16f27aa466c75450b3a51a54a2610c4b5097630822f5c5eb091e01427f5cfeb216554a65f9850513e5549e6d99017074a41a2a92ca5d14fa0b0c518552394fa548652e82c1147d14c629886e6aa3f341451d5515aa2a29baa8ec035023202b253cca7900aa297204ec07907ad025e04b809d0049546e270851aaa1b5434a8d8a7909722a92a8dc4b5096e29f2a8cc2fb14b5545e02a8aa4823b045408e8024aa2b0c144cd55138236044c0125511a16a484aa7cc5df0bc253e2468ca6d23122a922ffc13f11a250022fec5fd0bfe316494d550fa5521144896550d94e62a5c25d8a92aa17158c2b486811f914d7e2ca9408a6a329746738a7898f7188c8648c7aa63f0fec98f4dbfa6a22a625a3cb47060227421c0c38107064d7a36dc1c90db536866d08dbeaa130ba490c5507a97626c2a82c015269d270617c83071381540e7268390a9d753ac6c5550185e2057c8d682eca9ff1ad49a754fd844a3de2a7dc57f29d953e647492c0a9ef09e464e4b7d96fa50145f654f5985a36841918a10a9e70ebc2ca93b8a9e32e2493c94ef80320e42a76ca350cad53ae2d691d88cf719ec2cc54e989c616e2a18d4311f49539e19481d4a9cb507c11392dca9c700d464a53cd97ba4f344f454e18da61b9431154df89ee284a842d4dd10ee42141c854dd809e04bc1c847478b221d1c99a534b8d9a4d2aa0ac2972829536e02393c29bf337e41138e0ea9b3156c2b28656a9af0f742728416a93f527c4544bcf80562f3aa6acdcd08ca36f2a5fc83f004a03a40a14f278b9208724e4d4bf1392276a6fecf270456089c6fe4d659aca08a46994f279c4a08a47934f1f9f2638441148f1e9bff3c8470a82291f5133f66ff8cfca2ff2d3c5b7917f178d47f60d191fd03a93f168fc8a9b10d937fe1f58fc49bf72d4c5ee917f16f534b611582271bfe37ec6964f239fa2365c1d28ffe9bff08ac1138dfe9e3b3c7411582251e453c767c182291e39534e71982df045247faa68c2972259532e7c18e0f07e23dd2a64cbb5241a2daaa63c12f0d0126f6a5f89bc93930be44e45291a5222e12a5fc30706022d32a5ecb7b05f22d4aa5dc3030612276aa5cc5bd0bd14bce9798000a96f07ec44754b5a96a0a141488e80a96b3b04a59c2831edd52c62df8750a75f0c649d7831ca3b740748ed8ea6a95b20cc3df4ee780ee3b9aa55c51726a5126624c86e6a94317342b7549f806a051234ac6eb0d2952763768c44a92f027c04c889e8d670bcc35786b29367046c44749a393b2268c15f89b28b5b00d42d6547f86521b9c9e0cfc9278151ee35782f28eab1d544265357a6ae420aa37cf890d164072a2cc57f28a342d42f254238b92508aa21c0f1235944b635a912ca8530a5c179816302be224a723d049015906360c68e46a8470b9410e541d946e45a2a0ac2f3063139861e587509b13086c10e80131b11391e91281831c8d397e72f868b1cc1503604589aea1fb1bec87e540983460e3aa01c01f01a11d0e3a18201002200549cc838c8e87156c2af874307194ffe38186e6a45f00ec85f922ea7e3498422652a5a6da1b9a842c4c70281391e2ad8f669c6738cca0483a51c8d40ae0d1838a9b87370c81583a521092e7e5d28b851716) (ReplayFast.packedGroup 6 0x1884905807f028a4b3c19993cd22de473c18c8f8086670944310920b0c3e173c12984c7284e50742768ea91d2a53d45cb81df06664a5a7aac2a106392c5e12980ab02c22c5a598cb9116620b046154b17aaaa424a0b0c2530156058420594e104a2094c8c288d7006a347c944925f00d6362c1da854d26f6325c1788b17279e4f2c8ca93d0962f26349568be282c309441298b1702c2235c7ce4b1784a602ac205934b23ce10048b1915311ae0f7c870956b2306051427a807f04a6347c7118f5527160bc498d8ca50dfa35045bd8be30dde0b044da9419162d4c6e711931b18da0e2c24784f32ab54c6e4c683e6a1c355ac8b19183028a094c3088d1f0156388cab6942107be100446b91531eaa55ec4c6938b05e13d5692984c7277215949a7851e95cb0754a0e807521c12b565178b1515ca0b0456a49299252253416189829d47256c49082c312812b4e58a8ae305822b4a73ecea305220a1473e4ea39d460a0c7aa4cc780e6362a551d31b198d291e5348aa50582291a229c4530a3e2a8c40355a5834607547b380c900492ce60d181d500e60092517ca2f057a0b0c59c55a3a47a134a593cb2716d60b045dc55a1a46a241aacfc83f00a154869b691e692ab028c9f341c396d62ebc4aa8bb91762070c5754f3d84a228b279acf2f1e6a3cf2673ca45152e0b045314b83907e45c258cc50519cd2b4658c8ad096372e0c58d8ae0a20f01cc8834ad195a22c529a8ca7d2a424d42aced30704852b4656882c115bd426684c8d1f802a347aacdd1a526ad028e051809b107d56660458a069bbb377469455978272134aacac13b2b27412492f5591a25a51c48b6558f903a175aac6cd1305464c8a805c8f920153b2612992c72126388c9758e4d1d912f3e3458575179d3d2601b8f489c5b38846f38e2d1a1634caab2c38f2aca5022ac5c4951f79559600c81689a830e4c46b90c929c221b46364d3d9a7a55946a083a11a6955961d183a71c7d53be1c986fd082243249a594e11aaa171c00c84d690bb07f442e869d054e22d40d051c5a97a29fa1e9c3d329dd29ee1298f9d2aca0c62199d2170466471419948f991f229eaabac2530c2255d4ac255639b7211946d7524188a235ca4dec9bd2a3d455e33895629f873f0c7e4d34b0d393f0e18e831502b61bdc2c38699274e3f24009821f22ae197a706d1691ae5382637b86992a2125f651a897c968739b46fa92a71c19250e2919405216637c45a19241128537c67048df11cc64a9c7334c9b9f8625025cdc7511a3203341c74b2594de01545534757964a2aec4a98b9b171602dc3358757193556262fe8faca5674f8c28d485d8ce221726eecd2f1a5634d469d862d055a119c9594dd59b9e37746858dd485bf0b7c11391fea7e74a241aa89c8a7bf094c3088f8107be4fca95dd19104564aea7c0cf811eea35ec1d2957a826f04dc9ef4fdb9f8e3f6c1f18fe6a7bf03349ef48ef91de2bda388cded1c6e39543888d3898e7444c63994529c8348046968e409e8b0a2c7a2558780ea0f6a6aac8d718da43246aa5585a8425212a81c3df0bd23ee61ef85bf0a4639227dbcd671e723cbc6858ed887cf3f947e3857707cd389e4158e271c413d2605480192a053b9631094230b2a53c274ad3b312dd386603a81d49b07408451a82a899c73e3c7db8d8319c63b925aacf8f1f763a5406b8f48921b24345aa83ef07e23ee25aace1d07da38625a1c08f012623f4a0288f695732ae4a028b5495732ae41058b42a9a3534418e5429863250a418e5583849251c2a42cfa71f123b8ca428e14ab03388479282291fa155fe942935907a955f684e8e211fa20fcc7e655658daa51fe2cc947ea747148c42050f5a746105a7cec03721ea4e2c9d74d979ffe3f446cb8d0b1de90f9e7f28d8d1f8e559477643e187c20f9c1f68f9c9f3f068c01243e19f263ee41f08f9eaaf73e046bd8f751dc2338e0168ce2aaf3188c1d781a3290555de1808b68905738847168de7105634caabad43513d600dc76953f3a7e63b4ca655165838e01427c3d1650b4d0f9e7c783e71f0d029e82480a6921b3e4c7c783f31c21232e465890caae728dc2264773855a1dcaab8d2db27a212dc4e348c780fa2254463549b9f523e941f98e1493d7526c7c4495f92be024c04788fa92bf27ac045895e8937126c6f04e33a3fe38cc11593ceaadf03c413c556d881602aa152c2a50cb555ae0f686ff067d55a613f831c90bb1b54337885c9d2f0cf4a1186e6843308641214e8f9d2e3a3c23a8f94aacf04e41c48c810b2e0aea685c5772ac9339699d8ce50e9e023c685556599221fcaaafc60d2abd558e339838eaac30adc24e82b4aabf033c121555d92b2022c4f2555b8a3e1034055554fa2521042969c2172a9d3ef637385950d013d2e9b682b69e3b15dc2bd8fbc9d2f11c42398e9898cb3a5c7c88fbf18ca3d2a6d1cda325a537e678e8df91c3955660b481a2aaaf0e048ba555580e21032aa9c731021102be48880af18ad385e70b8e1eaa6f08fc9dd4d0f8bea343a07ac0f505e1537e37f8c4aa86303c413d5097a8623e2268cc88b084d2f1e68c8c4296af0c8ca6f42f785ee2d5a477d55316f52376a9b8bc691b3425c46e846f11b1237684b88dd11dd3a867508fcaa88715a4a2152dba5b62e5aaa9c30513d1550eaa1838eaa6f339c5b746bd8d7a))) (q (q (ReplayFast.packedGroup 6 0x3e1a117c3332ae9058620e8233045e0584129825107cd114e2c185e887cf160c2f485bd0b824b746e9941f242208945518a8684670944117841d0c42058412992ed0466494c905900b0a42160c2f480170b82374c9ac898d1c4908ce128822f083a05842c185e90b7a17046e98233231a49f48c192212a060cc694883e68467058420e822f0466160c2f485bf066216f412885c11ba6344c310861f04a6114c8058ad11d2a3892229c3af098e148ca858fbd1c924a44665433184a605141da937b20163caa119c41d045e05842c185e90b7e404453d422f883a18842e782530bc2177ca90823307265084636825106620bd418c832926c6051425384530f8208bc4158931948e5014537482b84a6022c4158e751c9520ae04584a7280a276a117c2f5120e27fc498822f041220ac48093f92312254a229c14503de482c1ff845292631d7c3c989ff2386254a198c251083a08cca1082530bc2177ca908161283e56843e08249066254845bf433198da0dbca108393044a022c96e947124f22e242078019071613d465283310ead1f06119816124211d5e6908aa688a7460c8b1915323f90f26aa1801900365562119c253083a17842ef952104a2114c3ab9523126208cc64d808b136a0b044f342338792107412985e10bbe548422982510eae24c4a9182f50b9e08cc3af879316f61f043778be28eaf114c128841d07920c6419482530bc2177ca9086210c3e494c1da83af098e509c3ab824926c63b9441595730a3e3aa4673959912651d5e20e83b504a20f2418c83290c3e509c26383af24a60f7c310816104924d8c772882b2ae6147c75487108793094420e85e10bbe54841ef816114f60f24a91922d07cd0f260b0841d04a617842ef952104a20f7c53d8ac50492188430f9253076a0ebc2638b8b2b422dfc04589c92a0e0ca4a13875724fa4f8c28f840f28e20bac30283c929491d5e4e483291b060aa47de84510ead2e2e1ef83e6958b0f7c716916f07be38b42f086210c3e494c1da83af098e2dfc4e48329284e2b14810845124fa1d5c7de4b7f9a1629ba562c9c9242e4f8c28f8da11be11d5e4e492170d6a147c754441d8eae107465289438dfa350220ec757083a05841298943150e31cc551c919011a266a4a1c757083a0584128824927460584129894305ea0c7418c8f55052e460c29192111e4a094c46b82f328e2473c4df8e269287507c948923512862a8c04589f295473904a388523239e26fc7318e3d074a34fa4a1cb8b16fd1d5e3ab894324a607bc55182512a4a548c0fe918d24fa439a551c1610eae250c9298253083a402c128922d158a092488b94711c4a235c6e94943883a250c5518a869287094420e875702c2094c1248943201648b45628ea5063a0a5c1518523106637c4a38882b27993cae9438be29d4b3884291909c958b2c9c71693972319250e4a1841d154705849d14961aa6a541a4a1c24904a210743ab816104a63a9417a831d052e0a841518145094e250c5fd8961158a2dfc7928aa29d4b107412885231d493c964b0808b13e13b5e848822b255939ae346868f1cd53a960b083b5098e0f9c94888e713de394c115906a883b058420e84169a174c2c5564c7ba45a342c716482ba9a20c6220ec3df0eae058420e8ca524a61bf428994ef2192235c9a594e10bba10449ed939318f6479c00f953b04a220aca9149ff926a260a198c1df13b60cc44ff89a10172528a73ac9d5058226e2713d20d12a6359604589da9a432e945c5c307143114e664d920d2ab9107627a875702c2094c46b934b0822479c1db8d65072631b41b78251049251c46e9941f1b2e568452381df0a3e54341e393590a7234843fa8b8b0f7a10726e9cf5523064eba6cbd2dd283e08947204d65a696479c0b0841111ae0f7c3ab82511aca548c12494710a3e3a94272882a9acb05841288411076e4d2c8f388d709ea0f7c3ab8253076a0ebc253851f1d4a0dbc1e384e5049251c49d782f11056291c4838a6f1a43462473a93fb0fea0b043de841d148520ae9d782f110562724685cd971aca08a47958f251a163b5a415c2f1139220ac713937b1ba52c5e8598bfc94f71844ac2475788a60584aba445382c20cce30883df2b09058658b816104a6187c310920b01560f7c2f0840304a20924849938b006e4b1c036806b1c9a0ccc3ab936326f649f4175845319c63a549f9957127a24f2c6c58d010db64a5a229c0ab07be388c68f8393076a4ee409e813b1b1615943e88cdf0db6332c9f993d113264a5c2298d0b1a411d5e1998b170c3e094c8498e4d04a202ac2f08e2302c2188490585cf00fe051425387571f3a0bd445a8a7b2ace0e2c2478ea919ce24cc11987610ffa2e5c9508c2c9f3b1d5c967814506662c5c30f825321263934963825101560f7c711816119c63a5463695670716123ca138ea91f03485c6734e95931a48b4446952299c7507c1f34757828a129c9678333162e187c12990931c9a092412880ab1c46347c0b086212416173c03f84c7075e4ee4a13941d06de165c75491e719ce485c119875f0f2630b490b91c30ead0cce58b8253212601ac036938b04a202ac20185e107be0584310920b0c225084671833326c649f47c082eb131a272455383b5252e1b6c6c543338c222c5c12980ab07be0584a108ce3212601b412884031a3e) (ReplayFast.packedGroup 6 0xb7eac4804e844700dc02786f704464e9c7e4422384a6424c03880ab21c21032101d241055105861f18e9b08ce3f72027c1610a7604649b281610a760464027839303c609441118183062a0ca49b0855b0406502463642038a76088c0b081190222045c128820303064d842ae855b04920c541948195009e0e4c0f1812f02725694acd8ac48447080c0b0853b0232013c1c982df244a156c3a482231286134a111c53b02c2013c08c820305be48942ad87490276157412481170222078c09c8f3d121a23440ac815b0446365a486c329199636246968cab1c8123461c990e52b4a46941f047498726078c52f914921564404a048e331e790b7e101825102c214ec08c865b022e0444027839303c6094c0cb81810492371c2ad855d0abe192c16f813b0e920cac09c95a323d51d2609d83931e7a1bf41f095a5256a337c6658d23044e329c22f8ca285bf0e4c0f18a5f21564f3c8808f3d28120b7a37ecb1d15a60b0c15e8b328a770514027839302c24b3c0f1918322c64394ad191710a760e4c976910f18d914ee0b0804f07264b3c0f191710256504c1c986fd1aa90f8616f80d884075084027c16104061c4402783e102c2078c90d941287c34b3c0b081e32306458c87291710406013c0cf80a325da04ac12983af29063d22101c04f02c2094c10181190cb60f8429d93470e92234412889cd2a4a3a8c0478e6d1cce0fb472148d1822e044408c81e304a6060487880a929be01ac8aa8ad08e9314ec1f081610406046491e825115a2565c855453b87c2080c027853a8dff423c1148f3e8a7705840f18111022e14ec5f592530232196c12988d7269653841da91e7027647ac42087bf0dfe2b54100855f22d2321c668906c8dff53840f18beb2ad61bfc0c1957887c3058410181190cb6045c088804f03c6094c1f083df0a764d1c3a443e191a2243476983e091a3196c3df87499f823e547df8ee91b0e15cc382453ba9c20ebc20b818101363e7a101c04f02c2078c87382030a761d241288ad08e93013c101853b02c2078c8bb8145094e439c8a883112a46486c6fd453b82c245c40f19183033e028c09592cf22c6439429d8253075e520c01b82010ab63d2229dc16122ee0c440f1814524a6094c8b89183033e028c17a812b259e458c87284a721ce235c1d79483006e0a8c7a4883f0aca0df40388de123be3aa45989405173d080e101804f02c245c40f19183033e028ca508bba8407494c129816122e2078c0279183033e028c09592cf22c643948bb816b11ae52841d794830406196c3df8f951d323ba46c38d1d1f75080e17a92cf2306458c87288b5006e3d2414b8203107e15945aa8bed00e24984668404f82c214ec027871182324d92027c53b04a205840f181452306458c96790e721ca1c440278ad12b46344c976918f0c4249d2027c16122e204ac96781e322c6439c92983af009e344c976851b0e924ee4a749152809f0ebc0a2925302c245c409592cf03c6458c25390e709ea145c20583ff11aa454c17a93b9009e15949ea928b15aa4624415d3e917551c4629d92cf02c2078c8c1916321ca051438895a31a26439c976868128261bf4415471182c2078c8739171259e14ec1289253075e1c4496388d5062a2344689851b0e921ad42dc48d18a761c44963861107be5212388c16122e24b3c0f183af21ce14ec3888d130e921884415c58325291c460b081e304a614ec967918322c643941d791710256520c388928b0a2e0ffc8a9862129e61f5c9dc471188164bb47a4454f9a16376a29dcd0704a205840f1934b29c2479c29d8119030a4894568855b075e0ed40d18d8b110203249dc453ba696479c6838c7304a20584388853b24a61bf46548b270c46432452891168a771c440b08c7311aa0bd4a7081e32306458c8728145094e45c49a591e71a0e092412884f504a6504cabc86e90a9e2b54516891d03be462429d87fb216e2c6c047921d1575153ea7081e32af21ba428d82f5025604a425388d709ea184413f928b03f60a8ca5b882b112a54ec1e893b90b162904a2994550d1615d4468854f102e444c3c092f30596023c56391c89483290455c8f351a411c460b08c7311aa0bd48b8812929c2078c8c1916321ca0514253934b23ce235c683824904a213d41ef923d0a2e104422794710e22196c56a8a2d29ee46242af8201004e2c746a88e71008a2e548988f3525be08a480d4b959a16375258ecad3163a0afc5ca471187be0bd4308827f052e0a8c38891311a423cd46a88e710052011402e92df0e36563c80d4d21966250145cb47119bba37543888d0b9cba38e47214d07845e31ce1288161032e06240cd803722e220fc04d807100de31cc8b8812b02524b3c0f1916321ca439c0a288d722a64a146839253164e342ca914d07894e13d46838b2726a2342ea5e8fda9a0f4ee428d8565269d31ce0b0819722e200dc41f806f00e2026c0cd825127be235c4f592852521317635c8d8a9717337c5c4cc5d074a341a5bfc1c703a64d7a562d4d31e792a8e79482291ff527fe04589a28a7314e457949cd96d62ee41618aea93832dac5388e2d060e27724dac9c121022732499d34b23cd20ae10e9471043615a400f934e8f83059c9f1826b29fd14e65ed82c316e9107629c93fc87cf460c63443339c3638446988de50aee00b4119c0450b22)) (q (ReplayFast.packedGroup 6 0x1a3434790709a0f04d42d0477783be1dda67cc581076928169e282f0936f51bc80c4807936e281416089d087c30f844034ce99b0e35f42328d8099a322540a34b7f80763252599c60504d62cca304c1bf16fd0df61be8609084d05660ac807c99973f8c9568ab89957159436d919a994f12dc2568bf499471d442148609071d31ce639847b08c23ae2643d06d0d1241a2599c0c911161d4216dcb3305b531ee639905908d23aea639cec120be118c8364bf989fe2fe261bc93f12f624e41dd897e983f4ecc4c24beda0c2419c2309056885b03242164b9f865209d20b2c16510b92e5601280c91cc118ee2cb863a8a6714cc8154b55872e35ba5a9cea71d7a0e946a746158cca18524b5c96b04ed2cce0b881731bb122ce459819c963b567c0124b1baaa60172569c66b17250a1e1438ac79d3a3fa41458f4e958b076c29f4ab99866287c2828c4694f713341da4a379d1a3254a01811e893328dc24c49cd939a3f4a4dfc54128e523b65f88c1f17d114064df88ed0a01295e8b593690aca2c2a149c48f08a10a1e1438e8105263dba143c28705123b020cec1c7037e0672528d3cb14a20e841d38d9c94a340641d18db485ff2bdc4f482ff16a5290619383291379234e21786f11891032606488d2942741c480e83a51b7127be0ef94c491b3236475044ab897212ac61b4141831e050202fc05f04e927367f08e30831f063c0c281d48d2b354419993351ce112668ba84e10932255230ac6eb0c2a1a524e0d01920b61194838490d99f2337a235c46b121918fe31f928492f3352419c8eab074a3b2c0b68e6292ab28dc8b543399b263f341d28ff8866b0cd419c45098a1213f45094943a11a40bc23290788047008c7fe43e1a84a367c2308da6866b0cd44a1847707c1250e19a9077205923e627b8b0e8a0326fc28089ee88d723e4235846d1fa523e67fb84771f9511669ac891f11f10ce681383392066116483d490d9fe23ff42388fcc91f30bb4175863d241d23b64f784fd0a12284246ed05920da119480b48d182ba13b2458c26b22991dbe45d8b90883b10745e146e5889a4dccab946539e5e3d64806876f2025180636a86dd0dc214c22fec5bf232514bea738278883b308429743e188c2407a198cc231af230b216fc88122e108be0c591ea84470c045a9404f87c2187c19882df1ab20b7c1f0804f258e4d9446a404f809e4fdc37b88cd04460b7c198822f07c217f434e866f0ce231d473b8a57099e094c05593650b064b047dc92911cfa2bea1f0c04f06620b7c1f08653253635649bd938711a90f8602786f7045e133c26884c9094e0cc416f825306364fdc32986d70dca1804301929b272a21b41f093870839194e7d6804e87c30f84a8f80d8883b0c6ca248a7f083a31ec1ef8ea48bfb25f49bd92ce86630ca416f804f0dee233419885fd0ca607a49b2858311d245c496091f9025215a42e094f68ca70b7c47645fd809e1bdc198822f05be09441248fc28bd30a4438c4333a89a466476284651d590cc6198804f06520b7c37b88cd0666344c991929b23f254042e0845286670cc4027832905be1bdca7c4331809e08bc26782df119a094c198824912f2146c19981e322c24e1c01b93bf23f233a2199c04f045e133c19888cd05be09244bc851b27ee134426486f704a602ac6a0884120162702198c04f0dee0cc412488d72192188c942936721e90cc6027822f099e0b7c37b88cd2696479434e8979270e147c20b42df8666013c37b85fd05be0cc4128831927ce073c094822f0992507408c84cf09a217a434e91f90cde19c424e858318ea4bac63685bf179a4cf428d8ea88bd34f9c0e78119045e1a64329958d27aa028ca554331809e4fdc19982df045e133c26884c904a617f437b88b1027a04ec0898119054e39dc34e9593283a19bc3388c750b06148c2f490230b7e55947248c6d066122c602793f706660b7c11784cf04a617f437b88cd259e360c458869d055219c42c1907518ea04a498491712a064a4467148b1809e17f496786f71b06458c9fb833305be08bc26784d10992233434c9511216a0f7c63a93d5069a45cc640838b22e20064110959d017b338c4e480bc86670ccc027874905be1bdc151869d23f219bc3388c7505420c3c8c18583268a5052199c2df009e0ccc37b88b10d3a19bc3388c750536463c2e0928e91630a9c199c2df009e1bdc8c183330d3a47e433882f10b0617049754333809e08bc12985fd06521bdc34c90fb05be42d42bf9183053a0bac458833311a922c602785fd05be17a411784cf09a2132428f8ec92b06103a3a4c30b27ed10764e4841d22fd14ee501808b12dd107620e951517b90cce9df89552715088e111804f0dee094429d822f094e132426884cf0b06187ca10833303c64de409f92cf11aa04a463f941d09ea23746b982a311d10cce308853b28420ccc027822f09a2094c47c8a7a8a7714ec111804f28424b1c117861f09921d2408c93e712aa4b3c0948e091a2638345e6485d802e13ca3a4c58304a602ac2ef8ec88a77013c26883b4845f523c0a24223845e088c02786f726f63f22111c037009e1bdc46682532306094411181e322e2028c41f8cf300e214ec9d3819b253647e442e88b1193914ee01b822322e220fc03880a30252013c0a284cf099245dc16f8201270e157c8fc9169201d) (q (ReplayFast.packedGroup 6 0x52c509942107c213d428f885302ce201c4e3868b13810f860e4941f081a0f8427485c719b627220bccc95063a38cc6cb8ad11975030e4d28a3115be2bcc8d08aee8047129c0f582532802037c8ec9135223202fc06080c301fa008c65284cd099e14cc26b8209234a51c493c89b30ac615742b48a892252553c636912713ba2ec45dc8aeb157a2eb45f28bb30c9248ac27f843302f1135e5f78023099a133c0f59401194a14cc06f80c1017e446489a824f13662e74636803b244a12242ae831d056a45bc26b83d915a233d46fc8a70847323745be4023a80244640f580df0186030405f913523b2129c01191a528e249e42b1855d0ad208e426393b9151246cc28f8412847308240f580df018602c489a912323b2094c8948f672a9e449c6368bb5157a27745d78bb70bea08e428291bf24b1008e0118bef83d6037c06080bf28024464a5b93648047008c0f580df018202fca009119226a52dc5ce922514c3156c9dc402383d650045f784c90a66037c06080bf2232129c1278a61287a31b49bd803b296e42fc18e916f1b3e148c0114a61849e07aca008bef099214cc06f80c1017e446406983df10524dec01d94b718da1224912831d0ae245bc6ca8d6b1b8229825f7c1eb01be030405f9401223244d489191d9049e4dec4d98829244a38e42ad831d1ece31b46cb8ad1268e3e125f4c31d05d52f965d78be517de2fa42108bf09c8304fc9678ea9025237c25beca8120fa2df271ecbdd280a2dea702cf5d207240d477f92a71f2537a609d80e91b1646748414dbd9a5634bc9538d449ad7356c6cc8d7b254e35aa6afcde9254e3812530ceeb1fa63d349538f7494a744cc2b98579206d1dce1d28dcd1abe36f46bb868b0ee52646530899105f6294a71cc139119a134a70ccbaf14e617545e44df19bc24dcca0e4d798ad20f62359c2990d65008e4a18d7900451a561608a60804339c46b98d510666000438b871f218e205c34a8d23055a00824a1ca93280a298a1f0caad0eae2c9467383e1128632be282899a9287250c34583a520652d1e9538cae94ef2d1c183880680ab01545a34a7580ee0b9c9a694308777293c5398a3f14ea0eec53b40f181e2386202ccd7b1eea3e142be805881d703ac6f84d97991e365a182c30514b9027e04c809f107d335e8718cd71c8d38cea10941f12c228b2716c3030612272a6eed2571bb937ee6fd8afa967b0af41618b3c95af46f456b4e278dae4eba6cbcd971475088e53f822313d13866ab79373173d384614892e2813b139404e4cfd8486557c9e34cf599fa33d2299d1d9224614ca6cac8ef1c223f647e794db1b2938468ff88ef1ffd38367068e3f1cd20fb47314e0d9c1a40d41f7908a9c1b0fcc1f8902e9c131b5436594589bfb2ab41838a1e9bf726c42838b108897168c2254df18c0a15ba6eec563071114460b785109bb755bc8d280f4932b4daca2289949bab13cc8b290249b7f165c1c842f785ee2e126d0d577143d367e6fe8f3a86af15dc1ab4d97aa66541a533c37b1a3129365328a3d14ce0eec5264d8195b247dc5864b9f973e46b26bec51b26824cfc247934e9af336fc553422f815600d41174d418116287a682c5bd2b1642d233ec67d20950d0e1a18345200930be8a4912100f9307ea6c92d510b92d5e2cc801696572c4457d850316112c7e1218b1f229504560d290a1022a46d247ccb0911f22c4227cc4f9185113f628184fd1879234e2ec957e85fb0bf468240cd819a49422e2c30d2451086629a88d2818f031c10c42418b8a0902274c07909d12aa6842838c9513005c59545eb802217aa512ce771f8926d697a93ba916300d4758485b82ce53fa13bc2770bce102420592c7274a388c4588653a88a4ee213bc5e704ee0ea41fd84050b020d8c26384cd094e173c100827f274a26d412281ed275a0cfca21943b112a1b349308cbd10b649f45128ab9183e25cc71d83230116194a512cfe31ca63cdc112904c936b08049b5825724d256724cad44328761c0c9ad4973940e2d5c50c42778bce09dc20785bf0f83160c2f24711a52e0c8c4ca4653944a2a4c54a85f5252e4eaa13bc9b503da510ca22833f0d9e1b2c3748245098e133425385e707be0e4c2e783ff0e22147c6be8d790f8248642c183af03f60dbc44a8cbd22d649f49f68165008225cc97b89c11a8236046b78277185e194a4b9ca8912e638ec5548d819f6e08946b78fe49af3131ca218d789afb09fc6bcc583244a08048c195048e231c4446a49b584ae26d4983936522c535be7a78eed254e3fa2617c68b006215dc96f8db8985708949624a89952a243c0578a888cef19dc8ba4c098c1a0dfe1bf8b9488ff1144154426984d24db415d885f08fd0dfe1bf842c969b089479b48b18b06100c849936b291509b613688b092e730ac4b98c2f13de3022554d4fd1e4126d64da8256933311fc15d42fd86060bf45a6427793322a3455289171552075ca6240f584f203d413b4d598b063c5216dc2db2a6126d62c1926926d6090a13ac0ed04e918fe84f8f9484eb382c31f8274931f26d44c74d55811a243a6a4d5412abd35067d08fab1f363e247458e149467022c5194d3f811e23d2120c241234917f62fe8e19266134c68a582569a5b4ed4705812d214d348e3458ece9a43119498046018d9a180268ed06d051e3f8a685d06327d6) (ReplayFast.packedGroup 6 0x1566788a3a804732bc55340018046037400092cd026e53ac6c58055098e130c12392bf24f651c40b040558046037400092cd026e362ca758247257e49ec325947102ce157402a84cf09a20b649f240558002008c123864b0ac64b3406e813703d604ec037925710ee01542668389207d015609b802300024b3406e8d8b048e4afc0b393690c9615a417381eb02764d5c037925728e20d4493d824f29c609fc0a594eb07be21dc02080fd00aa54dc03f84a701a6134c9bd8239207e2234206836f1f7a13d43748ce30292294c0b480db20324f0c6da40db83564f0c6dc834101b616a20d5cef9203a4a9c7ac41699dc635fc7c481ab06b10526702913310a237246c294d51b9a0d042d44137804600040378037113d02f6716830480ab008c00092cd01ba07ac02a813b10ee40fc0f5802301ba000496680551b1653ac43b8393017a329424781370b56052412592bf24f60586414816727c905260118001259a01bc05e84c9092a3294a9b8253048e0d449ff40db93821a2c0a480db1549052629b88530fea1ef44cf40db942e0c1c5d140bd8046000406e8393048e01bc6ee864a80ab0e4c011800100de54dc06e81eb00aa04fca4b8c6d025e04ac09492cd00de3204887849d017a3ec46a4856522be45a495489bf0a4502f6966806f0c96495c2b18aa880ab008c00082d90aba091c3254021972e2cd41608c328003000409d8023006a015426684c301ba07ac12980212856492ca2280990816152c36786d30ea203a41c4903f0049008612780010276008c01a8055099a03740f5825301a602f4010916f05720a8466b83df19c5030e5f18b7b05822cb205ec055099e0004127813b0046037401092dd28424dec0fb8a131eaa507c6cb8c8f03fa0a6c15a80bd0652116407594eb0b160f7c7c080c329ca294c2d98aad113a191486940c3a0de1dcc80d40bd938e27249858a6e815b328c1c5402180aa1334414400180460f840f590e7049e015426784cd0986008c06e8253015a04fc96780c3025204aca4b889300e2036c6408c6d017a000445a85f722de3f9c7bc8b2702c23f1a000c1eb027e04ac26692cf0986034c01082a9040611441998d511ce2000438f88171a4645bc7f74021852e00846f0863d285102f65f28b6f16522f2c16089ea815b07ac873824f00aa133c2668023027e4b3c0619497006e371c056855b214a537418e8c6d22de2b447bc405580460374253825301a602f496b8037258e160ca15824f0fce1d440b4839309a2131c1d7847f09ae4dec14d918d2762492ca2283df277203ac0208ce30eae271c02a8149136e11dc78790710aaa36e20a4d017029221446d94055891201544c944e99efe3d4c7798ffd254e3fe226bc1eb04a604fca4b85e329b911fe2c181eb04a64d8c87392cf132905a601180dd017a4b1c01b942b03d6094c23f83e102764dec089829b09ae132473b91f929d6362c82482ed081605a4a21926089af008c05e92c70b0638e406e824f0fce00dca15847f07c20a6c09d92d703d6094c26993b124965114a2187030bca0264075888f207e17ac68291af171626349e68cd288ff4d8c1f0c253292e179a05ec24f017906ae67488511f1101661f08058817b008c01b80bd098e13441c980dd094e07ac06981ab04720ae423f813b1c8e547403885230db61404680447f81a607ac01180dd017a0e4c25384d1098e06ac11c82b903fa091c14d82a102260ebc9bd813b07be026444985a1070a03ac23f8d8b19be44cc6e08c5318c6313c4e3447f87be07ac12980d303921c0c6f88ce3138e4b6c89889c128de37046dc868b19d10f867bd8f8508ca3dd215cc037260a32546e3831d07be337c2b88dc11482314a11cc13b173a0ea45af8113013240fc44941ab806e0e4c06e81eb01a6525c44f8b5f00e20ebc15c823904fe00dc44f8071292e2d7c967918301ba091c0fe84d707c2307c23f81aa87c3148c5af81eb01a6271428083e125b62724754915d2099135e29182530e06460c0f590e701a64d6430282eb1666140432b83e11c82485c6738b24891329dc4c943e19ff63f346c988570af6370211cc1eb21ce00dc44f8071292e2d7c9679183027e037403f825301a60bd49d382971c4e3934a6e85651bc200840d585010a3a08e4a508b31100e08648c49299171d0ae65af813f02564b3c8c190e707264e1c6e3855b0abe4ee46f0831d0a5e00846308be90dfa2954280851d1efd05e69ac851e8187525c90340bd804607ac0bc80bd065604b487382b90cea32c48248035091102f60bc80c30992091c127802301ba07ac1f084d70276044c41482a705364a6c8fc8e7705da53ac6c5904902d20f7c33080bc89af07ac09f94970256481c29184d700e252da26bcca3071631b45dd916f10ad0f860bc80c300460a841279183006e4e9c8fc93ae8187008c06e81eb01860cac1f040c3804603741278247063a129c0f5803710524e1c6e391f91cee15742af8ddb192a365ca0f8ac701850f8609688b121cd05e6123824f004603740f582532826134c01a813b10524dec71c817905420a6c1f084d721ca1f448b78cd519762d1c66c44d7854216b41ef916f19c50f86a098035105238e40bc84d3094e31b4247849507c22e2c87243e19052504c150941f05364dec07e807f00da16b4a5b81370e061d5c10c941f0eae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x684137814480e701cc28042d187f215c2137c1a1291d07ae0ad827505d506860ad8329099e13241aa81a10222045c6c580c903d6066495988d308a2180a0f5c355000213440d0811102b60ca46c581170d7250f409d822f0b8a013c12b41a186aa132426784d102b60ca416681e302d6000434181eb07ba068413792b30a360bd4186830f03361ad48b69591225a0f441b9927f019e08241a79409065a156c2c592ed004e0d94898842b0ea621dca1a9113296a0e945188af3238e2b7a137c00103d614dc93f82d106aa133c0d081e303d614dc28d800109a213241ee826f0bfe23342ec45ff8abe18dc96045d986aa133c0d081e303d614dc28d86b50002134426483dd22da54ac44c8ceb22e114de0d08355099e146c0f584c902b6078c19484d1281215944668001099e0d541ee86b522da49141e890090a5e20fc01b928a834300040f184d1099e13241aa81eb07ba056c194819f22a20684a578537061a17642ff9409119a4e622ffd27f0bfd176695485d910362c8c120481b993a51d436b9115084d176619494090ab6371a1eec15b065211441ee8537089e45a435a912d23be1594a04952a87bb1144194951b0a36137c1798367048250240d18563234a328a120c427048210a20f5c5d907ba13242288355099e13440ad832903c647f44e28de127c644b42b2855f1a260bd4186952b06ca2c2c63684f5033607aa2ecc355099e13440ad81e322c640248aa81290bb206844698603a2da146a2ecc32902b647f4186830f0c06146c35a916d0bb253dc2b4855f07b2004c1004603861e056c0cf94af18da2f349c3823887bb07348b8435582b60d540f183dd2012028c945915510a2180c11f881a8c070d540f183dd2012028c87684d10992056c19491a3251631fc42886030a2e271409483df059a05ac34188570d9a1b2c34d88290dc2090c41f821705ba49a401381ff0c8615bc2c58753a26210ac43b87531aa235c46dc913f1a9d21de72a905b1d7a4e34837442b9f12404c753901d296a10aa430ceb308d2411a42bc32922aa25f434e91f90cde53dc10b832d03fe4b02301c6f723ca180c474847e90a30d540f183dd2012028c87684d10002095c40ec829009d206e36b929b2a7e0bca403d18b08210f768b1835589a2056c1948111022e362c35c80c906aa145c0cb880709a2132408b815b0652362c08886b901920f7408c88c5119a09d2403c13b03c64e4c20f910724f21574aa7435589a2132408b815b0652362c08886b901920f7408c81e322c20d5446682751c1615a420f43dd832a0664430807528e2543c1ee88850aba44a23f3c001121d1f465648c2d186249944ba478b838a07249ab4137826e3b823b9cf791fca1a2c7f446e98ade217c06345bba426344c2dd92e70afe52e41a746e387f6478a370c01f002608548a540a7800204f409d80a68dbf161416c46db88fa3372369c16d133519d62038b5e8cc30e8c97f464b827a192a32fc0010222347a325c0012b29187602286df267517fe02785f78002095a2f5cb5f009d175e40e8cce8b4f15cc2d3881b0bad16b62d68dcb1b4e0e846e245ad8b5a0e8c1d290868b5b40dc1d3902c8b5746fc8a245a9819218722b8c4270ea20ea48f44537802a006c98488de8a6712549af451daaa2095a280ca5904821b9a270d2c52462333a26bcd5515010cd68b48334887b3ddc7bd8f7f087a3dd2255c4e11fd5124e225852c891319cc26486a2821b18a4070810c88ff1a74311866f0ce231d2108c5b3042111ae8f8878a81ab42e406a441d883a2f0c61084aa843f20fc10f4457822e044401288c3198d107e09d81170222078c10f801900e6198c6f4421f8442087c35c90a68837256c04589e687c3168c4e3439580562c6a1b8cbc916de2ef420f895681bf037c5c243698c5a434a1a8cd991fa60e9480043418aba4892195ca950b462a5a182cd711ed60e947ac42f98d8a45e2173cf7106d10b7e6439060857351149d68a04849737f45d542479b7241c41cf9046847331cc63d41eba24e53220d5d17b17e5037e2ea8ba881a7545c53640bfa2163002050c9910142270c17c89ce81430c041838b44813f124c6f04097a7260baa02cc34506e101062c882068003027c9bd81ab039e000404f811101be02fc04b903f00821b4c08c832b0dc20c9c0698b9d26f2337c2af80a114be1a7495a8b8900b1028604f8001017e4de42af8119173a094c05080df03561b4c08892c30bce073c04b903f06561b84193838322d61a740f594a1121a1bf202ccad1289201620f5c329064e4a443df8cd881bf06ac04f8001032a448a060caf91656483457040bf800207ac06f9401017e030416f41e58aca35f20d5c00103d6027c08b8111072a220c940812b0b5a079204fc00103d617fa025c45708da417a000c00114be00040f58147280208e4025809f240d012e000823903d6051ca009121028a538c12786e310ee01fc01a91012292094c5288247297e01c46518c8126f60a6c35081ab22de0bac27a804b255a2e345a889e708362f7a123c00103d6051ca009121028a0a84a71423983d600040a39401076a027c5af404b9fae36447a88f7d1f96012c77842039fbe195a0d5c6a122de4ab42358bca82d3197c35041618b2a0e3a0a4cf691f4a0a048264137808a35ea06ec12715a5036e2fa81db2821) (ReplayFast.packedGroup 6 0x19dc08c85e3065e42aca1b8b068cef055c0048a508bc7051457c867702ae078c08c8197030a50f457590ab0bc64f741a58b0795a23e8a2f1c9c7009e178c528906516d52be633b8af895fb068c1c54677828a06643ac449f89464cb433b944e828304bc0f190bd0282044408b8185009a032453b849f0aca45d257ccaeb286e2e3234fc66f0d3d2bae0f19100889311241d845c98b920d3a572cae304ad2b7e3f687328b8b17144908adf15ea48fc5764ae38c16090a570d0d9199d2b664cd81d903ae24220e0c925160e2b8c91f8afc814f07040534ad38382441a255c1c1095514ce0e085328b7707042dd41618382058222bc1c108ad29d60e08a7481e30704078409f8382027a563c1c116fd1b960e086e4828307040a04abf8382341255ec1c129f517f60e085fc92ab07044aa4499838212620c7c1c1031d28de0e08a3695530704ab943c983820f22552c1c12ac92a5e0e08ae4952b07049114a89838247aa540c1c1167129de0e095a494e707046c1449b8382126a538c1c12a85297e0e08fbc94b30704a0e4a57838250c252ac1c128a1294e0e08e08830f07040c345c78382171a520c1c12a7914c60e08530946b0704a764a3183824d7a50bc1c123f927760e094f2938f0704a04418d838206324e2c1c11b1523a60e088e8834707040d14595838216522dcc1c10b710d3e0e0834e835b07040d649c38382420a4dfc1c1138926d60e090489367070451a486d838221b24cfc1c1192925ce0e090e481d3070407446e783821b9a0eac1c103a91f4e0e0938082a305443e941a9874e06a232ac95714e6022c4f0444987660b62191c29f219d08864b98cbf064630a20a1c0012716267c9c38143262e31342249466828707040378655134a078c05181a1023226d40a1952d04412696000938a933f00049df499585420cfa4c9c0470db10cae1958a729323075c97c498d92ae2f245a78bc50b3a2afa4bfc01321d125f60d0831492d727244cd951914dd257e36a93c085f350442d182f891e7022c94f46c18382078c36044f1876e45b207dc0fb09e242c2463c2ab034d22c611591408d671acc18c46f9872623ca120d27f28e2090226bc00120150f764588f41044a39b20e9c6f90a95073e4af84d7133507263458ec08383070441483dc838325ac0e092d707b9070689192b907ba160401f820125960f740e781d30382072452f813f02260ea460388c690a30fe4428496b80024ae2487c00112390f7602783dc921b123c97748df850a4ac2469c68b266510a60648428902b011446186891029230e1d3886a902b2054767489987d62262458c2270456380244fc3a919d9226611585b100ce45049188094911f00bc01580331a69221671b816d1f8d220e028889290ef457ca3893e31d6900362bc85b3199e2064875876b0019215e16785da801b18a40064593806e46da1a2c3450b2513fe4ba890109fe25fa06bcd571aee373406b8da4864f4e541934851a79243cc009801528d10f6603a80c907b1206e14c93908fe70004055478b800236ea039c1d300e5192e0e3878a86e70dcc3254661805a1982281c1191a5913e628184f8893706f424d47c7800233ca1a1c3470685031e30380c68eef078400087768ea7222c5cd418d85420632193c3271d2d126e0e6849a85ef0bdc57d4715807a42fa388c5c514611bf63758be28d5324dca1744a18b824b2cacd449f8942127c2cb838c8cbf52a41b5402380462a6231fc581263d180e30186ed0dde2dd2301cbdb0dea2de22ffd4370a3d176695794ce8b8b248404589a48ae32e045ff82c1165d14de0ae83c7081a2c2c209931d1005146e022857b074a1b62280c39923ea1c543f9443d855a4cd43a7871d25fd10ae1d392f1102a4bfa20fc5230a3e0fe402fc1a712d645b402f43319a7236741f28dac85b70b6c4cd422faabe1f1c67e40ad86e608bc32580ac85d71554777418b874a36ba056c18b054208bc9bd80ad1052497c01a928903fa4a8c038829b27160bac19886a107262b6c52b911d1e022c2c20f89c92a8e55c438890608663062c117925f006a4a249bd80ad0d4207f49518adb054201c414d938b05d609fc6658d0b1572368482640ad845e497c05681ed00d64e2c711937b009e095c121955f0c160cc49dc8c76883f4ab455c84e886630ec419840ad815a0ec49bd8331869610aa056d101045e497c03580711c460ed4056422f8232062a09ac135056907ae0f5863f1f7507ae0f58faf08ca3e3a0f5d09f08c23e2a0c5c1eb271648942ae818b00de0dcc01a841f115107ae84c819503d648942af923b276a1d64122825126f60cc48518b1114762ac44969265162507ae0f5909903022e741b98035009e095c32f8c5c83d700d428080a900e20dcc11781cd26124dec84c8197032a062c19892250abe2e7435090ab220237840f5833511a210f454c82510eb209143e84501a132062c01a809b115110ae3508d0b17c50cc601a83311a3e047a198c3310136062c253803511510cc69bd8195032e062c0c084a7244a157c5ce8373006a08bc98480a9039a01c46969155025e45a4350842b066a234421e8759066110f652a86fd087910ae17e82ea86e70dcc1eec001256d0dcea708355a5ae013a0a9c6a904be054a194cb1515b20b0457442fd865206ec0e3815b16fd09be17e92c88343)) (q (ReplayFast.packedGroup 6 0xfe428b83a923ae146429585270a52149460884a518690d5663e80031cca065a144d37b0005065e8eb8cfa81cb18b4072844482830e842bb835c80d31ecc1de400d8a5614a41bb4003801a3454637800300d2338423e828880d30034637867506a9000e1aa800d18de000c33a8ce080070d540068c6f00d2343468a8527006e050467d8ec306ae000c63e8bd719dd050662f802d0af2065c1bc835f0f3643e40a0859319dd0de601b83e306f1065e0b5819718fa1abc659864101f231e4a3c8bf307c633ba1bcd1b719dd0d5e01980370a4e3b0c3ff87c900060f7c41a8cef199201c48778ccc86ab34540348d0d0af2340c1aa835719c20fb428587ef0f420d7c0168c5e86af340c1aa80691a1a00346378b5f07be0ff460d8cee86ab34540068c6f08f60a260868c7c835f06541b9410d800202b2006c0691a2a14a46868579001a340c1f78ce1021a11b467f81d11a1233b462f83791981043668a80691a1a003468183ef19c2043463e8589236614ac2938c85199a05cc6058c290a6e281a086c3ef19c2430423d81af19de0fcc29285110fde207c4238c9f00f6172c3f8883b02de00bc2bc884d021a155c65988b126923332006cd1500d234341aa8cfb06ae33fc295800d05123384428882903a233bc1c98ced265e34247f687b085130d5467d835719fe01fc29385290a4a0d4c23e86bd09be309460e400d9a2a01a4686835519f60d5c67f85790a5631f407783fb199a08ac86d8cef10a251e4a9d8ce11966123c1f88289001a21dc64f435787d633841f8847106ae34221f5c35519f614ac294852510a233bc2d883eb265e1ed487c87e1103220a41c988b1199a0fec63e8475097d0fee0778c9686ab0d5467083fb19de12642298d0289330fcc635445387f22d7a1fdc35519c214ac99787b50f621c343d48ec308b633fc4148d0907260ea41ba8cec86ab00c41f887fe835f019c295852707d230fc363415786aa055a034cd15035e12640348ce118de0e4c2be878508a633ba034c499072606bc03483a918de342467683750f561ecc5af83df07f60efc677406989320e4c0d78d150a5214946378cff00d20f7c1fd840519de340c1df846d1b561ed2034ccff0b02126468a863f19de151c03486891a1101a61c985290a4a12f43ee90f900d24d1464f454788ea4e7463e44998bfa33842a38d150afa1ebc28a84771a061b8c63e85470f5e34542be851508ca1e143958cfb09321f3ca2192b48faf0e5c68444998c42187c24c87cf9a120e5c67647af835e31ba395c5470bfa06bc3958d1486af14a42928689074212f43ef83568e5731bc6708cff0afa11c428a45478a8e33ba371c5fd0a8e06bc35e8d148d8f149c29283e91b1d1afe3d0816f20a91af66378cef19c215f423e85148bfb151c0d78d150b0231bc67785fd257a340a2fec5270a4a0fa41df87b50fde44a463e847b1b1d151e0d78d1518de114c3718ce088a716fc1f78d0307fe114a1f7c5270a4a1cac1f78477285914561f283bf0f5e33121ebcc6f1a060fbc6704355a1ae0dd20d7c00106aa06bc68a83d70a2a179c1ef8c9f19de01a487c879b1be602b463e45158bce102467043d786aa490a0dbc39706e906be93d82490b9e01fc00083d7035e01bc2e091a71f6200dc7c641af8d8e14ac0d781b70d7e14944b490dd18290f5e93d800100fe173c363852b0a4e06bc0db86bf0a2a179c201836707ae259c86e8c128a2b092493d43d7926e1ad400091cf27ea55b20c0c03102af15ec995414187c60ef206cc21d064e270c2b18569025a531a06bc3d7030203640a084c302ae000406b851502ba32a49a987270d964fd427780712612095c8b4927f1af1035e0a084c303c60f5c06c854701ae458c4df454782ae179a06bc1570282130c266818108ae0f5c06c84cf094e000406b85fd0cb65364a618547116a4efc2c391fb274a438c07584f51fce52f41dd45fd82ae050426680d903020f5c00480d708ae438c5e687cf1d51035e2fe81e302ae050426784c3099a03640c083d70012115c253816b0002438c873918311aa067c27a86bd0a8e4a2c14b82570776035c11a8bcd1ce238141998ce50a9d1af6898934706ca41fc08390388bfb03640a084cf0cb60a8c46a454ba4fe095a22bc00918d90f5e0ab85ea86cb3b045a9934683030504266815703c6130c22b89c70ab60d940c085410a2a068c53883d71a92000402788f088af078c06c918087af2bf41c4886d02b61f5a1eac001197106060f1854b0d9603640a084cd0986055c09f9163230604ac8878c7f1902158c2b28ca3013e13bc88a40d982821334267815703c6046409d943d0cb603640c2818102b6060c0ae87590bfa1efc17b8fe881b3055c0a084cd287a045c08881190986133c0f18001138a032457c85150332065c3ac8afd07aa0f5c440845700ea4a1406c8c6d0cb64d1c35e89cc87af196c00c83d71636445c5854b1b809e179a1eac14115f2065c0888117000227140648157099a50f426784c3023206643ac851507aa2c6c32d8c6d268e51244e64b1b8cb62c2e3df8a130385036617b80d9038517f642085fd1c912be600081410222045c4e286b90e4e486c12b46778a5a4e2462b41418282055c2f1cb5f0769127e35c82568283320c28a85e3025e050424f45e38cee50dc5e685e317c612b45e945e3828a) (ReplayFast.packedGroup 6 0x3a3c7d145b78a3e103a03cc0c9004a01e43a841698ab615940b4447f8dee11fa2d4d1250f0610f22c9c6990d3629522c7d2ab00f301e40ea45578c7216e22a9cf451f29111e2c18a53088e4dac1a7454d874a00b42bd874f218e1e8c407835b0baa33da2a5c6ef0dd629aa02ac0551531151e213842901da52ea005c76b218e0ab459b800b0081072e0e582ff800202b40a242e78026527a0e5c1cb05fe1d649fb911d083a07b40a3812b039644740a2912101d20cfc36782e68a8b20a452845438076051217fc145007a29420e5c2ff03962322173ca511b620b9c5ca8c8085ff150c7d182ff028a44149bd87231fee3d447f992a71de1150e0f691010eb24fdc20e42ff8a864fdc17f8be28a8707b419f86cb0446440c0e282ef0536051217fc1ed05fe051c0f6833f0d960714096812905de42bc68541cb848a441408c93f70cb64d1c088956b0eb2000488e841d1f463fdc0e58f6f17ba29fc140892115ea4994557429985324dfa29fc3a7102914de1d38ece8a5718d4a4940038b6e000a0dbc5750d16234c14781b68a530234047899a8a4f557c9de452593e634fc4cd4519800209da28ac77705a62752288c66911751436147828d1d81142e2098b5e89831bbc62444bf81ae266a25ecebb1f4a41646d99069179e41b2004c3a90011129610c853e88f30ed42a68478893300bc0158d3288f3179c2028ada88b71b54930404b8096416422d906c81330264037806b15c911d675f8fa91b6e3c347b6810b80560ab4070810a88e7347c385914a8217042c238c46d0e5d11be38b846da18e1dac989927088c70114384445f8636446c35a83cd23dd1176208911713e5114e2ad85632a41111e1518a9c888b4c5430f86211579110e4be831c88832e74027443d829e082c4a843fb896222ea1f9c8ed194e2fdc2548bfa87df114409c81a687db1b2c19e82ee87d707b492643e989de518400b429f8c6e0a7ca3640d581aa4ce21f2c6ed0bb10e861f283a3074237221f2d035074e36921f1d34716522bbc5a7825b1edd0f5e0f19412877f0a648a343bd8c6e0a6432e43978cfa1ba21bed0b911750de6008801911510316062854a8007000c413437780061cb20dcc00303710dd6001871286bf000c4044357800620121aac8b5274a4e1a10fc1e315a6087a144c1e32306067a0dbd36f0c990506000891281ef23840d990d481cb2f74066d515179901a631985b8801b0ea490a4003800601a40068ce08007000c066803718be00b48ae8d091982323465983a50879003600180cd006e003444f921480d333fc68480f700d211cc01985290a4a0e849ba814080d3338407b80cd000614a429287b70b0a00e4681846f01ca0e4c25f87dd21e64b5c84a90f907be34341de8cee801b000c2c3806919c21f5c0db87a7101e003467d806919c234242c7915b0d064b5400141b780d206dc670406980d20396001858505b20332034c0cd0072000c2c283931a120dd496b90d1212a1eac68683df00d233ba006c0cd01ca00e400192150512317c1c987b10f520032072c0e519c10a2600180cd0f6e340c2c2852b25ae425468693a119dd03961aa845f08ce0d5c14480e486af31f406680031966340c14f938286ab0d543cd87a7036d0d5629385290512110c22080050aa61f5c1ae42898f961ea40dbc1b71a11055e06b8e8c819b033407bc28918f9033663780cd0062149c29283571a1a0fc407b8d0308f21afc98c40f7819a0d5c686857b00060d5467d863518de14ac2938d0902ae33b407b8cff08e60e8428a8cef28d64b9426f844706f62f1207bc3571a1a34240ab8ced00060d5467d8c6f019a0fc42bd863506a614a4292890d091e03dc972876319de10443c28bf5072615042a18a3082af31bc0668031072e055a1abcd0906aa33ec066835318de149c292857706ae0f5c681847902de1e7c6614357819a15dc0018c6f06ae33bc3c283a518bd0d5e1ff85bf1932007ca35435598de0334001846718e21f3438687b30fda1e844168d0d06aa0d5c1f28cef0b7e484a1abce931a110d56293852507be0efc67783ff1b1e340a066c0cd072620a467042d1a6d60d3c98a4197869e4b9a099c2a3173903361448c6f0006338463e8133019a340c0b78197260631bc681816f032e000c29585270a520b441aa89f913ee13042a2435598de340c0b780030a4e14a40f8937d13da282467783f30a8a3434a078a8b0d910b460b780030b0a14ac294852513e227ec50583e907e633bc68685bf0c0249720cbc0030b0a14ac29385290a4a065c1b182d113f6284450583c70702200a168cd03000616142958529112e4b5467d846313ea07c450041978a56149c29289df13ca319c4f140cd96be20a40018c7d0a5614940cb80cd13f63014081816d16020a8c66640cd87f2000c2c280cd06f6109c2528635111503361fc80cd06fa0d8c00185850a4e14a42928c3502ca18d444582d0832f000c29385290a26065c0f88c1d216233ec22e84cd19fd065e001852b0a4e14a44fc8c03099a3034081816d15fe333409781ef24d904ce0cb8b5f0006161429585270a5214945ea83f90a2e14641b18c11186a3ed42d4813314cd065e0cb8003054606920cbc16b18fa0d5467f83571a062d7c62f83df032e1fac3d3800d03a233b20cbc0030a4e14942868463032d0d5e0018b5f17aa))) (q (q (ReplayFast.packedGroup 6 0x13b420b8a96831f1cac1148f30831b06540cc8b9d031a31b442084171775032e02682510222045c08c81e30d064fdc0cc81950306523c26884c9035a032457e937b24922e740c78c6d082e438a026c04d043e032ca47421f8002046422082568197044408b81190276134426480cb045e0d0410f421d834209ba0c7d07320de395c6db90450aea20820c2c32910560af41618b3e809b01341b581170232078c0009249015a06141ca81190882044408b800104ae2e7435c80cb076207144e241858cb62fac09c934710522b447cc8fc11c3e44c47ca8d87008e0fc436c404d86d6046432d811703c60004026812f17d6440424a9347057649245688829015a03067e08d871f7e3ba47ca8e1f07e2146a026c04d072a0464088811701ae000492480ad0882030409d883f1f4606140c7807b04ae2e746048252831f20fc0e291d50bc5061608b811929ba156c10040c18222045c08c81e30002051c1d4849f286a06b40c79009082e0bdc671404d872a0ee409d80c108a608748c691e7072219e402685028183035c08c8ad5000224740ef839507720ea409d84a706de196c08b9249043a013c0568641094a1fd43de8c570182105c4208be68183044408b811901ae078c0c28199031e068c540888104ea231403a92ab2146445c17b80c0877304645ce83b5072b0dac08c80d709a610748558b0686d7035c1c9882906d6134c528436b872620a4a10839304c6046408b9249000202b409c812f04020464088811703c6156c2ae8a77145a087c0c18d9e84c70e4c4148c6c84a7384c1f94233973a0ed210ec111022e03242d086c08197032c3314203a12234947d1404184a61844128804f088207ec10e8263072a080c15082a3052e169c1c98dbd008215cc2d783b90d164a9c6e7802b109e21546f781d11bd5080e1ca81fd03f60dac13f81fd03f6094c30883932b12080c6a18d2b1a6615cc67b880f10261dac40683cd1a8a11bc11943cda2ba4b546978bd11a7508ce69485731a6609fc1548d450d163324125864d1a76069431280f90799080e1c981fd03f61b4c020857304061c3c2b9823300563b042d28e9c8e1f37dc6f385a58d1623541254203872607f40fd915d077216946f388d512d6460c10143b99bc6374401582328083377c6fa802b008a017411987170aea431c736804122ba0ee2369c2a724fa2d0c2b985af08de379c9538e028b5f37dc7b785a5855a1d1a237c68b0232092a1cac2531ca9098e10e8441009e09442d2906f03f6098c9d3915d26f6094c46b846f1fc9098e6da802904fe07f40fd82630b5e0a5c3698ebd052e07f40fd836b1ed60e4c13f81f901c217ac3878f0b20d2011423d816f07291c3e1c9802907f23c2c8278045068e019c38446d39e263dbc7608045055a038423687170ee201722d7c2531fca1cbc75e426383fa4d8493e934b1fca3c2c7b582b70456098a2d2c21d088207ec12882530b5e16949d3915d26f6235c2378d8c8b4b36e46ae85910c221a2c2ba85a5101e002cac48db71ae20a5c3cf8d8c8b5f11042d786d30e1e0a8c787470f84a61c3c73982a71e1d1c3e77680fd11aa154478646d38b5e00a410e8441009e1a2c2ba870f10aa1e1414b86d28f3f08ac55647859dbe3c0c42781d11e0d1c3e10e868b0b5e110438782a11ce51c3e22086d3ab123c34556822b1dd916be22081fd03f6013c30885af0aea00a43b882328b5f013c22081fb03fa087401485af06d601141c9805d0e2e431c99a82ad20e645747b645af809e110401486110ae6169c1c982328b4f07f40fd836a8aa308ac369446f8552460c46a8c6912d50f3663c90f285b30384156846e84c70ab4525421d888207f4027861105b220a45af839307be087415393611ef23eac7718fa71f5215e43878550843b013c128824908820b644148b5f07be56241c9827f03f6184474883cd1f521e147bc82971f5615e46bf8ee31f4e3d1c131853f0b2233dc31482cd1f46169c40781d11e423e5c10e85af0689098e7d58ee31f4e3d1c2bc8cf701c218a4a2b82628f0b3a4412982f50e5f05b4115872d91aa266a1e6c8d704a64e9c8ae931719b63de446a896a85b33854129c5eb05b2026c01b8253015a2e0a16cc251006e094c944870b05b24ebc0278c1911ad0b6601b8253014a02ac944870b015a013c60c840711ae0f34178896b028a0b647f184cd04410b662c482d8812f529404b472b9c86357c71f400b850a002a386c6cb12bd192e095813e8a6715d4469434583ea0d12255c6cb0955007e36a85328027004c00f44c18de6130231cc1bb0c9507360e3870c813f073404f449b8c72126a270c22909c1175e11385d68e2715a455f44ab8dae12aa299c6cd0a6502f60b580bc814f157c6554035806a029a386c1bb14e9027e0de809e8def099415a463188be0882034c63100d1065ea218a53032d1b8e51989228d7f1afc29246c78a52245c04988fe8d7f14a404989048d7b3dbc9358ec08d5f022c8dd869ba25e4a7a284c509140d1a664f98bf917e519f623d846102ea06c4245467586124702265c4cb08f119a60f69412803f007c037914a81d751149d680ea8b83170466d821c8cbb463433c93b48c8319045908ae7057e2e9a320cb3d15ad18ce19b91cb098118b619b91cb178d18064fe8a188bfb21049688e4887b751d489683da8bb3) (ReplayFast.packedGroup 6 0x406401b8f89009e371c7088d9d25363be45e78591008a404c1038f59252603e40d390fd1a6102ae1128e370156043475340ab9b3a089471b80371f123f1c146802b07de406c0558ef908e240642b9802b1f1210ac80a901d136e2f3c2d2885520260a4c7ac40ab844a38dc0b580371f8e05c480b91b7201a0fbc80d80011f8e089471b803702d61c2c797822701560f7c80c85731f120a3442b8ccf0bb63d6441182fb22ba1e044db82ca87df089471b8fc707de05ac0b89017000255b21f7c2251c6e3be49638f89005600dc7e3828d07de11c68ae8f5901c20ab4238932087df3e2480c802b01fa40744db82a90aea2f3c29f885520264054149c293200d08962d3901b0b063e247e3828d20320fbc80e89b70aea0894753927d1eb2169477c42258b4e406c03f8fc701fa22142d78f2f044a1cb22d7c583009e4eb21f7c07f0b4e406c6ce912b0b063e247e3828d009e4dec75388850b5e4c840828f5901c60a741f790128b5f01fc89587330e424eb42f38f2f07be30aa2d3c07f1f8e08ac77c85a71d4e0f4c2a845a7a03215cc7c4828d26f640744db85a51eb20a6c51d45a58c52002c986428d851e0a3480e937b1d4d112e8dd87c32361034e0698a7905f229a4a05844b01a502fe87185a3017d0b46529857f05a1159e25386890d422ab22b0c68b0e0d11a6838905b08d23af229bc86120790d960008bdb13ce256c5bc8bdf06ca29f21d5c5cb0755149625892648a3727ac038943483c307740f089128a1301c484944c58be61312281d1cd00b913de0238708898b1bac30d44a5827a03a224fc01918ed11fe096846285af082416b445fa86e2a6422f8245079a1f4222fc45f27ee07b437d824511f6280c0ef8c310de2266c4668ac90bea02dc93292270ada14f45f9925509ea27842578a010fb218c222fcc31286e091422f446f9d1a192a22fcac9119a05ac9fb82f5153230b44ba91c1241213d4859822116b61d2422f446d809a2322231c04d22e1115e844885e8883100c0554427935a26a427b89aa8847013438a4275891e09d21f9c6890a6d0f8e80c8ef9267636721eec4cd08f10b6e0d282da87a7013446a43cd894e045a1ddc3bb07ba38c21e5c1ed19a10eee1ee8f2c87730ee45aa8d7487730e641d28f6287630a742c38efb1ebd0e56156846d0ef5081e14182ad040e431416343898b0e0a749bf436b87fa109a1b2c6f303ba022c656830711c21e54a0281b30e7a129c0ba80fd02890d4694f8561216e1a3c3fd88ba868712dc5e6434196f6091453f926515850cd60a7911e8667290c34a8a8c8653069c80942f78df62a6a15ed3af1e850ac626286a085134fbc284427587120e2c2b28e9e84df150c924425d898e1142076c0ed009a047a10fc5250d7e1b8a0fcc3af0b021b249b58426835742cc3008b16831f160c52a40f183562a62031c27503e604fc09581290eb2000406b806301561c9c89b84cd1052133c2618251048a063c18582a303f652dc29080d9112a54ec1e8838b01e1063e13a91830eb2000406b8063015644dc26684cf098607cc380865b031e0c6c35a8a3108ae402c9a38e58831f035c03185210e4d03c622b900b0a9e09ba031c72709ea09d489b84cd1052133c26180d700021d6412881f30e020f7c289818f2ada347c7118a39116a00dc849844f2512018c95589b519464554640834318da091410f934701e20d947b78bcd03f203846a88e710056118a10fc275226e133441484c30002129c3ac825105ea0c2c1dd898d1aa20ccc738855523b5063e13a9137099a20a426784c304a207cc38090e7031e1044a2294430b061a0452a418fa26e1334414821f098609d40f9864b071631b48b187010eb20944393824504ba144c37290e707be13d426780d70002129c17a87e50ace0a241858297077626346a883331ae6153c738841b0aaa1a2c0c78e0485134d1c07883651cb23dbc3888655050635ca10fc7270a2609d489b84cd1052133c26180d703e61c04873813f22c604a44df864b1946087c1e58c6d16a6508437c889308460f244478659173e0b345098305227e38448cc421f83e644dc26187270a2609d400084cd22c626fc09f8129099e035c65183cb07fe20a4449865b043d09d689b84cd1052133c26180d700021d640f9870126f64d849b1899500760dcc85f81570ab61be410fd3471cb219544e0901d1b7241cc10f8f0e84df00048058ac913c2255c5e48e1913222f2a12eca412929094e02692468153000405441958bd6179a0c6cb5f075d060e02694648247035c5d24119809a0a2208bc04d0289044602688688197158c1e9404b80962fb2064d29b08fd030612e81230561013602682450182013408c80cb0cb604440f19225173a156c2af80c90332060c18693b52156440419a83b507c6271c1a540c9809a04645ce83b50395030602681190196196c08b80fd03c60004064833f031a49240568723173a426c0ca80550d7a030412982811475094e77b90031fa640046cc8e3106a2087e6488180832b000405680c90232045c924804d0276078c19f818d0e46426c4e18d9e831b078c026833f0d9a479a064c13b009a046418680c90cba0aea064c11702324924026830d0232044408b81e3035a032409d8183032a06640658251031a2fac9128b9d0ab615742af860f22d21a0419e86e70d6e)) (q (ReplayFast.packedGroup 6 0x13e461643e3830e0c721c7c5630ad20e3c94640ed807603b21ebc04117c106062b98353279e06043ce881107ae35ec6c892f11ab50f5e1a993cf028a0fc42b986d9008a3bc49bd86971ded0ee61dc8f5b1eae0e7c6b643bf816206d4974436386c62f721dec6fb09110ec659a8b09057e30ca1cbc267112509561de8255215d0e5624a8dbe870b0c145a98e8314250e062b9802908550d9615182a1052e36e46a78e831ae10d8e5ec8bcc86a301348bb432980022402191c3f117e50bee78e948c858b4a4c87b428da94e119423e8eb8835306a46d8404180d20102140c54d2675012e17d82c9058900b670a8e5500960d4c69c92111bda00b42c8804525f61c5c38f90c7102e49c4691915b055a396434191fb1c0d02ae420841717e5012e0db814526f638dc11280ab0096395c71281b71ca239642bc8e150d1a0a3c69c82810c9a20dc4088e5507e637b2140c6290c4e381c727829b084506de71b82810b120c8c72c82250752391469c8e550156389470a81b724fa0a32140c323015638dc14f8225075239142638e251c0e385414092331c9e1db46f643239c6e376419181d11c8a00fc69c8e551c2a44f438b90c722ba37b46288e06864738dc1918d3910520ea47228e591caa15d471d8854864700ac69c42c785f60b1c2fb43178dee2a9209ac893052e04d2162c53901ae23bca9280c3027207bc06b846f058a463400082c7062e0c8c5bd82c3177e0b0c4ad8bdf083648fa191c0cf2abe07348aa431781ae0004163927f0b890b2616380c30a6a180c164813905f600048c682592a4a0c5c47783650646557c1048329280a0b0c578432992822dc45bb89cb19364704782929909ea141c5a08b7323a22daa191c5c5058625045bb8c9b06a22db218bc47f01850bee0618267027204b422991e70dee1b74983959d22be0beca1f888285f7030c8f386d50d9a19fc0fe83968593030c55b8ac105925014177c4b715910b260968463156e26741838a22858f030c0348932858b0e3c2cb91e6857b15fc0348aa1288a1aca158c393105106a60d48da9073636d20f5c0d7009a0f5a088c1eb17e5029e14b938480d320742f5804f0bbe178403488b711c901a692980a704a201a2053c4050c7e187c31080a718ea04441d4867b08b61662034c40504920884158806912d63f8a124c409080a0462034c2b10442188430f8111098e2aa403482490c42187c08883a9080a177c2f0947f0daa336c93e84bc8563088403486210c3e04442028353015612f42638aa882230b1415883b30bbe478423c8363081210141c985e12492092430f862104a201a42dc92a50a62165431d94f10222452415e82c6858b0ac41d98363080a18fc2f084eb0702155c9f842b1880a18fc2f08249058a473c00b8f2705610b162f084090bbe1b5c12891e10d9628d423c840507260b149888111058f088418c896b09d10b162f084090bbe1b5c365825123c228d41248479080a0e4c38682b128465424088822109d21d5caa3824b096e3eca158c3b3070a18fc1b18409249205146179512852724aca068aaa82d3060c09e803d03c607b40dd81690a920a4c2c283230562108c1f482c522b232dc17742c584420c5c4de8fe285630a9c149c183027a1a820c1c82928ca20a426886a1030600f414982a7133d0a4e41484d1224105a641484d10d4252642c28293007a01341b683b322421d44153852b02d23a34a40839085275194414428d8c52381a0dcc14f037109de20e84d31f45095e1d2800a82931b342488a58822b284c23e8b52819340f4232904680af15ec2bb906e805f00bc6a680291bad00be015802f1a6d0146379854b14d9012e96b8581236618fc08a937b00024e7c01e8b9d24fa012c02884cb056247e40649443275a015c8b5926128be08847298b4d029101469cf805080970ecc68586a11866012c14694430c7a155a08ac1151fce3f942b98f790b124dec93e8fe90ee6428c7a785a51dd904567f283930b023de49bd927d1add015e93e80eb275a510c12b851d116625aa028c58924fa4d945af937b180e4b5c00083a9007a09dc2ef86210c3e094412480570daa51fc4b58f27214242b4028811480af336c2e0896b022a42b400c805680d3160432b806926290a36077955722d1093e127845e851309fc9d440ed853603b2112c8290015083e0268372840f0a2434c411d80021c2a07cd1a71dce2712056c03d01d902ae642800a80af4284028811c801700040568e3701563e2402b8ea726f64d8415093632032367480e89b70abe406c77c800b1eb21c8c94993b505563cbc166933521964cda005c2ad050a002c3bd4057815a38dc7c4804f2032367477c820f046a095c19780f91eb20a0c15680570efe0b1207cc32f203202ac7c4829701f2081c11293a70c6e005413c82ab266a43141644225a032407487e8bcf0651083e6ce8ef9008a3e2480c80ad1c6e02ac02783e30e9e1d343a5871d0efa430c461901500ae3d6414b80f9041e40741488bcf058e231c809420f815a38dc055804f0762111c797820f2035081e05582971f1238441df901c81f302ac34183bf136d015e022802f0e3a015c02e8735050603841ca93210b46022c55540ad81563e2445a901d136e00040568ea7052203e414b8f591d4e03846ce83951df103e600080ad1d4e02ac45a89b7203a) (q (ReplayFast.packedGroup 6 0x6760f9819526ca046c28b8069288606748b49445081610141ff931504f609dca0b8a5109e6088c5f182c70daa4ab41e58245064d09ee8a48cf910b907ce034944322d20b440f984d3192e14620f9c13b032a0b449b2811b00d251141ff84d1253650fc8fc8dd482cb06541ff8069288a005400d858302c9067635a816722d214fc277413995ee2c4c30f849315d10046137800380d209ec0348003032e160c9b2924924d21794008955f0bee0bdc8b1838e800707ac0018139033a2e74509419da6ca2e74a10829116a504e6001819507be01a41379445032e106458a865302721d6439381f3080a102c1ff800b18da00b41b3910f052612842d18f3920e2413c96c90f90f3637cc9b281c8827301a45898069085e09bc25385cf0b46185c41787fd16224a745628506800701a40cb800302720acc2fb413980d2510ca22819704de0e542c192c726ca17949b583d91a321d4c09c819d067a1c4a1cac19508060ffc08c4003832e000c159c0cf0b060f62001c00300d22f8437e826f094e173c2fb8727158617d430c882f0ffa2f7456289e8800701a45f086fd032a0f7c0cb8419080a102c1ff800b005a0e649a380310b9e3eac688907120a6167c343806706b61e6c87c83c10b6a000a13dc57f0b26196a10fc7f3043d065e30793650b06492413d92c7005a00445ce826f00d24daca1d818f0c2a065c159839516960ebc636846328ee194c1cc427ba49200542c180690d9a1b3c93494430c2a266413d82bb0baa17da313d5670e85183e31388290c1e09bc267864d26ca183c03181ef01ae189c13780690b9e458c8c194c3142e31b456888ef2a520dc2329cd97063a1dca326c0691539183e474819507be189c5ce936500160e1430794b51f563d1c1458e908c1f09bc25380690b9e2f843078af313de2bb2313cb9d00d2492400886528c2b01a4a218d588bf301a4a2145d580d24eb4a2281c50566281419e8a548b8b168ca03453f832a0ffc8f944ffa22222ea27ec45122d60aa210fc21f0059044684b811089bf385c7358e5e89b31af44f98a85011614fa230cc6d09ad0b4603482d0888f13641f9443d90a6106e0d9927287b301a42f2936b29610e6620d8a7c819303241cc9562878701a4a21858322c6147217cc6fb0d45096e146800a846f411c23e8eb284173c3c23e8e7283b32d7c6d1891f07fa473a0e4cebd030f072474840d9830e19ea060cc5507b2271202dc4df265215a462a95871389012602484470181012606080491096200427e869309f211bc02d86ed0cce1a442ab864d0d5a187c18883288183116c27e869309f20bd4060846f01b2349c2d740d9818211bc27c845b0dde012442587db09fa1a4c33382f501b2129c2638d9b0d22117c2ab846119150366060846f09f2016c27e86931f450306024884b09fa1a4c27c80c10b5e13347d181ef099a155c88084ad08bd030622d8041092217e425c85568177035c18e404989fa1a4c27c82f50f2e012422d93d90f32076423780d706510126223846f0ef213f434984f90092187c05d833d018216bc263845f0aae19349318c2704b6212419487fd0d59030606082510921030617c83c303b6177c0f4832881773e8c02dc4b70aad0126223846f06220ca4301830b0bbe053c27e869309f21de406081db03da1e243b482f504a2091424885cb01b2082c21e82370092155c6b191970202189c312824504a2172c24880bb05f2016a12dc311061a187c12d85de888f13f434984f901ae094424882450b9617d43019137094e133426185570b5e117c2d184210c2a171436985d50616111c63384ff0d311b4e27c85af0b46187c32d864d1f7d1a4e27c82bf0582187c22d86d309f2094424883110652200441886e308de09142e585f509f21a4c92785ae8dc71ab42ab46d3857e187c18585df06220ca40a782510922180c17a86d3048a172a369c7890ed2082c8b382368883077425e400180021102149c0010525078600081e08a13000428446c7800234c2360c0011251195600086548d7f000449a46bd80021b1a28ac0010a29087e000821e88e7000423946b780022b6229dc0010a75070600081c0839f00040e746b380023bf228ec0010a390dc600083708837000420d4699800230da34bc001146d1a560008d1e838700040e144ff800213fa347c00115111a3600089068d130004725467b8002388a33cc0012125198e00092348cbb000494442d380020b4a32cc0012611195e00088bc8c9b00049f040a580020292068c00101a118fe00088708c7b0004437463b80022192318c00110c5189e00088748c4b000443946218002249230fc0011259183e00089208c07000448c4601800224222f5c001122d179e000893c8bc3000449d45df800224fa2edc0011205172e000891a8b8b00044b645c1800225122dcc001130516be000895c8b4f000448545a5800225622c2c00112ed15ee00088fa8aaf00044ba454d8002251a2a5c00113011526000894e8a7f00044b145398002256a298c00112dd141e00088f489fb000449c44f98002262a275c001125d132e00088f6897b000447e44958002261a248c00113111226000894888e300044a6446f8002261222fc00112f5116e0008952888f00044b2442b8002249a1f9c00112950fc631487550fd10fbe1838a8683730c840dc43e989fa) (ReplayFast.packedGroup 6 0xd67bc8fa30456159c7d54031809e329406b9437006242a4137913715b650f452880c311de070ca1a878b1ef100c6a1b804f194a07bca1e803500621c9c0e9819510821efc50981c2806302342a0804f02ae00d4a1e9437194a0894016803100b60274271865b032a058406080c9064647fa060c1950cb644c49a394551b72264c823409d81ae1482018c035044a1064027943d286e00b4018865b032a44c482887bf20e6414c99790f90f36284c1ad408d809e055c652838b006a00b4a1e80d708c1013e65281ef01ae046c0898147099e04ec0278541011a03042e185630ad2171c1398681037a02744e286b102d106f62b185c3085a0f3c18b408d8082051c01a84cf287a035c0de9117202254bc2dd8225005a0cc4a9c83a50d16279c0468538837b051c01a943d01ae018c9bd8bf3005a17dc26b836718da09d40c5404f83fe051c267804f05421d641634149854e062c010404f83fa0a840ca87590292051c01a943d01ae013c1088207067206f44f983ef170908469548841131e507a0a4c1ff028e00d409d84cf0226046ca1e8ca503de035c227814922d6114415b856504220a843ac93e31a2631b453b804f09ce20cc2b8898f1fca02fc7914211828e329426784510226052415b81ff0e4e030a0ffc147006a50f484b94211775051e56d81ef023622a4a1b80d7215250f4652913714a214840618147032a146a0b4c0630bed051e0a38169076650f20b4c3ad06962eea0a3c5dd0d9e051c56d816922421d420b4c1ef09ca10941e881d50a8620fa0a3c1ef0bc632040a34131a836165c3514065811600b202ec5b300ca00a402e87090e2e1c6c87587450bae054c108407ba8ca05a41da40259a0e1834067824306ce48e432b83ab00f604c401281ff0ade09c47a543718d36315a1b1c13d0d2d094602085f6849f0944127435983c60c9e06b941285a70b1ca92428b85160fc2165c57d1a4101463088050812f4f8c04b42b987d2345a159c4c72239052636e814885270f740004035809a00d2146c069275909ce034862284d301a4934424980d2511211bc27f04dd088e89b8000841725c433e41f9800244320dfd2650a2106f61ef85fc835309a47a5419d860216a20cbc4bb07c903ae0268b82815f514c00583a52225028e0518a9480fb172462c4061a86e000200dc4790003000403084c700350006414806100fa0b4425380eb0036065403485cf032e31b41b7848f031630c4aa28001140615ec93280af159227d48e9851f0442549a000c06105a2065c00d8c6d091e062c00085568317002c50989c108ca062a000c00b00c2006c0cb8c6d091e01f41688069288a03ac2e7808b03ae00b4000867b06e60e3414683671862551490f8ac8832f03ac072806917c201f403084a7032a173c0cb83ff081600b40ce93ab0bea17cc5618367178106764f2808b0b49065e00580eb01ca06541ef90691b661554784407d8036018426380610036132403e418f83b6075c0a0407d94fe01840758023094e01a42e78aa71556501c2d18aac80c3006c097807d003606540348061031e0e0c0a29513032e067420486c9185d06761da8060832f01a467c93ac831f0ecc030c01b031e018425186cd0dba2af40d4418f80d2510ca2292690b06063c07dc0fb0bed063e88e801a81f7149c28e40eb80fa01a4075830f02b6160c15c40eb80fa01a407585f70622065407d840b274903ee034807d01d617dc18883d281d709140ca80eb081601a4a21807d01f622cc93485830a3903ee0ca80eb07fe0d9c28b840503320bd4034823500fa006c24185cf24d2160c0fd829705464dac2f28b1f01f6221c636800b06e208dc3d6820a81f70ebc24783b481d706540758069275a160435440eb80d203ac36e86cf031d03aeace807d8036065c034801106f607e200dc01b032e4d942c1916307b1006e0ca801b049209cc00d8311122a01a42c1936b288a17942df807d01d650fc16885188037006c03492690b0617942df81fb04e6065407d8409079503ee00d80eb80d2160c9b594450bca16fc03e83b5287d032e185833d06760f2200dc0690b064daca2285e50b7e01f40fd801b032a50fc06583a9014a16da03ec19d053a01a42c182a301d60a9c2f285bf288650ec934827300360b4498b844d0df62454127833f0a3e06ec0de81bf01f6220c03e92d7089231b411188d8833b09cc149831107a609cc1498311122a06540ce801b25ae102c1d98c6d083a0d8c8304293856609cc197827f00360ebc78c822105250ace00d851f04e60cbc13f801b0526098c9e642939b6641b47d2904120d214cc34588170f020b2a0d4cd0b03521a845f1427b86fa533a139c0690bee01a4934858326d65672136c069288a49a42c181fb04da179413992d284ef09dc7608e91050a39fc73783591a8d09de13b8f6f0506154c77483591b0d09de14582910aa635a41ac8eda83e72f2c32a84de833b01a428c84d281e70b4c07941658dde1bd4621401b803601a4a2181650b7a16fc930416580d21f02079c7770882145200dc1950a2e10140349443288a067400a801b02ca11448b580f324d2492489686f903e613f465e831883e701a4a218195080a0f7ca4a82d1076a088c671419d833a0654034944322d251141ff91830b0621720cec19500d2510c8b483ff03e606748a4915909e5))))) (q (q (q (ReplayFast.packedGroup 6 0x55435591ed21fe0d7c114862b0b1a019c1b883770ab21a1424282af0cd906e618689b083430bd45888ae90dea470c3ca87fd0e520684189920d037206ec213947d085623cc57f41bb96222ba490684f523861e543e291cf076e06ec2828621011607020ddc507070646ec4d341b985ea2c4457481a1241a13d48e187950ffa0c4c0dc91d1043d06e65888ae90dea109ca3e85051609068617a8b1115d2470c3ca87fd022e129c3b2419583ae06e20b8d4371629050e197873f030904ce1228ab0821f0a64aa5410b86f2544a084c3e1073103ee1ef87f32af9025608a800a80d30904045832c80731054a56401b809a511a008c071028d000e149800100221d64001826f1052294401c8250800720a400080110eb2006c128800318da00e60008759032a09b41ef91c519c5006e124800100221d642c182690bf203ea008c0010036088c3938f19032a23ac2898039002201a426180ca80d331b40724039803600042668222803700041ee801b05a200440ca83df003609a41288235000201a4005803906ca02540849437058d0426a448f970a023b8a04ac095000100e6000809518d9006e00d844500020654a25826f0d42043c0dd82bc801b00e45af81090dbe00341c9840700724b5c0868b9d0266457413f81431d7e41ac6db90451fce042c7b64143973a09fc01c915d026604341fe83df080e06840e4817102863adc81d810b1ec905c674e8fe51faa3de47a781711dd9072675d906920823e947b48f0902e30b6489e4143880e0f7c1fe81a1173a09fc01c915d021a050c2b98ebd1ed6042c8214143880e0f7c1fe81a1173a09fc01c915d021a050c7488f971e8e042e0b8810a8287101c1ef83fd03422e7413f803922ba04340a181c91d023c5c0b8822706aa266a0e4c8571e6639ec76c82d910b1068601c915d026636d46d68d8d1ae215cc42b8d6706a20472085c0e10209042608681a11e1e3b045af840720da0ff482983df173a3eac13f8db90392042c7b7829703b23fa482f817109aa042456f850e839306847608db900563eac5ce827f1e1e2d7c203823903a20764123850305b23dba0d0cb5f07fa101c01c92d7021a2e742c4827f068243dc41481d107260d141b581c9034241ba0e4c6290aea0f2423d81c91d22098473943c99f4a4a9c784436b9ed211ec740434588ea06841a28e811e8e3d846b8856122790d1665085790c52194432788350d163e6c7cb8ee30b620d120d0d0691d7a3dac78581a11f4d0d0e75f905d20de36dc5e78fa8868304345af8407173a0aa40ec82390b1200e4253807f03a20d04941828a86830dac649927f0d9e1acc625825080cf019c18b41058056041439886a485170f0c6058c2d1146155a033c61f1622228c581401b8036019a0d0c2ad051501060208b1481ef02745ee943701ca2dec07b8be3058604e61638af681ef02745ee80f7286e2f8a07bc0e516f616bc1eb852d0f2a1cf43c887d50de602745ee80d713d2075c5e68ca514fe45bc5e9808b01ee1994256820b0e6d039604e806317b9033611a8250813b0f5c37885af0a6a02744f480e5019a2dec07b8a7e819b14d409c809d01ca27a42d783d727ee0bd48e08a7e813b16bc0ef83d7019a129c92d86f1034229fc913809c834304e406681a1094e14d48e28e3c819b0d0408b80cc868316bc0ef83d722861fec85b87f70e76045c0a289e901fa05dc53f413997c60d0c2d783d717c64ce44008797027244241a041398b5e0f5c09c926514fd04e6561824505910106020813881f7010407d416580820592012c041004902fe02080be8787010461843c180821b1a078c04101e10ed60208aaa8767010431643ad808218ca1d5c0410c810e7e02084c08133010404c40c5808203120e0c04103810cae020832a8737010428e42198082086206fc04101bd0e660208996872b0104217438f8082195a1c6c04122710e2e0208702870701044d7437d80822d921bdc04118290db60208a1486d301042a54363808215221adc04113ad0ce60208ba6866301045d0432d80821252191c04109210c5e0208b1285b7010461d42b780822d8214fc04113750a360208c4284e70104506427180822872120c041143508960208ba884230104622420780822d9a0ffc041159907d60208c4883e72ab46a084f883a7211415a40ef885203bc2a341c3809a0d8a0dec45b1aca29ba0d5c2412725005e00b84ef07f221720b9c68b090105a6196831882c304f401e869682af13d40d582b902ba094a0a3c0eb014901d603a80d0819326cca2040c383be02e4644839f07364812060c31d1b2e363204ec24515850256261822e80d30654202858122520a3400087270785019e41481950002019c03483ff15b502369de824280d3088c00881950bf20004207944b0a26294435082c703e617648ba88ca80cf0654000840b15b5016e1258757096e551a027c11701e500fe2c180690bee033c1ec4035806a3de41158573007e3b8c0fa80450b22013c86883df07f220a47cd8393068e019c2d8805b1d220254390871b10d5016e14f852b1e8e0da47d0404f8b2207d42b98fab0456162401f8b5f06da0f7c7cd8347113216c474890d301da18a47a340359ef2173c01a949b0b9e08ac01485731f4a05cc2708f2103a2142c5ce887705360b6a01ac0351ef24dec74881a50aa1) (ReplayFast.packedGroup 6 0x58e0cf833b030600ca00ac19f067600cc0c180148197001ca30910f02c50056065819f00661bec07b8003116a161c15193a7002a06ec7af881b215e0954a6982e128ba165488741bb8196067c151800701ee05fe5a983050506508206cc00325ba02bc07a82290059032e019819f0df61a7433782f723f21a8419d80f7048a032c00380a5003e455c304849d0c7205fc06c9421000606e47608eaf050a37441148e7883730a44a5940cb848a00cc37d869d0ce20bdc07b81fd25821be40198915033e0c2c17b91f925361bec07b8003003219ec10d94d30b9a032c1e78a24814b02941ce419f80664fdc0cf41a780064aea0d2c0031b3d067e07b81711052507c001819f034241ba0cfd41f04ae067c0d0c22b0059067e0018db68337000c69e93cf04560e846e14171806603dc01b81710d424e1c32f8a5082e300dc0b8825081cf0a1c0734171801a00cc07b8147099201bc1178c6c811b557c04641639a960e7414183b882ab1b5c36e82a3052e07f42b788290c8609d463640339052058c07b941f02aa07ac07b831d06323d5414b82a3059a002c5a98a13060a0454019913e82c705540f5824a82bb0a5c16e930e82ab091427c815500c607d45678c470de2077c9138ab90a79056e03f90ec82ab13e403181f5079a2b3c9328c4682a701fc016415184a208d42c886d082874dec38b871f218e205c99a8d2305560ab43918f6e82670a5c1518f6e823b0a5c00340fb905207e207ac0031b6e002c83785551e1903c65678a1f16d2482427c406d81521fcc0368f7281cf0aa400340b181f638343458da080e301c401b80a8814b17a46a5409fa4062d8a04dc07f021a00340f380a5033622d401b82010abe02c4963800701d6018c231809b00e2027c4688ea9057203c476640b1a1ce4c3a052c1e7000e043403f8c4b0d9a1b2c01b8201270e09142af82871e36295c07a806b115d01fe05886fb00fe0c2c18683bd119a07b40c180a506e6093c45a89a50d2a49bc13c9169225a17fc75440a58d2a0b9c8ac865d023a02941798163215e1a7a058c07f061602c4186869521e102c603181ed027e04bc8b19477016201fc1858007061a1a5401b82010abe1424297885b028a003409f812f0fe60f7c34a84550a3e3aa4a09839304ed02c603f830b0cb501fe03f815b03d21b2c178806f006e03aa03fc9a5006e197403f82f081470d0c839407f8d964c92033c9a1008328649328270800f001c020806315d101060038171062e01fc34180410c3e001c5868143099a07c40338b0280ff0c5c30f807f0a5a1e443ea84830082001c58484cd095a1cfc71a8d8080ff1a0c0208143000d0106003817100820c5c00380f7160610846528b0c80830cbc00380d71b2e001c18b861f01ee035c4d881ef0b461a0c0ee832f08d646e455885ed019e2c2425c8041030a455412181cd2319019e71a86768037141403386470035019e2cd85f126ed006e28286450d1644ec9bb85ef21a5001e51d8317000e2c4400d861f271e04cc0338af7009a078c03f80a3096a2c22051c61f04f602c41a880a307a501fe9c7861f00fe08ac11481a5235613d428b8add236249dc58740678c3e001c9c781331622077c378801b00022c2407391b10ff6489c85b8ab103c601340a98b0308964a7ca6083b700fe05448d5806682a722e493f91d3161a0dbc58784a9001f10cc24340078036001c27a800f04a6057447c40e7801e13d400d8350801f187c0998dfa800f2c4437880070c3e077c8d8922715f6003c5588133048a2ba410e8cb4801f039c588861f03be1bc48d89227162a003c557824505920c7a073cb110c3e46c4a6685f30bda1b0c36281df0de2489c00380e70de22ac45818afb23a622e493f80cf161e2c341b7875117260edc0d884dc81cf2c4430f94cd0be617b40ef86f12362489c003801b0002129c5588b0315f604cc067875120d6100423640079622001c30f400f89761712003c6f103be46c4a66913b011e42ec3fc87f50fee200491386c50d8617cc2f885ef24e61e0c3f1875d0f7606cc0da80b3016a001c1fa83f7068e0e942bb819f01ce136c1e288a10f7243340aa874104be054c007862e81cf0d1c07383c5114243e4866879b0e8210ec1ae419f83ee08c2073c43f0f360d7421c843721bd003e2bb83a5068e067c0aa823103ee0b3c00781a1078a1ed487c880d0f360b2c36d80e68343136c21f88350595067e3dc883d078a0b2c26d41558eb6084c11841518a2e05740dd81a4826726c4588808b02aa2c3c0a884fb15d2316c0994155833e2c4404586f100360f1c0aa8add22da473c9f184f5034e470421e880b1b2d0556588830102aa47020cfcb1101161bc458180b924e605562828b0880372c4417a801b02d60c5c30f831b238213d46fd84fb161e47448e78b03076e1aba00dc3170c3e2c4437881550036068419d82f5000226c41868add048a2ac42fa80b70b3a480c913856d161e01fc29e8afb02ba13d41e381bb033d055658881df0c3d006e30f815513622c0c58883170de2077c2f980b90ada06e403f8afb02ba145c00d41bb89da108c20a41b9862e06841868b1103be2b74901813282ab068417a81b9062e019e581815500ce2c3a0aacb110de2077c3fe88f90a79019e05c85f316221bc40ef8787105e244430d88ab115a2b742e985d10642)) (q (ReplayFast.packedGroup 6 0x20e003816f02060a5412c918c80d31994128801f07260da4238863f0c7a472c3c8878d0faa1e0c21a80251afe010e35f91e70dba1b048c68259025a1bdcace82d70bcd009638480590086123200ec251003e0e4c2538069011a020c047808913e6025c079853b10fa27541b6887f2396134426387910f2a016c50587d50e521f143328435003a27ec81884f718ad00768e98025142200744dc409784a2133400f408d899a12f2034c4a70a6a02343bb853504a2007c1c984a701060224034940506b621e443d88bb0de2134426387f900b6274c3ea8665086a011c90284ff139e18341df40478e12010c0238b9280d350144e8405b894e1a24a028baa804f004411a8003004e2e74060831d12c23f9402d8e2f1bce0a04710405b804e001c00f81bd058649540f9402780d207ec0fe8027002e004400f800301621d5c33189c90dc24954ace9307107e0e2c125821700b628d499c87f70ff61cec85b80d901fa49f4089951327c62c742d0851f0442025c16f81770752117206cc88d01ce051453982e904d6131c52f8b1c816301a46c68fe503fa009c00b8011003e0e4c11a9255071628d40588e311dee00a430e40b18d1615d40a881f31bcd01a60fe8297026a4d8417a802701e6005c00f94652b3a05140108209094e01a405883ad0f1e1d741169405020d02c64ed8ba50a0a470422d4069804e0894079839f075a1e543c787fd0eba08b408380691aa60572013c027002e004400f8f1124aa13340f7937b26c2489408586e1006725ac71292ad03e5009e00f858914f5005e00f824d016200cc27a823f0c0e182c008801f0726000c0b8885f004e06a49aa80d90c0a148c28f802112d63f946c6801707761a2c2ba8bab02a205546f340179b1a0f7c001937b0c6a460c74e80172b02119c175402790be02c400f8393046a001c10080c1063a258491280271fca3a7407c82830c6e187476e4171816200cc27a86cf0dba161c0fe869d12c205c490691e702dd05c600391e7145d05be0038ad5121e0eac33a89a282ab4834083c68905821afc04589b8816308fc0088099800637fa019c23f0dae004400180331ba637e2019c0330b12217c5ce9355047e182c3678011003e0e4c00180d90c0a45f44b58fe51b1a02641dd937b0c6a02c48c18b49044102c60018aa31c5502662ba868b02a22ae47794033847e1b5c36786dd0022007c00180330d3a026406c83bb020e0bc44b580b12b023f946c685552351041e00183bb0726071415d91830e460084176896b09d211dcac040d9847e1b5c6e94099846a0362019c23f0022007c1c9858710be18d49bd80030132453c4b5957d00650266151831c8067000cac08fe51b1a3a742aa857705d63bcc6f3816f020d004601b803308e61b5c367867b003e0bfc0088367001a2772019c01106ce091417f800d006e007c0aa80a5032606240d184c72772051c04c803282ab004417f8037001a007c001840d0cb21f1c1ea86b902472b8c9dc40f98a1a3f946c68e9d00560a4430e8ef6802300dc00840d99afe000c0058fa91dc60a047d340a5801a0eba019c6590f8e0f549eb914a803f007c17f801f01ee00cc6bf8fa307460e9c4148f90806700cc00f80a5052e2e7406c8543058902961228033003e03dc05280bb85420512052c0150d06001c5ce82c3069634f4ab0890f022e27fa019c0f7003e294407b801f00661b7c414819a8067007c00a92ad0006080c11582ff09bd007e019801f035e005434180a503220c9a052c245003e00dc05280f7134a19e43f984732abe031c04c8154814b007c12280f7006622d400681af000e02946e3855b221e458c1f1401f8176001c07b8015105200cc122801f284214d41618123063902ee07b8015017620a401982a314261a2ca1040bb905200cc05d800705420a8c07b82970006514c07c4169800e035c0f781fb02d102ee019824504fe02ec00fc82901ee31b413f8095047e00cc12280150d06552418e831507160b8c37381e3003d04d61338135018e3d2a04ac82901b100ce01981a501ee00cc41494e501ee00cc4148015012a168caaf824501ee00543418003232247fc01b95670756567424f8146812b20a401980f729ca000c837404b846a012a019c235002a1a0c0198095048a012a04ac095021320a4a0f4095806601bc1e98245002a1a0c6478007012a168c084888d02ba0c1c0328362812b0054019824500de0f4c6478007012a0e64446815d060e08920aec35b05820a7a04ac033002a129c122806f07a6323c00381fb03fa08f4341896b042a223441f809503de130c94181d5027e00840b3937b26d2270204ac0f30eae496c3fd88250342185a019c095173a01bc07b8d7f034e00ca037c03700dd02560fd80f7012a01be0378146812b35fc0198829034d00ce7f283a510523dd200ac829002a05c407b8a5101ee31b4019815c811b132ca0284bc8067005412880d9047e02340cf803301ee000c1c78b5328420b3416e82e502fe0c141a780e12262284ca43876b106a025446f415d81b202340cf80f70006449cab3815d02fe001c15180f9870a002a06cc0d901ed023600a819f04a200cc07b800326c24dec2ad929b01f20234a6940f9a6c2157407c4163873a1c6414283b8802b067c01980f70df60cec00a8163132a4dec01d86a123f20bdc63686090359) (ReplayFast.packedGroup 6 0x82426680f30022131c26883930056001c5ce804300ae0074012802f0a9e114476380931346471c56a4057800e0c0c286805f00b100be001802f1afd00ae01c81fb04a2001400b8011099a134400183930716009c6bf802b003a00be70f8e1b1bca01cc2bc8e1c8057458c12182f512d61b8406c40058072094400884c709a20e4c02b804d03c60f4c08c846307be458c87394910a2e04a44df806d03f607f414b8005078252741cd40058072094400883d307261344026805707be078c8739491023201b41878517098e08d48af8071075200146bf8e9100563b8c30e8fa6800b094400883d3052e09fc0f1804d22c626fca4890e702d6000c010802f000a028c2b98468805f00846b885371aba1db46d7400580425244234827f292209440088073000a14dc13f885500d61a2c0c380e102650016002806b005d01ce128823502a21874015818680e300e4128801107a6015c001880680db09440088003000e2e7489881851afe01b4053807280870c24021405fa736276202cc0f313aa276468d89d2807301c402f805900fe020c29a803707260c2c6bf8007275200e404c82dd173a01cc1ef8523212d01ce748855318ca00ac00182fb0f4a1c7c03992fd1dd101ce748855308fa09da01cc0ed00b20c2c9d4833d09a2020c29a84c7006e463404689c500e644b428f803880bf07b402c80830a6a131c01b8071067a024428f816700be04ec4e2808f225a17ec11e89552b21023e076805f810614d401b80590122148c1ef851f00e20c2c9d481ed28ee458c09f812b012614bc20f805f0aca023a049c00703722e7476082851d0e39bc73f85551a8d024602c807106164ea400384d103da020c29a84c7006e0244a3b9163012606e476082851d0e3a140c38ab8812714bc2af8b9d021e0ec2048c0ed00b201c418593a9067a13440418535098e00dc8c6808d138a00e4039c07326ba469a01cc08d061625fc03f8003225a08845ce841707b600e437f8e66811b0c2c17e407180b207b403f80830a6a131c01b8003067e023403888e70442024409d93690126238c1f68ad30076071c0af8b1d0752105c42088dd17e5024e04881ed067e1b348f387228123016426388e703da0cfc36580e723060974178805900fe000c04883a916be06ac20940919d5202aa038c059010614d4263803700e102369bd808c811f0f1c9dc408d83da0cfc365805909a20f9c32d4071848a01c2044c02b0c3902160ed808b016e05f439c873b033a1fdca19837c80b3020c01b84a709a2086402c827106460f0c103808b06020cd202cc4c70106134410c8393094e0224046862509f2117c2ef85570d5a1994180814f0ff2447c8cb87d5010a024407e80ff197a51dc0908049091a01646c6408d894e4994045827b036602e404788671592023455a408f8a6a0a2c5ac808d8602447a044c535006e129c122806780ce0ca2041c4cd24aa020c1228089159611bc904821081132d8c03f8083048a000c1c98acb08de08446238c2d0bea02dc04581d7072a15b4044830b000e4ea432481031bee39b470f8d451d82174c15f804502762cec36c82b5015a390a044c4c708de091456580b7042217d462383950106075c2b68bfd011630b461c807f006e000c03888e70826088461e94710866116472d40718a3e01c40bc4083806e2862038d471268501ae0828e7280d34d5422b40578232035c5af84f5006e094411a800300ae41bc005802d1e1a33946db4057806e129c06f838d23120bd41e9403780ae00dc1e9405786220c3402b82451b11015e02b8311000e00dc034819900d6026400181b91d820a146e88e7904523a22036c0031daa35fc78f94350e0901ae034819906220c34a3b930e80d300dc08c405786224ea49708014806f091401b8393002a1a0c086809b28721c043344037821a00340f380570cb20f5401b8071013650e4054868f00da1b2c367870100d603dc0c68751092e07941c8405787be01fc95f810d001a000c04d8311001603d46718057044e39ec6b38ed91e723244a46405ba6da1662021c0f3003a094400f84a7004a020c044805b08e2134426386f3066e16e42c287910f2a1e3433287d50e7a1e0c034820b00864c9a034c471066e1e5439e85b902f605f40a6810100d1016e00e80f301062e94044801d01e6020c0128251003e129c91f86f3066e1e443ca878f0faa1cf43ae805b09a2131c60b8c0f0cca47240d981b521aa518c0ba4089803a03cc0418251003e0da419884d1076605943c7875d00b6233c1bd4083804a094400f84a723421414041836309a20ce4376841b223d020e28284a72342094400f86f123824a6488f8d5307e606cc0d8814f0ff21fd43fb84d1098e2eac2f087d50f7a1d74041805b0cca170424591dd086213c2012c4a70786009402d8089280a15344518b86811314c45c8923f1809016e128955f041208b2012c4a70ec21d7c3fe879323961dbc2a6401d84a2007c253801d01161334012853b280a1532012c251003e007404584cd01e6134402d84c70122024c04284a70106009403483670d5a46841db87f5170a1f8c8e98446810712248d08584804b1994079808b01220214128801f072601a435691a10a0a1fe43fd83630c7618c42e087d50eea20942628435004a36346bf868b010607f414b82a3026604d46b082ad09d5))) (q (q (ReplayFast.packedGroup 6 0x27e01e959d000d0276063803c81374f5c01e4099807a4c1c0034097a96e001a04ac6b90079024e1338006812319fc003408f84ca001a046c29d000d022e14d8006811307f40034087847e00f2042c2a3000d020e089800680ab0a84003403b83f6001a016ce291f9606047fa40199afe3f947c194cb1eea04dc016400d9c1e3f947c181811ee9000e92a801904a2003413f831d046a000c13f800507264ea423f805514923b047748d7f01123efa00cc00d04fe08ca006d255000e07ec01d825100fe0034983814700de0064aaf81228077001c151825100fe003414b81fd026a0a8412884cd0716000c253800705ea4c1c4a1803b061e118c0f18119071e04ac4ee84ab04b500ee2668003094e0bd44cd8047126200fa006c00d06a6000c26683a924fe06dc2538235052e07f409a81fb05460bd41c99307098e2d7c1ef801b061e046407584f507f2145c0ac803b041207841d691892a99006e4a183b500a2266c0238087007e291c1999405240a2e64536801b0c3a3c3a03fc0bb000d01ce015807280f300ac06983b480eb000c015403f876a00fc5374073aa1a034a035c2510092072a008c4df00210196035800305fe0192038c245005101b6122803c80d7007c01e80b70056022c0eb921d00da1c940ce815300d501b6045801f007a02dc00a8197013901ae04f82b680b30504300919f0fcd01260148250808f18040a0868d16321f9a01fc6bb154d00a692a82b3007a00a41da8003028a045c07e803f04e201241e18505008e0c8c10383010109011e25b84a905b500fe01483b5000605148a49105022e0acc0f6924f007e0db41208273053e12c47d182bf000e0c2c023403f80520ed4001814526f604340fa803f0645012601483b5000605149bd810d249e0da4146803f8116137a014d24f005201fc01f8071143211bc6238aa70116000c0a2937b09bd00fe014924f007a1bc415981ed007e000c0a28117220a4524024805903be489c8d88ab9096212dc611405988be12c427c4049a4ca0124023c33f0e460fb201fc2cd153e226c556889d0c0612c405b81df037e516c13d80171a1e0c342b985b3205214a45704029807a17d4159924f07260c9401f86f100b201ac54f889b155a22743018665096202dc0ef83fb04f6005c27f87f5041a00a41ab804705aa04941ba406b807a0acc02c8003028a045c882937b00d603c4258926500ce012418092ac80d7283c904845e80b32da452d85df0a4a2d7201fc03f220a00e4553403f856611bc61c8b3b16c62a9c05b812724ce000c3b38117032a286201ec03d00c6094201ec25100b200fc035925514460ef451384af119a28841da803d024e19ac5c9836f03da060c636403f80b200fc567405980da0162038c04d02b501665658059159d01ae341806a80db50dc565406ba4aa005202cc03f0b962aec0ff82ef0d7650141608ab300b211fc4d04059860e28aa01fca2b1592016401f89a080bf0c4400340598b9607fc25b88bb0ff642dc3fb873b14562294453808b0a0a05dc13d80d52382040407f80b3016a0bd4004870880873e8c0028e90807f00dc08b403d8bb6077c0eb84bf145100ee5268a62805b15cc36c4005800e013409e820f000a00b401d8b9d244a4d949bd80ed158e156c2ae918d038e469c01e8163007e070c04a8245147e29745f4831d0ad6293a01fc0cf04a2018c0fc403da77a1094208402d809a083c01681cf000a0134107802d09ae50f401d937b217e062a002c20f099a00040028b5f244a156c01e8841009a04f456381c700763a34266922f007e0eba01ec003150e00165ce803d009a3a3409e803b244a0014530403d899a00041078043007a321420b403d8086134402682a500b200f41b083a902c20fe4077405980860134746897f099a083c18d851f03f2059c035404384a20134746897f099a0004107813d067e1b2c02c851f00be07e4021806b81a2271202fc03d08460fe48124059973a105a01fc3a9023e4ee421284a480630a9c003402f805e07bc06b82b1072600246528059006200ec0868c67007e2944636942126d21044076813b0b1e10940e98149158d016601781ef01ae0ac4004941f0c9625ac1288d970c1a1b84a5b402f87260ac4004802b283e035c1da824b194a2a7c2108a8e8057007c1284009872607b419f82450eb2072c367800900560134086813b0226046c2698263105200ba02bc3b5155a2a9c301827d145500be00081ed005e015c2918043082225cc0d1807480af00740ab95268087000428f852309ca1042017c38700f100ae1c987590cd100260f683930eb2504c003839303960914026865b00120584851862718d900261c981cb009a07b419f86cd0eb2002491b803b217d00261c981cb0cb6043402680070eb2134c247802b0a46055c0048d1d022100ae1c9810d009a1d6407d40258daa2d5a00ec001082d006e46088bf0036276a00bc5ab1175004670d8de51c3e15d40a84005819e1834074837e800700ac0028039003a365c01280ed00720944002801d05ea133411580431072005c370813b26f600442688003260e544c0898883138a16841d494d71f523b4426c4025807209440028017099a13440128587005d010e0798251094e219c05093d1298a0e62017c38b146900ae01c8251002200b2012c03904a2001400b91630486) (ReplayFast.packedGroup 5 0x2922005c00f09a2132400380cd21820044037800a8023001c05a83d3191e0422007c4d10129001e0038011001e02240a29361005e03dc126801101ae0224066800703de0de404b800f028a4d840868031014e00ca008c0070026051408680310036045c00080030726033400e80271f4635fc00c80111dae092a00ec01b000e05140188d0b1559006e003807b0027001c01583b5009e003c03985450271003e003814500621a82003c075000e1334001803b0026266c35b8089009202641da84d100a20e4c253838b0046003c00e806f010e0d4c1d48b5f0192016c06283df008e00fc0db8a4700420ccc00d816d188205cc1254013898e012423183d301d604ac052809b0025007600384cd098e134403a83b5094e266c0118025008e00fc52391b10ff21f5400e93b700d5009600384d1099a012404c800100060224007806f0122114c8c6808f230e25ac88b8ce2801f0e6c0488075094e266c0238025007d001e06680070112026400780d701ee00bc060811d00aa0c641cd918328f5003e414800700ea129c00784d3025e118c35b8079004b291c537801d80ea129ca02930b0495003e06680070112026400780870122114c02d91870ea2559a007c00f00ea0ed402880cd094e027c1cd80a1001617b4048812f2842118c523868d0666008c0619370801f01d425382d314f1002e0548c6c800f03340308007012a20a404f806f015e001c04f806f013220a401d8089099e025403a84c9119a0184253801d00160214046834f00fa0f4c012858b1336008c1b78979013a1d8c00788db1d3a3634900849900b20d24071846700a602041028eea803b01bc01d8075076a129c07e8083009a015404589c51336008c0a58077163a0dbc04e800f1e46016400e86131fc9007642186a714d1003e1b7807500461adc1da84a7153e1d5c4b5925b27c6003c28f801d1505002e41484cf012a1324466800b18da04541b7809d80ea0ed425387e7148a298c5498a9103ba037204ac07514fd024e07c8b24804b0d3c1a6802500fa42c4051405b8076024c04a8089012202c444880b3013a016c055406b947a47dc5324043a79e16b414793d3008501a67e883811c4100d677a8eeb0302379a00ccd7f1fca006470780351f0500f611a806a800f00f4034800680cf08d4033401f803e00f2013c027007900a611a802880af08d402b4049846a0122060c1690079001613f8004808709fc021404b809600f205dc27f019502e613f80c0816b09fc221407d80fa001a059c397000d004e009803c8163217c01e40ad932a001a055c6e9007902a6117803c814f1b8401e40a3963e00f2050d55f0079)) (q (ReplayFast.packedGroup 4 0x2cec02683ea801700040318001000a00dc253801f00ca0102002c0050013018c0004005800201c4002950d00020014036800100ae0392002c00127ee000400286fb067600243398131030600041a580e480130be4000400580024fdc0008003000a0cec86083bd027e458c004838901760392004c001049e001437d929b0fa6096a003c0710001000e0008063000201b4001807f0079000e00080030072005434181ed01ee002402a94128007000403680030052000403683b50bea129c00381410bd6169c004941100be063c4cd4007800201b41da85f5016e2a9c0ef88bb28b6005c27f8d0f04f61fd40fb8573017e44943c183df04761644022800711120172003c00100ae01b2001c0010df607b492a882927ee02b41278085197a1a7424d825a8003001c00080d7191e55a47f28003046e051486093cf0019000e003800101ae323cab4800500ea13342678e9d1336040c19540018002002c00783930006045c0a2800d821a001c8608c8f01723f940068035005a01a40a18660801f000400580cd000e00ac0a2811701fa266c860937b021a1a840078043009602f400c400f801605149bd86a10056543417a800b000e43045288e3c801703340058003072601d40038005094e0a24049400b801601d40038005094e0d6407980791c72) (q (ReplayFast.packedGroup 2 0x400491370012045c0028015003e000c23780f701b60ca2004c009000600040028037094e005400f80f708de036c0334003800e0004001800b226d000e00580050006019408b827080070014032800b002a000c00080e5097612cc50c8aeb1871000e005800500ca005400f80031f46499415f80011432) (ReplayFast.packedGroup 0 0xe000400183228003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29865 : (runProg 6 (evenMask 217) (s29865,get4 s29865 0) p29865).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h40 h62 h76 h82 h84 h86 h88 h92 h104 h106 h116 h126
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u68 := (R u88 (R u84 (R u82 Z1008 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s29865 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3764,(R Z7731 u116 116),(R u1 Z3 1)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),(R Z5172 u106 106),(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨Z1959,(R (R Z5816 u62 62) u126 126),Z1959,Z1959⟩,⟨(R u127 Z2840 127),Z6945,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z249,(R (R Z4188 u62 62) u126 126),(R Z7843 u116 116),Z249⟩,⟨Z1289,(R (R Z5383 u86 86) u106 106),Z1289,Z1289⟩,⟨Z2162,Z6156,Z2162,Z2162⟩,⟨Z3068,(R (R Z7100 u40 40) u104 104),Z3068,Z3068⟩⟩,⟨⟨Z477,(R (R Z4767 u62 62) u126 126),Z477,Z477⟩,⟨Z1508,Z5562,Z1508,Z1508⟩,⟨Z2357,(R (R Z6638 u40 40) u104 104),Z2357,Z2357⟩,⟨(R u127 Z3300 127),(R Z7361 u83 83),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z702,Z4898,Z702,Z702⟩,⟨Z1799,Z5722,Z1799,Z1799⟩,⟨(R u113 Z2573 113),(R (R Z6823 u68 68) u92 92),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3587,(R (R Z7640 u92 92) u116 116),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3816,Z7755,(R u65 Z30 65)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z5314 u86 86),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R Z2002 u40 40),(R Z5841 u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u88 Z2900 88),Z6982,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z288,Z4332,Z288,Z288⟩,⟨(R u82 Z1331 82),(R Z5410 u86 86),(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨Z2238,(R (R Z6324 u40 40) u104 104),Z2238,Z2238⟩,⟨(R (R Z3121 u92 92) u116 116),Z7123,(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨Z512,Z4816,Z512,Z512⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5605,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2399 u106 106) u126 126),(R Z6690 u116 116),(R (R Z2399 u106 106) u126 126),(R (R Z2399 u106 106) u126 126)⟩,⟨Z3375,(R (R (R Z7427 u40 40) u92 92) u104 104),Z3375,Z3375⟩⟩,⟨⟨Z720,(R (R Z5101 u62 62) u126 126),Z720,Z720⟩,⟨Z1832,Z5747,Z1832,Z1832⟩,⟨Z2659,(R Z6843 u68 68),Z2659,Z2659⟩,⟨Z3637,(R (R (R Z7667 u40 40) u92 92) u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z88,Z3855,(R (R Z7778 u40 40) u104 104),Z88⟩,⟨Z1171,(R Z5343 u86 86),Z1171,Z1171⟩,⟨Z2104,(R (R Z5868 u62 62) u126 126),Z2104,Z2104⟩,⟨(R u113 Z2958 113),Z6999,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4551 u62 62) u126 126),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1401,Z5471,Z1401,Z1401⟩,⟨Z2273,(R (R (R Z6467 u40 40) u92 92) u104 104),Z2273,Z2273⟩,⟨(R u63 Z3237 63),(R (R Z7157 u40 40) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u76 (R Z613 u68 68) 76),Z4849,(R u76 (R Z613 u68 68) 76),(R u76 (R Z613 u68 68) 76)⟩,⟨Z1659,Z5653,Z1659,Z1659⟩,⟨Z2492,(R (R Z6728 u68 68) u116 116),Z2492,Z2492⟩,⟨Z3460,Z7488,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z745 79),Z5129,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1894,(R (R Z5767 u62 62) u126 126),Z1894,Z1894⟩,⟨(R u113 Z2733 113),(R (R Z6875 u68 68) u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3683,(R Z7687 u92 92),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),(R Z3988 u86 86),(R (R Z7823 u40 40) u104 104),(R (R Z167 u12 12) u20 20)⟩,⟨Z1259,(R Z5365 u86 86),Z1259,Z1259⟩,⟨Z2142,(R (R (R Z6004 u40 40) u68 68) u104 104),Z2142,Z2142⟩,⟨(R (R Z3017 u106 106) u126 126),Z7030,(R (R Z3017 u106 106) u126 126),(R (R Z3017 u106 106) u126 126)⟩⟩,⟨⟨(R u1 Z414 1),Z4676,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1480,Z5533,Z1480,Z1480⟩,⟨Z2327,(R (R Z6543 u40 40) u104 104),Z2327,Z2327⟩,⟨(R u127 Z3259 127),(R (R Z7332 u83 83) u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4872,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1750,Z5702,Z1750,Z1750⟩,⟨(R u113 Z2528 113),(R (R Z6778 u68 68) u83 83),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3533,(R (R Z7598 u40 40) u104 104),Z3533,Z3533⟩⟩,⟨⟨(R u15 Z768 15),(R Z5150 u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1929,(R (R Z5787 u62 62) u126 126),Z1929,Z1929⟩,⟨Z2791,Z6900,Z2791,Z2791⟩,⟨Z3729,Z7711,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3771,Z7735,(R u1 Z7 1)⟩,⟨Z1023,Z5178,Z1023,Z1023⟩,⟨Z1969,(R Z5821 u106 106),Z1969,Z1969⟩,⟨(R u127 Z2849 127),Z6967,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z259,(R Z4275 u86 86),Z7848,Z259⟩,⟨Z1295,(R (R Z5390 u86 86) u106 106),Z1295,Z1295⟩,⟨Z2211,(R Z6264 u83 83),Z2211,Z2211⟩,⟨Z3085,Z7105,Z3085,Z3085⟩⟩,⟨⟨(R Z482 u12 12),(R Z4788 u86 86),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1517,(R (R (R Z5571 u62 62) u106 106) u126 126),Z1517,Z1517⟩,⟨Z2366,(R (R (R Z6643 u40 40) u104 104) u116 116),Z2366,Z2366⟩,⟨Z3319,(R (R (R Z7379 u40 40) u83 83) u104 104),Z3319,Z3319⟩⟩,⟨⟨Z706,(R (R Z4902 u62 62) u126 126),Z706,Z706⟩,⟨Z1812,Z5730,Z1812,Z1812⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6829 u68 68),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3596,(R (R (R Z7645 u40 40) u92 92) u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3828,(R Z7760 u116 116),(R u1 Z36 1)⟩,⟨Z1086,(R Z5323 u86 86),Z1086,Z1086⟩,⟨(R Z2025 u104 104),(R (R (R Z5846 u62 62) u106 106) u126 126),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2921 49),Z6987,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z4368 u62 62) u126 126),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R Z1337 u92 92),(R Z5415 u86 86),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2243,Z6336,Z2243,Z2243⟩,⟨(R u63 Z3137 63),Z7131,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4822,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5610 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6713 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3397,Z7440,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z726 15),(R Z5108 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1846,(R (R Z5751 u62 62) u126 126),Z1846,Z1846⟩,⟨(R Z2671 u20 20),(R (R (R Z6849 u40 40) u68 68) u104 104),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3644,(R (R (R Z7671 u40 40) u92 92) u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3863,(R Z7788 u116 116),(R u1 Z100 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5350 u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2125,(R (R Z5872 u62 62) u126 126),Z2125,Z2125⟩,⟨Z2981,(R (R Z7009 u40 40) u104 104),Z2981,Z2981⟩⟩,⟨⟨(R u79 Z341 79),Z4568,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1419 u12 12) u20 20),(R (R (R Z5493 u62 62) u106 106) u126 126),(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨(R u76 Z2278 76),(R Z6492 u92 92),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u63 Z3247 63),Z7163,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u92 92),Z4853,(R (R u76 (R Z617 u68 68) 76) u92 92),(R (R u76 (R Z617 u68 68) 76) u92 92)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5660,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2503,(R Z6737 u68 68),Z2503,Z2503⟩,⟨Z3500,(R Z7574 u92 92),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5137 u62 62) u126 126),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1900,(R Z5771 u106 106),Z1900,Z1900⟩,⟨(R u113 Z2744 113),(R (R Z6881 u68 68) u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3697,Z7691,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4012,(R (R (R Z7827 u40 40) u104 104) u116 116),(R u1 Z213 1)⟩,⟨Z1265,(R Z5369 u86 86),Z1265,Z1265⟩,⟨Z2146,Z6032,Z2146,Z2146⟩,⟨(R u63 Z3031 63),(R Z7034 u116 116),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4708 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1491,(R (R Z5541 u62 62) u126 126),Z1491,Z1491⟩,⟨Z2341,Z6556,Z2341,Z2341⟩,⟨Z3264,(R (R Z7342 u83 83) u92 92),Z3264,Z3264⟩⟩,⟨⟨Z669,Z4879,Z669,Z669⟩,⟨Z1761,(R (R Z5707 u62 62) u126 126),Z1761,Z1761⟩,⟨(R u113 Z2534 113),(R (R Z6806 u68 68) u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3543,(R (R Z7614 u40 40) u104 104),Z3543,Z3543⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5156 u62 62) u126 126),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1933,(R Z5796 u106 106),Z1933,Z1933⟩,⟨(R (R Z2804 u86 86) u126 126),(R Z6922 u83 83),(R (R Z2804 u86 86) u126 126),(R (R Z2804 u86 86) u126 126)⟩,⟨Z3739,(R (R Z7717 u40 40) u104 104),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3794,Z7746,(R u65 Z19 65)⟩,⟨Z1048,Z5183,Z1048,Z1048⟩,⟨(R Z1973 u104 104),Z5828,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2859,(R Z6972 u92 92),Z2859,Z2859⟩⟩,⟨⟨Z264,(R Z4292 u86 86),(R Z7852 u116 116),Z264⟩,⟨Z1304,(R (R Z5397 u86 86) u106 106),Z1304,Z1304⟩,⟨Z2218,(R Z6272 u83 83),Z2218,Z2218⟩,⟨Z3094,(R (R (R Z7111 u40 40) u92 92) u104 104),Z3094,Z3094⟩⟩,⟨⟨(R u76 Z486 76),(R Z4793 u86 86),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1538,(R (R Z5583 u62 62) u126 126),Z1538,Z1538⟩,⟨(R Z2374 u62 62),(R (R Z6649 u40 40) u104 104),(R Z2374 u62 62),(R Z2374 u62 62)⟩,⟨Z3326,(R Z7387 u83 83),Z3326,Z3326⟩⟩,⟨⟨Z711,(R Z5080 u86 86),Z711,Z711⟩,⟨Z1817,(R Z5734 u106 106),Z1817,Z1817⟩,⟨(R u49 Z2598 49),(R Z6834 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3616,(R (R Z7649 u92 92) u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3832,Z7764,(R u1 Z42 1)⟩,⟨(R (R Z1099 u18 18) u24 24),(R Z5330 u86 86),(R (R Z1099 u18 18) u24 24),(R (R Z1099 u18 18) u24 24)⟩,⟨Z2083,(R (R (R Z5851 u62 62) u106 106) u126 126),Z2083,Z2083⟩,⟨(R u113 Z2940 113),Z6991,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z300,Z4440,Z300,Z300⟩,⟨Z1364,(R (R Z5430 u62 62) u126 126),Z1364,Z1364⟩,⟨Z2248,Z6412,Z2248,Z2248⟩,⟨(R u127 Z3164 127),Z7136,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4828,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1619,(R Z5634 u106 106),Z1619,Z1619⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6719 u68 68) u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3413,Z7452,Z3413,Z3413⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5114 u62 62) u126 126),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1868 u68 68) u116 116),Z5755,(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u49 Z2706 49),(R (R (R Z6864 u40 40) u68 68) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3663,(R Z7677 u92 92),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3875,(R (R Z7801 u40 40) u104 104),(R (R Z139 u68 68) u83 83)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5354 u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R Z2133 u106 106),(R (R Z5984 u68 68) u92 92),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2990 u62 62),(R (R Z7017 u40 40) u104 104),(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨Z349,(R (R Z4588 u62 62) u126 126),Z349,Z349⟩,⟨Z1454,Z5511,Z1454,Z1454⟩,⟨(R u76 Z2288 76),Z6512,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u127 Z3251 127),(R Z7170 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4857,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5670,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2510 49),(R Z6742 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3506,Z7583,Z3506,Z3506⟩⟩,⟨⟨(R u79 Z753 79),(R Z5141 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1912,Z5777,Z1912,Z1912⟩,⟨Z2757,Z6888,Z2757,Z2757⟩,⟨Z3708,Z7695,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4035,(R (R (R Z7831 u40 40) u104 104) u116 116),(R u65 Z227 65)⟩,⟨Z1274,(R Z5373 u86 86),Z1274,Z1274⟩,⟨Z2150,(R (R Z6076 u40 40) u104 104),Z2150,Z2150⟩,⟨(R u127 Z3049 127),(R Z7058 u83 83),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4728 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1497,Z5545,Z1497,Z1497⟩,⟨Z2345,(R (R Z6604 u40 40) u104 104),Z2345,Z2345⟩,⟨(R u63 Z3272 63),(R Z7348 u83 83),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z690,(R Z4886 u106 106),Z690,Z690⟩,⟨Z1770,Z5711,Z1770,Z1770⟩,⟨Z2541,(R (R (R Z6811 u40 40) u68 68) u104 104),Z2541,Z2541⟩,⟨Z3560,Z7622,Z3560,Z3560⟩⟩,⟨⟨(R u79 Z793 79),Z5161,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1943,(R Z5800 u106 106),Z1943,Z1943⟩,⟨(R u63 Z2811 63),(R Z6928 u83 83),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3747,Z7723,Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3810,(R (R (R Z7751 u40 40) u104 104) u116 116),(R u65 Z24 65)⟩,⟨Z1065,(R (R Z5189 u62 62) u126 126),Z1065,Z1065⟩,⟨Z1977,Z5835,Z1977,Z1977⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6978 u92 92),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z277,(R Z4308 u86 86),Z277,Z277⟩,⟨Z1321,(R (R (R (R Z5402 u62 62) u86 86) u106 106) u126 126),Z1321,Z1321⟩,⟨Z2229,Z6312,Z2229,Z2229⟩,⟨Z3100,(R Z7117 u92 92),Z3100,Z3100⟩⟩,⟨⟨(R u76 Z497 76),(R (R (R Z4798 u62 62) u86 86) u126 126),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R (R Z1550 u86 86) u126 126),Z5598,(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨Z2389,Z6656,Z2389,Z2389⟩,⟨Z3352,Z7417,Z3352,Z3352⟩⟩,⟨⟨Z716,(R Z5086 u86 86),Z716,Z716⟩,⟨Z1822,Z5741,Z1822,Z1822⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z6838 u68 68),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3620,(R Z7659 u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3847,Z7768,(R u65 Z68 65)⟩,⟨(R Z1153 u24 24),(R Z5337 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2090,(R (R Z5859 u62 62) u126 126),Z2090,Z2090⟩,⟨(R u113 Z2952 113),Z6995,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4516,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1390 u92 92),Z5455,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2256,Z6448,Z2256,Z2256⟩,⟨(R u63 Z3232 63),(R (R Z7152 u40 40) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4837 u62 62) u126 126),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1631 u24 24),Z5648,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2476 u40 40),(R (R (R Z6724 u40 40) u68 68) u104 104),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3451,(R (R (R Z7471 u40 40) u104 104) u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z741 15),Z5123,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1873,Z5759,Z1873,Z1873⟩,⟨(R u49 Z2719 49),(R (R (R Z6868 u40 40) u68 68) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3670,(R Z7683 u92 92),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3885,(R (R Z7819 u40 40) u104 104),(R Z163 u12 12)⟩,⟨Z1235,(R Z5361 u86 86),Z1235,Z1235⟩,⟨Z2138,(R Z5996 u68 68),Z2138,Z2138⟩,⟨(R Z3013 u126 126),(R (R Z7021 u40 40) u104 104),(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4660 u106 106),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1470,(R (R Z5520 u62 62) u126 126),Z1470,Z1470⟩,⟨Z2317,Z6530,Z2317,Z2317⟩,⟨(R u127 Z3255 127),(R (R (R Z7300 u40 40) u83 83) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4864,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1734,(R (R Z5686 u62 62) u126 126),Z1734,Z1734⟩,⟨(R u49 Z2524 49),(R Z6747 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3524,(R (R Z7590 u40 40) u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z761 15),Z5146,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1920,(R (R Z5782 u62 62) u126 126),Z1920,Z1920⟩,⟨(R Z2777 u62 62),(R (R Z6894 u40 40) u104 104),(R Z2777 u62 62),(R Z2777 u62 62)⟩,⟨Z3722,(R Z7702 u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4145,(R Z7837 u116 116),(R u65 Z238 65)⟩,⟨(R Z1285 u81 81),(R Z5378 u86 86),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2154,(R Z6124 u92 92),Z2154,Z2154⟩,⟨(R u127 Z3057 127),Z7069,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4758,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1502,Z5555,Z1502,Z1502⟩,⟨Z2350,(R (R Z6630 u40 40) u104 104),Z2350,Z2350⟩,⟨(R u127 Z3296 127),(R (R (R Z7355 u40 40) u83 83) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z694,Z4892,Z694,Z694⟩,⟨Z1789,Z5715,Z1789,Z1789⟩,⟨(R u49 Z2546 49),(R Z6817 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3579,(R (R (R Z7636 u40 40) u92 92) u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5167,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1955,(R (R Z5810 u62 62) u126 126),Z1955,Z1955⟩,⟨(R u63 Z2823 63),(R Z6934 u92 92),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3760,(R Z7727 u116 116),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3765,Z7732,(R u1 Z4 1)⟩,⟨(R Z938 u20 20),(R Z5174 u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1960,(R Z5818 u106 106),Z1960,Z1960⟩,⟨(R u127 Z2841 127),Z6960,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z250,(R Z4256 u86 86),Z7845,Z250⟩,⟨Z1291,(R Z5385 u86 86),Z1291,Z1291⟩,⟨Z2189,Z6168,Z2189,Z2189⟩,⟨Z3071,Z7101,Z3071,Z3071⟩⟩,⟨⟨Z478,(R Z4784 u86 86),Z478,Z478⟩,⟨Z1511,(R (R Z5565 u62 62) u126 126),Z1511,Z1511⟩,⟨Z2359,(R (R Z6639 u40 40) u104 104),Z2359,Z2359⟩,⟨(R Z3316 u126 126),(R (R (R Z7363 u40 40) u83 83) u104 104),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩,⟨⟨Z703,Z4899,Z703,Z703⟩,⟨Z1800,Z5723,Z1800,Z1800⟩,⟨(R u113 (R u82 Z2574 82) 113),(R (R Z6825 u68 68) u92 92),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3589,(R Z7641 u92 92),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3817,(R Z7756 u116 116),(R u65 Z32 65)⟩,⟨(R Z1075 u81 81),(R Z5317 u86 86),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2015,(R (R (R Z5842 u62 62) u106 106) u126 126),Z2015,Z2015⟩,⟨(R (R Z2906 u104 104) u116 116),Z6984,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z291,Z4340,Z291,Z291⟩,⟨(R u82 Z1332 82),(R (R (R Z5411 u62 62) u86 86) u126 126),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z2240,Z6326,Z2240,Z2240⟩,⟨(R (R Z3122 u92 92) u116 116),Z7127,(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z524 15),Z4817,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5606,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2400 u106 106) u126 126),Z6694,(R (R Z2400 u106 106) u126 126),(R (R Z2400 u106 106) u126 126)⟩,⟨Z3380,(R Z7432 u92 92),Z3380,Z3380⟩⟩,⟨⟨Z721,Z5104,Z721,Z721⟩,⟨Z1833,Z5748,Z1833,Z1833⟩,⟨Z2664,(R Z6844 u68 68),Z2664,Z2664⟩,⟨Z3639,(R (R (R Z7668 u40 40) u92 92) u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3858,(R (R (R Z7779 u40 40) u104 104) u116 116),(R u1 Z90 1)⟩,⟨(R Z1181 u83 83),(R Z5344 u86 86),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2105,Z5869,Z2105,Z2105⟩,⟨Z2961,Z7000,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4552 u62 62) u126 126),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1407,(R (R Z5472 u62 62) u126 126),Z1407,Z1407⟩,⟨(R u76 Z2275 76),(R (R (R Z6468 u40 40) u92 92) u104 104),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u63 Z3238 63),Z7159,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),Z4850,(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5654,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2493,(R Z6729 u68 68),Z2493,Z2493⟩,⟨Z3464,(R Z7567 u92 92),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z746 79),Z5130,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1896,(R Z5768 u106 106),Z1896,Z1896⟩,⟨(R u113 Z2738 113),(R Z6876 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3684,Z7688,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z194,Z4005,(R (R (R Z7824 u40 40) u104 104) u116 116),Z194⟩,⟨Z1260,(R (R Z5366 u86 86) u106 106),Z1260,Z1260⟩,⟨Z2143,(R (R Z6018 u68 68) u116 116),Z2143,Z2143⟩,⟨Z3018,(R Z7031 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z415 1),Z4680,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1481,(R Z5535 u106 106),Z1481,Z1481⟩,⟨Z2329,(R (R Z6544 u40 40) u104 104),Z2329,Z2329⟩,⟨(R u127 Z3260 127),(R (R (R (R Z7336 u40 40) u83 83) u92 92) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4874,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1751,(R (R Z5704 u62 62) u126 126),Z1751,Z1751⟩,⟨(R u113 Z2530 113),(R (R Z6781 u68 68) u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3536,(R Z7602 u116 116),Z3536,Z3536⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5152,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1930,(R (R Z5788 u62 62) u126 126),Z1930,Z1930⟩,⟨(R Z2800 u126 126),(R Z6919 u83 83),(R Z2800 u126 126),(R Z2800 u126 126)⟩,⟨Z3733,(R (R Z7714 u40 40) u104 104),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3773,Z7736,(R u1 Z9 1)⟩,⟨Z1025,Z5179,Z1025,Z1025⟩,⟨Z1970,(R (R (R Z5822 u62 62) u106 106) u126 126),Z1970,Z1970⟩,⟨(R u127 Z2850 127),(R Z6968 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z261,(R Z4276 u86 86),(R Z7849 u116 116),Z261⟩,⟨Z1298,(R Z5394 u86 86),Z1298,Z1298⟩,⟨Z2212,(R (R (R Z6266 u40 40) u83 83) u104 104),Z2212,Z2212⟩,⟨Z3086,Z7106,Z3086,Z3086⟩⟩,⟨⟨(R Z483 u12 12),(R Z4789 u86 86),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1527,Z5573,Z1527,Z1527⟩,⟨(R Z2369 u62 62),(R (R (R Z6644 u40 40) u104 104) u116 116),(R Z2369 u62 62),(R Z2369 u62 62)⟩,⟨Z3320,(R (R (R (R Z7380 u40 40) u83 83) u104 104) u116 116),Z3320,Z3320⟩⟩,⟨⟨Z708,(R (R Z4903 u62 62) u126 126),Z708,Z708⟩,⟨Z1813,(R (R Z5731 u62 62) u126 126),Z1813,Z1813⟩,⟨Z2594,(R Z6830 u68 68),Z2594,Z2594⟩,⟨Z3613,(R Z7646 u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3829,Z7761,(R u1 Z37 1)⟩,⟨Z1096,(R (R (R Z5326 u62 62) u86 86) u126 126),Z1096,Z1096⟩,⟨(R Z2027 u104 104),(R Z5848 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2927 49),Z6988,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z297 u86 86),(R (R Z4417 u62 62) u126 126),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1341,(R (R (R Z5416 u62 62) u86 86) u126 126),Z1341,Z1341⟩,⟨Z2244,Z6342,Z2244,Z2244⟩,⟨(R u63 Z3140 63),Z7133,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4823,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5615,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6715 u68 68) u83 83),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3399,(R Z7441 u116 116),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z727 15),Z5110,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z5752 u62 62) u126 126),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R Z2672 u20 20),(R Z6851 u68 68),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3645,(R (R (R Z7672 u40 40) u92 92) u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3864,(R (R Z7797 u40 40) u104 104),(R u1 Z104 1)⟩,⟨(R u88 Z1216 88),(R (R (R Z5351 u62 62) u86 86) u126 126),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2128,(R Z5956 u68 68),Z2128,Z2128⟩,⟨(R Z2986 u62 62),Z7012,(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨(R u79 Z343 79),Z4576,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1420 u12 12) u20 20),(R (R Z5505 u62 62) u126 126),(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨Z2285,(R (R Z6506 u40 40) u104 104),Z2285,Z2285⟩,⟨(R u127 Z3248 127),(R Z7167 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z618,Z4854,Z618,Z618⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5661,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2504 u104 104),(R Z6738 u68 68),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3501,(R (R Z7575 u92 92) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z750 79),Z5138,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1901,(R Z5772 u106 106),Z1901,Z1901⟩,⟨(R u113 Z2745 113),(R (R Z6882 u68 68) u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3699,Z7692,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4020,(R (R Z7828 u40 40) u104 104),(R u65 Z221 65)⟩,⟨Z1267,(R Z5370 u86 86),Z1267,Z1267⟩,⟨Z2147,(R Z6040 u83 83),Z2147,Z2147⟩,⟨(R u63 Z3037 63),(R Z7035 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4716,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1494,Z5542,Z1494,Z1494⟩,⟨Z2342,Z6568,Z2342,Z2342⟩,⟨(R u63 Z3269 63),(R Z7343 u83 83),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z671,Z4881,Z671,Z671⟩,⟨(R Z1762 u106 106),Z5708,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2535 113),(R Z6807 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3553,(R (R (R Z7615 u40 40) u104 104) u116 116),Z3553,Z3553⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5158 u106 106),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1934,(R Z5797 u106 106),Z1934,Z1934⟩,⟨(R (R Z2805 u86 86) u126 126),(R Z6923 u83 83),(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩,⟨Z3742,Z7719,Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3797,(R (R Z7748 u40 40) u104 104),(R u65 Z20 65)⟩,⟨Z1049,(R (R Z5186 u62 62) u126 126),Z1049,Z1049⟩,⟨(R Z1974 u104 104),Z5829,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2870,(R Z6974 u92 92),Z2870,Z2870⟩⟩,⟨⟨Z267,(R Z4300 u86 86),Z267,Z267⟩,⟨Z1307,(R (R Z5399 u86 86) u106 106),Z1307,Z1307⟩,⟨Z2219,(R Z6280 u83 83),Z2219,Z2219⟩,⟨Z3095,(R Z7112 u92 92),Z3095,Z3095⟩⟩,⟨⟨(R u76 Z488 76),(R Z4795 u86 86),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1547 u86 86),(R (R Z5585 u62 62) u126 126),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2376,(R (R Z6650 u40 40) u104 104),Z2376,Z2376⟩,⟨Z3327,(R (R Z7396 u83 83) u116 116),Z3327,Z3327⟩⟩,⟨⟨Z712,(R (R Z5081 u86 86) u106 106),Z712,Z712⟩,⟨Z1818,(R Z5735 u106 106),Z1818,Z1818⟩,⟨(R u49 Z2610 49),(R Z6835 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3617,(R Z7650 u92 92),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3837,Z7765,(R u1 Z44 1)⟩,⟨(R (R Z1102 u18 18) u24 24),(R Z5331 u86 86),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2084,(R (R (R Z5852 u62 62) u106 106) u126 126),Z2084,Z2084⟩,⟨(R u113 Z2943 113),Z6992,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4468 u62 62) u126 126),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1383,(R (R Z5442 u62 62) u126 126),Z1383,Z1383⟩,⟨Z2250,(R (R Z6423 u40 40) u104 104),Z2250,Z2250⟩,⟨(R u127 Z3165 127),(R (R Z7138 u40 40) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4831 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1627 u24 24),(R Z5636 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6720 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3415,(R (R Z7454 u40 40) u104 104),Z3415,Z3415⟩⟩,⟨⟨(R u15 Z732 15),Z5116,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),Z5756,(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u49 Z2707 49),(R (R (R Z6865 u40 40) u68 68) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3665,(R Z7678 u92 92),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z148,Z3880,(R (R Z7802 u40 40) u104 104),Z148⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5355 u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2134 u106 106),(R Z5986 u68 68),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2995,(R (R Z7018 u40 40) u104 104),Z2995,Z2995⟩⟩,⟨⟨Z353,(R (R Z4620 u62 62) u126 126),Z353,Z353⟩,⟨Z1456,(R Z5514 u106 106),Z1456,Z1456⟩,⟨(R Z2289 u106 106),Z6518,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u127 Z3252 127),(R Z7171 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4858 u62 62) u126 126),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1712,(R (R Z5671 u62 62) u126 126),Z1712,Z1712⟩,⟨(R u49 Z2511 49),(R Z6744 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3517,Z7584,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z754 79),Z5142,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1913,(R (R Z5778 u62 62) u126 126),Z1913,Z1913⟩,⟨Z2766,Z6890,Z2766,Z2766⟩,⟨Z3718,Z7696,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4045 u62 62) u126 126),(R (R Z7832 u40 40) u104 104),(R u65 Z232 65)⟩,⟨Z1280,(R (R Z5375 u86 86) u106 106),Z1280,Z1280⟩,⟨Z2151,Z6096,Z2151,Z2151⟩,⟨(R u127 Z3050 127),(R (R (R Z7061 u40 40) u83 83) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4732 u62 62) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1499,Z5547,Z1499,Z1499⟩,⟨Z2347,Z6608,Z2347,Z2347⟩,⟨(R u63 Z3273 63),(R Z7349 u83 83),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z691,(R Z4887 u106 106),Z691,Z691⟩,⟨Z1782,Z5712,Z1782,Z1782⟩,⟨(R u49 Z2542 49),(R Z6812 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3561,Z7628,Z3561,Z3561⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z5164 u62 62) u126 126),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1944,(R (R (R Z5801 u62 62) u106 106) u126 126),Z1944,Z1944⟩,⟨(R u63 Z2814 63),(R (R Z6929 u83 83) u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3756,(R Z7724 u116 116),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3811,(R (R Z7752 u40 40) u104 104),(R u65 Z25 65)⟩,⟨(R (R Z1070 u81 81) u86 86),Z5190,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z1989,(R (R Z5836 u62 62) u126 126),Z1989,Z1989⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6979 u92 92) u116 116),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z282,(R (R (R Z4309 u62 62) u86 86) u126 126),Z282,Z282⟩,⟨(R u82 Z1322 82),(R Z5405 u86 86),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2231,Z6316,Z2231,Z2231⟩,⟨Z3109,Z7120,Z3109,Z3109⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4812 u62 62) u126 126),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R (R Z1551 u86 86) u126 126),Z5599,(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨(R (R Z2395 u106 106) u126 126),Z6660,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨Z3353,Z7422,Z3353,Z3353⟩⟩,⟨⟨Z717,(R (R (R Z5087 u62 62) u86 86) u126 126),Z717,Z717⟩,⟨Z1826,(R (R Z5742 u62 62) u126 126),Z1826,Z1826⟩,⟨Z2652,(R Z6839 u68 68),Z2652,Z2652⟩,⟨Z3632,(R (R (R Z7660 u40 40) u92 92) u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3848,(R (R Z7769 u40 40) u104 104),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1154 u24 24),(R (R (R Z5339 u62 62) u86 86) u126 126),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2093,Z5860,Z2093,Z2093⟩,⟨(R u113 Z2953 113),Z6996,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z314 15),Z4524,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R (R Z1392 u83 83) u92 92),(R (R Z5463 u62 62) u126 126),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2259,(R Z6450 u92 92),Z2259,Z2259⟩,⟨(R u63 Z3233 63),(R (R Z7154 u40 40) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u76 Z595 76),Z4838,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u88 Z1646 88),(R (R Z5649 u62 62) u126 126),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2477,(R Z6725 u68 68),Z2477,Z2477⟩,⟨Z3452,(R (R Z7472 u40 40) u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z742 79),Z5124,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1885,(R (R Z5760 u62 62) u126 126),Z1885,Z1885⟩,⟨(R u113 Z2727 113),(R Z6870 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3672,(R Z7684 u92 92),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3886,(R (R (R Z7820 u40 40) u104 104) u116 116),(R Z164 u20 20)⟩,⟨Z1236,(R (R (R Z5362 u62 62) u86 86) u126 126),Z1236,Z1236⟩,⟨Z2139,(R Z6000 u68 68),Z2139,Z2139⟩,⟨(R (R Z3014 u106 106) u126 126),Z7023,(R (R Z3014 u106 106) u126 126),(R (R Z3014 u106 106) u126 126)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4664 u106 106),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1471,(R Z5525 u106 106),Z1471,Z1471⟩,⟨Z2318,Z6532,Z2318,Z2318⟩,⟨(R u127 Z3256 127),(R (R Z7320 u83 83) u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4866,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1735,(R (R (R Z5692 u62 62) u106 106) u126 126),Z1735,Z1735⟩,⟨(R u113 Z2525 113),(R (R Z6768 u68 68) u83 83),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3525,(R Z7594 u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5147 u62 62) u126 126),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1922,Z5784,Z1922,Z1922⟩,⟨(R Z2778 u62 62),Z6895,(R Z2778 u62 62),(R Z2778 u62 62)⟩,⟨Z3724,(R (R Z7705 u40 40) u104 104),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4147,Z7839,(R u65 Z239 65)⟩,⟨(R Z1286 u81 81),(R Z5379 u86 86),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2155,Z6128,Z2155,Z2155⟩,⟨(R u127 Z3061 127),(R (R Z7075 u40 40) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z455,(R Z4761 u106 106),Z455,Z455⟩,⟨Z1503,(R (R Z5558 u62 62) u126 126),Z1503,Z1503⟩,⟨Z2352,(R (R Z6631 u40 40) u104 104),Z2352,Z2352⟩,⟨(R u127 Z3297 127),(R Z7356 u83 83),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z695,(R (R Z4893 u62 62) u126 126),Z695,Z695⟩,⟨Z1796,(R (R Z5716 u62 62) u126 126),Z1796,Z1796⟩,⟨(R u49 Z2547 49),(R (R Z6818 u68 68) u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3581,(R Z7637 u92 92),Z3581,Z3581⟩⟩,⟨⟨(R u84 (R u82 Z904 82) 84),Z5168,(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨Z1956,Z5812,Z1956,Z1956⟩,⟨(R u63 Z2826 63),Z6936,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3761,Z7728,Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3767,Z7733,(R u1 Z5 1)⟩,⟨(R Z940 u20 20),(R Z5176 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1967,(R Z5819 u106 106),Z1967,Z1967⟩,⟨(R u127 Z2846 127),Z6961,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z255,(R Z4264 u86 86),(R Z7846 u116 116),Z255⟩,⟨Z1292,(R Z5388 u86 86),Z1292,Z1292⟩,⟨Z2197,(R (R Z6248 u83 83) u92 92),Z2197,Z2197⟩,⟨Z3079,Z7103,Z3079,Z3079⟩⟩,⟨⟨(R Z480 u12 12),(R Z4785 u86 86),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1512,(R Z5567 u106 106),Z1512,Z1512⟩,⟨Z2361,(R (R Z6640 u40 40) u104 104),Z2361,Z2361⟩,⟨Z3317,(R (R (R Z7370 u40 40) u83 83) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z704,(R (R Z4900 u62 62) u126 126),Z704,Z704⟩,⟨Z1801,(R (R Z5724 u62 62) u126 126),Z1801,Z1801⟩,⟨(R u113 Z2575 113),(R (R Z6827 u68 68) u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3591,(R Z7642 u92 92),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3823,Z7758,(R (R u65 Z34 65) u81 81)⟩,⟨Z1084,(R (R Z5320 u86 86) u106 106),Z1084,Z1084⟩,⟨Z2016,(R Z5843 u106 106),Z2016,Z2016⟩,⟨Z2912,(R (R Z6985 u40 40) u104 104),Z2912,Z2912⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4365 u62 62) u126 126),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1333,(R Z5413 u86 86),Z1333,Z1333⟩,⟨Z2241,Z6328,Z2241,Z2241⟩,⟨(R (R Z3123 u92 92) u116 116),Z7128,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4819 u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5607 u62 62) u126 126),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6700,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3392,Z7434,Z3392,Z3392⟩⟩,⟨⟨Z722,Z5105,Z722,Z722⟩,⟨Z1834,(R (R Z5749 u62 62) u126 126),Z1834,Z1834⟩,⟨(R Z2669 u20 20),(R Z6846 u68 68),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3641,(R (R (R Z7669 u40 40) u92 92) u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3860,(R (R Z7780 u40 40) u104 104),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5345 u86 86) u106 106),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2109,(R (R Z5870 u62 62) u126 126),Z2109,Z2109⟩,⟨Z2968,(R (R Z7002 u40 40) u104 104),Z2968,Z2968⟩⟩,⟨⟨(R u79 Z335 79),Z4560,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1415 u12 12) u20 20),Z5477,(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨Z2276,(R Z6472 u92 92),Z2276,Z2276⟩,⟨(R u63 Z3241 63),(R Z7160 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u92 92),Z4851,(R (R u76 (R Z615 u68 68) 76) u92 92),(R (R u76 (R Z615 u68 68) 76) u92 92)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5655,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2501 u104 104),(R Z6730 u68 68),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3465,(R Z7568 u92 92),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z747 79),Z5135,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1897,(R Z5769 u106 106),Z1897,Z1897⟩,⟨(R u113 Z2739 113),(R Z6877 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3686,Z7689,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4007,(R (R Z7825 u40 40) u104 104),(R u1 Z200 1)⟩,⟨Z1262,(R Z5367 u86 86),Z1262,Z1262⟩,⟨Z2144,(R Z6026 u68 68),Z2144,Z2144⟩,⟨(R u63 Z3024 63),Z7032,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4688,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1482,Z5538,Z1482,Z1482⟩,⟨Z2330,Z6548,Z2330,Z2330⟩,⟨(R u127 Z3261 127),(R (R Z7339 u83 83) u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4875 u62 62) u126 126),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1759 u106 106),Z5705,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2531 113),(R Z6782 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3538,(R (R Z7605 u40 40) u104 104),Z3538,Z3538⟩⟩,⟨⟨(R u79 Z786 79),Z5153,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1931,(R Z5789 u106 106),Z1931,Z1931⟩,⟨(R (R Z2801 u86 86) u126 126),(R (R Z6920 u83 83) u92 92),(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩,⟨Z3735,(R (R (R Z7715 u40 40) u104 104) u116 116),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3774,(R (R Z7741 u40 40) u104 104),(R u1 Z12 1)⟩,⟨Z1037,Z5180,Z1037,Z1037⟩,⟨(R Z1971 u104 104),Z5823,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u127 Z2852 127),Z6969,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z262,(R Z4284 u86 86),(R Z7850 u116 116),Z262⟩,⟨Z1300,(R Z5395 u86 86),Z1300,Z1300⟩,⟨Z2214,(R (R (R Z6267 u40 40) u83 83) u104 104),Z2214,Z2214⟩,⟨Z3087,(R Z7107 u92 92),Z3087,Z3087⟩⟩,⟨⟨Z484,(R Z4791 u86 86),Z484,Z484⟩,⟨Z1529,(R (R Z5576 u62 62) u126 126),Z1529,Z1529⟩,⟨Z2370,(R (R Z6647 u40 40) u104 104),Z2370,Z2370⟩,⟨Z3324,(R (R (R Z7381 u40 40) u83 83) u104 104),Z3324,Z3324⟩⟩,⟨⟨Z709,(R Z5078 u86 86),Z709,Z709⟩,⟨Z1814,(R Z5732 u106 106),Z1814,Z1814⟩,⟨(R u49 Z2596 49),(R (R (R Z6832 u40 40) u68 68) u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3614,(R Z7647 u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,Z7762,(R u1 Z39 1)⟩,⟨(R (R Z1097 u18 18) u24 24),(R Z5327 u86 86),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R Z2028 u104 104),(R (R (R Z5849 u62 62) u106 106) u126 126),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2932 49),(R Z6989 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z298 u86 86),(R (R Z4419 u62 62) u126 126),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1343,(R (R (R Z5417 u62 62) u86 86) u126 126),Z1343,Z1343⟩,⟨Z2245,Z6348,Z2245,Z2245⟩,⟨(R u127 Z3162 127),(R Z7134 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4825 u62 62) u126 126),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5616 u62 62) u126 126),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6716 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3410,Z7443,Z3410,Z3410⟩⟩,⟨⟨(R u15 Z728 15),Z5111,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1866 u68 68) u104 104),Z5753,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R Z2673 u20 20),(R (R (R Z6856 u40 40) u68 68) u104 104),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3649,(R Z7673 u92 92),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3866,(R (R Z7799 u40 40) u104 104),(R u65 Z127 65)⟩,⟨(R u88 Z1218 88),(R Z5352 u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2130 u106 106),(R Z5972 u68 68),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z2987 u62 62),Z7014,(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨(R u79 Z344 79),Z4580,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1447,(R (R Z5507 u62 62) u126 126),Z1447,Z1447⟩,⟨(R u76 Z2286 76),(R (R Z6507 u40 40) u104 104),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u127 Z3249 127),Z7168,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4855,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5662 u62 62) u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2505 u104 104),(R Z6739 u68 68),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3503,Z7578,Z3503,Z3503⟩⟩,⟨⟨(R u79 Z751 79),Z5139,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1906,(R (R (R Z5773 u62 62) u106 106) u126 126),Z1906,Z1906⟩,⟨Z2750,(R Z6883 u68 68),Z2750,Z2750⟩,⟨Z3701,Z7693,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4028,(R (R Z7829 u40 40) u104 104),(R u65 Z225 65)⟩,⟨Z1268,(R Z5371 u86 86),Z1268,Z1268⟩,⟨Z2148,Z6064,Z2148,Z2148⟩,⟨Z3042,Z7036,Z3042,Z3042⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4720 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1495,Z5543,Z1495,Z1495⟩,⟨Z2343,(R (R Z6575 u40 40) u104 104),Z2343,Z2343⟩,⟨(R u63 Z3270 63),(R (R (R Z7346 u40 40) u83 83) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z688,(R (R Z4882 u62 62) u126 126),Z688,Z688⟩,⟨(R Z1763 u106 106),Z5709,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2537 113),(R Z6808 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3555,(R (R Z7616 u40 40) u104 104),Z3555,Z3555⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5159,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1941,(R Z5798 u106 106),Z1941,Z1941⟩,⟨Z2806,(R (R (R Z6925 u40 40) u83 83) u104 104),Z2806,Z2806⟩,⟨Z3745,(R Z7720 u116 116),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,(R (R Z7749 u40 40) u104 104),(R u65 Z21 65)⟩,⟨Z1063,Z5187,Z1063,Z1063⟩,⟨Z1975,Z5832,Z1975,Z1975⟩,⟨(R Z2881 u24 24),(R (R (R Z6975 u40 40) u92 92) u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z272,(R Z4304 u86 86),Z272,Z272⟩,⟨(R Z1313 u18 18),(R (R Z5400 u86 86) u106 106),(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨Z2223,(R Z6292 u83 83),Z2223,Z2223⟩,⟨Z3096,(R Z7114 u92 92),Z3096,Z3096⟩⟩,⟨⟨Z491,(R Z4796 u86 86),Z491,Z491⟩,⟨(R (R Z1548 u86 86) u126 126),(R (R Z5586 u62 62) u126 126),(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨Z2378,(R (R Z6651 u40 40) u104 104),Z2378,Z2378⟩,⟨Z3328,Z7413,Z3328,Z3328⟩⟩,⟨⟨Z714,(R Z5084 u86 86),Z714,Z714⟩,⟨Z1820,(R Z5736 u106 106),Z1820,Z1820⟩,⟨(R u113 Z2632 113),(R (R Z6836 u68 68) u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3618,(R Z7651 u92 92),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3842,(R Z7766 u116 116),(R u65 Z66 65)⟩,⟨Z1129,(R (R Z5333 u86 86) u106 106),Z1129,Z1129⟩,⟨Z2087,Z5853,Z2087,Z2087⟩,⟨(R u113 Z2946 113),Z6993,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z305 15),Z4484,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1388 u83 83) u92 92),(R (R Z5453 u62 62) u126 126),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2253,Z6428,Z2253,Z2253⟩,⟨(R u127 Z3166 127),(R Z7142 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4834,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1629,(R (R (R Z5637 u62 62) u106 106) u126 126),Z1629,Z1629⟩,⟨Z2454,(R Z6721 u68 68),Z2454,Z2454⟩,⟨Z3418,(R (R Z7468 u40 40) u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z735 15),Z5117,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),Z5757,(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u49 Z2712 49),(R (R (R (R Z6866 u40 40) u68 68) u104 104) u116 116),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3666,(R Z7681 u92 92),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z154,Z3881,Z7813,Z154⟩,⟨(R u88 Z1228 88),(R (R Z5356 u86 86) u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2135,(R Z5988 u68 68),Z2135,Z2135⟩,⟨Z3006,(R (R (R Z7019 u40 40) u104 104) u116 116),Z3006,Z3006⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4648 u62 62) u126 126),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1467,Z5517,Z1467,Z1467⟩,⟨Z2300,(R Z6522 u116 116),Z2300,Z2300⟩,⟨(R u127 Z3253 127),(R (R Z7295 u83 83) u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4859,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1723,Z5676,Z1723,Z1723⟩,⟨(R u49 Z2515 49),(R (R Z6745 u68 68) u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3519,Z7587,Z3519,Z3519⟩⟩,⟨⟨(R u79 Z757 79),Z5144,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1918,Z5779,Z1918,Z1918⟩,⟨Z2769,Z6891,Z2769,Z2769⟩,⟨Z3719,(R (R Z7698 u40 40) u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4047 u62 62) u126 126),Z7833,(R u65 Z233 65)⟩,⟨(R Z1282 u81 81),(R Z5376 u86 86),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2152,Z6112,Z2152,Z2152⟩,⟨(R u127 Z3051 127),(R Z7062 u83 83),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4754,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1500,Z5548,Z1500,Z1500⟩,⟨Z2348,Z6612,Z2348,Z2348⟩,⟨(R u63 Z3274 63),(R Z7351 u83 83),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z692,(R (R (R Z4888 u62 62) u106 106) u126 126),Z692,Z692⟩,⟨Z1786,Z5713,Z1786,Z1786⟩,⟨(R u49 Z2543 49),(R (R Z6815 u68 68) u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3566,(R Z7633 u92 92),Z3566,Z3566⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5165 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1948 u40 40),Z5803,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u63 Z2815 63),(R Z6930 u83 83),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3758,Z7725,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3813,(R (R Z7753 u40 40) u104 104),(R u65 Z27 65)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z5191 u62 62) u126 126),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R Z1999 u40 40),(R Z5838 u106 106),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6980 u92 92),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z284,(R (R (R Z4311 u62 62) u86 86) u126 126),Z284,Z284⟩,⟨(R u82 Z1323 82),(R Z5406 u86 86),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2235,Z6320,Z2235,Z2235⟩,⟨(R (R Z3119 u92 92) u116 116),(R (R Z7121 u40 40) u104 104),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨Z502,Z4813,Z502,Z502⟩,⟨(R (R Z1552 u86 86) u126 126),(R Z5601 u106 106),(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R Z2396 u106 106),Z6672,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3357,(R Z7423 u92 92),Z3357,Z3357⟩⟩,⟨⟨Z718,Z5092,Z718,Z718⟩,⟨Z1827,Z5745,Z1827,Z1827⟩,⟨Z2653,(R (R (R Z6841 u40 40) u68 68) u104 104),Z2653,Z2653⟩,⟨Z3633,(R Z7663 u92 92),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3849,(R (R Z7776 u40 40) u104 104),(R u65 Z70 65)⟩,⟨(R u88 Z1158 88),(R Z5341 u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2096,(R (R Z5865 u62 62) u126 126),Z2096,Z2096⟩,⟨(R u113 Z2955 113),Z6997,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4532,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1395,Z5464,Z1395,Z1395⟩,⟨Z2263,(R Z6456 u92 92),Z2263,Z2263⟩,⟨(R u63 Z3234 63),(R (R (R Z7155 u40 40) u104 104) u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u76 Z604 76),Z4845,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u88 Z1647 88),Z5650,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R Z2478 u40 40),(R Z6726 u68 68),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3456,(R (R Z7473 u40 40) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z743 79),Z5127,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1892,(R Z5761 u106 106),Z1892,Z1892⟩,⟨(R u113 Z2731 113),(R Z6872 u68 68),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3680,(R (R Z7685 u92 92) u116 116),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z3910 u86 86),(R (R Z7821 u40 40) u104 104),(R (R Z165 u12 12) u20 20)⟩,⟨Z1247,(R Z5363 u86 86),Z1247,Z1247⟩,⟨Z2140,(R (R (R Z6002 u40 40) u68 68) u104 104),Z2140,Z2140⟩,⟨(R Z3015 u106 106),Z7026,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4668 u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1478,(R (R Z5531 u62 62) u126 126),Z1478,Z1478⟩,⟨Z2319,Z6540,Z2319,Z2319⟩,⟨(R u127 Z3257 127),(R Z7321 u83 83),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4867 u62 62) u126 126),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1736,(R (R Z5697 u62 62) u126 126),Z1736,Z1736⟩,⟨(R u113 Z2526 113),(R (R (R (R Z6772 u40 40) u68 68) u83 83) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3528,Z7595,Z3528,Z3528⟩⟩,⟨⟨(R u15 Z766 15),Z5148,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1923,(R (R Z5785 u62 62) u126 126),Z1923,Z1923⟩,⟨(R Z2779 u62 62),(R Z6898 u116 116),(R Z2779 u62 62),(R Z2779 u62 62)⟩,⟨Z3725,Z7706,Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z244,Z4173,(R Z7841 u116 116),Z244⟩,⟨(R Z1287 u81 81),(R Z5380 u86 86),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2156,(R (R Z6143 u40 40) u104 104),Z2156,Z2156⟩,⟨(R u127 Z3062 127),Z7096,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z459,Z4764,Z459,Z459⟩,⟨Z1505,(R Z5559 u106 106),Z1505,Z1505⟩,⟨Z2353,(R (R Z6632 u40 40) u104 104),Z2353,Z2353⟩,⟨(R u127 Z3298 127),(R (R Z7359 u83 83) u116 116),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z696,Z4896,Z696,Z696⟩,⟨Z1797,(R Z5718 u106 106),Z1797,Z1797⟩,⟨(R u49 Z2549 49),(R (R Z6819 u68 68) u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3585,(R Z7638 u92 92),Z3585,Z3585⟩⟩,⟨⟨(R u84 (R u82 Z905 82) 84),Z5170,(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨Z1957,(R (R Z5813 u62 62) u126 126),Z1957,Z1957⟩,⟨(R u127 Z2834 127),(R (R Z6939 u40 40) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3762,Z7729,Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3769,(R (R Z7734 u40 40) u104 104),(R u1 Z6 1)⟩,⟨(R Z941 u20 20),(R (R (R Z5177 u62 62) u106 106) u126 126),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1968,(R Z5820 u106 106),Z1968,Z1968⟩,⟨(R u127 Z2847 127),(R (R Z6964 u40 40) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z258,(R Z4272 u86 86),(R Z7847 u116 116),Z258⟩,⟨Z1294,(R (R (R Z5389 u62 62) u86 86) u126 126),Z1294,Z1294⟩,⟨Z2210,(R Z6256 u83 83),Z2210,Z2210⟩,⟨Z3080,(R Z7104 u116 116),Z3080,Z3080⟩⟩,⟨⟨(R Z481 u12 12),(R Z4786 u86 86),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1514,(R Z5569 u106 106),Z1514,Z1514⟩,⟨Z2363,(R (R (R Z6642 u40 40) u104 104) u116 116),Z2363,Z2363⟩,⟨Z3318,(R (R (R Z7378 u40 40) u83 83) u104 104),Z3318,Z3318⟩⟩,⟨⟨Z705,Z4901,Z705,Z705⟩,⟨Z1809,(R Z5725 u106 106),Z1809,Z1809⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R Z6828 u68 68) u92 92),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3595,(R Z7644 u92 92),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z35,Z3826,Z7759,Z35⟩,⟨Z1085,(R Z5321 u86 86),Z1085,Z1085⟩,⟨(R Z2024 u104 104),(R Z5845 u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2920 49),Z6986,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z295,(R (R Z4367 u62 62) u126 126),Z295,Z295⟩,⟨(R u82 Z1334 82),(R (R (R Z5414 u62 62) u86 86) u126 126),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2242,Z6334,Z2242,Z2242⟩,⟨Z3124,(R (R Z7130 u40 40) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z531 15),Z4821,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5608,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6710,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3395,(R (R Z7437 u40 40) u104 104),Z3395,Z3395⟩⟩,⟨⟨Z723,Z5107,Z723,Z723⟩,⟨Z1838,Z5750,Z1838,Z1838⟩,⟨(R Z2670 u20 20),(R Z6847 u68 68),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3642,(R (R (R (R Z7670 u40 40) u92 92) u104 104) u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3861,(R (R Z7781 u40 40) u104 104),(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5348 u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2122,(R (R Z5871 u62 62) u126 126),Z2122,Z2122⟩,⟨Z2979,(R Z7006 u116 116),Z2979,Z2979⟩⟩,⟨⟨(R u79 Z340 79),(R Z4564 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1418 u12 12) u20 20),Z5486,(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨(R u76 Z2277 76),(R Z6480 u92 92),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u63 Z3244 63),Z7162,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u92 92),(R Z4852 u106 106),(R (R u76 (R Z616 u68 68) 76) u92 92),(R (R u76 (R Z616 u68 68) 76) u92 92)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5656 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2502 u104 104),(R Z6735 u68 68),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3498,(R (R (R Z7571 u40 40) u92 92) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z748 79),Z5136,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1899,(R Z5770 u106 106),Z1899,Z1899⟩,⟨(R u113 Z2743 113),(R Z6880 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3688,(R (R Z7690 u40 40) u104 104),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4008,(R (R Z7826 u40 40) u104 104),(R u1 Z201 1)⟩,⟨Z1264,(R Z5368 u86 86),Z1264,Z1264⟩,⟨Z2145,(R Z6028 u68 68),Z2145,Z2145⟩,⟨(R u63 Z3025 63),Z7033,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z429,(R (R Z4692 u62 62) u126 126),Z429,Z429⟩,⟨Z1490,Z5539,Z1490,Z1490⟩,⟨Z2339,Z6552,Z2339,Z2339⟩,⟨(R u127 Z3263 127),(R (R Z7341 u83 83) u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4878,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1760 u106 106),(R (R Z5706 u62 62) u126 126),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2532 113),(R (R (R Z6786 u40 40) u68 68) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3542,(R (R Z7612 u40 40) u104 104),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z787 79),Z5155,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1932,(R (R Z5795 u62 62) u126 126),Z1932,Z1932⟩,⟨(R (R Z2803 u86 86) u126 126),(R Z6921 u83 83),(R (R Z2803 u86 86) u126 126),(R (R Z2803 u86 86) u126 126)⟩,⟨Z3737,(R (R Z7716 u40 40) u104 104),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3793,Z7744,(R u1 Z18 1)⟩,⟨Z1046,(R (R Z5182 u62 62) u126 126),Z1046,Z1046⟩,⟨(R Z1972 u104 104),Z5824,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2855,(R Z6971 u92 92),Z2855,Z2855⟩⟩,⟨⟨Z263,(R (R Z4288 u86 86) u106 106),Z7851,Z263⟩,⟨Z1301,(R (R (R Z5396 u62 62) u86 86) u126 126),Z1301,Z1301⟩,⟨Z2217,(R (R (R Z6268 u40 40) u83 83) u104 104),Z2217,Z2217⟩,⟨Z3091,(R Z7108 u92 92),Z3091,Z3091⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z4792 u86 86) u106 106),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1532,(R (R Z5580 u62 62) u126 126),Z1532,Z1532⟩,⟨(R Z2373 u62 62),(R (R Z6648 u40 40) u104 104),(R Z2373 u62 62),(R Z2373 u62 62)⟩,⟨Z3325,(R (R (R Z7382 u40 40) u83 83) u104 104),Z3325,Z3325⟩⟩,⟨⟨Z710,(R Z5079 u86 86),Z710,Z710⟩,⟨Z1815,(R Z5733 u106 106),Z1815,Z1815⟩,⟨(R u49 Z2597 49),(R Z6833 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3615,(R Z7648 u92 92),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3831,(R Z7763 u116 116),(R u1 Z40 1)⟩,⟨(R (R Z1098 u18 18) u24 24),(R Z5329 u86 86),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨Z2029,(R Z5850 u106 106),Z2029,Z2029⟩,⟨Z2935,Z6990,Z2935,Z2935⟩⟩,⟨⟨(R Z299 u86 86),(R (R Z4420 u62 62) u126 126),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1357,Z5421,Z1357,Z1357⟩,⟨Z2247,Z6406,Z2247,Z2247⟩,⟨(R u127 Z3163 127),Z7135,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4827,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1606,Z5622,Z1606,Z1606⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6718 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3412,(R (R Z7446 u40 40) u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z730 15),Z5112,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z5754 u106 106),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨Z2700,(R (R (R Z6863 u40 40) u68 68) u104 104),Z2700,Z2700⟩,⟨Z3661,(R Z7674 u92 92),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3868,(R (R (R Z7800 u40 40) u104 104) u116 116),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5353 u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R Z2131 u106 106),(R (R Z5982 u68 68) u92 92),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2989,(R (R Z7016 u40 40) u104 104),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z346 79),Z4584,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1452,(R (R Z5508 u62 62) u126 126),Z1452,Z1452⟩,⟨(R u76 Z2287 76),(R (R Z6508 u40 40) u104 104),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u127 Z3250 127),Z7169,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4856,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5665 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2509 49),(R (R (R Z6741 u40 40) u68 68) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3505,(R (R Z7581 u40 40) u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z752 79),Z5140,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1911,Z5775,Z1911,Z1911⟩,⟨Z2753,(R Z6885 u83 83),Z2753,Z2753⟩,⟨Z3703,(R Z7694 u116 116),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4033,(R (R (R Z7830 u40 40) u104 104) u116 116),(R u65 Z226 65)⟩,⟨Z1273,(R (R (R Z5372 u62 62) u86 86) u126 126),Z1273,Z1273⟩,⟨Z2149,(R (R Z6075 u40 40) u104 104),Z2149,Z2149⟩,⟨(R u127 Z3045 127),(R Z7055 u83 83),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4724,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1496,(R Z5544 u106 106),Z1496,Z1496⟩,⟨Z2344,(R (R Z6603 u40 40) u104 104),Z2344,Z2344⟩,⟨(R u63 Z3271 63),(R Z7347 u83 83),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z689,(R Z4885 u106 106),Z689,Z689⟩,⟨Z1765,(R Z5710 u106 106),Z1765,Z1765⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6809 u68 68),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3557,(R (R Z7617 u40 40) u104 104),Z3557,Z3557⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z5160,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1942,(R Z5799 u106 106),Z1942,Z1942⟩,⟨(R u63 Z2808 63),(R Z6927 u83 83),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3746,Z7722,Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3800,(R (R Z7750 u40 40) u104 104),(R u65 Z23 65)⟩,⟨Z1064,Z5188,Z1064,Z1064⟩,⟨(R Z1976 u104 104),Z5833,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6977 u92 92),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z275,(R Z4305 u86 86),Z275,Z275⟩,⟨(R u82 Z1319 82),(R (R Z5401 u86 86) u106 106),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z2224,(R Z6304 u92 92),Z2224,Z2224⟩,⟨Z3097,(R (R Z7115 u92 92) u116 116),Z3097,Z3097⟩⟩,⟨⟨(R u76 Z496 76),(R Z4797 u86 86),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R Z1549 u126 126),Z5588,(R Z1549 u126 126),(R Z1549 u126 126)⟩,⟨Z2383,(R (R Z6652 u40 40) u104 104),Z2383,Z2383⟩,⟨Z3351,(R (R Z7416 u40 40) u104 104),Z3351,Z3351⟩⟩,⟨⟨Z715,(R Z5085 u86 86),Z715,Z715⟩,⟨Z1821,(R (R (R Z5737 u62 62) u106 106) u126 126),Z1821,Z1821⟩,⟨(R u113 Z2634 113),(R Z6837 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3619,(R (R (R Z7653 u40 40) u92 92) u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3843,(R Z7767 u116 116),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z1151 u24 24),(R Z5334 u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2089,Z5858,Z2089,Z2089⟩,⟨(R u113 Z2947 113),(R (R Z6994 u40 40) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4512 u62 62) u126 126),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1389 u83 83) u92 92),Z5454,(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2254,Z6436,Z2254,Z2254⟩,⟨(R Z3175 u126 126),(R (R Z7145 u40 40) u104 104),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u79 Z556 79),Z4836,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1630 u24 24),(R (R Z5646 u62 62) u126 126),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2475 u40 40),(R Z6722 u68 68),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3420,(R (R Z7470 u40 40) u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z739 15),(R Z5120 u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1871,Z5758,Z1871,Z1871⟩,⟨(R u49 Z2717 49),(R (R (R Z6867 u40 40) u68 68) u104 104),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3668,(R (R Z7682 u92 92) u116 116),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3882,(R (R Z7818 u40 40) u104 104),(R (R Z162 u12 12) u20 20)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5360 u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2137,(R Z5992 u68 68),Z2137,Z2137⟩,⟨(R (R Z3012 u106 106) u126 126),(R (R Z7020 u40 40) u104 104),(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4652 u106 106),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1468,Z5518,Z1468,Z1468⟩,⟨Z2312,Z6526,Z2312,Z2312⟩,⟨(R u127 Z3254 127),(R Z7296 u83 83),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4861 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1733,(R (R Z5679 u62 62) u126 126),Z1733,Z1733⟩,⟨(R u49 Z2518 49),(R Z6746 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3521,Z7588,Z3521,Z3521⟩⟩,⟨⟨(R u15 Z760 15),Z5145,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1919,Z5781,Z1919,Z1919⟩,⟨Z2776,Z6892,Z2776,Z2776⟩,⟨Z3721,Z7700,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4048 u62 62) u126 126),Z7836,(R u65 Z237 65)⟩,⟨(R Z1283 u81 81),(R Z5377 u86 86),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2153,Z6120,Z2153,Z2153⟩,⟨(R u127 Z3056 127),(R Z7067 u83 83),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4757,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1501,(R (R Z5550 u62 62) u126 126),Z1501,Z1501⟩,⟨Z2349,Z6628,Z2349,Z2349⟩,⟨(R u127 Z3295 127),(R Z7352 u83 83),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z693,Z4890,Z693,Z693⟩,⟨Z1787,Z5714,Z1787,Z1787⟩,⟨(R u49 Z2544 49),(R Z6816 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3572,(R Z7635 u92 92),Z3572,Z3572⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5166,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1950 u40 40),Z5805,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u63 Z2820 63),(R Z6931 u83 83),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3759,Z7726,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3814,Z7754,(R u65 Z28 65)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z5192 u62 62) u126 126),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R Z2001 u40 40),(R Z5839 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u88 Z2889 88),(R Z6981 u92 92),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z286,(R (R (R Z4312 u62 62) u86 86) u126 126),Z286,Z286⟩,⟨Z1324,(R (R (R Z5407 u62 62) u86 86) u126 126),Z1324,Z1324⟩,⟨Z2237,(R (R Z6323 u40 40) u104 104),Z2237,Z2237⟩,⟨(R Z3120 u92 92),Z7122,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R Z510 u106 106),Z4815,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5604,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2397 u106 106) u126 126),Z6688,(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,⟨Z3359,(R Z7424 u92 92),Z3359,Z3359⟩⟩,⟨⟨Z719,Z5100,Z719,Z719⟩,⟨Z1828,(R (R Z5746 u62 62) u126 126),Z1828,Z1828⟩,⟨Z2658,(R Z6842 u68 68),Z2658,Z2658⟩,⟨Z3635,(R Z7665 u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3854,(R (R Z7777 u40 40) u104 104),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u88 Z1159 88),(R Z5342 u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2102,Z5866,Z2102,Z2102⟩,⟨(R u113 Z2956 113),(R Z6998 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4549 u62 62) u126 126),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1398,(R Z5466 u106 106),Z1398,Z1398⟩,⟨(R Z2264 u12 12),(R Z6464 u92 92),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u63 Z3235 63),(R (R Z7156 u40 40) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u92 92),(R (R Z4848 u62 62) u126 126),(R (R u76 (R Z612 u68 68) 76) u92 92),(R (R u76 (R Z612 u68 68) 76) u92 92)⟩,⟨(R Z1655 u92 92),(R (R Z5652 u62 62) u126 126),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R Z2479 u40 40),(R Z6727 u68 68),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3458,Z7485,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z744 79),Z5128,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1893,Z5766,Z1893,Z1893⟩,⟨(R u113 Z2732 113),(R Z6873 u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3682,(R (R Z7686 u92 92) u116 116),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z3970 u62 62) u126 126),(R (R Z7822 u40 40) u104 104),(R (R Z166 u12 12) u20 20)⟩,⟨Z1254,(R Z5364 u86 86),Z1254,Z1254⟩,⟨Z2141,(R (R (R Z6003 u40 40) u68 68) u104 104),Z2141,Z2141⟩,⟨(R (R Z3016 u106 106) u126 126),(R Z7028 u116 116),(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R (R (R Z4672 u62 62) u106 106) u126 126),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1479,Z5532,Z1479,Z1479⟩,⟨Z2326,(R (R Z6542 u40 40) u104 104),Z2326,Z2326⟩,⟨(R u127 Z3258 127),(R (R (R Z7325 u40 40) u83 83) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4869 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1737,(R (R Z5701 u62 62) u126 126),Z1737,Z1737⟩,⟨(R u113 Z2527 113),(R (R Z6777 u68 68) u83 83),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3531,Z7596,Z3531,Z3531⟩⟩,⟨⟨(R u15 Z767 15),Z5149,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1924,Z5786,Z1924,Z1924⟩,⟨Z2782,Z6899,Z2782,Z2782⟩,⟨Z3726,Z7710,Z3726,Z3726⟩⟩⟩,⟨⟨⟨Z247,Z4175,Z7842,Z247⟩,⟨Z1288,(R (R (R Z5381 u62 62) u86 86) u126 126),Z1288,Z1288⟩,⟨Z2159,(R (R Z6144 u40 40) u104 104),Z2159,Z2159⟩,⟨(R u127 Z3063 127),Z7097,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z466,Z4766,Z466,Z466⟩,⟨Z1506,Z5561,Z1506,Z1506⟩,⟨Z2355,(R (R Z6635 u40 40) u104 104),Z2355,Z2355⟩,⟨(R u127 Z3299 127),(R Z7360 u83 83),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z697,(R (R Z4897 u62 62) u126 126),Z697,Z697⟩,⟨Z1798,Z5721,Z1798,Z1798⟩,⟨(R u113 Z2572 113),(R (R (R (R Z6822 u40 40) u68 68) u92 92) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3586,(R Z7639 u92 92),Z3586,Z3586⟩⟩,⟨⟨(R u84 (R u82 Z906 82) 84),(R (R Z5171 u62 62) u126 126),(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨Z1958,Z5814,Z1958,Z1958⟩,⟨(R u127 Z2837 127),(R Z6943 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3763,(R Z7730 u116 116),Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29865 ok29865)
