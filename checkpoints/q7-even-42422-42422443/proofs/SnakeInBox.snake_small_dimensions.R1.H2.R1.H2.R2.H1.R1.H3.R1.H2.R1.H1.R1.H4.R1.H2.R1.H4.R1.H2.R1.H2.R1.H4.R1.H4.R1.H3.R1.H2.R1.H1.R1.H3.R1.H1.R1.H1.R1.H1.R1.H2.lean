import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s41160 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424567) (lf 846770193803214890) (lf 57349)) (node (lf 160535408844804) (lf 136351656640566) (lf 160535408844804) (lf 160535408844804)) (node (lf 5436465169) (lf 1044940128051331110) (lf 5436465169) (lf 5436465169)) (node (lf 16040943823) (lf 8560136001704948105224) (lf 16040943823) (lf 16040943823))) (node (node (lf 92368641532038) (lf 3342691) (lf 8117414167024857743410) (lf 92368641532038)) (node (lf 15771984011) (lf 131956025983066) (lf 15771984011) (lf 15771984011)) (node (lf 12618104422856248573974) (lf 1004410481391730744) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1135041812513980628) (lf 828739302619283468) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 79724190736521) (lf 131951059927056) (lf 945863679390908484) (lf 79724190736521)) (node (lf 135801968418983) (lf 891787499385962504) (lf 135801968418983) (lf 135801968418983)) (node (lf 1826911) (lf 1098987173548294214) (lf 1826911) (lf 1826911)) (node (lf 70926889492573) (lf 7748479269057321205780) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 12550627467) (lf 9297942731852075089960) (lf 12550627467) (lf 12550627467)) (node (lf 14228693124) (lf 891817739512496148) (lf 14228693124) (lf 14228693124)) (node (lf 9076870068535266164902) (lf 7231790284410349322248) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 17249018081) (lf 891820483057057828) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1409359877) (lf 3227973) (lf 909828284765110320) (lf 1409359877)) (node (lf 127005875364007) (lf 119860592590926) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410953392339) (lf 1044940128319766570) (lf 120410953392339) (lf 120410953392339)) (node (lf 111225898279995991998988336) (lf 9002920909869565952008) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 13624270987) (lf 3178869) (lf 7231970454783723536440) (lf 13624270987)) (node (lf 61026049810471) (lf 8855419056655101018196) (lf 61026049810471) (lf 61026049810471)) (node (lf 16644833494) (lf 909832140706365500) (lf 16644833494) (lf 16644833494)) (node (lf 16577781943) (lf 8560235083095773691916) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013707411) (lf 8043744265628499492880) (lf 1044943972181082182) (lf 12013707411)) (node (lf 16644513974) (lf 1062924286098661384) (lf 16644513974) (lf 16644513974)) (node (lf 1153045214564941984) (lf 120952655151184) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304224653533) (lf 9002920916466635718676) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 103914386186389) (lf 116559507521576) (lf 103914386186389) (lf 103914386186389)) (node (lf 126458200178887) (lf 1062954525352886292) (lf 126458200178887) (lf 126458200178887)) (node (lf 1117024664621465828) (lf 891787497707962376) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3293453) (lf 134148203872292) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1105927) (lf 3260753) (lf 909834881834975280) (lf 1105927)) (node (lf 57727112241161) (lf 123157516910646) (lf 57727112241161) (lf 57727112241161)) (node (lf 64327672045651) (lf 6375997488) (lf 64327672045651) (lf 64327672045651)) (node (lf 8255332403) (lf 666609713886167052) (lf 8255332403) (lf 8255332403))) (node (node (lf 9731940485) (lf 3441021) (lf 909828285167910968) (lf 9731940485)) (node (lf 3288670225) (lf 105013293342740) (lf 3288670225) (lf 3288670225)) (node (lf 8191345281055680184474) (lf 122608700489796) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16712130745) (lf 1044916484390027284) (lf 16712130745) (lf 16712130745))) (node (node (lf 116558232961156) (lf 131951865233436) (lf 1062970465587003472) (lf 116558232961156)) (node (lf 138001394393259) (lf 882782499154460684) (lf 138001394393259) (lf 138001394393259)) (node (lf 7315726437) (lf 1098993765584724050) (lf 7315726437) (lf 7315726437)) (node (lf 974943) (lf 91262686642212) (lf 974943) (lf 974943))) (node (node (lf 8117288054694580748428) (lf 8855446054063609479208) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1477237857751449608) (lf 108864469516324) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 15906726091) (lf 8117333079141820743688) (lf 15906726091) (lf 15906726091)) (node (lf 3490077) (lf 6936804525309719674918) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208417415) (lf 3539291) (lf 120952453726256) (lf 11208417415)) (node (lf 127555698237606) (lf 123159127523406) (lf 127555698237606) (lf 127555698237606)) (node (lf 121510330785941) (lf 891817741525762098) (lf 121510330785941) (lf 121510330785941)) (node (lf 13724936103172250681444) (lf 990868890009763852) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13892722831) (lf 92368640737296) (lf 8117459208518689669180) (lf 13892722831)) (node (lf 133053122240658) (lf 74773166325768) (lf 133053122240658) (lf 133053122240658)) (node (lf 123709890978005) (lf 909835989198389318) (lf 123709890978005) (lf 123709890978005)) (node (lf 8255135803) (lf 990873288056373268) (lf 8255135803) (lf 8255135803))) (node (node (lf 3825377289) (lf 8855392004271011168284) (lf 3825377289) (lf 3825377289)) (node (lf 139100906021021) (lf 81370236092436) (lf 139100906021021) (lf 139100906021021)) (node (lf 1099008067021611204) (lf 5460866824533992112136) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 9445859000902036996286) (lf 115454224236580) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1269903) (lf 116559910174766) (lf 1269903) (lf 1269903)) (node (lf 1053962173398212746) (lf 134153237332004) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16175177963) (lf 8560090965708674318344) (lf 16175177963) (lf 16175177963)) (node (lf 3227943) (lf 8707908129171172032550) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 155655) (lf 3391803) (lf 8707854088174666743850) (lf 155655)) (node (lf 56628540203047) (lf 123157785346106) (lf 56628540203047) (lf 56628540203047)) (node (lf 6510223377) (lf 860285396771553322) (lf 6510223377) (lf 6510223377)) (node (lf 16040714415) (lf 7748515291257270468616) (lf 16040714415) (lf 16040714415))) (node (node (lf 1812045835) (lf 3342697) (lf 8560172053591711318066) (lf 1812045835)) (node (lf 15906201741) (lf 136354475212896) (lf 15906201741) (lf 15906201741)) (node (lf 16577650887) (lf 909832140437930040) (lf 16577650887) (lf 16577650887)) (node (lf 8121147495) (lf 8560136003903971360780) (lf 8121147495) (lf 8121147495))) (node (node (lf 79724123619464) (lf 102264245534736) (lf 1098986069003206724) (lf 79724123619464)) (node (lf 9076653869361651826838) (lf 105012487913480) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778319) (lf 1004418179181199434) (lf 778319) (lf 778319)) (node (lf 68726792364093) (lf 7305793440084505690132) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1286173) (lf 116559507521576) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 1004413777510744084) (lf 1630279) (lf 1630279)) (node (lf 8121098345) (lf 7748299118475156291592) (lf 8121098345) (lf 8121098345)) (node (lf 3219847) (lf 1044942872669356068) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483134469) (lf 3424585) (lf 1044936275599491120) (lf 2483134469)) (node (lf 1035927981128999046) (lf 123159530176596) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 120410819158163) (lf 1098983323848310826) (lf 120410819158163) (lf 120410819158163)) (node (lf 1153054011731837160) (lf 1098953083654373384) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 7453250302387237781643) (lf 3252619) (lf 8560136028093227171896) (lf 7453250302387237781643)) (node (lf 131403384971431) (lf 9298167936022699835476) (lf 131403384971431) (lf 131403384971431)) (node (lf 51133398278171) (lf 990896933999181884) (lf 51133398278171) (lf 51133398278171)) (node (lf 66528440393833) (lf 8707854071681992327180) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12013756563) (lf 6420223628153316507676) (lf 9003056051943247773766) (lf 12013756563)) (node (lf 1531963) (lf 1099000913752653832) (lf 1531963) (lf 1531963)) (node (lf 876647) (lf 129755190755408) (lf 876647) (lf 876647)) (node (lf 139104664527037) (lf 1062930883168305172) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 121508719730843) (lf 131952670539816) (lf 121508719730843) (lf 121508719730843)) (node (lf 1035945575865442438) (lf 1098959680724262932) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1117024664621465768) (lf 990866690986508296) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3490065) (lf 1044956066809085988) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2617368583) (lf 3227987) (lf 1044942872669356080) (lf 2617368583)) (node (lf 31338833158153) (lf 8855419040162426601526) (lf 31338833158153) (lf 31338833158153)) (node (lf 64327135158293) (lf 120959097602096) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662547) (lf 666609716033650700) (lf 16443662547) (lf 16443662547))) (node (node (lf 1171471) (lf 3383707) (lf 1044936275599687736) (lf 1171471)) (node (lf 1466419) (lf 105015977697340) (lf 1466419) (lf 1466419)) (node (lf 1810525) (lf 990899682979577924) (lf 1810525) (lf 1810525)) (node (lf 16712114409) (lf 9002758786880050085908) (lf 16712114409) (lf 16712114409))) (node (node (lf 450583) (lf 102265050841116) (lf 8560280157574954451026) (lf 450583)) (node (lf 7010609527555859234970) (lf 909832137485139980) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852630117) (lf 1062970471157170268) (lf 7852630117) (lf 7852630117)) (node (lf 2105583) (lf 91264834125860) (lf 2105583) (lf 2105583))) (node (node (lf 8117414157133615890572) (lf 100067235512366) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1486246157188972619) (lf 111057050353700) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16846250187) (lf 846751500763267080) (lf 16846250187) (lf 16846250187)) (node (lf 3440927) (lf 8560118003799113007142) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1122313) (lf 3293533) (lf 990907372917112880) (lf 1122313)) (node (lf 1400875) (lf 117661971955796) (lf 1400875) (lf 1400875)) (node (lf 16443482325) (lf 945860937054306354) (lf 16443482325) (lf 16443482325)) (node (lf 13724936103172250566740) (lf 9002776796880513089548) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 13892706439) (lf 9150341744470226436112) (lf 945859281344397372) (lf 13892706439)) (node (lf 31339772796967) (lf 860280996443275272) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733455517) (lf 122608834707526) (lf 121510733455517) (lf 121510733455517)) (node (lf 16980598971) (lf 7748434233061047418900) (lf 16980598971) (lf 16980598971))) (node (node (lf 153935386148872) (lf 8855419025868775440412) (lf 153935386148872) (lf 153935386148872)) (node (lf 1564855) (lf 860280997248581652) (lf 1564855) (lf 1564855)) (node (lf 7449927719) (lf 6936606350433440595976) (lf 7449927719) (lf 7449927719)) (node (lf 8658067553) (lf 134148203610148) (lf 8658067553) (lf 8658067553))) (node (node (lf 1564823) (lf 8855364992568851546158) (lf 1564823) (lf 1564823)) (node (lf 100949364644900102929432590) (lf 860285396503117862) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980517101) (lf 7305739390291907379208) (lf 16980517101) (lf 16980517101)) (node (lf 3309867) (lf 891806189405732906) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 97861903990832) (lf 1138821)) (node (lf 10847144907794660253702) (lf 1736788) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1728595) (lf 882798991828877354) (lf 1728595) (lf 1728595)) (node (lf 62129722695761) (lf 891787498379329544) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5033287691) (lf 3260781) (lf 9002920932959310135346) (lf 5033287691)) (node (lf 15839084684) (lf 138555109113976) (lf 15839084684) (lf 15839084684)) (node (lf 15101255893) (lf 990896933730746424) (lf 15101255893) (lf 15101255893)) (node (lf 7986667575) (lf 8117450174931155845132) (lf 7986667575) (lf 7986667575))) (node (node (lf 1204243) (lf 117657408552976) (lf 8560280149878373056580) (lf 1204243)) (node (lf 8120639543) (lf 1004418174752014344) (lf 8120639543) (lf 8120639543)) (node (lf 1827023) (lf 1044946171204460618) (lf 1827023) (lf 1827023)) (node (lf 139105067245789) (lf 8560172037099036901396) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 33537050976269) (lf 100066832859176) (lf 33537050976269) (lf 33537050976269)) (node (lf 6912925767) (lf 945837291984273428) (lf 6912925767) (lf 6912925767)) (node (lf 108807751488355205487820840) (lf 9002677715489687502856) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3293443) (lf 945864778902454308) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630814725) (lf 3244363) (lf 909830483788398640) (lf 4630814725)) (node (lf 31338833174565) (lf 131955757547606) (lf 31338833174565) (lf 31338833174565)) (node (lf 133605361344659) (lf 105015977410608) (lf 133605361344659) (lf 133605361344659)) (node (lf 140753663541480) (lf 9002956938666584981512) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1206973497100812292) (lf 3449251) (lf 7748515317645549535288) (lf 1206973497100812292)) (node (lf 1071961176664260774) (lf 9298239994716249522262) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 138003542139091) (lf 1098983325056270396) (lf 138003542139091) (lf 138003542139091)) (node (lf 13872528070710259515448) (lf 9003074034455920082956) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1220629) (lf 8855193845887406506012) (lf 8560235117180634153034) (lf 1220629)) (node (lf 11584825526706189451290) (lf 76972189581324) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1892581) (lf 990907373118521426) (lf 1892581) (lf 1892581)) (node (lf 9445872513900345131196) (lf 8707809040083765051412) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 103914654638221) (lf 8265069178910537269288) (lf 103914654638221) (lf 103914654638221)) (node (lf 7047094343) (lf 105014769303588) (lf 7047094343) (lf 7047094343)) (node (lf 8255283307) (lf 747672308155727880) (lf 8255283307) (lf 8255283307)) (node (lf 3326229) (lf 1099008059235991588) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4765048839) (lf 3490133) (lf 990900775847247920) (lf 4765048839)) (node (lf 57728186064937) (lf 116560715481146) (lf 57728186064937) (lf 57728186064937)) (node (lf 64327135043605) (lf 129749620613168) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315731) (lf 8707529812508821061644) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301723147) (lf 3506559) (lf 9003002001051137835064) (lf 5301723147)) (node (lf 1378164161762451474) (lf 134153237332063) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 68725718605909) (lf 1044942872669577284) (lf 68725718605909) (lf 68725718605909)) (node (lf 141303956185273) (lf 9002776801278559600660) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12282159251) (lf 119857237147676) (lf 9003056058540317540434) (lf 12282159251)) (node (lf 9224227823600260169882) (lf 1004423672578670604) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852564517) (lf 1062977068226936936) (lf 7852564517) (lf 7852564517)) (node (lf 2056431) (lf 93461709930532) (lf 2056431) (lf 2056431))) (node (node (lf 778263) (lf 116559910174766) (lf 778263) (lf 778263)) (node (lf 12175328519692063694858) (lf 115455096930340) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1941613) (lf 945830694041813000) (lf 1941613) (lf 1941613)) (node (lf 3178789) (lf 8117450189224807006246) (lf 3178789) (lf 3178789)))) (node (node (node (lf 139273) (lf 3408225) (lf 1044956066809086000) (lf 139273)) (node (lf 1342130966965370923) (lf 136353669906516) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 16443416725) (lf 1044932977064927282) (lf 16443416725) (lf 16443416725)) (node (lf 139104933028069) (lf 76971183046668) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9346855575561) (lf 8264925050528321617936) (lf 8560280145480326545468) (lf 9346855575561)) (node (lf 11437512781245968695318) (lf 860285394489851912) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 139103322218653) (lf 990900782491205702) (lf 139103322218653) (lf 139103322218653)) (node (lf 16846250171) (lf 828743700665794580) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107127819) (lf 6715398561528040243240) (lf 6107127819) (lf 6107127819)) (node (lf 1441222253529727024) (lf 860285395295158292) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 16577798375) (lf 8117197971152999383048) (lf 16577798375) (lf 16577798375)) (node (lf 1056889) (lf 882806686598234148) (lf 1056889) (lf 1056889))) (node (node (lf 10805813393) (lf 102266795671606) (lf 10805813393) (lf 10805813393)) (node (lf 131405532684431) (lf 882810541465698342) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584211023) (lf 8560117987306438590472) (lf 7584211023) (lf 7584211023)) (node (lf 3211569) (lf 1062942977795948586) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204363) (lf 3522881) (lf 1098976173398310960) (lf 1204363)) (node (lf 127005338443943) (lf 1966192) (lf 127005338443943) (lf 127005338443943)) (node (lf 12470404365078758055954) (lf 105014769614890) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 70926084153393) (lf 8707754990291166740488) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 10403029131) (lf 3457393) (lf 1098976173398556722) (lf 10403029131)) (node (lf 26941189349415) (lf 8265123242996786741326) (lf 26941189349415) (lf 26941189349415)) (node (lf 136354475983060) (lf 1098983324787834936) (lf 136354475983060) (lf 136354475983060)) (node (lf 16712130743) (lf 990868890010124300) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570256915) (lf 136349106503696) (lf 9003056050843736145988) (lf 5570256915)) (node (lf 991289) (lf 1044940126038065160) (lf 991289) (lf 991289)) (node (lf 12987084341976450695248) (lf 1099000918181838922) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 139105067049149) (lf 9002902902068126203924) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10478164980977407000588) (lf 8855256902879259574312) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 127008023109831) (lf 1004423673115541524) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803301) (lf 801715503818375176) (lf 136905372803301) (lf 136905372803301)) (node (lf 3457287) (lf 115454224498724) (lf 3457287) (lf 3457287)))) (node (node (node (lf 10000375941) (lf 3490127) (lf 1044938474622779440) (lf 10000375941)) (node (lf 26940786663433) (lf 138553498501216) (lf 26940786663433) (lf 26940786663433)) (node (lf 1089990970819895442) (lf 108858027065392) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 8255348851) (lf 8707908112678497615880) (lf 8255348851) (lf 8255348851))) (node (node (lf 86321394720907) (lf 3219847) (lf 9002893914660080746552) (lf 86321394720907)) (node (lf 26941189333009) (lf 9298239996915272777818) (lf 26941189333009) (lf 26941189333009)) (node (lf 138003542139035) (lf 909834889686761540) (lf 138003542139035) (lf 138003542139035)) (node (lf 136905775554793) (lf 891794094777729044) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 117108525670533) (lf 100066027552796) (lf 1044950569250865232) (lf 117108525670533)) (node (lf 103916399648939) (lf 860285394758287372) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990887) (lf 1044957723190165586) (lf 1990887) (lf 1990887)) (node (lf 9445872510601273245884) (lf 9003001981259928535060) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 121506572181645) (lf 8855392010868080934952) (lf 121506572181645) (lf 121506572181645)) (node (lf 5436383241) (lf 105015977410596) (lf 5436383241) (lf 5436383241)) (node (lf 7181262891) (lf 8117315064743311228936) (lf 7181262891) (lf 7181262891)) (node (lf 3522841) (lf 1044926379994775590) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11208302727) (lf 3539287) (lf 111056043720752) (lf 11208302727)) (node (lf 128105521160359) (lf 8265069188806141919290) (lf 128105521160359) (lf 128105521160359)) (node (lf 16443416787) (lf 860290894866645042) (lf 16443416787) (lf 16443416787)) (node (lf 2007157) (lf 828739301008506892) (lf 2007157) (lf 2007157))) (node (node (lf 81605370723237347941498886) (lf 8043483056850111528976) (lf 8117450201319434911804) (lf 81605370723237347941498886)) (node (lf 133602945163411) (lf 860268901815189512) (lf 133602945163411) (lf 133602945163411)) (node (lf 53332555767837) (lf 1062972120760156228) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056315) (lf 891794094777827348) (lf 2056315) (lf 2056315))) (node (node (lf 14429905047) (lf 138548935098396) (lf 9003074078436385194076) (lf 14429905047)) (node (lf 68723570860061) (lf 1062954524816015372) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638241477) (lf 1099005860212703327) (lf 15638241477) (lf 15638241477)) (node (lf 2023647) (lf 107756703318052) (lf 2023647) (lf 2023647))) (node (node (lf 1319055) (lf 100067235512366) (lf 1319055) (lf 1319055)) (node (lf 128657491869899) (lf 127556167467044) (lf 128657491869899) (lf 128657491869899)) (node (lf 1639378441600868458) (lf 1098953083654111240) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3309861) (lf 990883183661285414) (lf 3309861) (lf 3309861)))) (node (node (node (lf 756683911430455428) (lf 3514795) (lf 1099005860212703280) (lf 756683911430455428)) (node (lf 11745452171) (lf 131955757547606) (lf 11745452171) (lf 11745452171)) (node (lf 134704470204565) (lf 1099000916571226162) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298276040563618513108) (lf 1098955282677366796) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 44533509398541) (lf 113259361976336) (lf 8560181070686570725444) (lf 44533509398541)) (node (lf 135802102669491) (lf 882810539452432392) (lf 135802102669491) (lf 135802102669491)) (node (lf 9298167940976811344028) (lf 1044943972181205062) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 68727732084845) (lf 7231970434992514236436) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12550643867) (lf 7895990182247599030312) (lf 12550643867) (lf 12550643867)) (node (lf 1613893) (lf 1004406080929234964) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 6272559592575707807752) (lf 16040911015) (lf 16040911015)) (node (lf 17249050873) (lf 1044936275599491108) (lf 17249050873) (lf 17249050873))) (node (node (lf 160531382312964) (lf 117659958689846) (lf 160531382312964) (lf 160531382312964)) (node (lf 1071978770998018190) (lf 105014501179430) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194347) (lf 7305757404690416893960) (lf 16175194347) (lf 16175194347)) (node (lf 3227955) (lf 6936804527508742930474) (lf 3227955) (lf 3227955)))))) (node (node (node (node (node (lf 90117) (lf 3506487) (lf 8117450191423830261802) (lf 90117)) (node (lf 1368103) (lf 138550679928886) (lf 1368103) (lf 1368103)) (node (lf 62128917192783) (lf 1098983323579875366) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040943791) (lf 9002857859474782650376) (lf 16040943791) (lf 16040943791))) (node (node (lf 92368641532036) (lf 3211625) (lf 7453367409167124955186) (lf 92368641532036)) (node (lf 1053944579064422538) (lf 136354072559706) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 14430134471) (lf 891817741928415288) (lf 14430134471) (lf 14430134471)) (node (lf 1135043461982748884) (lf 8117396131735627300876) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 88520417976457) (lf 138548129792016) (lf 990899676335702084) (lf 88520417976457)) (node (lf 7010591510958326464662) (lf 1004411577682149384) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794719) (lf 1098987168514957382) (lf 794719) (lf 794719)) (node (lf 68727329366109) (lf 8117414150532183326740) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698111115) (lf 100066832859176) (lf 14698111115) (lf 14698111115)) (node (lf 15302434948) (lf 891794096455729172) (lf 15302434948) (lf 15302434948)) (node (lf 1908841) (lf 7305577260705321746440) (lf 1908841) (lf 1908841)) (node (lf 17248952545) (lf 107757508788260) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 2483101701) (lf 3260741) (lf 101160438923312) (lf 2483101701)) (node (lf 819750800968704134) (lf 123159127523406) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 133605092925651) (lf 1044928579018416170) (lf 133605092925651) (lf 133605092925651)) (node (lf 111225898279995991730552880) (lf 945830694042075144) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 11476885643) (lf 3277173) (lf 7305757431078695960632) (lf 11476885643)) (node (lf 61026049777679) (lf 9150566961834990714964) (lf 61026049777679) (lf 61026049777679)) (node (lf 16644833492) (lf 105015977574460) (lf 16644833492) (lf 16644833492)) (node (lf 16577650871) (lf 8707809035685718540300) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161191059) (lf 9150548910053085855760) (lf 1098987168514834502) (lf 14161191059)) (node (lf 136351858475176) (lf 1062972116733624328) (lf 136351858475176) (lf 136351858475176)) (node (lf 843877) (lf 122610311200848) (lf 843877) (lf 843877)) (node (lf 141304224653501) (lf 945837291111841812) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 121506572230805) (lf 117659019165736) (lf 121506572230805) (lf 121506572230805)) (node (lf 117661570228358) (lf 1062930883168428052) (lf 117661570228358) (lf 117661570228358)) (node (lf 9150666052579048063144) (lf 909801896485879816) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3326221) (lf 990907372917112868) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1006706695) (lf 3293521) (lf 107757508788272) (lf 1006706695)) (node (lf 31339370061861) (lf 131953610063926) (lf 31339370061861) (lf 31339370061861)) (node (lf 51132995624981) (lf 14965932080) (lf 51132995624981) (lf 51132995624981)) (node (lf 7718199347) (lf 6789068428839538032652) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537279629) (lf 3506557) (lf 8560199078488010473528) (lf 10537279629)) (node (lf 7583703081) (lf 12818571312) (lf 7583703081) (lf 7583703081)) (node (lf 9224371956933029675162) (lf 945863686705791044) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303956283625) (lf 1062930883167944724) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 954848892909928580) (lf 138548935098396) (lf 1098999263142838352) (lf 954848892909928580)) (node (lf 102816351084699) (lf 1004410478438940684) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852597349) (lf 1044956072647655516) (lf 7852597349) (lf 7852597349)) (node (lf 14093889000144529899614) (lf 828753594659684388) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 8117414157133615939732) (lf 9150593959243499175976) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1477237857751433224) (lf 108858027065380) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 15906726059) (lf 8707628889501600137224) (lf 15906726059) (lf 15906726059)) (node (lf 3522845) (lf 7231952430489609371686) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355901063) (lf 3195229) (lf 127550328799280) (lf 13355901063)) (node (lf 127554691580040) (lf 131955220676686) (lf 127554691580040) (lf 127554691580040)) (node (lf 134704470319301) (lf 1004411580500721714) (lf 134704470319301) (lf 134704470319301)) (node (lf 13724936103172250681428) (lf 1062926485121433612) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 11745222795) (lf 7822176171160722800656) (lf 8560181066288524214332) (lf 11745222795)) (node (lf 133053390676114) (lf 122604673597448) (lf 133053390676114) (lf 133053390676114)) (node (lf 139103322218715) (lf 909835982755938374) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599027) (lf 1044916484390125588) (lf 16980599027) (lf 16980599027))) (node (node (lf 153933104447496) (lf 9298113862040845713436) (lf 153933104447496) (lf 153933104447496)) (node (lf 16980091037) (lf 122605478903828) (lf 16980091037) (lf 16980091037)) (node (lf 1892455) (lf 630578717038575624) (lf 1892455) (lf 1892455)) (node (lf 2105473) (lf 120952453464100) (lf 2105473) (lf 2105473))) (node (node (lf 1564827) (lf 123156980039726) (lf 1564827) (lf 1564827)) (node (lf 1695823) (lf 134148203995172) (lf 1695823) (lf 1695823)) (node (lf 16980484331) (lf 9002812823478508863496) (lf 16980484331) (lf 16980484331)) (node (lf 3162411) (lf 9003056034351061729318) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 155659) (lf 3522875) (lf 9003056036550084984874) (lf 155659)) (node (lf 56628003266567) (lf 131953878499386) (lf 56628003266567) (lf 56628003266567)) (node (lf 7583965201) (lf 860288695306485802) (lf 7583965201) (lf 7583965201)) (node (lf 8855513644349823500462) (lf 8560172030501967134728) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 2885787659) (lf 3457387) (lf 9002893911361545863218) (lf 2885787659)) (node (lf 15906349197) (lf 138553498501216) (lf 15906349197) (lf 15906349197)) (node (lf 14430036119) (lf 105015709139000) (lf 14430036119) (lf 14430036119)) (node (lf 8121147479) (lf 9002857861673805905932) (lf 8121147479) (lf 8121147479))) (node (node (lf 87970662170764) (lf 7896044212248988041232) (lf 8117513256112264724548) (lf 87970662170764)) (node (lf 9076653868811560468630) (lf 122604673957896) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843423) (lf 990902981514461258) (lf 1843423) (lf 1843423)) (node (lf 114852675792889672658288700) (lf 882786896194338836) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15944730714125) (lf 123156577386536) (lf 15944730714125) (lf 15944730714125)) (node (lf 5839118407) (lf 105013293219860) (lf 5839118407) (lf 5839118407)) (node (lf 66528037642281) (lf 8117233999950018412552) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227907) (lf 1062957271447273508) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630618117) (lf 3457353) (lf 1062950674377408560) (lf 4630618117)) (node (lf 1035927981531652230) (lf 131955623329876) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 133604958691475) (lf 1099000916034355242) (lf 133604958691475) (lf 133604958691475)) (node (lf 1153054011731837160) (lf 8117513223126915891208) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1155085) (lf 3375481) (lf 9002857885863061717048) (lf 1155085)) (node (lf 131403384971407) (lf 9298239993616737894484) (lf 131403384971407) (lf 131403384971407)) (node (lf 104576584825608357357961242) (lf 1004423675799896124) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926621122665) (lf 9003001976861882023948) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14161240211) (lf 92369446043676) (lf 945866977925791818) (lf 14161240211)) (node (lf 33539064487979) (lf 860268902083624972) (lf 33539064487979) (lf 33539064487979)) (node (lf 942183) (lf 134153237332048) (lf 942183) (lf 942183)) (node (lf 139104664395965) (lf 1098959680724140052) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 88521223348365) (lf 136350717116456) (lf 88521223348365) (lf 88521223348365)) (node (lf 5436399685) (lf 1099000914557960212) (lf 5436399685) (lf 5436399685)) (node (lf 1117024664621449384) (lf 1044909887320260616) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3178773) (lf 1062970465587003428) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4764852231) (lf 3277139) (lf 1062957271447273520) (lf 4764852231)) (node (lf 57728185999397) (lf 8855446061760190873654) (lf 57728185999397) (lf 57728185999397)) (node (lf 64327672045637) (lf 122610311200816) (lf 64327672045637) (lf 64327672045637)) (node (lf 16443662515) (lf 7748299120674179547148) (lf 16443662515) (lf 16443662515))) (node (node (lf 3154255887) (lf 3408255) (lf 1062950674377605176) (lf 3154255887)) (node (lf 32439284424723) (lf 107764958093380) (lf 32439284424723) (lf 32439284424723)) (node (lf 53332555817045) (lf 990899676537126980) (lf 53332555817045) (lf 53332555817045)) (node (lf 136905641238713) (lf 765693303735009300) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 712727) (lf 113260167282716) (lf 8707854110164899299410) (lf 712727)) (node (lf 9224227824150620029098) (lf 945860934504169484) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7315693637) (lf 1062972122370768988) (lf 7315693637) (lf 7315693637)) (node (lf 2105567) (lf 990883183660941348) (lf 2105567) (lf 2105567))) (node (node (lf 221207) (lf 102266258800686) (lf 221207) (lf 221207)) (node (lf 1486237360290619402) (lf 12818448420) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16846250155) (lf 882780298319101960) (lf 16846250155) (lf 16846250155)) (node (lf 3473695) (lf 846767994779959334) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1140924423) (lf 3342685) (lf 1044950569250865200) (lf 1140924423)) (node (lf 32438747488267) (lf 119860995244116) (lf 32438747488267) (lf 32438747488267)) (node (lf 14832803989) (lf 990896933328093234) (lf 14832803989) (lf 14832803989)) (node (lf 139104933028083) (lf 828739301008605196) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892968591) (lf 9297915697060171284496) (lf 990895278289190972) (lf 13892968591)) (node (lf 30239992635415) (lf 1004396184519131144) (lf 30239992635415) (lf 30239992635415)) (node (lf 139103053766813) (lf 945864786217418822) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846315739) (lf 9002812830075578630164) (lf 16846315739) (lf 16846315739))) (node (node (lf 1269787) (lf 9298140883638609985564) (lf 1269787) (lf 1269787)) (node (lf 1564847) (lf 1004396185324437524) (lf 1564847) (lf 1564847)) (node (lf 7986798631) (lf 7231754255613330292744) (lf 7986798631) (lf 7986798631)) (node (lf 1056893) (lf 97861903990820) (lf 1056893) (lf 1056893))) (node (node (lf 1564815) (lf 8855392014166615818286) (lf 1564815) (lf 1564815)) (node (lf 131405532717255) (lf 1004400584578973734) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980484325) (lf 828737103596027912) (lf 16980484325) (lf 16980484325)) (node (lf 3326251) (lf 93463857463338) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 945853783786012720) (lf 1204357)) (node (lf 10847144912192706764806) (lf 1753174) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 50033618231379) (lf 1004410480452206634) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129722695729) (lf 7748524298456525225992) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 2885902347) (lf 3309933) (lf 945853783786258482) (lf 2885902347)) (node (lf 129754989936780) (lf 8043735292514105196622) (lf 129754989936780) (lf 129754989936780)) (node (lf 16711868629) (lf 1044940129259290680) (lf 16711868629) (lf 16711868629)) (node (lf 16712130803) (lf 9002893890470824935436) (lf 16712130803) (lf 16712130803))) (node (node (lf 1812111379) (lf 119856431841296) (lf 8707854102468317904964) (lf 1812111379)) (node (lf 3825655849) (lf 990896930509520904) (lf 3825655849) (lf 3825655849)) (node (lf 1843297) (lf 1044957722653294666) (lf 1843297) (lf 1843297)) (node (lf 139105067245757) (lf 9002893894868871446548) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 51129237020685) (lf 7600878305864728363048) (lf 51129237020685) (lf 51129237020685)) (node (lf 5839052807) (lf 1004418175557320724) (lf 5839052807) (lf 5839052807)) (node (lf 136905372803303) (lf 747672307484622856) (lf 136905372803303) (lf 136905372803303)) (node (lf 3318163) (lf 1044943972181000228) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9463472261) (lf 3293515) (lf 103359462211632) (lf 9463472261)) (node (lf 22542605918217) (lf 123159932829786) (lf 22542605918217) (lf 22542605918217)) (node (lf 1089990970954121427) (lf 107764957872176) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 140753663525096) (lf 8560280116893024223240) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1206980094371930122) (lf 3506553) (lf 8117450199120411656248) (lf 1206980094371930122)) (node (lf 1071961176664260750) (lf 8855446081551400173658) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510733439131) (lf 891820491177246788) (lf 121510733439131) (lf 121510733439131)) (node (lf 13872496543863466164280) (lf 81367081975828) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5704491029) (lf 95667980976156) (lf 8707854105766852788298) (lf 5704491029)) (node (lf 11585104750433446281258) (lf 122604942032908) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1925349) (lf 1004423677276291154) (lf 1925349) (lf 1925349)) (node (lf 9445872513900345000124) (lf 9002956945263654748180) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121506840682637) (lf 8855364989270316662824) (lf 121506840682637) (lf 121506840682637)) (node (lf 5436399625) (lf 12818186276) (lf 5436399625) (lf 5436399625)) (node (lf 7315742795) (lf 6789149491433807593480) (lf 7315742795) (lf 7315742795)) (node (lf 3408153) (lf 828753594659766310) (lf 3408153) (lf 3408153)))) (node (node (node (lf 79187223900077411688054791) (lf 3359063) (lf 1044943972181000240) (lf 79187223900077411688054791)) (node (lf 57727649128457) (lf 123157785346106) (lf 57727649128457) (lf 57727649128457)) (node (lf 12544308438262509879364) (lf 134153237332016) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16846315699) (lf 9002677717688710758412) (lf 16846315699) (lf 16846315699))) (node (node (lf 3154239495) (lf 3539327) (lf 8707908139066776682552) (lf 3154239495)) (node (lf 1378164162030886930) (lf 860264503768612872) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 51133398294557) (lf 1044957722250641476) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249018041) (lf 828743699055116308) (lf 17249018041) (lf 17249018041))) (node (node (lf 14429642899) (lf 123155772080156) (lf 9003074072938827055186) (lf 14429642899)) (node (lf 1548349) (lf 1044940126306500620) (lf 1548349) (lf 1548349)) (node (lf 6778560549) (lf 1062977062656868447) (lf 6778560549) (lf 6778560549)) (node (lf 2056415) (lf 97859890708516) (lf 2056415) (lf 2056415))) (node (node (lf 1288081172219478030) (lf 123156980039726) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 129207314800843) (lf 120959097602084) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429788193594314408036) (lf 990866690986606600) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3195173) (lf 8560172046994641551398) (lf 3195173) (lf 3195173)))) (node (node (node (lf 335881) (lf 3440993) (lf 1062970465587003440) (lf 335881)) (node (lf 1342130966160039946) (lf 138552693194836) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 134705007206597) (lf 1044957721042681906) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104933028053) (lf 945832893065068556) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 44531361898509) (lf 8855220860888101011472) (lf 9003002003250161090620) (lf 44531361898509)) (node (lf 11437512781245968597014) (lf 860288693024784392) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 139103053717661) (lf 990900776048754758) (lf 139103053717661) (lf 139103053717661)) (node (lf 16846119099) (lf 7748461254658811691028) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107389979) (lf 6862972514117985091624) (lf 6107389979) (lf 6107389979)) (node (lf 175930450870328) (lf 1004400583371014164) (lf 175930450870328) (lf 175930450870328)) (node (lf 15638257863) (lf 8707493781512778776584) (lf 15638257863) (lf 15638257863)) (node (lf 8657969249) (lf 891813885987192868) (lf 8657969249) (lf 8657969249))) (node (node (lf 15100813469) (lf 1490998) (lf 15100813469) (lf 15100813469)) (node (lf 1071978770998051014) (lf 882796792805621798) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584210991) (lf 8707691939896383438856) (lf 7584210991) (lf 7584210991)) (node (lf 3244337) (lf 1098971775351783466) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 80273610948740) (lf 3547567) (lf 846777889042399280) (lf 80273610948740)) (node (lf 100616656707719) (lf 2031736) (lf 100616656707719) (lf 100616656707719)) (node (lf 12470512451469814947858) (lf 945860936517435434) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 62129454063665) (lf 9002902895471056437256) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11476770955) (lf 3482023) (lf 9002956961756329164850) (lf 11476770955)) (node (lf 26941189316623) (lf 9298276019115222040654) (lf 26941189316623) (lf 26941189316623)) (node (lf 15034138836) (lf 882810542942093372) (lf 15034138836) (lf 15034138836)) (node (lf 16577880279) (lf 1044912086343876620) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570453523) (lf 138548129792016) (lf 9003074065242245660740) (lf 5570453523)) (node (lf 136901614297257) (lf 1044909887320743944) (lf 136901614297257) (lf 136901614297257)) (node (lf 1585337444088922192) (lf 115461539381328) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 141304224719085) (lf 909808493958610964) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10478164998020038606868) (lf 9150404808059149271080) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 118211393151111) (lf 1044940126843371540) (lf 118211393151111) (lf 118211393151111)) (node (lf 132506789388457) (lf 828737101985251336) (lf 132506789388457) (lf 132506789388457)) (node (lf 3178765) (lf 120952453726244) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221601413) (lf 3178833) (lf 1062952873400696880) (lf 13221601413)) (node (lf 57727649128487) (lf 138554572243056) (lf 57727649128487) (lf 57727649128487)) (node (lf 1089990970954113170) (lf 122608834625584) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 7852679251) (lf 9003056017858387312648) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731940491) (lf 3375485) (lf 891813886658396216) (lf 9731940491)) (node (lf 3288719377) (lf 9298276037806919712880) (lf 3288719377) (lf 3288719377)) (node (lf 138003407855819) (lf 909834883244310596) (lf 138003407855819) (lf 138003407855819)) (node (lf 16712130805) (lf 81369229459476) (lf 16712130805) (lf 16712130805))) (node (node (lf 85771907383428) (lf 102265050841116) (lf 1062964968028782672) (lf 85771907383428)) (node (lf 103916399648923) (lf 860288693293219852) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990891) (lf 1062964973599031378) (lf 1990891) (lf 1990891)) (node (lf 1056887) (lf 8707908119275567382548) (lf 1056887) (lf 1056887))) (node (node (lf 121508719730837) (lf 9298113868637915480104) (lf 121508719730837) (lf 121508719730837)) (node (lf 7046995977) (lf 107764957872164) (lf 7046995977) (lf 7046995977)) (node (lf 109412288176133265261412394) (lf 8560036922513145774088) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3391773) (lf 1062940778772693030) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355786375) (lf 3391835) (lf 990902974870536240) (lf 13355786375)) (node (lf 128104447402121) (lf 116562057658446) (lf 128104447402121) (lf 128104447402121)) (node (lf 14295916693) (lf 882810542271004722) (lf 14295916693) (lf 14295916693)) (node (lf 68727597867123) (lf 846753699786424332) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9731956875) (lf 6420223621556246741008) (lf 8560172059089269456956) (lf 9731956875)) (node (lf 133603213598867) (lf 666607518017028104) (lf 133603213598867) (lf 133603213598867)) (node (lf 68725987057693) (lf 1098986074036666436) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615731) (lf 909808493555744788) (lf 8389615731) (lf 8389615731))) (node (node (lf 963870385950048390) (lf 8043708243428550230044) (lf 9003074085033454960744) (lf 963870385950048390)) (node (lf 8389107741) (lf 1098983321835044876) (lf 8389107741) (lf 8389107741)) (node (lf 16443613413) (lf 1099005867393450088) (lf 16443613413) (lf 16443613413)) (node (lf 2023615) (lf 108856349163556) (lf 2023615) (lf 2023615))) (node (node (lf 1564833) (lf 8855256906177794457646) (lf 1564833) (lf 1564833)) (node (lf 119860593516682) (lf 127558314950692) (lf 119860593516682) (lf 119860593516682)) (node (lf 1639378441399517284) (lf 6789203534629336137736) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3326245) (lf 1044926379995037734) (lf 3326245) (lf 3326245)))) (node (node (node (lf 79174032212100) (lf 3162467) (lf 1099008059235991600) (lf 79174032212100)) (node (lf 15772016811) (lf 136353804124246) (lf 15772016811) (lf 15772016811)) (node (lf 9003002017000365523092) (lf 860290895269298232) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1135043461982863588) (lf 7231925394598193938444) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 44533509398537) (lf 116557896908816) (lf 9002902928456405270596) (lf 44533509398537)) (node (lf 101717107859607) (lf 882780300131205128) (lf 101717107859607) (lf 101717107859607)) (node (lf 1135030266232520860) (lf 1044957722384859206) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 68727732084797) (lf 7305757411287486660628) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 14698127515) (lf 8264925063722461151272) (lf 14698127515) (lf 14698127515)) (node (lf 1459221260487139332) (lf 882810540257738772) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 16577781959) (lf 666607514862911496) (lf 16577781959) (lf 16577781959)) (node (lf 17249050865) (lf 103359462211620) (lf 17249050865) (lf 17249050865))) (node (node (lf 160535408869413) (lf 119858981978166) (lf 160535408869413) (lf 160535408869413)) (node (lf 8781650092016033906830) (lf 945860936248999974) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194343) (lf 846751502105542664) (lf 16175194343) (lf 16175194343)) (node (lf 3309875) (lf 7231952432688632627242) (lf 3309875) (lf 3309875)))))) (node (node (node (node (node (lf 155653) (lf 3522871) (lf 945849385739747370) (lf 155653)) (node (lf 30239724216359) (lf 1523770) (lf 30239724216359) (lf 30239724216359)) (node (lf 62127843434513) (lf 1099000915765919782) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040911055) (lf 7305793433487435923464) (lf 16040911055) (lf 16040911055))) (node (node (lf 1138699) (lf 3228009) (lf 882803388868755506) (lf 1138699)) (node (lf 12684976269) (lf 138553095848026) (lf 12684976269) (lf 12684976269)) (node (lf 16577650899) (lf 891813887665029176) (lf 16577650899) (lf 16577650899)) (node (lf 2023543) (lf 846753701128798220) (lf 2023543) (lf 2023543))) (node (node (lf 720655664502898824) (lf 100065222246416) (lf 1044942872669454404) (lf 720655664502898824)) (node (lf 9076653869361651925158) (lf 909832137216704520) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778331) (lf 1099000917913403462) (lf 778331) (lf 778331)) (node (lf 68727329366077) (lf 8560136008302017871892) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698373275) (lf 102265856147496) (lf 14698373275) (lf 14698373275)) (node (lf 125358554259588) (lf 1004411578487455764) (lf 125358554259588) (lf 125358554259588)) (node (lf 8121032807) (lf 7453151213295266594824) (lf 8121032807) (lf 8121032807)) (node (lf 1157563659344281824) (lf 945863679390810148) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 4630585349) (lf 3293509) (lf 945857082320945200) (lf 4630585349)) (node (lf 1035927981531660455) (lf 131955220676686) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 118211795902611) (lf 1044957720505810986) (lf 118211795902611) (lf 118211795902611)) (node (lf 132507192107241) (lf 990866690986868744) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13624369291) (lf 3309941) (lf 846777890384609336) (lf 13624369291)) (node (lf 11142328842871013457934) (lf 9298140914424935563348) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1794139) (lf 122608163618876) (lf 1794139) (lf 1794139)) (node (lf 9150697582724241866934) (lf 9002956940865608237068) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12013723795) (lf 9298122862643030704144) (lf 8117513257211776352326) (lf 12013723795)) (node (lf 136351858475176) (lf 1098983321566609416) (lf 136351858475176) (lf 136351858475176)) (node (lf 876645) (lf 127556167467088) (lf 876645) (lf 876645)) (node (lf 141304224522429) (lf 990873288056635412) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 103914386186381) (lf 119858042454056) (lf 103914386186381) (lf 103914386186381)) (node (lf 126457663250566) (lf 1062972117538930708) (lf 126457663250566) (lf 126457663250566)) (node (lf 1080992019110461608) (lf 74772159692808) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3162383) (lf 1044950569250865188) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2617319431) (lf 3162451) (lf 945863679390810160) (lf 2617319431)) (node (lf 26940786647049) (lf 136351656640566) (lf 26940786647049) (lf 26940786647049)) (node (lf 64327135158341) (lf 115461539381296) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577896691) (lf 6936642381429482881036) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537246853) (lf 3539325) (lf 945857082321141816) (lf 10537246853)) (node (lf 7583703057) (lf 105015306608690) (lf 7583703057) (lf 7583703057)) (node (lf 9224371956933029609626) (lf 945863680263340100) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249018101) (lf 1098959680723779604) (lf 17249018101) (lf 17249018101))) (node (node (lf 116558702747780) (lf 100066027552796) (lf 1099005860212703312) (lf 116558702747780)) (node (lf 138001260109995) (lf 891817738975625228) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047258181) (lf 1044956066809110620) (lf 7047258181) (lf 7047258181)) (node (lf 2105595) (lf 846767993437601828) (lf 2105595) (lf 2105595))) (node (node (lf 8117414157133615939724) (lf 9150666016837537234984) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1663051) (lf 122608834625572) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 9002776794681489833992) (lf 16040943819) (lf 16040943819)) (node (lf 3359007) (lf 7305739406784581795878) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13356032135) (lf 3244381) (lf 129749620490288) (lf 13356032135)) (node (lf 1044936279962468488) (lf 136353267253326) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 134704470319253) (lf 909832140035276850) (lf 134704470319253) (lf 134704470319253)) (node (lf 13724918087124272316500) (lf 1098955282677268492) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 13892706443) (lf 8264898028930557345808) (lf 9002902924058358759484) (lf 13892706443)) (node (lf 1089973376620322962) (lf 860278797419986952) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 123709890977949) (lf 1004413780866187334) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980599019) (lf 1062930883168043028) (lf 16980599019) (lf 16980599019))) (node (node (lf 153935386165268) (lf 8043744272225569259548) (lf 153935386165268) (lf 153935386165268)) (node (lf 138551150198940) (lf 860278798225293332) (lf 138551150198940) (lf 138551150198940)) (node (lf 7047274567) (lf 630578717843881992) (lf 7047274567) (lf 7047274567)) (node (lf 8658067577) (lf 127550328537124) (lf 8658067577) (lf 8658067577))) (node (node (lf 1826971) (lf 131953073193006) (lf 1826971) (lf 1826971)) (node (lf 44535523139655) (lf 134155384815652) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104396091621) (lf 6936804508817045258248) (lf 139104396091621) (lf 139104396091621)) (node (lf 3195179) (lf 801734195516145706) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1161938600137375748) (lf 3350935) (lf 828760191729549360) (lf 1161938600137375748)) (node (lf 10846928735012546469894) (lf 138550948364346) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 62128917192721) (lf 860290894329774122) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974385) (lf 9002893888271801679880) (lf 1974385) (lf 1974385))) (node (node (lf 5033271307) (lf 3178861) (lf 891810588123512882) (lf 5033271307)) (node (lf 12617859212) (lf 136355548954736) (lf 12617859212) (lf 12617859212)) (node (lf 135804116164807) (lf 122607895183416) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147447) (lf 882782498147827724) (lf 8121147447) (lf 8121147447))) (node (node (lf 87970662170760) (lf 113259361976336) (lf 8560235113882099269700) (lf 87970662170760)) (node (lf 1515577) (lf 945860934235734024) (lf 1515577) (lf 1515577)) (node (lf 1827035) (lf 1004423676739420234) (lf 1827035) (lf 1827035)) (node (lf 114852675792889672121417788) (lf 7748515297854340235284) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 33537051025429) (lf 131952670539816) (lf 33537051025429) (lf 33537051025429)) (node (lf 6912860231) (lf 122605479264276) (lf 6912860231) (lf 6912860231)) (node (lf 7584161833) (lf 8559955857719852957704) (lf 7584161833) (lf 7584161833)) (node (lf 3260675) (lf 1098986069003108388) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483200005) (lf 3162443) (lf 1098979471933243440) (lf 2483200005)) (node (lf 1384489) (lf 138552693194836) (lf 1384489) (lf 1384489)) (node (lf 133605361377491) (lf 105015306240048) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507124990184) (lf 8560235080896750436360) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 9887580933094851559428) (lf 3408249) (lf 7305793459875714990136) (lf 9887580933094851559428)) (node (lf 131403384938639) (lf 8265123247394833252438) (lf 131403384938639) (lf 131403384938639)) (node (lf 104576584825608357357895706) (lf 1044940129527726140) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66528306077753) (lf 8707908114877520871436) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161436819) (lf 92369446043676) (lf 990902974870585418) (lf 14161436819)) (node (lf 32439015923739) (lf 1004384090159480844) (lf 32439015923739) (lf 32439015923739)) (node (lf 942187) (lf 134155384815696) (lf 942187) (lf 942187)) (node (lf 139104127525053) (lf 8117513229723985657876) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 103914654638229) (lf 138549740404776) (lf 103914654638229) (lf 103914654638229)) (node (lf 7047012421) (lf 105014500835364) (lf 7047012421) (lf 7047012421)) (node (lf 1925227) (lf 1062924286098178056) (lf 1925227) (lf 1925227)) (node (lf 3277077) (lf 1062977062656868388) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2617434119) (lf 3293523) (lf 1098986069003108400) (lf 2617434119)) (node (lf 57727112224777) (lf 9298167919530025418806) (lf 57727112224777) (lf 57727112224777)) (node (lf 51132995510293) (lf 127556167467056) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880275) (lf 8117234002149041668108) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301739535) (lf 3441023) (lf 1098979471933440056) (lf 5301739535)) (node (lf 63225878470707) (lf 115461539487826) (lf 63225878470707) (lf 63225878470707)) (node (lf 68725987057755) (lf 1004423676336767044) (lf 68725987057755) (lf 68725987057755)) (node (lf 16712114361) (lf 6936741465019331723284) (lf 16712114361) (lf 16712114361))) (node (node (lf 5838659591) (lf 116558702215196) (lf 9003002015344788996178) (lf 5838659591)) (node (lf 9224227824150620029082) (lf 945832893937762316) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315693605) (lf 1098999268176199772) (lf 7315693605) (lf 7315693605)) (node (lf 2105535) (lf 1044926379994693668) (lf 2105535) (lf 2105535))) (node (node (lf 221199) (lf 1425454) (lf 221199) (lf 221199)) (node (lf 1486246156383641610) (lf 14965932068) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 15772246187) (lf 891787497708060680) (lf 15772246187) (lf 15772246187)) (node (lf 3490079) (lf 8560136018197622521894) (lf 3490079) (lf 3490079)))) (node (node (node (lf 73735) (lf 3318163) (lf 1062964968028782640) (lf 73735)) (node (lf 58827831894059) (lf 123159530176596) (lf 58827831894059) (lf 58827831894059)) (node (lf 16443416773) (lf 1004423675128807474) (lf 16443416773) (lf 16443416773)) (node (lf 136905641320661) (lf 846753699786522636) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 7600842263877932630150) (lf 6715398548333900709904) (lf 1044938474622943292) (lf 7600842263877932630150)) (node (lf 65424633258023) (lf 105012487651336) (lf 65424633258023) (lf 65424633258023)) (node (lf 139103322218709) (lf 945864779774967878) (lf 139103322218709) (lf 139103322218709)) (node (lf 16846315707) (lf 6936804515414115024916) (lf 16846315707) (lf 16846315707))) (node (node (lf 3959660571) (lf 9298167905236374257692) (lf 3959660571) (lf 3959660571)) (node (lf 4094107697) (lf 105013292957716) (lf 4094107697) (lf 4094107697)) (node (lf 6912794663) (lf 630578719991365640) (lf 6912794663) (lf 6912794663)) (node (lf 8658034801) (lf 1098976173398310948) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826959) (lf 8855446057362144362542) (lf 1826959) (lf 1826959)) (node (lf 113813078204559) (lf 860288695038050342) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135039063399416036) (lf 7748461248061741924360) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3359023) (lf 945849385739485226) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138823) (lf 3473729) (lf 1044932977064558640) (lf 1138823)) (node (lf 100617059377319) (lf 1785946) (lf 100617059377319) (lf 100617059377319)) (node (lf 63228026183699) (lf 891817740988891178) (lf 63228026183699) (lf 63228026183699)) (node (lf 70926084186161) (lf 8117459179931387346952) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 5033517067) (lf 3342701) (lf 990889780731052082) (lf 5033517067)) (node (lf 15839232140) (lf 8855401038958056620110) (lf 15839232140) (lf 15839232140)) (node (lf 16711950551) (lf 1044957721445335096) (lf 16711950551) (lf 16711950551)) (node (lf 16712130791) (lf 8117477196528920117260) (lf 16712130791) (lf 16712130791))) (node (node (lf 3422724115) (lf 123154966773776) (lf 9003002007648207601732) (lf 3422724115)) (node (lf 8120639543) (lf 990866691188293640) (lf 8120639543) (lf 8120639543)) (node (lf 12987084341976450695248) (lf 1062960575552520266) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 139105067180253) (lf 891794095449096212) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 51131384569877) (lf 7822239234749645635624) (lf 51131384569877) (lf 51131384569877)) (node (lf 47834057990151) (lf 990896931314827284) (lf 47834057990151) (lf 47834057990151)) (node (lf 132506789404841) (lf 765686706262540296) (lf 132506789404841) (lf 132506789404841)) (node (lf 3326211) (lf 111056043720740) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000343173) (lf 3342667) (lf 945859281344233520) (lf 10000343173)) (node (lf 57727112241189) (lf 131956025983066) (lf 57727112241189) (lf 57727112241189)) (node (lf 981902380739747986) (lf 107758515421232) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1990771) (lf 8707854069482969071624) (lf 1990771) (lf 1990771))) (node (node (lf 1206980094170578948) (lf 3539321) (lf 8560172056890246201400) (lf 1206980094170578948)) (node (lf 1071961176664227982) (lf 9298167939321234718810) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 138003542139083) (lf 891820484734795844) (lf 138003542139083) (lf 138003542139083)) (node (lf 13872528070710259417144) (lf 846758097832935444) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10182981046450943836164) (lf 7822203199355556839452) (lf 9003056054142271029322) (lf 10182981046450943836164)) (node (lf 11585104750433446281242) (lf 860280996711710732) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1990885) (lf 1044950575089516626) (lf 1990885) (lf 1990885)) (node (lf 9445872513899808129212) (lf 8560280123490093989908) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 121508719763613) (lf 7896161319033439420456) (lf 121508719763613) (lf 121508719763613)) (node (lf 7047012361) (lf 105015306240036) (lf 7047012361) (lf 7047012361)) (node (lf 7315742763) (lf 6936723444023752441864) (lf 7315742763) (lf 7315742763)) (node (lf 3424537) (lf 882796790993518630) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9597689991) (lf 3408215) (lf 1062958370958917680) (lf 9597689991)) (node (lf 57728185999369) (lf 131953878499386) (lf 57728185999369) (lf 57728185999369)) (node (lf 14832804051) (lf 134148203995184) (lf 14832804051) (lf 14832804051)) (node (lf 16309182643) (lf 76969035464716) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301723143) (lf 85771570872336) (lf 7305793462074738245692) (lf 5301723143)) (node (lf 102816619585683) (lf 630578720997998600) (lf 102816619585683) (lf 102816619585683)) (node (lf 68725718605853) (lf 1062957277017636932) (lf 68725718605853) (lf 68725718605853)) (node (lf 16712016057) (lf 846758097833033748) (lf 16712016057) (lf 16712016057))) (node (node (lf 12282159239) (lf 131951865233436) (lf 8707908158857985982556) (lf 12282159239)) (node (lf 4094124061) (lf 1044912086343999500) (lf 4094124061) (lf 4094124061)) (node (lf 15906709733) (lf 1062977070374420584) (lf 15906709733) (lf 15906709733)) (node (lf 2056383) (lf 101158828245028) (lf 2056383) (lf 2056383))) (node (node (lf 1319067) (lf 131953073193006) (lf 1319067) (lf 1319067)) (node (lf 120410416439435) (lf 120952655151140) (lf 120410416439435) (lf 120410416439435)) (node (lf 13429788193594314408036) (lf 1044909887320358920) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3227941) (lf 8560181054193896308774) (lf 3227941) (lf 3227941)))) (node (node (node (lf 92918464454791) (lf 3473761) (lf 1098999263142838320) (lf 92918464454791)) (node (lf 1342130966965346314) (lf 119861129461846) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 121510330671253) (lf 1062954527366152242) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905641205973) (lf 990868890009862156) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 26939175837705) (lf 100065222246416) (lf 891820483728162884) (lf 26939175837705)) (node (lf 101717107957927) (lf 1004403881100640264) (lf 101717107957927) (lf 101717107957927)) (node (lf 1135030266232520916) (lf 1004423676470984774) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 9298289549712696230074) (lf 8117396136133673811988) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537361555) (lf 95668786282536) (lf 10537361555) (lf 10537361555)) (node (lf 175930450870320) (lf 860288693830090772) (lf 175930450870320) (lf 175930450870320)) (node (lf 15638257831) (lf 9002641686692668473352) (lf 15638257831) (lf 15638257831)) (node (lf 1056881) (lf 101160438923300) (lf 1056881) (lf 1056881))) (node (node (lf 15100813457) (lf 113261912113206) (lf 15100813457) (lf 15100813457)) (node (lf 999912930287337614) (lf 1004410480183771174) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7449927727) (lf 9002839845076273135624) (lf 7449927727) (lf 7449927727)) (node (lf 3162419) (lf 7231925411090868355114) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1089541) (lf 3178821) (lf 882806686598234160) (lf 1089541)) (node (lf 127005875314855) (lf 2064508) (lf 127005875314855) (lf 127005875314855)) (node (lf 12470512453668838203410) (lf 990896932791222314) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 111225898279995991999184976) (lf 7748542312855034740744) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 13624254603) (lf 3506545) (lf 9003056040948131495986) (lf 13624254603)) (node (lf 61026184060967) (lf 8043744303011894837332) (lf 61026184060967) (lf 61026184060967)) (node (lf 136354475983060) (lf 882808887433527356) (lf 136354475983060) (lf 136354475983060)) (node (lf 16577880247) (lf 1098955282677628940) (lf 16577880247) (lf 16577880247))) (node (node (lf 10134659219) (lf 7896161305839299887120) (lf 945864778902536262) (lf 10134659219)) (node (lf 12416630952) (lf 1044957718224109576) (lf 12416630952) (lf 12416630952)) (node (lf 17248821469) (lf 122609640030288) (lf 17248821469) (lf 17248821469)) (node (lf 141304224719069) (lf 8560199058696801173524) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10478164998020038606860) (lf 102265856147496) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 127007486173319) (lf 1044916484390510612) (lf 127007486173319) (lf 127007486173319)) (node (lf 136904835899561) (lf 846751500763168776) (lf 136904835899561) (lf 136904835899561)) (node (lf 3244301) (lf 127550328799268) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221666949) (lf 3211601) (lf 1098981670956531760) (lf 13221666949)) (node (lf 31338833174537) (lf 116560447045686) (lf 31338833174537) (lf 31338833174537)) (node (lf 1744981) (lf 111063492804656) (lf 1744981) (lf 1744981)) (node (lf 7852679219) (lf 9003074032256896827400) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537246859) (lf 3391869) (lf 8560181064089500958776) (lf 10537246859)) (node (lf 7583703087) (lf 105012488036360) (lf 7583703087) (lf 7583703087)) (node (lf 138003407855771) (lf 1004413780731969604) (lf 138003407855771) (lf 138003407855771)) (node (lf 136905775554745) (lf 945837291111481364) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 954848892909928580) (lf 1277980) (lf 1098993765584617552) (lf 954848892909928580)) (node (lf 138001394393267) (lf 860290892316508172) (lf 138001394393267) (lf 138001394393267)) (node (lf 133056612319460) (lf 1062964968028889170) (lf 133056612319460) (lf 133056612319460)) (node (lf 1056863) (lf 9003056024455457079316) (lf 1056863) (lf 1056863))) (node (node (lf 121508719730829) (lf 8855401018067335692328) (lf 121508719730829) (lf 121508719730829)) (node (lf 7047094281) (lf 107758515421220) (lf 7047094281) (lf 7047094281)) (node (lf 16040960235) (lf 8707610875103090622472) (lf 16040960235) (lf 16040960235)) (node (lf 3440925) (lf 1098969576328527910) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208351879) (lf 3440987) (lf 1098989367538040880) (lf 11208351879)) (node (lf 128105521160329) (lf 117661569302606) (lf 128105521160329) (lf 128105521160329)) (node (lf 121510330785989) (lf 882803389875388466) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727597867093) (lf 882782497342259212) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9731956871) (lf 92368640737296) (lf 9002893916859104002108) (lf 9731956871)) (node (lf 102266796662930) (lf 1004384089891045384) (lf 102266796662930) (lf 102266796662930)) (node (lf 68725718556701) (lf 1098986069003329604) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389615707) (lf 81369229557780) (lf 8389615707) (lf 8389615707))) (node (node (lf 1543675913) (lf 8043735265026314502172) (lf 1543675913) (lf 1543675913)) (node (lf 12685107357) (lf 1098955282677751820) (lf 12685107357) (lf 12685107357)) (node (lf 15906676933) (lf 1099008064269221996) (lf 15906676933) (lf 15906676933)) (node (lf 1958111) (lf 111055640854564) (lf 1958111) (lf 1958111))) (node (node (lf 1826977) (lf 102266258800686) (lf 1826977) (lf 1826977)) (node (lf 128656686538890) (lf 129755190755364) (lf 128656686538890) (lf 128656686538890)) (node (lf 1639378441600868452) (lf 7231925392399170682888) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3162407) (lf 8560280133385698639910) (lf 3162407) (lf 3162407)))) (node (node (node (lf 756683911430455428) (lf 3228003) (lf 9002839868166017318962) (lf 756683911430455428)) (node (lf 12550758539) (lf 138552827412566) (lf 12550758539) (lf 12550758539)) (node (lf 1761367) (lf 882810542673657912) (lf 1761367) (lf 1761367)) (node (lf 1135043461982863572) (lf 9002812825677532119052) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10035389090457605750796) (lf 117657408552976) (lf 8117477227315245695044) (lf 10035389090457605750796)) (node (lf 135802102669479) (lf 1004410478170505224) (lf 135802102669479) (lf 135802102669479)) (node (lf 1135028616763703452) (lf 1062958376529264710) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 70926889558125) (lf 7453331363877431509012) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12550627475) (lf 8855220874082240544808) (lf 12550627475) (lf 12550627475)) (node (lf 125908377182341) (lf 882786897200971796) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577781927) (lf 6567707497755597504520) (lf 16577781927) (lf 16577781927)) (node (lf 17249050849) (lf 990895278289027108) (lf 17249050849) (lf 17249050849))) (node (node (lf 1315106069458231300) (lf 123157516910646) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 6510223439) (lf 1004418176765280294) (lf 6510223439) (lf 6510223439)) (node (lf 16175194319) (lf 7748479262460251439112) (lf 16175194319) (lf 16175194319)) (node (lf 3326259) (lf 828755795293700138) (lf 3326259) (lf 3326259)))))) (node (node (node (node (node (lf 90119) (lf 3359035) (lf 990885382684540970) (lf 90119)) (node (lf 30239724199943) (lf 116560715481146) (lf 30239724199943) (lf 30239724199943)) (node (lf 7584096337) (lf 105014769352746) (lf 7584096337) (lf 7584096337)) (node (lf 16040911023) (lf 882780299124572168) (lf 16040911023) (lf 16040911023))) (node (node (lf 1006739467) (lf 3309929) (lf 7748515314347014651954) (lf 1006739467)) (node (lf 15906349227) (lf 131956428636256) (lf 15906349227) (lf 15906349227)) (node (lf 14430134423) (lf 1004411580903374904) (lf 14430134423) (lf 14430134423)) (node (lf 8121147507) (lf 8117414146134136815628) (lf 8121147507) (lf 8121147507))) (node (node (lf 720655664502898824) (lf 8855256889685120040976) (lf 1062957271447371844) (lf 720655664502898824)) (node (lf 9076653869361651925142) (lf 1004413776705437704) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778327) (lf 122609103142986) (lf 778327) (lf 778327)) (node (lf 68727329235005) (lf 8707709960891962720276) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8043618171440365453450) (lf 1376296) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125358554259588) (lf 909832138022010900) (lf 125358554259588) (lf 125358554259588)) (node (lf 8121032805) (lf 666607517010395144) (lf 8121032805) (lf 8121032805)) (node (lf 3162371) (lf 990899676335603748) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409392645) (lf 3342661) (lf 990893079265738800) (lf 1409392645)) (node (lf 1035923583082487942) (lf 119860995244116) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 133605361361107) (lf 1062954526829281322) (lf 133605361361107) (lf 133605361361107)) (node (lf 141303419347177) (lf 1044909887320621064) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13624500363) (lf 3342709) (lf 8117414170323392626744) (lf 13624500363)) (node (lf 96218744414351) (lf 8855446078252865290324) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133398278219) (lf 945860937725395004) (lf 51133398278219) (lf 51133398278219)) (node (lf 2039929) (lf 8560280119092047478796) (lf 2039929) (lf 2039929))) (node (node (lf 14161207443) (lf 8855446040869469945872) (lf 8560235114981610897478) (lf 14161207443)) (node (lf 16644513960) (lf 1098953083654496264) (lf 16644513960) (lf 16644513960)) (node (lf 942181) (lf 127558314950736) (lf 942181) (lf 942181)) (node (lf 139104664527069) (lf 1044916484390387732) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121506572230797) (lf 123156577386536) (lf 121506572230797) (lf 121506572230797)) (node (lf 126458200121478) (lf 1098983322371915796) (lf 126458200121478) (lf 126458200121478)) (node (lf 1117020816129425576) (lf 945830694041714696) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3457297) (lf 1062964968028782628) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4764803079) (lf 3195219) (lf 990899676335603760) (lf 4764803079)) (node (lf 57727649128485) (lf 138550679928886) (lf 57727649128485) (lf 57727649128485)) (node (lf 46734814781461) (lf 115455096930352) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846332147) (lf 7231790286609372577804) (lf 16846332147) (lf 16846332147))) (node (node (lf 702640716170477700) (lf 3359103) (lf 990893079265935416) (lf 702640716170477700)) (node (lf 11216124826914795094032) (lf 105015709261880) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9224371956382669815962) (lf 1004418178778546244) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141303956283577) (lf 6936723450620822208532) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1237015) (lf 8855256896282189807644) (lf 1099008059235991632) (lf 1237015)) (node (lf 138001260109979) (lf 891789698409218060) (lf 138001260109979) (lf 138001260109979)) (node (lf 7047258149) (lf 1044957723861254236) (lf 7047258149) (lf 7047258149)) (node (lf 2105591) (lf 882796790993436708) (lf 2105591) (lf 2105591))) (node (node (lf 8117414155484147122316) (lf 9298239969427482083368) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 58829979607051) (lf 111063492804644) (lf 58829979607051) (lf 58829979607051)) (node (lf 16040943787) (lf 828737101985349640) (lf 16040943787) (lf 16040943787)) (node (lf 3408159) (lf 828753596270444582) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7305658333200028598407) (lf 3277149) (lf 134148203872304) (lf 7305658333200028598407)) (node (lf 127555698237576) (lf 138552290541646) (lf 127555698237576) (lf 127555698237576)) (node (lf 14832804037) (lf 105015306485810) (lf 14832804037) (lf 14832804037)) (node (lf 13724936101522781798484) (lf 9002758782482003574796) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 11745222791) (lf 8855193839290336739344) (lf 909830484191166524) (lf 11745222791)) (node (lf 1499191) (lf 1004393985495842824) (lf 1499191) (lf 1499191)) (node (lf 139103053766869) (lf 108864469598278) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980599003) (lf 1098959680723877908) (lf 16980599003) (lf 16980599003))) (node (node (lf 153935386165256) (lf 8265123215508996046876) (lf 153935386165256) (lf 153935386165256)) (node (lf 1564859) (lf 1004393986301149204) (lf 1564859) (lf 1564859)) (node (lf 7047274535) (lf 6789032397843495747592) (lf 7047274535) (lf 7047274535)) (node (lf 8658067569) (lf 129749620228132) (lf 8658067569) (lf 8658067569))) (node (node (lf 1237135) (lf 136351119769646) (lf 1237135) (lf 1237135)) (node (lf 100949364644900102929465358) (lf 105014500917286) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175177957) (lf 7231952413996934955016) (lf 16175177957) (lf 16175177957)) (node (lf 3244331) (lf 882798990016774186) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 882803388063301680) (lf 1106053)) (node (lf 10847144912193109426215) (lf 1687630) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 12396716473473078771728) (lf 882810541734133802) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 62129856946281) (lf 7453376393276635529224) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 2885804043) (lf 3244397) (lf 9002902918560800620594) (lf 2885804043)) (node (lf 15839232170) (lf 138554572243056) (lf 15839232170) (lf 15839232170)) (node (lf 9076798001593970114710) (lf 945860937456959544) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986798679) (lf 7748515293456293724172) (lf 7986798679) (lf 7986798679))) (node (node (lf 87970662154376) (lf 116557896908816) (lf 9002956971651933814852) (lf 87970662154376)) (node (lf 466999) (lf 945830694914506760) (lf 466999) (lf 466999)) (node (lf 1827031) (lf 1044946177043005514) (lf 1827031) (lf 1827031)) (node (lf 139105067245805) (lf 8117450179329202356244) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 51129237069845) (lf 138549740404776) (lf 51129237069845) (lf 51129237069845)) (node (lf 5302181895) (lf 945860935041040404) (lf 5302181895) (lf 5302181895)) (node (lf 8121032745) (lf 8707529810309797806088) (lf 8121032745) (lf 8121032745)) (node (lf 3285391) (lf 108857020432420) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630683653) (lf 3195211) (lf 882808885621522480) (lf 4630683653)) (node (lf 26940786663461) (lf 123159664394326) (lf 26940786663461) (lf 26940786663461)) (node (lf 133605092909203) (lf 105015708942384) (lf 133605092909203) (lf 133605092909203)) (node (lf 140753663541484) (lf 8707809033486695284744) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9887580933094851559428) (lf 3424633) (lf 882806687403638840) (lf 9887580933094851559428)) (node (lf 855780147877691534) (lf 9150566962934502342742) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510733439179) (lf 1062954528037240892) (lf 121510733439179) (lf 121510733439179)) (node (lf 13872528070710259515496) (lf 9003056020057410568204) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 7748434236364146507923) (lf 7822176177757792567324) (lf 1098989367538090058) (lf 7748434236364146507923)) (node (lf 67623924949035) (lf 105012755988492) (lf 67623924949035) (lf 67623924949035)) (node (lf 1594336947366314084) (lf 990907379560972370) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 9445872513900345131228) (lf 8560235087493820203028) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121506840682645) (lf 7822347321140702724136) (lf 121506840682645) (lf 121506840682645)) (node (lf 4765294601) (lf 122606686879780) (lf 4765294601) (lf 4765294601)) (node (lf 7449976939) (lf 1098953083654012936) (lf 7449976939) (lf 7449976939)) (node (lf 3293461) (lf 1099005860212703268) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4764917767) (lf 3342675) (lf 108857020432432) (lf 4764917767)) (node (lf 31339370061833) (lf 9298239977124063477814) (lf 31339370061833) (lf 31339370061833)) (node (lf 64327672045589) (lf 129755190755376) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880243) (lf 8559955859918876213260) (lf 16577880243) (lf 16577880243))) (node (node (lf 3154239499) (lf 3473791) (lf 9002956965054864048184) (lf 3154239499)) (node (lf 1378133375436873746) (lf 127556167467103) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 53332555816989) (lf 1044942878508122180) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249018089) (lf 8117333085738890510356) (lf 17249018089) (lf 17249018089))) (node (node (lf 5838921751) (lf 117658213859356) (lf 8707908153360427843666) (lf 5838921751)) (node (lf 9224227824150619963546) (lf 990896930777956364) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852564549) (lf 1099000919389798492) (lf 7852564549) (lf 7852564549)) (node (lf 2056439) (lf 1062940778772611108) (lf 2056439) (lf 2056439))) (node (node (lf 188431) (lf 113261375242286) (lf 188431) (lf 188431)) (node (lf 1486246157188947978) (lf 115461539381284) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 9224444023324234301610) (lf 74772159791112) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522847) (lf 882796791798988838) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2751602697) (lf 3375457) (lf 1098993765584617520) (lf 2751602697)) (node (lf 1342104577880973322) (lf 131955623329876) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 14295802005) (lf 1044940128856637490) (lf 14295802005) (lf 14295802005)) (node (lf 139104664576213) (lf 882782497342357516) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1187857) (lf 95667175669776) (lf 1098981670956695612) (lf 1187857)) (node (lf 11437233557518980268054) (lf 122604673695752) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 123709890928797) (lf 1004418178912763974) (lf 123709890928797) (lf 123709890928797)) (node (lf 16846250203) (lf 7231952420594004721684) (lf 16846250203) (lf 16846250203))) (node (node (lf 6107144219) (lf 95668786282536) (lf 6107144219) (lf 6107144219)) (node (lf 175925887434800) (lf 122605479002132) (lf 175925887434800) (lf 175925887434800)) (node (lf 16040927463) (lf 7748263089678137262088) (lf 16040927463) (lf 16040927463)) (node (lf 8658034785) (lf 846777889042399268) (lf 8658034785) (lf 8658034785))) (node (node (lf 8191210140627507527822) (lf 9298239972726016966702) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 131405532717199) (lf 1004403883113906214) (lf 131405532717199) (lf 131405532717199)) (node (lf 1957999) (lf 8117396129536604045320) (lf 1957999) (lf 1957999)) (node (lf 3506479) (lf 1044928579018031146) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1204359) (lf 3506497) (lf 1062947375842476080) (lf 1204359)) (node (lf 96218610196615) (lf 1835104) (lf 96218610196615) (lf 96218610196615)) (node (lf 12470512453668972429395) (lf 909832139498405930) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 62129722499121) (lf 8560181037701221892104) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 9597722763) (lf 3285391) (lf 1044932977064804402) (lf 9597722763)) (node (lf 1433647) (lf 9298122896727891165262) (lf 1433647) (lf 1433647)) (node (lf 16711950549) (lf 1062954527768805432) (lf 16711950549) (lf 16711950549)) (node (lf 16712130775) (lf 945832893065330700) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570207763) (lf 131951059927056) (lf 8707908145663846449220) (lf 5570207763)) (node (lf 466985) (lf 1004423672310235144) (lf 466985) (lf 466985)) (node (lf 1585337444088922204) (lf 1098989372571549770) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 139105067180221) (lf 8560181044298291658772) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 51131384569869) (lf 8264961092519480180776) (lf 51131384569869) (lf 51131384569869)) (node (lf 56630687883271) (lf 990873288258060308) (lf 56630687883271) (lf 56630687883271)) (node (lf 136904835915945) (lf 74770012209160) (lf 136904835915945) (lf 136904835915945)) (node (lf 3408135) (lf 1062960569982205988) (lf 3408135) (lf 3408135)))) (node (node (node (lf 13221568645) (lf 3440975) (lf 990895278289027120) (lf 13221568645)) (node (lf 31339370061863) (lf 131956428636256) (lf 31339370061863) (lf 31339370061863)) (node (lf 1089988771796639890) (lf 108864469516336) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 7986913395) (lf 9003001974662858768392) (lf 7986913395) (lf 7986913395))) (node (node (lf 1206980094371930116) (lf 3187075) (lf 8707746009480191049784) (lf 1206980094371930116)) (node (lf 3288719401) (lf 9150666044325327929434) (lf 3288719401) (lf 3288719401)) (node (lf 121510733373595) (lf 1004411581708681284) (lf 121510733373595) (lf 121510733373595)) (node (lf 13872528070710125199416) (lf 882786895388770324) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 117108525670547) (lf 8855220867485170778140) (lf 990907372917112912) (lf 117108525670547)) (node (lf 11585104750433446215706) (lf 105012756086796) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1925351) (lf 1044950569250971730) (lf 1925351) (lf 1925351)) (node (lf 9335178535360133824700) (lf 8707854076080038838292) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 103914386137229) (lf 8265096200508301541416) (lf 103914386137229) (lf 103914386137229)) (node (lf 7047094341) (lf 105015708942372) (lf 7047094341) (lf 7047094341)) (node (lf 7449960491) (lf 747672310303211528) (lf 7449960491) (lf 7449960491)) (node (lf 3490073) (lf 91264834207782) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10134560903) (lf 3424599) (lf 1098987168514752560) (lf 10134560903)) (node (lf 101716168335497) (lf 136351925076026) (lf 101716168335497) (lf 101716168335497)) (node (lf 14295916741) (lf 860288695843356722) (lf 14295916741) (lf 14295916741)) (node (lf 9224480056519836713138) (lf 801717702841630732) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5301985295) (lf 85771570872336) (lf 882808886426894396) (lf 5301985295)) (node (lf 133603213631667) (lf 1004379691844468744) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725987057749) (lf 1062957271447494724) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445854497302812360888) (lf 882786895388868628) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14429642887) (lf 136349911810076) (lf 9003056064037875679324) (lf 14429642887)) (node (lf 8389107771) (lf 1044957718492545036) (lf 8389107771) (lf 8389107771)) (node (lf 16443580645) (lf 1099005865245966440) (lf 16443580645) (lf 16443580645)) (node (lf 2023663) (lf 103358119936036) (lf 2023663) (lf 2023663))) (node (node (lf 1319063) (lf 138550143057966) (lf 1319063) (lf 1319063)) (node (lf 129206509461643) (lf 122610311200804) (lf 129206509461643) (lf 129206509461643)) (node (lf 1639371844329750628) (lf 1062924286098276360) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3260709) (lf 945847186716491814) (lf 3260709) (lf 3260709)))) (node (node (node (lf 92918464454789) (lf 3490145) (lf 1062977062656868400) (lf 92918464454789)) (node (lf 12550791339) (lf 123159664394326) (lf 12550791339) (lf 12550791339)) (node (lf 134705007206549) (lf 1098983324385181746) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104664461525) (lf 1044912086343614476) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 44531361882121) (lf 1179664) (lf 7748524331441874059332) (lf 44531361882121)) (node (lf 101717107957911) (lf 1004406080123928584) (lf 101717107957911) (lf 101717107957911)) (node (lf 1008927827197329564) (lf 1044943978019749958) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2072701) (lf 9002839851673342902292) (lf 2072701) (lf 2072701))) (node (node (lf 10537361547) (lf 7822203205952626606120) (lf 10537361547) (lf 10537361547)) (node (lf 175930450837552) (lf 860290892853379092) (lf 175930450837552) (lf 175930450837552)) (node (lf 16040911047) (lf 666607514057605128) (lf 16040911047) (lf 16040911047)) (node (lf 1056865) (lf 990893079265738788) (lf 1056865) (lf 1056865))) (node (node (lf 123156108116112) (lf 116560447045686) (lf 123156108116112) (lf 123156108116112)) (node (lf 1071978770998050958) (lf 1004413778718703654) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7449731119) (lf 7231970428395444469768) (lf 7449731119) (lf 7449731119)) (node (lf 3195187) (lf 9002812842170206535722) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 872488965) (lf 3195205) (lf 891813885987192880) (lf 872488965)) (node (lf 100617059360903) (lf 117661569302606) (lf 100617059360903) (lf 100617059360903)) (node (lf 12470512453668972421138) (lf 1004423674591936554) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 111225898279995991999184944) (lf 8117477194329896861704) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 11476787339) (lf 3539313) (lf 9003074055346641010738) (lf 11476787339)) (node (lf 25841409253391) (lf 8265123246295321624660) (lf 25841409253391) (lf 25841409253391)) (node (lf 16644751572) (lf 891817742196850748) (lf 16644751572) (lf 16644751572)) (node (lf 16577781975) (lf 8117513225325939146764) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403094675) (lf 8043735258429244735504) (lf 990900775847329862) (lf 10403094675)) (node (lf 136351858475176) (lf 1062954524547579912) (lf 136351858475176) (lf 136351858475176)) (node (lf 15101304993) (lf 120959097602128) (lf 15101304993) (lf 15101304993)) (node (lf 141304224719037) (lf 8707773011286746021908) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 86322065875085) (lf 113260972589096) (lf 86322065875085) (lf 86322065875085)) (node (lf 127008023044231) (lf 1044957719029415956) (lf 127008023044231) (lf 127008023044231)) (node (lf 136905372803241) (lf 882780298319003656) (lf 136905372803241) (lf 136905372803241)) (node (lf 3260685) (lf 129749620490276) (lf 3260685) (lf 3260685)))) (node (node (node (lf 882786900221427845) (lf 3244369) (lf 891820483057057840) (lf 882786900221427845)) (node (lf 57728185999399) (lf 117659958689846) (lf 57728185999399) (lf 57728185999399)) (node (lf 51132995625029) (lf 12818448432) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986896947) (lf 666609713080860684) (lf 7986896947) (lf 7986896947))) (node (node (lf 86321394720901) (lf 3416479) (lf 9002902921859335503928) (lf 86321394720901)) (node (lf 62125695688721) (lf 105012756471820) (lf 62125695688721) (lf 62125695688721)) (node (lf 9224371956933029675210) (lf 107764957970500) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16712130793) (lf 990873288056274964) (lf 16712130793) (lf 16712130793))) (node (node (lf 116558702747794) (lf 123155772080156) (lf 1044956066809086032) (lf 116558702747794)) (node (lf 103916399583387) (lf 882810539720867852) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876069) (lf 1098993770618060882) (lf 1876069) (lf 1876069)) (node (lf 974959) (lf 9003074038853966594068) (lf 974959) (lf 974959))) (node (node (lf 6936696433977169445004) (lf 8855419032465845207080) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1477237857751449668) (lf 122608700391460) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 16846266603) (lf 6789167505832317108232) (lf 16846266603) (lf 16846266603)) (node (lf 3473693) (lf 9002812839971183280166) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355835527) (lf 3490139) (lf 115454224498736) (lf 13355835527)) (node (lf 101166412513416) (lf 119860592590926) (lf 101166412513416) (lf 101166412513416)) (node (lf 134705007206611) (lf 1004410480989077554) (lf 134705007206611) (lf 134705007206611)) (node (lf 112434676557187077582389332) (lf 76971182948364) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 11745239183) (lf 6715371526736136437776) (lf 891816085681651772) (lf 11745239183)) (node (lf 133053390700723) (lf 105012487553032) (lf 133053390700723) (lf 133053390700723)) (node (lf 12839492374438441861204) (lf 1099000917779185732) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8389615675) (lf 945837291111579668) (lf 8389615675) (lf 8389615675))) (node (node (lf 3825393685) (lf 8265096193911231774748) (lf 3825393685) (lf 3825393685)) (node (lf 16980091067) (lf 105013292859412) (lf 16980091067) (lf 16980091067)) (node (lf 16443547845) (lf 1099008059235991647) (lf 16443547845) (lf 16443547845)) (node (lf 1958079) (lf 5369102372) (lf 1958079) (lf 1958079))) (node (node (lf 1269911) (lf 7822257252446690033710) (lf 1269911) (lf 1269911)) (node (lf 128657491845258) (lf 129749620613156) (lf 128657491845258) (lf 128657491845258)) (node (lf 139104396091627) (lf 801715505831755784) (lf 139104396091627) (lf 139104396091627)) (node (lf 3211559) (lf 8707854085975643488294) (lf 3211559) (lf 3211559)))) (node (node (node (lf 92368171745412) (lf 3309923) (lf 7231970451485188653106) (lf 92368171745412)) (node (lf 15772115115) (lf 123159932829786) (lf 15772115115) (lf 15772115115)) (node (lf 12618104422856248672278) (lf 882806688410271800) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1117027414004498644) (lf 6936804511016068513804) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10035389090457605750792) (lf 123154966773776) (lf 9002920942854914785348) (lf 10035389090457605750792)) (node (lf 100617327796375) (lf 891817738707189768) (lf 100617327796375) (lf 100617327796375)) (node (lf 1135030266232471708) (lf 1062958370959122502) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 70926889558077) (lf 846758099175309332) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 14698111123) (lf 9150368779262130241576) (lf 14698111123) (lf 14698111123)) (node (lf 15302557893) (lf 1004410478975811604) (lf 15302557893) (lf 15302557893)) (node (lf 15503777959) (lf 6936642379230459625480) (lf 15503777959) (lf 15503777959)) (node (lf 17249018097) (lf 1044938474622779428) (lf 17249018097) (lf 17249018097))) (node (node (lf 1315106069458231300) (lf 131953610063926) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 7583965263) (lf 1004423674323501094) (lf 7583965263) (lf 7583965263)) (node (lf 16175194287) (lf 8117414143935113560072) (lf 16175194287) (lf 16175194287)) (node (lf 3359031) (lf 8560118005998136262698) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p41160 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf48c952e18bfe18c2923c11505a2491c09a52df821a017411352dd90e61ed645887b4a5b7048c0a147c78f8e074a96cc4710cf94b5e29c867a900322c440052d580ba07ba969c5ff0c554b460bc81bea59f209445252cd88d6020a965c7af114915f62be85750dad4b262ae8386a58f177c2f2853ca58b060c09f52c38ec20ab40f752c180ca15fc1d452bf81ce038c00d52bd8a061ddc28b52bb9dc240dc0c88e74a2df06048b752b986d6037c8dd52b786aa4ad60b6819aa2171124885510d88a2112488652b383064ac606d81eea55f15542d347c390361f0a956c1730dc2104c2554f878dd20d2a7c2cebd1f0a3adc2218f868a37140c28d52ab806e0e12954c5750b4d4a9e2fd85f90a794a9643988af916222ba951c50309b2145a8a6c5750b45445679c9115088e4532950c7470e9e1cba94cc65525314a7e0bb80bd037d4a763bd85e90e614a6e8268ee7088e41ba94cc12d086d4a5e28187770a2e485c1ba52958b9a14f21a6c36706991fae40687ea93370c5c187899aa527048c21c52918a1e142c24e528f8e9216f439a528d80b208a2945c50d0a1e10ca944c57d0af21d82943c27706954a1609184369f471ba41a64ebd9f463af421f8ebe9f4711342238fa2a507255c1aa8a56a41f1dec9075281806a01fa93fc30902aa01fa93ec573074949ee2ba8224869f0d9c1a7527986ce1ba41a7527782f2071293ac1f10186042a15ac36b056909be045826ea4e70ac4938c6070c0614f2937c08b04e9359e6b38dc701ee39aa6b3c0f901f6359a500c30f06322802936ca81151e1334543526b86ce191c3258350a33316e48cc9264a4d300ac931526786ce191c325834aa4cb025413a52638a960dea412c86d10491ebe43687aea4c31b34193525f8ab61ca433d525d8e56496e234867c8f6320343d85259a4b2113c2218e30a4b338ac2248e36a4af14dc29c86f4a2ff15fc8bf52558aaa15d491643f78a1603841fb40cb8be60afc06582a4a4a7037c08552518ed60dca39cc0c3017a1ce402e801aa49f022c8fa524d8a921c142ed524b8a9a16d404591eb04e649263f187d0a48f043c3d55245a45a1de43b052438a22143c1d4524183ea48aa3fac09504e5043e45b87f48213043c0ec8108a47f0384083511ba236092411e8f46a2373f0c1198f709f173e2c2a8854d22353e2e7c585491f1948f629e866b0bd948ee096843aa4730bd48bf52378036461416c8306a46b02741ed523382f605dc1ed52318a1e461c00d817503dd1fb646487eca45f21c43ddc8bf0f7548b637286e30a7948ae06f810ca4533d7c7db82331b9d489e2e2860aa44b02741ee52238aae19cc2d152218dce13ac39a51ad8a2203ac8d6521f813a0f7a90ec6eb084e130a90dc4eb06c61cda90cc0df0211146628183770a32485e40b887790f221da90ad1af0035484e3708173066948461b386f1241f17e43b0520d8a1a0d9c3798760a41700f41c152098ce61cca903c655025a0b820e4c6450a7a1a5433f41c7838e07540e451ef8a5e47bc2ed520588a2045409a52038a8e07fa900c0a30a6e0a0c0be801aa3ff17fc31751fd8ef61cba8fdc88f0fa947e629983dea3ef1c0c2ed51f5803e03dc05851f3848e07f28f8c531074947be44688b710f547b6381844f0ccd47ae0148200a3d316cc2eb51e78b6a175a8f2c821111f22a444751e38e0a199a8f0c1890279477e44685d68f1f1e3c4518666a3bb1a8c0ac8306905b20b445b881ca3b700441c151d98a9e00bc228837aa3af189c3128760a3ab194c37982e2a3a7112408b8134a3a3154410051cf826a1f5c3d6c8970f59473641688b70f35472e35c86c30ec147260c980b6a38f052c34591c582ce1ad48e1c7b710f222ca8e0c471010546fe2fe862ea37b07640eb82b50eae0c228ddc5ff056946e60a4868d05e61ad40a2c7ff119222aa09fc6e70985020e0a28013027d0206041800f010146de35f91b58d9e1d822eec57504b20bec03082288bb3177429285d88c6746bc09d462d8c5a1d2431951b38b66176a8d8c5cd014e0f728d7c11f023a07ba8d6c60907ed46ae1b5860905690ace1b582b2a2c7144430483fa8e73067c0d580bd03de04748b147378e6e1d1439c5163818e006c0cf81ab22c546a631e82d0a34f14441fb51a5916e20b2000c0012347159c10847e3916e1f8a8d0c003110716d4139484b8f1e212a3c4c7891105467e2378380a33b16cc1e6519b906222a442447df8fbe22e43fb5199879a1e4c3f45197905a22dc446519591721f7a8c9c55f08f120ce2ac838288f311e41c242af86d60aba3c9c793106546463ef88b90fc9463e23783848fbb22dc3ee518d8ff21f9e45487e6a317048c22d81428f4f21d444d87a6a31307c405f81c0a30f054c0ab801aa30b05540a8801aa3071b9c0bd84c281ff032c15d80fea30318bc2aa8630a2ff019411448bb900e232445d468380ea01dc00d467d8d0614d433e50d38c36185c869517d824245ee32582e0a2f3075c0ef81c4a2ef05dc0bd83dea2eb07640f081c4a2e70bd419051718a720b5c115516f8e9a1d1413e834ea2db1d343a28179069945ae090801aa2cf459c8b4c40707fe29828b3ca870812245a8b2c05d22c701840f7516180760e1a8afc039028545768ae915f003e008c71f515fa2ba35dc0148d60a2bb0084013802d1ac5) (ReplayFast.packedGroup 6 0x16aa9c7c179271d087e073821f05694f2e9e5817f05b94f4e2ad867aa7a31d4426153c18c124f029e7c07102cd4f2e90393cb05bd4f3654484db12ad4f2e32984c2a79300d403d53c782a20c0a9e2c175026e0702438c12105b91c2e28b88710e1520164028880a7874afc15a41cd8bde07329e0c0eb05694efe03d9315802e04ea41bd315106d4ef60a7869124794eee0bf81eea77307848d347c382da1b7c3e1819ca76f09e415953b3842a0ac4157875727654ed63c983cea767079c18453b184ee4bd607592f4a75f17fc15993ad851247fa9ced39d04bd4d6e0f9935aa75700ec964537586ce4dd29d4c03524e6006a9d3c8710a2d4e960f0810ca74700dc1c052dd8f6a204c1bb47b38bd218ba0ccc13302d21ecc0cc52a382664b7495153a1824205029cfc5330a7619fa9cec10d04ce03742ca822b0a7a4e6e34e899aa72709f49c9437586ea06749ccc7c1102d4c8e3be9322a72f1dec2f491fea72b1d44462539385aa006a9c8c17502ee1a0a9c7c27724f148c605c80bf24614d760b6935ca71b05d40bb801aa6bb0d649ae538b8292059a9c4c2ff05c14e1e0bc9278a70b05d409b81c2a707146c96ed2dd02d14e063a3874f0e694dfe1418292a6fb11c40a0537b8efa1ba439a53798246116c0a053778d361d821f3c5f707cd4dd6376834d0c9f193c3b053738bee0a929b8c7890fa51e4e3c987c8a6df016c03d536d8b960a0a9b5c6f1069d4da63c393678fa208029b2c277118a078493c536382da0d540ce536190e620a41e0535f82da4d7636f8336a6b71e0c29053598eee146a9abc70d112e20429aac82b10e94d4e10a830903ce46ea98ac8570901073606481cd26294d46038934f8a364b740b3534d80760e029a5c0770182042297fc37325fe059a9a4d18506114d1e37984c6a68b18b49a1c28b02114d062f3853ca67f030405d801aa67b131c262842109fd4cee01c80c6a66f1bb499b533981ba043299bc17d05b60d4299ac0df118b09dc15947c38e1a1f0c462533383ea1b86070810c82e705cc3708336a6630b54181532f85060a42996c0df24e94cae02c8226a65315d411353278aba0dfa992c14b02cd4c8e0f984f10a414c862fe80e10c62460497783f8a63f15fc1d3531d83c2041a98dc16f09aa1b742565319830a1bcc26253178266066a98ac33704d20aca986d30d2627205c43b851aa6231dd41ba47a98f52205a987c0df05654c363bb8374a617064c771522fa45e0672984c0df25ed4c1e3bb8375260b485c28a53038aae169a980c8990c454bee3bb92fa913f206444f47b38f761eca97fc7b7102d4bf6939807ca5f70c5c1b9489d90ee227297cc0df04ee4bde2ff82b2a5eb182415952f389220e9a978c57525194bbe2b985a6a5db15641bf52eb9096208a961c6dd095521c644b8870a56709047b252ad912e1c32943c81710ee4af293fc7eb0f9549ce02a805703dd48f60e9887ca46f17f41fc4079802a01e2907c5fd0c5148262fe8630a40b3d642a78f68a3ef136c28b51f3888a3b5a8f6cd77089236ba8e4c5ff056146f6096865505c546e6007801702851ce601c8738a3330dac961499b86d248da469c55b247923461b4927e919f0dac93948cd804e4722465c54923d923262a891e2918f15248fb48bf862a46e245ec50d256522e628292ac916f1b9490748b1812a4662454c36b250d228e18c899a8feb16e43fa489b83b646f243cc02d23a121b6017920490bf1de4904481b8a8e47ca256c50509590f9e28483e68f4b206c3d2481990362062405c81b1015201640d88048f73206c3dc41d390f2074a428c87910a11f0643c87c0907321e441c480d90f2217a3d4c8790f511ede43c87b6801b203400647db901a1f6a3d1c80d0f451ff640687fc8f2321b43c8486990da21a2421c86d10851e8643687a0909b21b442645bb913616ea3cac89b0f29226644d88989057226c41548579162215a414c8b11051225e45f88bc90b722fc42d4809917e20223e7c8c90f9d1e5e464879690a7232442948079192201a3ffc8c90ffd222e44b88a290cf225c43348659152219241fc8a9107d20c645488308fe722a43f9479d91521e7241ec8b910791fc645c87f08f9b22dc3e640d9916e03623c3c8b70f0d211645b88448e87233c3a1488191a61d0a43fc8cb0e8521f6468874290f723343a147cf918e1d0a2ddc88b0b7514be43e852e8f9b21ec29747cb910214ba3e4c87f0a5d074e3e681d28f8b1f2c0e947a58f9e074a3ccc7c903a51e5e3e281d281b31e9406c40538f2e014a3cac79900a500363ca800c8f231e44006478d8f1a00323c5c78b00191e1e3c3800c89571414255447f8a0e11fa240c50709010fa628483e88a2f140c28b45158a061452962c50d25893e1e1b38f86827f143409f528f8ea24a3a7d1c3671f4548e62bf9238a5d31ddc1bb52658b72499291dc65524754b9e2a691eaa43b143490e51bb86d646ea972c03b0705463e2ac918ea30713ac8c1519f807a467a158c36b05610fee28883fa897f143425f43f58a220fd21f9c51107e50fe628883f8860b0da4182430986d20c22185c36906150d461b3835086970d9c1a5434986ce0d22247c50f091d0c0e1b48302860f0da418344c78a1a131a261c50d0985130628684c0898b143426245218a1614828eec36923b94b8e01d8832a327)) (q (ReplayFast.packedGroup 6 0x531431a864328ed3386a4e83ad19c151dea3b822d298551dea4e94c1006252fca4e836906d60164115853103fa1f543e9888f0f1251dca6354c9875a30daa63c5910baa0eb435386f71a0233ac22c8678a98b00c4a5f87cb0fb6530c1169202a9875274a1e94c1875a2bfaa5fd49d06d20dac2b185650456016457f54bd8b6600c4a4e82010faa223c2eb9477875a51daa5dd49d177652e61d68bc0a96f52741da83bb196551de3098c3699e30d9c1b58b1f8b9a029c1414b05a94e106a578c02324052ba6572949d160a14fc2ac855f0aba0dac1b48531044a08b4115805906ce14cc00a82830a6a005c1728ae9001e0e0457883b51782340467e8467293e008c67883df0e06525c6704af197b2355c637845708de34d4a3b8b9a95d32c9458f8aff16322b7c5748af10b6a159431e87cd0fa207ea589c5b50f992c16572836906d62c142ba822b161b003c1c14b0595ca2c141b4836b24164b941c1837f001e007401b843d08ae119c1118b1915b22b4c56f8b0d162608b490181170326473aa59c013070952c63c394af8fa207faa52c8ef057a245a582d4b100d22b94a4e83670ebe07ac1b4836b24164b941c1837f001e0044009801d08ae119ca4f8223045608b429b85390aea0a0c1ef82e5294a0fec58294b303b6078c0e08cf119d652bca5ac4a712a152ce1c583b514be34d42538d42a9630dfc0348ae5293a07a40f581db0eb6115c24792e500e2041448854af968a2e040c98cf0a95b14e417254ab8b5a4892a54c50901ae074aa53c84d0fb1319632187cc960b2e1c6708c17160a2f1c632808b008e0454a51942ea94b2d4c5958b4516722d245698b2f166a045402380952406528e3c887d8a943119c290549f8eaa078c22b8467098552761b4836b293715fc032822aa933170490f54978a9a08048fd91b2a92b01eca49c015018d52463e887d90faa46943d0888f079a02c420285d6a91f120c1d3548d811a522e3ec87a101695226257921ea90f120ca42c05b074d520e2af837ea903184c2ea44738abe11caa3fc467259151f63eb888b0cc151ee36494798c9219e2239c47322c151de31e802d04021f44087811505a21f5c44584490cce19943b288bea8eb0d9c1b4812d0caa0b92a39c5c10bd951c62ac9448a8df15648b0518f807a463aa36c88f0ba951ae0fc94698f3a02c25d6c3190cc92b965728baca8cf0aec4ea544d8c262402a22c6130bad300e32582de941b0d545064c01811602d25fdc01902812fe637b86808f3b1e743ea4bf1887a0dfa5f6d44d03fd2b965f68ae517d30da45f3c6d506412d962ab867e95cb2fb4a228be917ce08b41b48c010a8e2fe45f8803124061f5c44583bb15ca0c8435386cd180618f43328451087a11145b28bfb006a515aa32c36928c71b3419054618372457a4a1c6490e4e1a0249dc93b06ae250aa2fc72d06c92fe65f3826317f210f401b838317ce2fb46008547288a2fa411683690abe300c31e81fb0fae222c332945d8d4e0c825fccbf927462b92a2dc5290b212fe660083bd17f14a162419284a8b3120ca2ac573074d5146321811b08352fb65f68369140251443649454a8af048c0a0545584c22f9aa29c55f08da4aaaa28c36917da28043a6875b18061b5ca288b6528a60074018918f17e1514e5f68c0306d228043a6875b0dae51445b28be7288a2fa431e85510d4e08b40ff87d71116199421e9453288200d45f88141088a048c5fd545384be2f9aa28c36914022f9c2ce944517d218f42a886a7045a00b40ff87d71116199421e845106fe2fc2a22cbe7045a0d9c1b482df240e21c43258bfb16ca300c224802d0aa207fc3eb888b288a1a9c1908a0117d9513e100944d8cca510e44587d697cf0da4a21898306d62f9aa25c6f703120d92a1fd43f063d2f9e5f389c8a89300dc1c154478c7a1992a22c36706d20b7c31a864b0cca300aa21c369063a0c3c5f654418ab24aaaa1fc74d06d21d6c18e86d697cf0adc5f3543d86d20daca1dc059044550e636f87cea86f14e41d29435885e123aa19c77f0b3e18aa327c6530c9d50c636f870ca76f006c95f93b6a85f00b40fc542d8abe4b92a15c783285307d429054278cde19dc938542585660ad413d82190a79508e2f9840b057e188aa10c5c30bd90f9e06b83e6a83f1d1c3ab862aa83b1a2c0a58480a837061437984c28e171da4385541981b6037400d47a98f520ddaa0bc16d0dbe0cd2a0ac35f24f1504e350830aa8231ddca07c4090a355036348814f05e5502e0a5868b08fd50263ed87caa80f414c1d79048a80b41dc71c82451f59500e1248f648f870d643e15401a802500c7bc82452051500e129824d1ea950066e38df1048e366a9ffc87310ea22bc44c86b50e7e18723dfc8990f7d2aa626a84d3155148be0b784cf245e145a9f3c31527cd4ff618a81490d1a0bca9fdc6df0be21f3a9fcc159091d4f9e0a493e6a7ef05d40df412b8256049c0f753f58b1a0f029f9c42109414fc601b807ea7df00d409e53ed8292052c51f53eb8ee64a8a9f4c011002a01fa9f3c76f269d4f961b3817903dd4f8e2728520a7c305e41a753df8e8a1bb437891810a794f76038938aa71345c49c453db8c1203ac1fc53d9835a46ba19bc33727af2024408538786c24e1a9eac1791f4516ae325867e8197032c3ba87ed101e0dda2d4c5a90a62) (q (ReplayFast.packedGroup 6 0x53fc018947506d22fa4a8594f92a1a1144a808be71a6954060ff87d1108a045ca80863b0a0e106aa86d50506d22f9c6ab54f98062088c1018c93158e323c579950119320ebc2ab8c830d9215cca7c550b97d200c4a3a836706d2542c5638c8f2a02300c64c550b806251d4a829509159e34d46ab9501aa0207fa5f4cb9b17d22dd2a84c25d06d2541e36a8324aa0b0d9c1b48c02a9ff088c117822d06d20c746174bada9fa3064a3a82231596330c5bd802d29fe2eb4a8081ff2a0708bc61955018c76112408b82230fa21f643eb88450f5e222c20d841d23a61994333868b02961b7426a816f0eca1ad48e388b3008a20340e98787012212b25d6c63b089200b4111823103fe1f5c4458baca3c7112431d91e2a9ff0b24a6654fd86ce0da4438426d841209b43e654fb86ce0daca6054f984be169a60cc36706d221c460c54f5888a1992a79c6ad0cc93066a798c19076e2e2a60cd4f30062088c11a92030fb220948ec836706d230646018b5a983353d460c836706d20dac04d82830a760b7a60cc3b7183153d60188223046a480ca3a836706d253d4a7bcc031a7d53d6111856706ce0da408b844705be18d432587d1108a1f3420e85b50b7212946ae94991a2d53cea3a8cc3167e088c2b3823505920d9c1b4836b05ba21c416f94cd022200645bd86350a7600b422482832406303c3e888450f9a10742da85b9094a3354a4c8cb8a9e3303ca77c299186553b61b3836b0b865302a75c7db240553a625383cea9cf07eca72d1fb0bad535605a84d523652b4e5698025003e2cfa569caf900562b4aa4ec79b234a0f329bec649086d34062ab8ce788da0e125e0c62f0b412ba608b91d30cce135420e4ae586ce0daca6c4ad9875e0ee4673422395ca2ba41118ad9178253541b4836b0aea08ac00b800f24f6096c680937d16493406a4e94e5075e3402a72c36906d615d41158017001e4df2a6acbc115b20da41b585750456005c007937d19b52f0656c8bc129a951ee36485a097830da41b5927b04b651ec5e08ba6a8f705841b48bc11649496e2ab872b28f52f063648a0095b353541b4836b24f608b412d949d1782496c56c8161075e2e02a71c6a70cc92b6656c845129c5496e57c816116f52f06a6a836906d615d4115927b045a096c5e08bbb0aa22be401181ff0fae222c6198017001e53942a894e7036e496aa73c13d087a04f422d8cc30c762eb2a72c55115f2008c0ff87d90f4230cc59f80f50162536e045808d181e33c465c4bc186d20dac2ba822b002e003c93d822d04b65274a6d94e3004a153c1d794df1781538e2a78adf29c300c4a6fc1ff29bb1f64412837aa9b710f40a054d9852a0a342e18282a9af06e40a154d586d20dac93d825918fa0da41b5927b04b2096c579949d075e320a93fc5b924fe4992a69c3691401531e6ae844b1a91088e5748223298b53142a3854517755316667855317b1088e574822315c9530e29b85eca97f1e242c854bd82361e1aa5cc53b0bd952b68e18164a8ef11f424f543f8b8248926a8c55b0e4e19e267bc8230c7a2c6644586648447088c58c8bba99c30c3c4c14b1997b25274a5c4223a93a1d343ad8223163233dc6598d011aa21b5c67083bb15fd3546a4e836914361ab41908c82963335441d68b1906d228041908c9296330eb43a6875b0dae33841d78b18a87b0da418e537186d20c826a8c74d0eb6333c66d83b515f2338463e8c9f8dae31863568a1a8447088ca4e836906d631840168c9f1966333c1da856515f250f402c8ce1045a30cc1158c7d03fe14dc29c87d30f123544394925b86da326a6a8c55b24b5327e6308223293a354467b83bb005a156ca4e836906d62bfca5f943d00b233841168c370456320c0ff85370a721f4c3c48c9f24b717b433d860d0d4e16426a8c02d0ab60da41b583ad075e2c64a1e805919c208b4626822b192607fc29c87d9104a4dc4340843d06f53496393925a98c3088c6308d25075e52741dd8cf69a4b156ca4e943f1aa22e0457f8ce11a4a30dc6418c9f8e520db464f543f8ab62e6c58c8ce11a4a313464993718e520db46564d51875a3186a4e8cb3199e2dec630872919360ed457c8ce118660db463e4c61999e5274659855b18c234961b4836b00b208ac29c84710d0133f629d867a99d7003c00b814099c3095ca1e4c1586d250fa111d477293a088c6598ccf1776335460a8c61876a2be260ad49d19661594a1e8257045a30cc63e86130d5a07ec9b88590844751dca4e82230c7a34946308bc10776527467e94bd298a33842da8cf1182931861d68d24844751dc6308bd91aa231bc0189475044652b469a4c61a93a0eb45e08c6119fa00c4a3a822319d652b6116844503fe1f64412926284470d9c1b4836b0446089400b94aca8ef51dca6394c2a9a3184c61654cf85be0b7429c8017045553361b383692999531e1b38369298e533666d8c0318b5532e141828ea98f52741b38369075a31846018d00a9870d9c1b48d57180631baa3bd4771a4a333aa60c09b050552ee0de828e9a4b527467b83ab1a4952de04580b0a8ef0da41b594b7297652fca3b8cdb15f23354a1e825700b208b46198c7d0456184c298853903f61f443e9810f0f121644353867f08b2330c321811b062a0b42a3bd49d28ee0eb467e5477a93a52f46708cf128ee16d41d68c14a8ef) (ReplayFast.packedGroup 6 0x111c08a89dd0aa600c4111875f03d62cbc0ff87d10542355c69f8b3d2a122c940228787012a345c2579489246a14ec219848307f12cf6111836906d6326417489c90532314a597c223045e0a846294ac984462e541508ba7159208bc5b64ac9888a2e3c2a98031044607fc59787d10a52158c2b691a51702120c1d083a707c6005c21a84a5095e2e1c04a83d0853f088c11a8567053e2b245ca8b2f05422e9a597c553006218f422281ff171e1f443e685ad0b7252245c34ac98446159c11a85530062112c5d3946516ea0ba40ff87d10fba2f84107429f844608d42a9803106d2113422881ff0fa21f7456481bd1a9a518c111856719220ba414f820e9593088c11a8553006207fc3ea888f0fa21f743f187db0446159c1458ac91aba314c2da82990f9609c4166820e95930d9c15083651a92312437b85b5290127761428b69089a114460e82a11851275e16882d305d20cb40ce939924a1081e135820690fb209c3ed863e840f154c0188205040e52c2136c11b04d918fe2a9803104010a861b381bd0e560d9214fc299189109b6321841c82bf11943e4829f19362cf4018855313ae1f64412826d195e498c1368caf0062154c5bb89d70faa223c2238451194e32c4324815f181a2cbca7d415f96ee09b465780310aa631644eb87d5111e16d42ed86f70b6a11446588447194e1924018855313ae1f5444787d1234a1f8c3ed8ac904461a0433e85330aae1b344ee8cad18f632842b380950fea49948d987cb05420cb419783cd0ed618fc0af94a910f909b6018855318b22ddc4eb87d129da30341368447089a11446538ca9128632c25fcc55b0d0109b6111836706d20dac4fb8a0713a20b3413649dd888e113465394891951275e11181ff045e30c214fc4650f92076c0f1829f167e2ce459581bf0062154c10087d10fb21ebc4eb420984460d9c1b5820893af045411194ff05d22cec4eb835504460d9c1b589cb040e1e1c0428ae48413082410387cb0f0e16b4042828293af0da4436946316b50a7e23287c913ba2dec3e48c5b04460d9c1b5829f181e0caca7789ca853f045401687550e9a53b4a7d8cd50b5a14cc29d8c330a9a08043e887d50fb6043c44789d70dee1cc42ea829f0c261b2466749d784460dac3408cdb0c7a1c143e582d10412275a14fc02d1596153410087d10faa1f8c087888f053e303ca7d85ad0a6e30cc2ea86130c1a1684667429f822a088c19585b504e209d416982cf0baa0a8414f80930c7e19043ba82eb85d648f25f0c29916d92ee62a98b5f8062537410049dd94220da44ee8b7108a231dc5af946318ad2d7e5b8845118ee111c6348649089a31ac2a98031044608c40ff87d50fa6223c3c48b5f17721bdc3938c75179f16d42ed4bb9844619f434086a70d92156c6378c750ace53442c84b5f98ee31a43248c0917c253ec63a8b2f8b5a14cca87868093bb088c1b489dd165e111c228844d16be0ba44f94b5f97c2154c0188bcf177208043ea888f16bd2f86a768c29183630744a1c55b12852ee66ae8c971a76309c32486cd177253ea5afc5b316bd2f3e5e78cf129f6345c64485330a761b3433f4bcf9852306c6058c1d182e1924a4486cd177314cc33f4b5f8bb61bdc5af8c2918162ed6366867c96bf176c37b85d70c1a53ec29b85330a761a0464c8c53288a355c36a85a0965f154c0188b6929da53ec5d085ad0a6614ec10087d5111e49342ed8bf9174d27761958367140924ce40c88b488cb1f241b48bb517762cbc4ee8bb72a1a11945af893308a2518c5f0493397722eec111836706d624cc5d8832b179d24ce5dc8115126511961b3950d17721f245da8bbb165e27745db846517620cac111836b179f53e44e54465807253b4a7d85ad0a6614ec8f7874d0c7a190c5f08bcf08ca048c94986812442050a8f7cbdd0a962ee4a8082230eaa1d341b4836b0cb21c1439889d723de0824501551191162242499d4ed29f62f742d6854b1265289e2538a26aa1b5434597550f8dee176aa86c223050a2ec45d9829906d62732a85c1350f5a208c1bd400d811e01240065501a8ca2f82a7fc36706d227c41aa8938a99b129c20e49dd93ba2cba5e9c573290d2eb6107852b05a127765d98bcb176a088c174875f0e9a0da44ee8bdd0c5e185c52149dd976a088c174836906d653b45d8829913911f265d694cd0f922cba499c02f06f6209c41087b1111e04d41ad85da91270d9c1b5835713b91f26a3a8bcf17760d9c1b4836b05ba21c416f801916be14e431a853b0a6a192c1418be1176224cc4498365037a0a2c3e48bd30e062f72449cbe1179e2eec5af86f70f93111c1458bdd0b6a53fc1118893114a1f242ea865f0ace183435385a117b153fe41291d892670d9c29d836b05062ec45e78bbb16be111c1118bb9126653e614c8bb292670d9c1b589d1139611ec1ab835513ae13cc49954f78fba0842a66cbad299a153c5dd54cd975a0d9c1b48c0317c12eb61648bad0aa61544a664d358066525260cc0130032031a5f4c37b23ca175a5d6cbad006253f4a3a822317d208c460c8b8f2a0a2e9c222863b03fe1f5c4458d34a9bf0d9c06183649833088c5f48231175a00c4a3a836706d207fc3eb888b1832537c22394f6a9bf088c018823129bd30662288c190c6a34d633286a729a530661b3836905bd2fa65d694fd1832)))) (q (q (ReplayFast.packedGroup 6 0x45c2a4808b1a760cb43f382730f16223c650c8c70fd3119c6d4478b822e18ec424852f0f16106c0a680d304160e5c65047e78a6e16b43f487e7109a1e44297841b08fa0e5c6614d3b85a6463459c4cc3874e3682658c037003a00f46c881171b5e31d421e8cb11c7a330c64b4cb1806e32c47108daf007a364408b8c75087a007400980110b820f7c2528d3b0fc6211420e826d0a5a149c31a8de318ae380c1438dc524de0ca41714d3b98ea00dc01e8d91022e00743d5843d198604d2658c037007a364463a843d003a32c466dc08d022e064c25381350f56469442283cf199314b420e4cc3832632c62338e36995f02342d994909913322409a4ca18f2a1f1264bd1cf25cd322620e8c7b908a1eaa3fdc3a71b051fae42687fa857316e404583cf106a1fac3d187db04e602c415c81fc98eb27741bf4c6f8322474a634c6e7097d316634f853c98af06448e7820096ef17041ee4b5b8a6e089a597c5cd07bd277601d8037007a0074008800f0a6214fc299855f0aba0df42ac8a1113ba11245ad8b2f1c7a47b46ba92e70faa223c62b852d16ee38a262bd2e70faa223c3e88845022e38a45c08e2107be129420f847d074e2e1e1d88e1a965f003c008801d13ba11245ad8b87165d30761b18294965f11245974b87801e004400e89dd08922d6c5c38b2a80d701ac0564b87801e004400e89dd08922d6c22483bd170e0424316944d20cd2e1e07a80f720cd2d6e8ad8b5b170d306e04680b0970f3abc71d907901ea0424316891696b741e430b914493bb14cc5ad8f3b1e7a3b046c68e4f25ce1f443ec87a113ba3c741ef84a51c9e211431d8531170e3c9a044c11901121e1a5c7c4a3175a1dfc3b04b87a3ea002c20f83b308fa0e9c78b49dd811a27725adcb5b1b1e35dc6c88d6125ce1f543e9888f0f122e3c5c386111b0d2e1e29f8b86971f091c6bd4b878bb2175c32e945a96b714fc2988b8716b62e3c606c3bd1e552e3e299853f0a622e3c1de8eba971f2e3c1de8f1a981313d40bd84fe97c305ec2634b8f87be0f7412681fd0fa20ed425288450c762e3c20f847d074e0ef478a4b8f849a07f41da87d90f42110400591f5171e3c525d6c4a30d2e126a5c7c24d03fa1f643d091f50a1a0e9c1f683eb17163c9425b84b5091612240f787610a3e2e3c07a8edc971f02b40c484ff0ef2128a5adcb8f16b52e5607a80b0971f2e3c5ca91a5111a2e0475d4b9596920f8c1d283b51d712e3e2d9808d049a07f43e887d90faa46943d0888f079e47d405a85db094a13440c486f709fa3c925c3c3bd1c912e062d98b778c22175a5b8c24d15e12da6126863b02362c145784b5b877a3ca25a7c70309bd2d2e901858f0cc92d26046919c968b1ffc4078372966b19943538b34967b478c0c888a50f5e474a59cc5b524dd2cd631d811728ee106a597c3bd1d392cae1de914695930bd41704a278d4e127a4eed1f51e4d275e35193f88ff300a40118d6a8fc309f40c08348859b046c16982cd04011f7e10882c70fe61f8214fc22f03f9081e21f8a26840b12bc949415f88ca0814103815e84d722ac35a4207887a2ee2102c15f087a11943e4822306ce0da462d8b3f16f600b408a820705d231f4102826b0516335410087d90f5e04d40c4829f19b60d943398320853f00b43e48c5b022a2cfc1428c0f04021f643d781350fae222c3e8810f06a6088c31e86671196275a135c54d04130a2c66a420598b6088c5bd820705d231f408a802d1936082410085250a4e153466a94ed181e0caca1782d3040a1fe43f382708413326c62d8b7b022a00b421e83690fb21f5c3d7888b026a0654664846919b60c842a8863d29c5081e1119503022a00b418f8cdb040e326c0fc8115087a1f443ec810f0f5e0b4409a8643032a330c22f8cc8840f00b408a822304d6083a0afc4650f92088c0af820718b62cfc5bd8285005a04546078209053e53bc107431f8aa218f40ff82d1059b043c3e8429faa06088a107c29f0fa207fc293852305a21f7c107429f8fba043c5d6420988ca082459f8285181e1f2462d802d1596088c1b3836906d60ba41768c7d053e277466d86cd139619f418f8a1b065e0b34394822d0ee23354358854d0b6a22ac0ff87cf0fa215a43e649dd84460a146078449089e330c664828b10f2335461987d10b6a08bc3f187dd0fea09cc65c8007291212bc108853b086615b42418cb2853f088c59f826b850a53c2104cb3f04120dac4e84209850a303ca778222840f057c23287c9044600c42a9829f16722cac08a8207166a082459d82e9046207fc3e887dd021e0b4429586350c86084c5a5804100a22d141b3836b09060e9c21b853700320a0a104c209089a11445a78b5b0e562ed2104c7c91672081c59a81150aa600c4111836706d20dac4fb8a0713a20b3410281ff0fa21f6c1044207822a09ac10342cf8f2e203a103c22306ce0da41b589f7140e081c4e8426b822a154c0188447089a11445a58b4f16b619241358b3b05431b3492e426b84460ba411881ff0fa21f7408791a505a20b3c296852b041e084c135804100a22d1424183a308660f8c25284af07a22d2214fcbb9053e2dc4226845118d60a8463b429f9772277414f8ac9089a112c21f8b9b174e2cf45c74ac99772277414f8ac9088e11445978d4d1a8634bc59ec5570c921b2433f4b2f88a2) (q (ReplayFast.packedGroup 6 0x31cc286851100b633ec689c38b1441336e2868511246931ce28685111ad600340c784691a8e116469c850f0a1a129c53a4be9831e11b4006495b9b46344a167c2cf06e501b631d8be923a500360068cd300da25946a3818f08ae34e4693850d0a2248d468984a712b5259601d846725923c5a4adc50d0a22297c28583fd14fd01b60068cd300da388467d8b570a16143c0ee81e50a1a144424d846708ae11bc6a38d39173e07040c98c731a26129c4ad838b12c931ce2868511155b0f64299944880db0034669806d1a2603542338d4716ae07740f2846f173e07040c9850f0a22252c4a78cdb071633ea036cb57163a007c0068cd30f32356c0468aad1a8e063c22b846f1a722e7c31d84a7022e1074036878d90961e32556c00d19a621fe285850f10db119c24d48618a1e143422e84352516005c29c924290bb10f424d4799887a063e285850f093500366ad800d087a360a006c00d00622f6a006cd5b0a9e0dec411888b001a18ec3328d5b001a063c098841106f21a9c948879908f5202e95286b48f33142c31d854f06f6208c44588270f6214348e984ab8cce0cd60c48d84831f356c006863b031e153c1bd882311162e7c25586a70cce0cd48f18d468957356c006863b031e153c1bd88231116197c19a8b9f0dee351c285850d08d613d219ac4a70e063554689400d831e356c2a7837b1046222c40e810f104e143c280850d1a7248ec639800d1e362e7a006c63d0f62153c43681150cce19940b7833505a60b4426a84ab06b2052442e88611002202c3d293fd001a4d7a0c7cd5b0a9e0dec411888b104e1ec440e810f0a1e14348ce8d39247631cc31e887f1a8e3c6c5cf886d022a19940c782d10f32136c33347998a16143c280850d0a222ab454c814f2816034442b879890ff356c411888b104e1ec42a791ef0dee1154287850d247631cc285887f09f22e7c0c4886ca3df356c287850d247631cc8f6c63d0ccd478e2359290a33b356c2a7837b0c76208c445918d8a16143c3f4c7e90cc93c762d98849109620c441183cf0006498a78dc45b10fd360e22884451b062e7a78bc7530e96142c28684f509ee3b060de87309d73115c286850f086a4a2c71bc5352965388628785110f15387e3c788229c3715749724e19942e24f42678a149187142c28688c29c2b142c0ee81e50a1a13dc3ca81be9c1f004c21a4dc58aba370e233837e9b83115c9554daf86a20d926d1c50d0a22366605385cd07c1365632582e29aab1f9c6aa4d858dee13ea6c1c87f1a710356286851107b60f6400885330709034606880d50f0d35f645786b49af3129c6b5d2351a2534ee287850d2475336e287850d0a220e841d18537002a0f82661c30b064132c601e846f02813286285850f09412fa6965866692c7035c9b9495d8c46145244ed2e50209188e44e8622902b4c0440a48c987460e840078531070511de39384770cf9230e39384f490ff143c286887e91831924945487f824610d23fdc50b0a1e1fa635384a08fcf143428887cb8b820f623cac50b0a1a1cb427a478b80b60e8a3a1c68b02961dc418c837710261ed442b88af02ce1c3624083b50d691a3e4b184cd12b91a263798185069d19062d984ad8a962fa219ac6410dbe0b4a0a6c065263d04660ea931c80a731d46588053029a00dc01e8d77022e18ec21e801d002204646d183df094a107442787b10669046601b803d1aee10f400e8118866b474c0c987e8829b014c6588c75066a053425685510c7610f401b801d00224b9c64b87d10326211420e84a507be119c70f8caf1c4912b600e83351962154463a843d029a315c31d88790fa21f643eb88450f5e222c20e841b23a6199c33285050296062c0c987650dba1a2c38688c11186215c4068481095a02343c8804b03a517d64528666872f0144108414d866a32c42a880530c7631d421e8037007a007400882010fa2211420e84a507be3614253814c866b32c42a8801d007a00dc08b82010fb21e840058d7b1b0e03e405840d3a836130c0bd836480a732c463a8037007a00742d6805301a6045c6bb8d8523a21f448d2820b029b119c6c540d398ea32c4029863b087a00dc01e801d001e034c6bb8d850aa202349b385370b5a21143e68787083611f41cb87fa81a732c463a814d065a05342a885ad0c7610f442787cb08360e44007853708fa0e9c029843d006e00747078cdb01a50cb63ed8878829b00dc02985ad0c76368c0a6884910621fa4105c08d29d1053621e8037083a129c3f4411999b61fa2069c4671c29014e2d6863b087a00dc01e801d001e17042e6832d059204646bb8dad1b2a045c2a4808b167a1f9c937827301a6014c3e640d3806e22346504053908a1e1c20e841b029a034c1058397242620240294119865a0b2400e803d006e10f42e685c10b5a18ec2a8868f0402045c08c87d10fae2b6c6c78d790fc61f3444588c9249649bc33386650bea1b7c3b2868910fe202419a432d806e00f4196868f0236045c6be468f887a1544007801d006e18ec2e085cd04021f5c44586650cce1d943ea888f0b5a1f443e688450a6e107420d850508fa1b741d3878b118e1a3c2338dc08d1f1a3c045924b0f0e17d40a680d304160e5c3ca87428f17370c70c808b072e1e1a196c00f003a00f401b843d0b9a17042d6863b15c235dc6d68d951b32) (ReplayFast.packedGroup 6 0x36161de83b321f1360e6c18e27075a38426c1c3b70756385a6bcc223046608bc5764d6b8c9e0b8a6adc51101c207ba6aac57f2459351e22c93f890cb21944244d3986aa24fa693c6010a7914663bb85189a33029425b83de99d31d243a8872e99cf14349dd40d183ea042a066c0cd01a21e6c0584ce587ca298a664c02d00d930ee08b94cc984b211420d4bf58c9619ea5c9c02d239e07fa5c4c3b11981257e5c48ae719820ec42b2468f8d1e257a5c4c3ad0ac92dce1168326961b214c455420b894e33241054af190f249243fa47e984ee50522b2c5650fd12b9e236818e8fd3143c2888b0c8acb063c5788b890aca309431d8c3b15ce008c12685470a16143c21e81ff0fae222c3f4456598762b9c126858316e614bc3cc84710aca099c4c44b7398762b9c0b08bab16e52bc65788ce518492bc6287850d24762e4c6738af1087a114421a928b1c6e2fd2578cc3b15ce093457887d7111618f42a3918c99cf160c78d852e97eb143c2888bf49877388461d8ce8946b129c51a4c3b9c421d2c2c1875d0c6230ec30d850b0a2228941fe8a3697fb11243324bef93820ff44d94b938a1e14445c94beb832a1c1c0364bab8d9a32825d2d44303fd2e4e63192c117d52e26287851117fa4b046774ae78a1e144458192c115cd2dce2878511190e4b045f74b6b836e04ea2b2c6cd0ac92cb6123824d15dd1596285850f08e21262297c2b9001a2cb4297856517491f9e17a82de8acb1f9c70d8b7e8a5f2e245d58b7316d600345b185470aca0ae4596852f111e1f9c5bf896517322e3438186110ba52e2615c8b2d001a1f9c5c9855f16fd2dae2d985b51712368c5b54b938fce2dfc01d8ce696e7143c286863b0c7a2e4c91d8b729a2706e4285850d1a1311ac27b41ed83da07740864cfb8376020a589c5411625339622c88c099a7117c4604c798e06197a615c2990fbd2bde00c81428fcf2bdc1d68b8485730ae46d187e7180b02ac14847e78fce0ae25fbc12102751056014881a85730ae420a8be988d6063a5f2c11b05a52ebe2b38045048208425b3c64305d20b4258ec3bb075a0edc6748e2116152c365d792c117891e563bb928706ed10563ca841495d7119c70a4795801a0ec45c6441597120ae40068b850f2a2bac5bf8415174a1574430c50f0a222c341d144158a22143c9608b671c422b740228241003e21845c9808d0aca15042d984150fa207f45b144158f0e10543e64aeb963a2e123cacb8503ba07940558aeb037e1e545bf8b1d95ee00323cac08d001a1594285850d10c22e4c23384f50f2a1cac5d28bab0a8216cc31d93b495d700345c28e2115ba2bac1dd8b7e95d7142c286882d88ce13da15cc00d05722e645c4882d16fe2bac5c28af79c420eec56e4aeb875a2dfa2b2c50f0a22159c2b28b6725822e12416c50f0a1a144475c8b93094e1fec5c28d1314e91fee287851111910ae615c846f031d0ae65f482b9001a3c6c669854500561fec4168d091a3210fc31d837b103a1f3428785110ace15945fb92c119c920b60068545105a0eec575482d805610fc105882d06f52bae0068f1b15d51fee5f482b919a6003478d87fb07762bae5888e21075a33ba3fdcbe90572334c00687fb15d60eec5834aeb85721fec5f48cd3001a38841d68ce48ff72fa415c8cd3005600342a2843f06f6207442287dd0a5a14a4055874b0a16143c0ee81e50eb216e42538b1d083a002408887fb185631e45f283bb165200d425086d7192a04ec60281c5046a084c19c82e705b91fee29682b917d2334c21f802b001a15141bd881d108a129c20e81110b7216cc411888b104e1e8c67d87fb0cbe1c1c1dd8af715d60a1c5914cfb811a00d409d81890169334e6698cbc97eb2fd49608cb699a7337c78d8cc7088218ec0068543011a1d2c3ac8ca10dae334c65b83b50aca2bf464a8bf500a233ec62f8d390f1933ee64a8bf5006a023405581dd03ca048409d8189038a33ec16e8d271a7300a45df4d2785ce0c6c04080ef177e02bc11a879b0fba084a67dc329067249fc6094cd39e36331c04680ab0a1e07740f2851107420e8c29c800f0082005c02d8afd003e1e3462f82e302760d740e2478d963a046c3c64c95806a095c639c05900fd30962878511180a4b046824bff9e3634ca5f4c18f001a11bc66683b71a452de601e92c896df2ffc9608cf485730ae40c743cf8a16143426984d914fd0ae6006843d08e22e645c483cf174a0ae42318b7f0a8a00ac1bd88270fb62dbc40d8b6285732e6405581dd03ca07042868b93094e2d8c2a382b916f2065c4a842b980520a1c5b582b916dd2f6e2a391ea963b129c13643cf811a10f400685410b662f6c5c9846316fe00ac1bd881d104e20848d287a3111e2c741e74bdb8b66003410591a5111a16cc2a0944516dd2e7e3258b5782420b8a58ec08d29a9256e17a917c801b063c0068cfb192a2fa46698bdb0aa62c745ab802b031e10f45cf895b06f52e7e0c784690019256e58e8d271a8e2e7c5f48cd316ae00ac41387a318e602d4612808d12b5349e0c78471001933ee2388b9e992b2c745ab818f001a064c2348d4698e72c745ab8be919a600ac0c98c00963b063c006850d0a2211642348d391a8e31cc6bc8b1c98e7143c5f48cd30a220e8c67d83ab1a4d2c76006818f08e22e7c285850f09421b3464a8161163a))) (q (ReplayFast.packedGroup 6 0x79c08555e5807204ea0cdc19b02c9578ea0c81eeabc30e944eb55df8ade1682693c6051a4d57660ac95d913ad57763af875d0285576e2139212a9ab473c34148ada84e5352135c26b1159576632a830aabaf1624ab555d5842a0c6caab55d3842a098aae8c6550a79573e16e865690a700cc03f426b8d16214c135473b8846128a35bc6490cfd1ace35b873b0d655736395867cab971a2c35a55c9801e08aaae3c0ed03dd57161b087308627052418943e981ae053e0a783e8ab87052c97f55c184060982adfc6df06654e9e9d39430ab7b0ff44cf55bb863253721f4c38b0d220fa2adcc455098d56c625095b1094556de123822f1b754d3e3b4934eab6b432485d83ad215d56ce08b8b92ab5f115c2474e379c6e44641d890faab5b56b4ad755b18842275aad7cf9d045e3f6a96fd32b25bd56b6123823b1e9156ae1298239048a3d32a80cd832a02098aad4c05900f5569e33b94d4ab4b52b435855a38d1a50e2ad0c019002e03b2acfc6df0e1556760ac830aab37131c22a84fe88ff053c23f5599928204cc515559780d2098aacac21504c1564e49c813313ed56461d58f88ab1f101cab848058d222014a0648378292557a1f4c83707d14c069808a86ab03560439954ed82fa53b41a6558d9d723e72ac5c1f11ab5562626d835b29c5561e2019568ab0b0c84130558382920e2c34884810f7321643dc8166ab0313b424f557f8e921482abece3722113ae675c8f82915b052c4564e279c4e094c1238da4aaf7077c18542f182920bc2713cf9d048a389a982c777260a4c02456c38b0d16120244bc897115955e63b9851aaaef138c262557584c608541908266aae744846c155718b1255a2ab7c03106f555b61a181eeaad71a3418a86b4aad31dcc30e851aaacf1ddc9a75565820201dc03a85330a621d7c3ae87570c1608acaae8683230a0c1cab1c12903dd5576070955caac31a340a491c4aabf1dcc203934eaabb026404e8d5b2a3e0fd2aa4d54904c54fce9f984a2aab70a643fa555982ce470c358555782b20c22aaac4570701554e2358cfaaaa300c40ff54f7a9ee1f42aa7c01700f5553648084011449552e1b08734a8db51b43ea51a1911a22543f187db234207f21cbc56d072d06f60de8ce8aa9308541905547a15e37ac1d790baaa3b04a4a8e554586b64942aa1c85b10215506014950f296d000e01480032a1f1e740fe41cb8daa543a0cdc1cb033554fe2288bb8aa7b0e9407382aeaa77548c0328609224154e625184a108aa123aa9bc17d0d0554d60a492feaa67094411b8f4caa631dc497f552f94360c5447a50d3a1a6432c30990c8aa5b093c11b8d92aa57119c1c0552980ae123aa93c965094154960c28350aa47019411355219b2608ec6d54b458ee22d12a79cda529e63e0aa6ac7510e925352a8fc06309160e9aa8ec33b05c5546e51b95191449441e3099106a50f3c446c28f3c9c17382c943551987fa5372a8bc05900ae0c2aa8ace5f01ea3692a89c76f0a3553c67b894f11b3546460a4934e84234644108550f8d9a1582a86c43d0105540e233934caa0301941d254ff83ee07baa7cc49107415136008944ca9e70ebc7c74b45968a4ff2a78c3af1ee553be22b89d6a6ab4d5428d54d18ede53426bec3731afa204aa76c12503dd53a61de94dca9cf079c08254e3a57a485c98054dd8eee4c4c98054d589da1cbaa68c80b0a3553363d08c1aa96711a425140b78d9a128a059c68d0d69000e05b8003016552c602d927c9133037c157461d90ea226430e54a98daa16a2a48c31914355206154860aa8ef037ca2dc1f102191e36046878ca89b005403d544585ee0494170543783e206faa1ac2d50615509602d83a4a82f18f408a82d2a81704d400580b4a80704548d4406d889201b29fcc54d29cd0b3632182cc992f00a464b53e3a4e250929efc75127bd4eee2a194f297d7110c5f54c798a9231e262bc02918ad2cf62a48b3ca71301849c4535188124d428cec56f23394ed601481fca71f00b40ff4c3b888630ea637c02718dd490e015837aa367152c8d94b818a822e02554c4cf1551032e16280ca92871dbc45f445f88be250a708c25b2485351e0aa8e1092cb1a8c6a3447388e625923fcc0310ff14dce34d9434a6bf0d64a0b528588b64a1298fc35f271d4c760f993e2a6031ddc1b952cb81c248da8c1c50d23054a960ea81e102154a2e1d883b71f012d7e2a9844d16bd33262248cc8a50f500412182511b5549fe0458882a4df12bc1ef406b811a01ac3c34143a35e050a925c0350281492602d9280a487155c36492a8a47b15bc2b8876085e31a34178521382f6130a8fac03700f50c4e039831302cd449e3ab87510cae4a9a709d127077a0ec47095127a24e0ecc71651ef80c60e8a8f5c1df03ae07028e7c01702a650da8cec5bd0aaa14f28bec25d010144862bb83a4a1f3017c0f7490d921a24542008a60921b10241fe890c9e373c6c2048407122d3c6e48a840b150d384610d83089c1701a4a008e07849e0954a014e0583e203740f74d858896114479a4d839c0a360c70883b51b09360e7028d831c0e0ec47054e059c0a384478d8d849c0b360c7024f1b9c220ef487a4f179f3a0ecc7c94d859b0a4412708c3b91c213ae61d683b71f1d38de71b83ad0756451271bd129076e448a70bc115172538461dd83af2241) (q (ReplayFast.packedGroup 6 0x593c14695e727260c2ab28d64b29224d54b0a564f8ea202ec1449415279a0d2a9d3c4db274d59360f8875706164e4c958564b82d217bc50d85d12b1e585295ec55b0bd91eee3af875d024a558a0b4d64b08421eec0b481f12c9a4af2b25c1692c93038493a52bd80ee0a4414a92bd256105a6b2481690f7658c4928961d2c960d7c0fa964d05224ac63af875d2c765914958564d8f76579aa9bc1812a6d592e3a887490e621cd4276867eac9310843dd81692c6201dc14a8365257b1d5c14885c704fa0ce495e8cc2ac6307d4a8dc0e102154af612b8321128f461418549418eea0dca0b4c7bb084201a43ab8a1b2c6252444a089470ea21d24b1288130f6a05a4acc961529c61324b0d872f0cde349ca8d49478eae10843dd8a1b2c622504a4887510e920d4c39887352c2a132403492bd10e61ed40b484692b312506a48894100d254c40a38149128e0a4414a83650672591e183825706155916051963aac6f52cc39a563194361eecb0a829506a6101cadd5355951e56244aa4cc3ac3e182c2bc826092734d541e047bb884202ec03a87bb1272077c9e68cc30eae0c1ca80d60b04c1330e21080bb12724f340ef875704ae330a9e6c1290d0524e621080bb0206040440882850f76030c03b875f0ea21d743a481ef279a24e4290832102b20bdc24f835109da0d9249cc42100ee02ec3dd875f02021d7408181ef12724f3613091852c7924e63af842102021d7408181ef094205641904811a79a1a0a3ddc4210202040c05d80c3015601dc3af87510eba1d243ab8583247a577c12e825b2c3e540429985210d0613249e683532ae207bc184816b1402286c3dd819d1afa1a3449c47bb8f762044b12c77106e555c68c3951f093e0fd4270921eaa03108408081030176030c3af875d0eae097412d96390d064f341a994ed03de0c240be8365140258c467454ed82a612829e6c75f0ea21d7414794ed2c751cee49d9589141910ae9e68a9088430424210875f0ea21d743ab842b0bfa17ec2f391d72a0110ae21093a526c616f43af96252c46356c13181f50942128c21595712c2910ae30285bd0bd61cec1cd8d272c1658a4215933eaae34e943af9363084216f4b128d5b03ea128c250962304c6099c186828b0ea20a241a780c30ba217bc3ab832122e6086c99f8425025e123c96683eb098a55c4505926d29c555c62039571149d0bbe0a482ee875315dc1d44a4f857a279a214c429098d292e9c996372c75251e52789472b12292ab21c0e107e910a6262842909fd57fe06e806688571d443ab842b2bfd59063a88285069a58eab1fc35d16ad35f63b88d7cac7b0184b054a3b880e584a4a0c94106b628eab1dc5c7050558e62ab95deac6f006417156358aee0e82a73c1d729cd58ce06e815500cd5876298961c94130054007821b230a019a210ca090ebe1d2421081f526964d8c9d2810d0a42356c06e961f224254ac6c1562fac16098a8e0c4d5143910863ab84a10946042405d962f0c0203848e0936307ea123c21083dea38358bc3008605021202ec06080c309461284504875107d6547c1cd8483274a131c8e095df25c6155c00d96330ea21d241478731050613ecb1a834cac67577c2ab92e30ea2131c25182852c6e5244b19563786be0d4427d9635824211eab19c3530ea21d241b2872f2c631324a719614a3831d443ab826304ce582c00d82f5025e470423786570ac2349ab17c1091412587cb1285370a66540697295008e771d5c39d562d84fa0d9239dc73b1a4d58ae6a3899a941304242fc80bb018218b42cd8a0926c657a40fa939d021218b42cd8a0926c657a40fa810d01ba09642fc85fb0eae0c8418596298a7a0b6499f55e9a45e12829b1c1d72bd148be3ab873b254d2826084862d0b364b8c2fe85f9244a02ec06080c3015617ec890951f07420194b0680170906043429e81d503ea128c12f830d0ea21d5c190813b0616192c16b847b050613241478353245e538c3b88373102e1f044a99363141134e669c8a08ac4f0a4414a835d05055896305961f0af2098ab11c5552bbd588615e89ccac3f1d7c3a8875d0e9248f4aef961d8a66182ab08c4c72c2148be4ab8a890eee538c91784c9098a2a0ab0dc67719d158663a887570cae10ac00d4a0b92820d54505560b8ebe1d443ae87492c15585e2e283dcac2b28dcb09c2bd13a5584627d847aac1f026404b81eeac1b017c1d2560ba51208aaad1d5a3101d4e960ea93a4ac134cdc95356078642095c4eb81592ba20c2aaf1c1f501a24a9406d85fd0ebe1d743ab92a7230e473caf1560583e24a940e0560388d2115489355e783ae579a386c3190e19580618c819a917722eca1855cf885a573aaffc66f0cad57f62668a14abf71a2c0a594ada95a1ad2af7c7652bdd57e61ff8a0e84d727d413589f8abdf04cc32e95eeabef1424a1c473b8e76123a531c3fd14c5576e27495da9017544c345880aaafb1d5c6a391dd02b24484ae8848eaacf052cab3414f9b6e09147a441458ade169206bc0d707fa053a059c145016538de71b957cabeb112486252ff885a195a928c5390a76182a386c14b0d161dc41ad925125fe204c42b88af0e1957ce0ac849e833704cc1ad84dd24a2204c40b87b50f82066aaf8c76504d557be0a4868d2b4957b6273921cabd70c1c1828155044d57a60f3810cabcf) (ReplayFast.packedGroup 6 0x26e27a7c54f1f5d3d3618c89aa9de73d3c1208fac9ddf3bbc77b84451de536c61248db09b77154483d4d939e9a36ec6d58d93047e366a6ddd205049608c46dd5205a40a37c27a6d6d304aa08f41248f4cada75b4c7a182411ef15b4e12682331f915b462bc8226ad9341ec2288ee4a40b08d46d950cfa40a15442a9904c9c1b38342288447219d383685c8449216138267048d811b1211146c84e099c1211442238e309c1338342248e08a56700e423092da9bab4acc6ea96c91b2d4aceb6892b31e815b4612682331f715b3e6ea824b1b2d5b2eb65929aad9b3b6c7708ed7040e3b7ab65c44908a24112b64c24d046a36c2b63c88b2d4718ec3334fcd9f9a38046ce82351b693f367e68f7f04823d127e6c233049a3f326e6cdcd20865b1c6e54dcdad465b1c1d58dccad475a8c6e756c787660ee481f56c58ade5b0e2aa85a492f7270415e897aad7b5af4b60cdcf20c65afe1dd9042ad7b5af41db83bd1b955af66ea83b920915aee247849aad734d8c9d2810d1ab65832a03d4071baa37341d68dcaa80f501c1da83bb207d0dd61aa83749b6f5ae4b5d8db71b495aee11e82491e915ae67e38f75046637aab5bc3552af95ad6300921f2c8536de1188db6ad670ffc4cf56b1a15e37ac1dd90c8ad5f13b429056ad8b1e163454656ab9e220ee46c656a9ad5238046fb83b71bf55aa6b5483bd0776435ab54d0db077243b2b53c3eb244d57a632a95e8a8d7022ca3556a58a963e2ab51c3af209d5a8680e901f075e371a82ad04b20aa0ebc6eb569f861e290a672c61119c94c4eb4e931320920eac829569da086413c1d69062902b1dd440a9310ad3725541ff894aad33133c535437582da0dd2ad7c4a32b5e1282b4bd5b5076e0ec485649338ee224cc1bb4f2d825610d2787cf2d088a3c3ab4ac551032633224edc30f13b55a4e3ba8376ad23123c250568f822a0c7a310c7750c4147ce8f98edea6270ec41db903ea5d34c4c97447bd90ae1ef2986c7772619187e3ba861ead1b09e405d8290ad17128c21284a0ad1309dc0bc835d069d5a1e3a8817d0f760d42b42c7bb05c910a60bf8428ac9b15b4b265683884e13fab40c55b17e948861b19220ac8b1d7c3ae85c70506591404f81eeacbf0b14b2f44e789ce1cbab3fc42d093d59f626384f482d359940b4567b86be0a52b3cc5e9052959de243815a926724cc35956759d0203d46f55673a37a275ab38c051042559be23584a2a62f137498b51f78eca47dab36c8bb26b9519e2768732920f519c483566ba9820a3ab34c2bb13a5599e01980c6accb0aec4e656638bd218b2b30c26705f6098ab2fc2bb13dd59762de85ecacb3162486456578bd614f2a33c2c528cd58f63dd801aa5ab1d7c3ae963d25aa08aab2ac2672ca7098401995a8aca30484af2480b8ede202ab27cc192bc9592ea60960786ca0a3a0b4c16911ed57a60968438abc7138c39755859bea0ebc85c557d8d1a0c446be5435806601ea483d435120d55c624f956589de4d6aa80c90306b62352a6ac1d50a41524e27e8520a8cf0aec4ed5435857a23b2958c39b00cd48be162946699870a64578492786b635f2478c8f1058a330a478c8f1124d330e15d89ec91e30af44784be5801e524a525cc1905c5204631e8be48843071423581be82d320442108169149617f42fc942b0bf601d48908a951986127c91780d101b6580c95382d985b21a0a917c5fd0bf250ac2fd807522422a54661849f08d21154b149126902305a4525881108422a5403b95e3017617f43ab94d5254d20460b48a4b08421d443af875d0eae50ac0fa881123ae592a408c49f152a01d44089603245e579c1488339256148be08087bb267d292e2108169149601d42fe91210bf217ec54a84a119871d5cb03957c952b166c2f3862c90230a5405d810302022042525c42102d2292c03a87510ebe1d743ab91d72a01292e2108169149601d4b05958500ea17f4890859b2bce57a2525c0750bfa448403b80bb0c5a166c2509187245d266e2de96312ca505a60b485bd08422a540fa899b018658c4b0e93910bda13c41b181c493372a540fa8169084201dc3a487572c9e266c12b965114961484af3810b0e5a50d2525c42100ea01dc0b48a952c9e266c12b957124a207d4b2885bd1496182a4cdc5bd198607d403b80750eae58c4ab880bb2aca266c6934a4b851a292caf39412a86b5064a1a8364aca301dc05d9656aae307d42de80770e92181407096310a4202ecab89654ac9b01443ef4a95884205a42de8a950186593cb2695e703e201dc03a875f0eba1d5c1838cc301c2356c9f287bb02ee266c171564dac9e108454a80c302d2579c12b80c30b7a01dc03a875f2c9a0a341b196512ca758742f6565183e24e446ad564f884205a4b11964b80ea54061909500952b286c210964b02d2588c2de807700ea01a43af87510eba1d243ab94912ca217acb0a96532cb2593c5059531028e0c1c18492892c522a52b27c07700ea1d5c1af964f2bce0c1c9c9828cacb301d4a8056538642095c03b80750eae594cb2c95e706162a568de80692bce282c3ab953102965974890848f2a322a52b2ed1bd0bd65124693864b05b204ecb2e872d08f6128ab2eca0b0ea21d24399965b8992538ab2cc0770176040cb2bc101230a59563af875d0eae0c2c9e681eeaca701dc03a875706be))))) (q (q (q (ReplayFast.packedGroup 6 0x311a598c05b0a7e14142808507088a18ec20b884b1e3a208c1bd91d924d200740188b61166211945e4809d07da01ec681c01b020646ba66ec5550a7e14c4282850719fe2f7c59094850062120c69e84450c760dec5f1d2eb082d025e04b809d234d0f2628485050b660f225d4c22d00fd2d76125938e964f02341e54ad195a22ea45ae8cdd005e0ee41db83ab164e35646818573290a120c6a084470832212c411837b0aa62f8a5aecad11752357c59383bd0766356468185590ae60e0c007803b074e2d7424180f71a8246ac20c9769887a4bb28d5c5590a12140c423883d081e18342d0849325d9357e5688ba9006e5d0c6af83830a6214fc2ac8d5917c60ec4308802d1a06016ca4284831a8246ac425807ca3571064420c43d070101f628485030fae21040fe840f045a03bc03e44198a0a141c08b841895a32b4466e91ab2e055d9e091801aa41f0c64ad251ab95a211bc66e4c558f06483a5bcc46f16f12b465689767164d2b4662a8ad116ba03e45f180350062154c2848503076e0eac6ac8d032492016ca58822d04b601ecb1880e103fa46ac3ec88431476103a568c03515a214041db8d590756340c924805b296215cc03d80e1020655748d78682aecf0ef41dc8d59231e3372168c64305a15d9600b821b05b90a7e2a9829ea9731c142a485d4a4bf156ca5c925eaec719ac3388d26aec30da434c8760a68317849a0575f8bfe5bea597c0a7165d5d762ff86310c5e15ccb9e92f5235a170c05383df0a1e17fc1b59181252a193c32397470d361bac32b574f80ca5d3abadc5990b2614f2bacc6970dad5d5ebab8a6d0812101c48792cb14dd5d5ebaa8a6f0816243ca1480e10e920fe2baac7830bfa14840ec83f8a2cb459411557539c36467c0e0575180e22372ba7c57f07495d3629b85330b4d5d2e32782dea89f1544a2757498cba286a071d1b101c60f72ba3c6510c9a1d82ba2c69b0ec2194424757438aba0e0aba0cb772362038e07182b2ae7f1174993573da4fa15ccb068065237520fe2ba8228904320fc41046478c8e19143b0573b84b24aa2ae6c6cb2b995ce6993837f0ab24b4a492c77f23fd242e492835712155c7e9848783275a5c7ab9bc5550b415cd63ba840725d14f7634a86930a794b7618792dd27b9595e2f19656ae671dfc96386930cd61b5ab98c1e707f1473660d91cd16915cbe1629692ae5b17f4b95c7830c615c9e3b99726ae531de43975727881a146a431c83d10c55c960e097238156057ab90c431098d5c7e06f80d0add315641c2497dae3225f415d88e6adcf5b9cb74824b047e3d02b8ec3a12c6a5c6e2bd8760ae2748f42d05585ae2616a285fd585217d52961d7904ca45f48bca525719858a0af446d5717829a0ad43049634ae2b006c95f80590569553688e910d250d3f2611782431f9144d6aa688f988160ffc47c47a9a26a455c253915081fb1ea407e56ebadd63c9ab89c25f0aea1682b88c5730b41447688e9118ae1f14e4b064e399c72411c83a84511dc15c362269044ae1701f402a805b07f15b9e81496e71ea95c261d3805f234d532661994c918995c1e8359049088e3b8ab82d04720d2111c7705703807a0e02b80c5c907b15bfe279873692c71d443a2862a90731d443a2862e8fdf16642c9922c87cf258c1f388390fdd5bf62ca859b2459257e4af800cadf7167cb7cc77f0c615bde2b985a4adeb08cc02296f3a94607e2b78c2592951257612295da92631dcc4ae492992520af44985087822e045484356ef8ade51ea604cc09286e13fa985c193032e3b5273bd30b1ced5bb62ae85ecadd73c2c1d68f14ab6b3d947af83b11eb526e615491f292f726e44bd50bdab6a5a5c85a83ab217933262a88cc8967b009c59e5389824a4e226ebc5c71bad4ace0dc92b2ad5f1df4b5756a58ba25a92abbc6e72aed588e3129622abab1a64aea42f1862a0bc2aecc6a32bb1473e34d91ceabb715349da55578dd6576aa91c6a32aad4f562bf9522a6e7054c9b9436186c24f52035c01f00d5033604380ccaa53016ca9456e99f7208c47b2553b8af254eab62c6252d895b9e11a8fb2adcb0b0cb71c2bd12e95b862bb853c9e9b0c5c7a656dfa1923f1c11a8f74adbb004c00b807eadb715bc2ac85a4adb300dca9555dd925a0d544ce51698b8a0f62709d5ad1c25298eaee916914c55b5e05183430252061ab6ac05b22415b462b7860aad971634ab455dda2d22a1a4f2c2b713c951fe01b947ea90300d4aee52c587560edc871529b8aba512291fc57707d650928f9c0592da1277e2248e8e926b277c1aa8934a23b45442238f3c9fc3494cb684fdd832604d4057c00b015d3bceb6591f325352fbe9628bee9c7338e4773844b1dad38e6227844d209927ae15b82c313d5384e7af9063046a3eda6eace13227244741da8e229b7307d491f42419b72090412682331fb927b62bc82248c3f187cb4949b9856e0b0c4f646219372375230ec6212d2514563b9861d0a29375e2bc94809b7b375c1268f66913f227c7f08fad046638e244fc89f1b5a08d46de489f849a3bca30fc89f0c3d5b4e06f8106ab6f188498855aba05240741dd8dc6aa43112c1bd52c587fe101c4d84621913e1882902d2c516ed36e66dc8da9046a38ca7d7ce551d66064c7b14f4b88962ee2120cfa904823d2a4dcd5ab2b6e54824bbc977057a) (q (ReplayFast.packedGroup 6 0x16e232dc5d306fa2d2c56880af076e2ef41db83bd15f6016c4338b7d08d62ea432d8cc490cf0edc1de8afb10ce016c30885090a0621e43ec88430b72103a433c3b70c221424281803516fa21e43ec88431706103a2e9c86b06fb0df40578ad10a86174c43384571a622e5c5ea486786fa174c03e92ab077a2c522e9c3bd00fa2b442e9843d089e4aac1c2803d15b5174e5688543015e18443818b4f10ce21a444888a50ba614b43334419806e4dba1becb4b15a202bc1db86110ba2150c2c185070a06332c20c8703198a0df42418cbb077a2bec91f8a7d14ee29e43be862896972d2c56880af076e01f41d883bd196a33cc58084191a824aaa5a5c3b700fa0ec41de8cb51602119c9554ae18a0a141c2578a7495ab03a400d49dd8b8214f2435c07d1b8516e6077807a87a3213445240958a12141404a85b907a1137e34d8c58840b00e45b540af80fa2b442828507076e0ec41de820519ae32d457d805b09be2ef432d8cc50c762774220844919962df4924803500f603bc435813d031206e45a08029186a1f443ec88450f4202bc20f486b845a18ec2a185050a0e044420f884f0fb607ea32dc05b1596521c24185390f1610cc21b817f0026049c03d849b03ea356a26fc3b7076201f41de8205196a2bec568843d15aa331422a845b290e120c6658b7d0afe15dc5f9807d15a214142818bbd005a08d490187db10d622244538ae109be158c29b85430dee196c2f6860d0b212b8629b85430b06199c33286f70d4e17b4b9584a095ab10f45de89dd993a2114450884f0fb618ec2a18b4b16fa492411681fa840b0e0c972944906fe2b540298bd080fb2b4429882050ab2157403e8d5317be0ec41de8cff1642521c01b805b1a7a4e8c21e846f193a2e8c03f884f005a08b4a75407d80fa156429a8ae11a6e277420c952b1a892b8622b83812746004c58d84370766218e2418cf886fb16cc1e491970ba501f630883bd076214fc298886316c22b845e1837d17a201f46a0c45719d901f621e805b290a115c5a680292a5601f46a08867169d2f4622b8b0e97870e049d1800f1602523c5874ae195c22f0ca438bd09a83120c6984b618a7e27741c08b611a81218e1de83b10a7e00ec9a68d4110c62d86a958b9690c74d3422b843d007654ac5878d3119da016c5a7886316c12e5e21e863b193a213c42287db114210645a5846f172d2d2e0168b4a9a8354ac22b8bd508322f42681c3ed2c1930d620a8c3499c706dcb284b278a1214145934205840a2b42230c4612525337608a82e923512d3e2828503169d327628285070c76105a102c53f0a6214142808507040a32741dc83b707562c6c5678cf9284a547c02d9485090634dc222863b082e212c4118cdd01c20dec8ec801d00562e745aa8bc91a05337603d801d06f5327610285310a0a141c66883b1077a32d457d805b290a120c662863b193a020403d822d003a00d45be8bbd0892105ca539202993b081466883b1196a0ef457d8531290a120c662863b284a016ca8f85090a0603bc0708c9d186a186c66e8847107a103a66ec5050a0e107c20b8111022e10f49f78b7c993b18ec56585050a02141c0c481f103de4e3400e803516fa112420b8c7b23a521960818d5a904f00cc90f83ed013a12dc0f78103018d0cb6a308b7c840b15541028cd70a7e0cb465a83b315f621943ec87d51086223c66e8b41104e102c8f385d918221c141428c9c904f1424281882699bb14242818b83104f209c2074b8381f230d2432c55519ae2ef443292e7168121962aa8cd7177a2b2c29a8501006621e45be881f19961064662845b02464b6c21b81ab033e121cb0793a888331414283863b088210644328416903f06e496644198a0a140c381844109bd0cb61028bbd103e33145c18b7d08921064196884e9707081440f8cc50aaa335c5de853f17062bec0118ce3168233740328bf3046652bc00b80390c7614142838845082e10f422094d71995338e011863b0a0a141c07b92e70fa21f6442287a1083e002c0584cdd804618ec29f803919ba4d9a5c1c63b0aaa335c5de8acb0a0a140428394b100b600d45d48b4119c6006c088841f109220c41e48cbb07da2e0c8d74ce380b62b2c29885012a3e2f2266ec5050a0e469442283c9083e32ec0888be3813a006a5d4c0350c761414283802917521f443ec88450f42105c20f843d001604448f080b4903f15541028cd7103e2ef25d4c0351752576a5e4d60f1707040ca1a4b318136006a413c6171869207e29a853f0a621414281928509062df4a4283a7029a00b457d801717e610dc119843d08aa07fc66587d90e0621a426f420587720eac66e85350a621414281820515c22c04018881f161e4a142418adb074e11448ec8017104610dc4338455169e2c5240fc5050a0e209a102c5050a0e207c5e18031040a33b4413c4450c762f8c9314205806214d4299853f104e2d1c31f8bb9195e10f4225845119c633cc1028b82904f1414281882724c6207441191a510ce0f246719489169e33ca413c44b08a233cc9598b82903f14c428094b1290a547c02d848316622b345e8881f087a112c2288d311722492401a859d00f6128c070851f2c62583c90a481f806214c4a42848300b6498c413881f0fb620f45b08b4d2bb621e4116928117212d86019807b0a12140c077840f0c2e) (ReplayFast.packedGroup 6 0x31fcae681be812b46b48d385fd087a01f429a96ef106218d4282850310922acc24a8ab7076e161c2c280950f260f2465d47938a6a0dfa1e4c5b30f260f2204ac07d0a6a5bbc41883bd076e0254590483180fa192432586351061025603e85352dde21242828ab70c92192c31a83b70b1e2c9c4df8c5d02d20252424c07d0c92192c31a88310c220edc30d83bd16422c9c62e8095812a2122593c53517e121262828507197633145a0811b083e466c59340958a0a141c4248e1b19763314608811b083e466c04a4b2199ae514c590484985123142418c5050a0e34446388d370236107c4248831079202545938d5318460a245aa49dd8ab6277258ac86b0ec2469c34d83d30a792c3e0bf801a95ef07841f684c695c34d5c1b94ad1a7320dca560c91308162a0255fcabf0a1214142058a5f01c2244a55fc50515012af6a24810895270fcc1fa875714fb079c2474a7583c2131a03ec07d1149289e69383f2923f12fc26087512771218e2b9848e908f32bc97345d3830a4d1a03ec07d07a90df63be8862815f141c53a407d892a0df403e8ad1123e1df405785d3108e218e27194d52aed211e28485050a02297c1f991a709120e640f5922d0ec102be423807d09220dfc0578ad119a2111469b83ab10c5174e28485052bbe588c2fe8ce90ba6297a48fc847092a2b4448f97491521249e43584c6923f197450e486b8dd61bbc29e4847908e125424880af0cb6138c2728a710e8229cc4a68319124d211e24a849114e202bc248849500fa0dfc4238a9287df17f48d3437d86fa289c4528491092a0fbc03e837f15a2211c48f80af10d6286a527ca4f151921ae18c886a908f02bc03e850914b629c4bab83190732211c2d080712856243a1f7c07d06fe02bc56883ef19a229c418c8a7c9543154422087072d45289e281850714ee02bc54c8a270a0e29a424b8a7b0632211c034807126662442513ca9906fa02bc03e8ad10a0a1404283843d07de289c53a8a7b07a61e0435f85212852076c488840b14f217f4bad86eb0ec1289e21e8a26953314242838a5c95270c646688a7d8772211a48fc451089e332a435c74103a21cf4a56465b8922141432d8aa30632211c03480712666247a417ccf907563342243c0e107f10fbe6a2844b089e33445ce803d07090df61be83d58a0e284a1bec0af00fa1414280850306fa0f541f7882f07b20f7c00880a107063344565886b07f2121c410486b8a0a140428187490ea217f4b898869892a29fa417c3d506fa212a1f7c3d506fa20bc1f7884b814a0f7a423c74103a21cf48e2483d8eae0fac247482f87aa141428184878a3e29fa1f7c3d506fa0f641f78483090e07ac3af83f8890f0fbc243837d0a0207bc050926e87df0f541be8ad10a0a0fbc23583d9105e1114535482f8a022b3441083ab19d9208624583ed03dd0fbe56883d506fa0fba32dc5090a0a140c54c849115250fbe2828503243e0f7c05083ef1722114453f849114d50fbe2a78445193a212c41192430a022afc0f7848b07562d1a1eac37d015e2b4425784b5096e20bc57b83d51042124428f851d092a139432d8d37088a3274425882314fa02bc567807d0a0220f48c381ef07da0fbc247974518b120f6057803510770ee458d465b80fa140432d8867107600d441e97130bfa1d8241ec3b9157920ee4339187027a123c090857315c1196e03e8ad10a02196c22891d9103a0eac4338845193a2b3467683eb0ec1196e2808ac10cb65c4a410caf715a201f41be882f096e14242808503107610f4235849309d2208464e8847109620f4411886b0c1a2a845878ac1081e219c4344b0f905e2b4441d843d10423274425882323b12a86568883b087a208464e884b104611ac0578a7d105d21ae057807d15a221ac53ed1d9173921ae2d095df10ce21aa410c83b09d2124c235843d15ee2b44417854f096e12bc1be80af00fa34dc5c8802f10ce20842d095df10d715cc435482190ce2b34280882110d303bc2fe8a7d10d5208630685090a060dec410840e90772bdc1ea8ad100fa02bc1be882f096a12bc280883b08a211145c88d37159a2c3c0dc803909fe2a843bd8868961f140c4338acd0a022d3458785fd188e1d8407c877b122a592427f4b0f959a1404550803507722c3a57bc5d315a12b8632b853c8cb717f432d4adb80222bda550c867230e123c2b983eb236a168253ec48b07da53fa417c82f1149219e2b88866914b140c50b486bae6254e2434c5fd0a02196e91e865a90cf1a6c29e483b8a0629b2417c4b506fa02bc03e8ad10a02124428e849506fe33445659713247a174c2fe865ba6ee14f21becad106fa0f4c2e9c5090a06298424884e3092a296c533865d14c90df62e285c90a6e01f41be85d306fe1834057807d15a2141428085d3065a147424a85a1159e33443b0848514d6111469b45d38a0a140c2488a7e86fb14142818a7f06fa17142e0853700fa147424a8bc086fb17142e085c9015e01f456885050a022b3c19684910a3a18a43b08aa1090a34dc1bf844519a10cb6282850314fd02be2e9837d16962b4405783b70a0a141c32d8b41105e32ec433883b108a21a4662863b193a107c21e844902220cb2434c48315c1219e1db86110a12140c20783bd01de2bec02d9434905f0edc30885090a060f2441783bd107a2bec207805b0066))) (q (ReplayFast.packedGroup 6 0x353c4608d33088e161415c447988a211145ff8b9887b311e468688b90a1a14441ec83db0a66476a23cc4791a9e15445a88861048a312a430c08d116600a40fe88a50fa233343c3882f1732463c15c447996a200a4625824501ea218467a83b5001a155c46c8d0d011a229466680b111661e6c3c3882f173200f423c48d98a1a14446d18c1f2a8215343e58d4a90c3218445cc8a5199921862af88609167143c2888045008e2dba452c50f0a220eec1d7800d012a33d2434c5111a462c741d583b9001a33d4a588b1690b7111492192cf2d4521462a88ba52d4520be08b8115105d21260068247189520ee31e863b105f31b469d8d328f6f045c224863b08391e4e3c98eeb088a3ba23c9c451088e426a3a0c55d28e5148e04582118e821494291821104e51d060fe873d0fa214a43f182728e7b53dc0fe470ba7aa03acba746b189b61c2a357d727242e5cba33ac17b03e613940e1465b89a222e2303c85b10a9142633a866d0a7914161b586070ec10df60f880c3038907469538630812b15cc1d0407d8a0a01f424886ae80fb196c282807d012a4c8c33e40958cb6025403e86590e8214240e8873d1296296c1be8a648d5f025454c465b8a0a02542848507092a2972322c183161d161e0198be28b0b1b2425145058a12140c04a8a6087ab155c2d040958a0a025403e83d50d8a128a282c09500fa0f54246c7810efa19f21eac8a509220f52229c3f315ee469a1e4ca7d07f10256452807d079211a422980950a0e29a2229c3c900fa11a404a848d0a0a1254551807d0cb21d040e8873d08a6196a246c4950792123403e445386320ef4aac43c9812a50a41e48491121e0f2424a8491012a01f432c874103a21cf4538807108a50f26a14809500fa19643a0850503a21cf428383c912422a7424b807108a62aba1e4c52103aa50a404a807d0cb21d040e8873d0a0e0f245348071092e29ec229c3192ab10f2603e86590e82074439e8507123a125c22c8923027e506c18c890b07910cb61b284ff283506160c280af8de60d3204ac507015e140c04a8a76815f02bc04a807d087a520c280849f0d761b242c38585290a14c429c86050d021b9c271876103b614820b1c573290902be28280af012b14140b18095065a1254541409582c60cb421e807d29061ac404a81d90a42132435380e901c207ac0f3807d0cb21d0439e87930b061abc45988510f6e114c1d58b011c2250d48be9523168e321461c80f92a5d114e2ab86590a02114c208848f15261d3c322869f13ba46fcb8947b787720ecc65a4793812a058c9048abe8d6302540ec85210d4e058c07081eb087a01f4282850107e2122432387611aa21c4433c85570c522b022c2c849107633420b1c09503b210f403e8163092a1484246c4e30cf9058e0b180950b0a12341f983d30d3e07ac280807d0c8e10f403e94830f2614f2246c74f091a2bda2c2c0e103d6079c28087610b0a0e6403e886b0ab6155c3148f1a8b0b123c25d83f282c702540f3807d0eae181430083f1091e19242c286c902c516163ab809503ce0fc4247807d0c9217f430086052c72058e3db8586812b058c04a8585087a01f428085030d62120c244882f234e520c43486c911b22b2c668864713ba18a466b891f8c222a1a46cc501076e34dc567843f0ec212d46a248698a0601f421e9483151219f4281920d14a6140437391830ec2254c1b48acb14820edcb5b482f887a058c25180950ea210f40b186b109060fac48f8be1105e01f2424c3b7077a2bea417d76309fd1ac603e83f507f2520c35886c90b0d208621e84a2879355641de8d7c86fb04cc907416380fa10f404a9483092a0df40b184e30a42075409f84830d620fe20b1c49502c50df624a837d02c710f433e807c812b161403e8505012a0f248d383f50c0217f4241832d092a1edc0b18a828f6f157c29e416380fa1254b1c850502c61624540416380fa19643a081d10e7a33443578d37077222cc22387b702c50f2604a843d00fa520c1e4848307f2349c3c9c5570b0d0f2603e843d29060f2237ac5570cf11616302839907f10f261e486b107f20e642c246b180fa17f41f596390b0f20bc1db83b1196916162c2843d012a0f2403e850107f2161c1b486b116ca334469b83b910911ac61fc84890a020da43b085c9073616141db83bd198a2bec37a884b1041161e1fc839b0b0a0f2435883b7077a331457d85870deb147c0fa8ccb00f6110c01a8b7c8b0f0fe42448501076e2b2c3b085c90b06122c04a843d00fa14142908d510e2218a466b86f50c224f9455b896914922ae42c395ee8d630fe4244809500fa14043588acb19a21e4c3b046b187f212242c2843d012a0f2403e850107721ac43b087931a6e212658d8447087e2e746a280350a3e20848d78831834604f23c9c5c90aae14f2358c1db159e14842ab85a11aa246fa2c2c43d09460f26282850310d102562828503012a21a41e4850515050f2639e81d10a0a1d0403e86490cb214041e485850c8e0fac4eb95a50b0f0c544fd45858c92192c31a85050a0e088c5668ac50236107ca32884f158e1ff45b343c980fa192c29a853b087a128c098843d0a0a04cc1e4830d062a47744fd43c980fa19643a0850503a21cf435888b30f6e059c9e78069077a0ee41e488d9243e36e21e4c1f30a420dfc90f917719a2) (q (ReplayFast.packedGroup 6 0x101c9fa4aaf8d465672556c27f0de20d42551c27b119d2a761ef8a8316b52a662e484b507bd2a4e2cc93dc95072cbc97a83da94fb14e429a85a094f700d46394a69894a2cba52cc63b289d2926427841a940715646e149fb895e10e24f2c2150569277618782bd0c39276e2fe839b07f1272eb3991dc937f14cc29d86808e7f0044019932e878301a4aaf82c3057a1ddc0348513028e0524203851b29ba21cc1a98829115e272c50d858929a20f0435986850e7e0e2432c958f137e54e42e887050e6e280a4e5c493139626224dfc2bd0586051c20389bf0d461ddc203851b10e622bca6e835300d2144c4e58a1b094654e42c4896529a21acc39f958f0ba21c1439b8a1c9397124c51489d10a36575443989f70f6a0c3c9c549bf8c1a26242498a1b064e16a418c965892e70b1447d4971853249fa4b4c1911275248e8c980009243112c921491d8376517a485c95f0c8d23b6287937691b714e429a85a691b310f40418e38918314d42f64405858a1014adb48bb82b21a8c8ee830b042a0c9a45cc33b05c922ce12d9623056922962a992429127045c62b8527191121a601a976690c30b0cb9a484982921e92423c22315be08e45d9433786aa4c440b683368c4727b493d8630846708c41198dc6881b36c47d942bf857e17cc3b99727081a188a41dc4b108650cce2a68332905f3834777481babd2275a404c32706110b4608d82d09007151c0fd47e58eae47cc184479d8b820f7a3ccc59f0c591e5e86d90d70762435230cc5970b3a14f230ac74f069915aeb7289e5135115a62a28f4e815b00a4100879d01590cce0148846865f0d5c45d833285d714c41d342cf8a6e14cc2d0427186d61e0c2ff876084230da40a89563041b1a6418342098ab24bba049c7712bf5023e9c681be809b4a9c31540019866088c30c82cf15f208e402282090f92316c59f800119aa013460785b50f2e2b2c1b38bbb02be0a3c2a691a1004606dc10881fd0e7a0d94049808f0fa215ac2b486f70fc61f742ea8271041a185419782ea8c3330cc0268797000233543af874d06d6333c315861313a90b3e30c879904ba0b3a3ccc04d04121f2462d8c330f2e088c1b4836b18fa0ba44e442cf809a30cc3cb836b12dd08260268001180901365dd8c33009a2cfc10480f515f21864167836b06ce2c7c65c800119aa16cc11195db041e1f4430987dd234a333c1cb8b4919660f8ca584209841218666198223045e2eea167cc33056e0dac1b38b1f1972000466a804d167e16cc6198209057e2eec107c54d29ca576a104c04d167e0dac1b38b1f1972000466a8bbb2bb600a4a6687d8809b000466a836b06ce2c7c65c85b3177601346198223045e000466a82bd27f101366198223177608bc1428c9b000233542a681fb0faa223c1b58367163e32e42d988930bb500060008c3306ce0dac02687970b860a241418b3f177600a4111822f03f21f643d08209041e0624165c019002204ea107cbbb00520dac1b38797163e32e404680ad01de03d4a268af884130dac1b38797163e32e40468b7b03220aec056404d977600041b3836b009a303c58f85c3051232e41418b3f011a2cfc01480191866088c11782cb18b608240fc820f0fa200243ee820c85970d9c1b482dc84132cfc619836706d6272c111822f005207e416596f515f20824077944c84131f643d08355015901361a9836706d609a414680ab0f92316c19589ca800330cc1118c9b050e303c3cb800115f2011411c828b167e2b4c2918bba800330cc64d8001050e088c3af81eb05162cfc5dd820929b600a410880511966469ca5840019866326c1438797181e088c1018acb199e08ec000828b167e2eec13094db0052105418682110fa21f643ea804d00921f8c3d087f304de1e6416380ad0c3205b4167479981f232fa000cc9b0f3230cc1118ccf0476326c1438797181e200c65c87f50fca1f8c8ca87d11776000440d4803a9b602ac6198223199e08ec2b38acb06ce07ac0ed836906d633c4607879712e625c45dd94c50052206c3e887d30fc61e2413985b7021625f4b8c85e90b22260418887712b465892104ccf101562eec01494db044607ac0ed836b18661e5c117821100a232cc1048c7d197e042c12e80f911b5084660782230f2e08bc108420999e21e5c1b4836b197e08241b68c9b0f3203e418788ec8f330a2c59f4209a96207ac0ed880304ba30cc0858c7d06da1e641048c9a9007016c0f581db10a6042a3ccc7990f8f1d7c0f591a68f331744619874d06d20dac6788cbf237e1e5c30b89da8f2f088c14c8c0e8f231b2498143e98bee0fa2280d6570e6111e69858e41032a39b21ecc94d14e6136c536439581161e1a025cbd71a46012c006839519ea38841de8b16872b012c00683b11a45013e28785110129012e4348ccd25c6012c4348ccc80970f6458b804b28e22122025c3d9162e14342888479199a012c5568d0c80970f6458b8479199a012c2a894531a9d012e5a883d9162e11e46668e2119ea013c3cc94530096353a027d4710571012e41d802903fa1f5c44587d90f5e1f4442287e3011a142c2808511105e1e4462b81350cce513c028804f009632ac0c587970f8e074c4378809100647dc9fe831f18da4d7c69d92651a66307c20d8339072a296223ccb510052154c0fe87d9104a490c285843d08f2) (ReplayFast.packedGroup 6 0xcae808832b1fd532ae557849e993b1dd496e4c9b892e0c9a348c1d92afd104e348841299131b9c399409981c20da40ac86a32c8e356c9e68099021532160f984ef038131fe099893c81ff03fca084c7d964e226263ac2d506a131c6304961698db15d412d928c961b120c0a646c5ab962c34a0e46bb8d761b143b04c5d813a4cea615c0470ada08e46154c5b8aa615147b24c518d2a1602625d3270c55311e3bf86d50c612ad637686f12eb526ee89e8643213126de26984dd09b22ad223cc479257525f62fe96f891e723cc4be48938322224a497c9b7125e56244dd4c3982b21a8ca9c4c358aaa17b22fbc1f10841035e2fb80d698671ddc9744c238efe167c36b4c1faeb2126a206c23308191e9e3a8873281ff1e9c07f465b8d320c22303c6e906be4a7223fc74f0e65104e20986070cb5104e209847e98232114a284c0f84d20b24adf4c0986325512602c7830c5d0d661ac92b4880b17c42024bff8ba613ea52cc02914b12fce0f2876097e3154caa847fd8a9e18f416887fd114e53d25f1c69906091fde17487f705a12f863ee8bc28fef1fdc8ca8bc291235b1c4484bdf805202349b44bd78a9a16cca048200941b154ca70493b92762832291c0290a452f46011854d29ca07f25e1c56d2ce12e0e56696e6969f062427d4a9d83be075c0e149e38bfa0fca4b0c0eb22c5216e2a7885a918b3bf478184a71e0110b66ca91bd025204fa026c5310a72164c02643c18ca210ca197c9e3134d0c4e02d885283970c4c4b081cb16fa0dac710805b07822f44385974f0afe4bdc46293e9065e2d3c14492af0bce4d042f4828728920204b8f8abf24ea4a945de8a9d0ec61d1421684c3064e2e3c264843d170624ec5e1824704862f525e1cbc31edd24ee1ad893a978709441b68f7e9707283451c8517242e4bea506ca0d12752d3e18981cb17a21c2c5be88c500b6020493a939710a62ade1b28294865f0c4c0e58b7d07822ef418981cb17a21c2c97b826922fe25845be93e9118a15fcba783c100b61d8c3a2877b0102214c55f92a5156e0a542e89341153a22ec21684c3059213244c7832f13092ade38592750ef60d924b0c14d27821e2a1e0c0810efe037cbae971683970c4c0e585a90ae652c4b7b8b99290a4f0407586090a6a4bc40ac88c52dba0b8cb78830683970c4c02d8bc301025d3c4b0814d061a016c38588532c62072c93a8069131626345c183c092c354ec385974f029a45fc0ac831306d62adc6ad91a703e2477402d8e2125ea24e4429963100fe00dc01a96dd27d215fc2418961266a0b8c1b2853528e60a524b0d1dd12c2128c5a782d7068a4a545eb8760969f0b8caf68a9c956f016c42992a495574f0489082b489771d8425d8bc0954f1c8438a876083970b0c0e5458f86b259b20e5cbd10102016c429870b021638841898bd12e9e15fca9d917f12720534040805b10a601fc01a80370906163c24993352c625b741b581f1039647744b08d95062e20bc5558aa692c31de455b975883970c4c5e8974f25ea54ec3858081234e1734710857f22fe24e40a6805b10a601fc01a80370906163c249933503e258c41b5830d24721b344b09245169e072a4b0c365181228dc4b08f85048e5532555c82f12c32aacac4896097af19dc23d87210ac1163e5e8814d22fe0c4c45d8bd12e9e020402d88532c62128c5468bd122fe0bd421e805b00fe00dc2c7831717ab3de45dc90b497a30c4c02d8bc3a782448415a80df01010c4e189808097835d1c21c4bbd8c5e18c42b992ae97770d749684b15962a06fa5d4c93906112c560bc94d893c724b4ac489ac927315ec35194848627261c1898b1527aa0c9c566473f8ee6162449c4313962a4f5402d85a90ae652c4ba692af16fa169c8c087630e8e1e0c3bd885300fe038408581f12bce0a54148873f06a60ce418588a306e6204c40b89e30f6a21dc18989ad135647dc4964313856e0c4c4ec49e393c60adc4d34ba58ef21b5c339849a97472abc18e4b9da7d22dda5ccc57b0d2e5212567c5cb06820a0a566cacd2a662b3a5cbc05b27e12c56710805b0ad61dfc5be8631230218bc2b994b1290a038455f85c110a64fa408581db162a0f7a5c8c4bb08f52e0e4c5898d27d624aa5bec5fd2da92deeb71898c96df16f42df876096d7052418a816692df583cae348dd91ba0aec4b74b678a62530a197c6df065d24065b389009663156c324868092032cc44804b6785860b1446e4b6186ca0a325add2710a7a170c1594b5585fe55b25a8c961154e56245554b4f8afe17ac29e8d550cad2d2e9e0961716952d362998cfc969746c41584b478c9210e21ebc0e507ad2d0633586710a792cfe59f861b220d2cfe8828617222d2cc6160898c964f4f048d84b2180b600cc5984273853216d48d1800704e52c763bf81d0963710a427d4b1780562c3e07c94b696032c047a3823b1f112c06123822f1fa52a8e29d8aa291e70b0c15b88f291df0b0415b88ee91e70b044794afb81c2036c1ee4af98c7a0b4a569c47d08352b3e5668f4304763de2566c2471f912b2e2ff8168831b0a5404d828e822706340898134958f1d1c3ab863087af0f5c8d347b98e4e4af20a5c14b0f7250721d4c5fd07512b1606f82b4958331d41c04abf81c20fba55cc40726c255e2559c407156655e255bd7630ce24912559c8731052)))) (q (q (ReplayFast.packedGroup 6 0x13e1e7804b19a62b9c6638117008e388465b8a5f12be01445d58c81001a1e1c3e88b5d177d011e90a83cf0096142c287886d079e012c5f4804f15fa03545948551008e0f3c025850b0a1e2b7424d84a11a2611543538b110c76199445387db17e2090c577404f81aa011c18683cf00961d2c285850f0eb2008c1249215031e10f4233845509421a9c36b804f238a15445f686950c760ebc67740d595c6011c0b08ae316c60354006804f231e2f141d78bbe81ab160c09882b916062cca023c04715ea03545df91e3001a1fec5e283b515c503560238ae303ca2bd2023caf501aa011c0f2cca10daa0eec00641dd879e2fa4025404783da2bd41e7804b008e077415c852f168611d40c741dd8daa478c8d48b7e808f035401181ed079e012c2868511026207743e581e5168632f4046833308d2115466f8cc70aa2045c023800d0aca32ca023c5110a1a1f2c65e804f196e011c5ef433383da04c470a81dc83cb0f3c575804a83bb0f3c025850b0a1a077421e846908ce11545a18cd919be3e2c66392e70d2a045c3eb8c97111612aa0eec131079e012c28581dd03ca143427a84f706c606fa06ac1ed079e012c56b8335026211cc57e846701aa2c1c70a8b2306662c2a239c33503da2b5c689887d11490cd60f68ad715ea0f3c0258add23b60ae20f6c3cf0096142c286847303da2b8c57e855300622c0c56e8d13031e11a422a8b291622045c59687d90fae1ebc445833502692cb60f683cf009611cc57e8ae315ea2fc459691ec9a270f3c0258451088e2ca46698b1083db07b41e7804b08e62bd4683800d07763302581c3cf1a26012a0f6c75d0e96142c28881ed160618c48b34b03879e012c239804f1606368c65b4b03809e0f3c02584730772368c5814335866a5a8a90bc5350b452bd657a83cf0096142c287849b08d20f3c025874b0a16143c3ac84a108ce1b5c640804f075e321a90ac50b0a1e478424d4b138c762c4a70ac3cf1c2a012a907c5390cfd288e285850f0a22288c1c58a2ea41b1b54b9d51f1863612828f6cd070019478e1e7804b08ce142c28786d5093147861e784690095476e285850f0daa11ac24e51d1801e4c528e2cb2919be0ebc68251ab879e46ac02551b588d6492a8d5c46914bd46a61e791e30095082e8d2884504152c66011824910a10c568ec881d021e18f4a01854f23b2208c18a8b18a34709145e8519b806a04ea8cbc5750b49460e1f08cbc9b47368c66083af1615458e014944e9b470eac1d98afc9a0f142c28786d5094132962a891ec982732f46d18c12950307ec3eb87d51116223c333852d249929862a2802f06f5297e36492908ea71b5419343cfa3061d4c8b1874b09921cd42f4850d0a221f2c3999197079e466c52f8a8108e211645c68ca51a0e298468e43cf879e466e26481dd03ca458c0e187530e96460c399850d232e11c48cd5163a2c60d8c8c14fb39f6607028d0c91b099a244a4d2c9ad099a26928cdca1509962842542c4d709962a12539ca73099a29aa8cbc50b142d465662f84cf899e25642668950899f133c26d8a84a307142c2868fc99f9228728b1c50b0a1a38627d9ce1b08f52a062018955099e2a021e7c50d079e34ee69d84d92d3134ee4a884cb129929860ca94b494bf142c286851114be2984267894a8acb0114023856498bf3ecc51c46958c7618f46638d3b18bd0f3e28589530a160f3c53646938d2a1a4c3ab934128652e461c0837f001e47c225ac4b51721332e5a2957d0292080c2c195971995445e54a92a703a218bc883c59526811ece3bd87b2a1ff138ca144079802201e287ec03325f943e63b89560a1b70984040509b822e111c20d4e1f8a9e112c3818e1f24c53f7622b92ec9fa7155c3658bf49f9357f450b4fb3927e13545194f85874e360a7bccaaf06413ba626a8ee89e9f078c0ed97248d03155c340406380c643e27a3d3a903813c769c681c09e2f52641ef85c90e693bbe06280bd230d3ba60b792c32a86551275cd3d5235a5d3a708c5c10aba15cc1c1800f00220e941d383df07d6219c43591d70ec216843bc87409b87154412593bb288607ea6dcc117083936c62ba857300ce006a6bcc6e70e61357e4e5974f2a4535663ab87490dad355629e88b70b41354e2cf897c9aa30d8c0e34d4f8aea155c36191cb0c8e172c29e44b18aee5c6a21dc651096210ea466d1cb0b961422463c7030bb11e7e46687030f3e1e8c44588950cce14b44634d4ba3d2176487f870321f935160168d418c7a513a69ecf171b5534de1ae813a827f04fc1b24d338ea218c25f9c1e317e534c61af93649217088c4854233845e08ca273c6e709cd0a7e018829e9a47155cb774d2181365902668c42319a131d60be8c749077194441d48479af2211a4edc0e913b527962ff89e4917304a445c4d1180524742490c54f124115a62a9856896bb151c5ae4c4188da520a138c50b04e105fe0bf972087af18041eb407d80fa3102686c07d1a4133fe0138fdc99fb101cb6547698ed24e9a67cc02928d533d6b5a848699e7160cb4b4ced863235f266bc69d2c5533563b895d699a314e4af048058a0e2012667c5f12b0d33369458eb899970c64a984cc58af24b525a2c30f168932fe2068f411eaa08f46cb4cbb81c2469a65cc4eb06f90aee15d8376996b2abc2504cb3a9462dc2600c02b1801) (q (ReplayFast.packedGroup 6 0x46be2df8df6a357170c29e51a98032056a86ac12b08f518a631481ad034235526fcc7170e4607ba6fbc6c10da607ba696cd2d21aa37e41d58df6a1ab0ecc1dc90d48f1b01143c65199a3ba12828c6d6fd0e6942de85b83b92195460e6f290a1075e428a8bbd0a51bca0ee48504ffd83b607ac0864dbf9b7e3ff41dc8ffaa2cb04340f596b8a1fb548c25040a98d06506405450e3876e428286fc74d0ebe18aa3cbc797258a43b41d690dea137461c8f74fffaa6e0d3a7e2cffb1ffe0edc7fe4f73ad165a426fdcf731c023f146fd4f739ee6438c1d990ec9ee73dcc7e2c3b1077a37e27d6d3dd0dad3dce1da90de9e8f5d3c6c14f0f8b0248b2742cf0f1d0902960528b769e5b3564a194f0f81f203d46fd43018406088c319830112be14f2786c4fb09fe21acadc4e338ef21cc2710c0172e2936b66d68f9f077a3eb270ac1e11c2307640e14e0b8e9e1d1436b4e078366069c0ee4e0589064b026d1c05b2e9e2aaa32ec919121e197448d4d6b8ea200cc08180752a6e58f41a64d5582b6077268ec36b055215d468e4d4f85b614f2696d0df1bf60ebc86b4d1d8b42344e9ee84729a0f1c6c3234d058a1e01ea677c48b0745339617a949a99bf49448ce4cdbab52098266cc5fb2e65334e38187092079235647d813311a9331e8a0861320c13306916872e997b32041844cb7a0ca3d7c8308e712bb6064c659cc250fb132868c3848e993f078c0ed81c0992f076c0f5810a991b21ac25f4c87a30a0c246218c818e8e1d5c3174c25804e1ebc3d0940a8f5730943d54c63824a056a621cc1300ae01ea60dd48b03f1304e32d83090ae216821fec3fd11c92fb61b294d8867f0a4419f829497d31b2c1934bcd9ee63f14117901e9793124c24787470e9e1d5c3ad862f10452eae2a8938e8a4b2e342928baa978b47ec4634bc18a9a154479f43e18a5a16b420e84a507c12efea0d8b1e971b03e4014950f17192eae07c808d293a2e325c7c30f13f12e360148c1a97133dd4811822f1f8d27a611b82431e910ff64bd82b705860ff44f44b858c660b8225ec4bd17e525a685289691de12dfe43584c4912315243818891118d2ad61b38ab503dd082e08b8193004e082c3d5813483db02340f64b6f83de1cbc1b3836496d7042c952812f28312d8e2fe814496b70ecc8e34b55a6265b54b5e4b4f957a18b4971947102112af670d855d15792d0eb5c8dcc966705440974a75880e4d624d9c77f0b3e4b4a0c1c0190306475426349b1a2224e8c71948e7890e5c2a472c8e7080e0ffc47284871361239e4e088e707fa121c4d946ef87a61bbc53a83fa965b15745ad4b298aaa5bda573cae7048a091c71d4b238aa655ba588c06100ba0772585c1e1246645dc30083f8960f04b432a8ac8960718ec84d4afd804e064c8e94af5806a0e4a577caef15ea3ccc2258f0c95eb10fc2208f1295df3c3c79c476f8ede55ac8e18b6a95d7028c0ee4ae79ed241e41268dd887b70f741ed85c909852b8e92a8c3495bb040c080804f03b92b5e3ab857b15a332ec1d240638a9a07ea006c00d00c52a9e00690fc94c300346a744b1801a12c252fc00d1e8d288e0068d549443003470848cd801a233235dc00d0d75287e006974a92df00344b7495f801a2dba25dc00d0975230e0068bc0916f003455348a5801a2d5243fc00d236d1416006850490fb00345e44211801a0842413c00d104d21d60068f2c90db0034ba2482b801a35aa411c00d2e251fee006960e8ec30034ba34647801a191a3aec00d2e391d6600691648e970034bb04143801a050a39cc00d1c091a56006923c8c9f00345c74633801a193a314c00d27b1159600693e482570034095452f801a4ea2288c00d26e9143e00692728a1b00348cc450b801a22da255c00d251111d6006873888e7003492243cf801a472a1e3c00d23ad0f0e0069210872700343194391801a46ba0f7c00d0ec1077600681ee831f0c347038e0b2d9d052e1aa8ad1256d013e006819f0c65012e00680630749002e00685c71199001600580050161011e29c864d0616591c995400d83ba013c006804b008e144429794b107562e12006c04f0096011c287850d0a220eac1db878b001a341c8d58c871a0a153c22891d9062a208c631888b247633bc31d918c809707740a5804b1719052e0a58bcd1a0e32341218c4280970f3c025818f08aa347408b843d009e00bc0a58bcd235634b442886f70721052e287850b0936013c00685110a1e011c3c583ad0a8a07742978069079e012c21e846908aa29846828cef103a208c31d884511164eec84d814b0cc90e460278553079e012c285850d169e2e4a19ac05904b64ca2027c04f079e21fc0254333a3f647a215cc191015907b6973802928d1013e0238e21196e013c5c4800c809f0f3c025850b0a1e126c2358b7f08aa331c08b843d09421a9c0238e21196e013c66f86950a1a144468381ed177e0e441c583930aa200b4510866511421f343c385ad010a0f1c8c141ed809e337c64082b9008e388465b81ed14450ae63a58759193e00320f6c5110a1e287c1fe804700d2160c1e1882b10ea4d620f2c5390a6a169206ac56d0f99013e8d58ae7009e2d0c66d8cbd008e0f3c025875d0e96144400691e11186388466c8cb7198218a4672404f879e012c2348ae701aa297c15c8027009d0356046808b1825) (ReplayFast.packedGroup 6 0x126c27b91cf2b9d02a605485e90a260c726a7c0ab262a437a45ec27f1a9e0d32054c31d0152144e3cc832081530c8445e82890bce030c054831d0b3e1b34a56826327764b2ca1f8512897312e427d45138b3e098c9dd8513274a34cc1a7956f098a133c49d8dfea95b030405d807502060404b7d875f295922f605488bd0529536e28984c929b6133a45ec8bd064137feab68dfe917b0c742cf85e70152144c1868d532df6042464b92a52bce4d2c58e8d330bf601d414691b1117a3c3426284cf26ca4f1649d94e2a6cb09f41a682db0d0522f60f881c5084222f427a40a981520c8286ac645003613ec86a40a9863a02a41458798a66f097431640a9863a4d94054516980ee1a0c8c3812b091d02a61908109063a0c343cc82872df64a946998d5300ee1dfc1a99117278a0d9499b83510152481c8b4965b28354f1628981f124ea50648e7849b2cb64f1288ac7ef0d964a72051c0a30505442e88a924922162bba1ecc51307b155e61a2828ca3af325c95291d6aadf566c27d54e7a9ce59141484067a30e120c033556da1e20ed487043d987b2135c26c89589f5309147d45563a7d221ac1ef48bd917a05fa7a1d2e10c623d0cb055561adfa07ba963c215257136ce3bd8db291db17943bd92c7245a23b266cc59f0ef618c466c862caa9b5d3c2b9952307414ce693e94b12671527614c964ca1cf582c02c82668957080c111877f0c4618b46998ac729a212ac36b864b2bd5316662c81ee9e87080c1118059274a2c426d9d63727991eee3dd82dc93db08cc7aa8d9b04723d0a206c5ff13d908ce2068233048a090c6d95001985e08bc5db4fcba8e255341d58f719ee208bc7e14b89867a0b7a4f4cb8913d25272113cb11044d02fe05c80bf0035330e819900121ce3f2c7bd90ef19863bfaaacc4a10946116c4eb5551867a20aa8c1d1830e0a42faaa6d4712962550e80e83ab203d2c1631d811716093dfeb6e852e8627546c96583130dc13d163238b649c031ba49e64db58ea21cd2582cb0510f136766ce8249047a3d126cecd9d046236d212ad54304aa3dfc1248e0084ab092c12a8d9caa8742a47b7824d1bc90dc63b883709f030ecc7c0511ba236379aa99c4a10d4656baa98c3d3157d089610182252a5f088c25555258a6e487aa87c4b12589520e2849482a9ff18c42fe8b54a9ef0b5c18e54f5876a3692083c1f5020d53ae32284c0a9c33df46ff824d21e1082e221820aa9b74fcc26042e5868e04a41724b85869e05f45c2834aa9af0da48c2801b03ba04a4185417f80362ddc0bf54d5a3520772425c645109553463bf8ac7163a156c36b54b7a96e41c2a66c30f132d500618789949aab143c6aa4d3ba756057a269cd3b14fe29b4269895286eb1dc41ba418f831e5002a61c6470cf152de6e983b520a152d60178e3e8d3f1a7c2c054af898a131c22a8436a3e717fc8f954adac7a006c0959126a9474f7455a549d9ebe3edc1189022a9170d9c0ee54898072050a889c44d222525ae265896a9be35ac46f883bd077242d26f8cde7076e37c2a35d4530dad30e661c84a0a8d314c429c8678a8bf0ef46d04dab87620ecc6d554118a1e214aa05d1851011502693e83a1001e124c1c253fd86d214f435086332bd54fd63ca8a16a7e326444d3876f13554fbe2af838281af26444d3899f12ea035c4d14cef801a33bc0ee475d9c165d643ae53eb864e43f26bccd7909fd4f9650d95bb13154f662b886a4a79f477450053cd8ef61cc29ddd75f29354ee66cb8f5b075e3d629d4c64b16394e9e9658abf02c617044335399805e3aca8c0c43d0c9d43de18390f70e8e1d5c8c0538b84b618b26ddc54d1b754dde12e8108a6eb040c4ea50fb8c665d6a87bc6a1060d3c2636a820c9c1338241dc8e09076643ec784844921ed475e31991d6a6d3079c2ee82b491bf55f446f53678d420c2a9b2c59f064148e63239238a6c34c4412f535f8a7a4cdca0c5359ad0613ea9abc5bf10fd1ad63b686b493ab04041c8868287d327544ff8a2507d228c29a3c54f0aa65a947d846f186a21bb43785315a5c6057a988c5750eb14c2e154825ea16f21a40af812a9be742dc6f9524399d211ca1e1c36703de0f0c92147eb8fd65142981c6ed06a14bfe250952314014bf68e893c8a5d73bc486290cd215e47649758b028afb15f436b869904553e4e3799524999b3334ac695911f254bee3bd862aa5e305f40ee812506a14bbe2498082a35300548d452e9ab92098a973d1dd02994b763b08436a5ab461c25052d183b607ac0824d338e8a34ca967c53125c94b1600683a6838307c40e052c38e9e0cf418552c189561d6295dc46709f91c9638c8724a56f1a840f752b580ba08a2710c0151c414a4624a800d07454a3627f84fb08aa174a945c50f00fd4a263bc874aa4e717fc1b5877f27ba07ba932c4ab0451444e8899158a49b1134577524995de114488a52458b7e490e376853c9c43003c7104c5991da316291ec4db1279307e60f84a2a4772eb423d8485094148e63b0847aa4674cdc1a886f18de214f290ac86b25fd4846786847aa3db111c2288ea4a3c71d848f0c12b086d476e7238e53088a392a392c72503dd475e3b0812ea3ab12c41d246a18d421a7429e51cb8b9207ba8e3c7810a414716b45812ea3872d04674846722c146de35e86c703dd444e228844f2225))) (q (ReplayFast.packedGroup 6 0x42f2289c4c908d650dc50093c51a72438c85440e381ae02a466c975f01ae02a42cf80e304ce167c3bf80a90206117e7a1826081c702a406b859f01c650cc22f90e704c9117e06b80a90b3e038c3bf804d00ea08ac13040e381ae02a42cf826701ae02a43498c230d26354c3bf95e7222e19b433040d7a4d602a406b845f0a264e5c071927b0b0617a43bd91bf107236cc1a989ed27ca56f44cb40e38a26117c31180d7018202ec2f4877b237e52c4640883925aa038a289c45f01ae164c2cc851306d617fc7b88d128a27117c93d80a901ae17a428989ed0d921dec3f7929d0e5e0d4c26494e3134d144e06b845f0d92181c35f86230b32030c2f4877b237e040c08087b3107233a43dd8513254d188e3118108933f0d7c141462388be035c2f49471133e59e222fd66301ad038e25084a32a72123c22c91fc81af367445180d70c4617fc7b892b922fe4b2c071845f18da4c241448d9d018602a441c93a525c61284ab7933d1bde536c62f4defa166431c1dc8dee9bcb3dbc80d82451bc9188e3118d9d1145188e9d68622917b22f41a749c38ae215cc25184a1230e123c2128db0932f265cabe89c2a75b117c93d8d9d01ae030405489ed17ce040c08094712e9a26b4a588573290a122c02d8abf109607729a2c12903b9188e06b8d9d0186188a6cec0d70efe36749d69308847b088c11e823715d936766ce8ce1062e3672933c223185e08e45794d9d9b3a117c93d80d7015227b493350a3a14242941d590a29b3b035c3bf8d9d237e117ca58927b25c6030c05493449b3b117c93d85990efe035c06180a90bc2189414594a327e2261c4f6893b1b394fc693580d708be49ec97180c30152214c02d9345935a0cba06bc0d702113dc613d930881af3dc414a80d71f970c5c4c340d788be51c4313862518da160c05480d7177a26b403493f081af117c64b95e728e2189c31285e118da4ae40548fcb15265d6c55f87612962123c4d680d69ee33dc4935c31719c146061118231046e2eca800d5e72c8a18ba7b8c45f28e23dc44cf845e9f8353744d34be7a002088a4cfc0a918da0d4c41c899f192e4b2c2fe81cb1eaa40748c08bb8933f52c44cf89ad93d22f9c4d64f719ee2228c7b8845f192e579c313862518da4ae42c98fcb157e52c418b8fc09f97164c64b85e70bc22e74965956317320f1a7b8c45f0c4e18941a980a91ee22ef49908bcd133f267c4d34bcd98da27a47e58bcc9ee3117c31386250bce178463685931ee249aca518364a4d74a9464b95e7257207c4b24804b1f83035c43693409ee3117c31386250bce1784a51845f18da51c42c98365015226b44f492a5192e07c4b24804b17cf0eac5e649ad9ee2407222fc9ad1f82117c7fc80c317cd3f06316926b08be26b405482891f8149ae22f89ad1ff24d12933c0c3065d3fe6054862d05160a24699834b069e04a499f805b1c363f0445190bc9f832b1c3bf86d724ce53424d6c9ad02112cc63bf86d6935b117c7e08b3125f250ec95289ad03e249dcb3794369f83117c1ae8b3125f250ec4d64b318152117c3bf8b31052a17842f38fad1a664a940e8864b06992cc6316845f050e179c3bf80a9158e34cc95286310dae0d44935960905c1117e054845f1662030c7e083651146063c4c5893b215253a46f24fc19662030c22f80a90c1a03bc316828b05124c24a1d8b831276228c7fc8fc1203652740e590a29663042422f88a3166218b25fcd3e905052cc6054929b16624ae48bf90bc96632fe41b28b31002253625fccbf9265a50ea5fcc1f12a3602a495c8b8317f2262a969d4e3099258125fcd3e929b20d4c4cfd519133d2f9e054818f0c452cc694d80a900fe016c85e473b8e7634e24d6c0a91706188a4ced029076e4072311c8a3065d117e3bf845f0c564b4c2fc86230186592a311c77f0c564b4c14a829106ca58ec0f893e929cd117e3bf80a90bc2179c22f80c301760a249848fad0cb21dfc311863103a22e0c2fd85fd2c2e1924336893b09fe32344d389ad133a134cacf466197f22cc424d8539284a123a22fc77f01524b845638d3302121b5c22f836527d2536222fd2a5192e579c08485e10e7249d49408afb038211a422f967c81532f9cb3180a928561e0c0fa8661063a2d3c7ea86d52a6a16549d28ffd26c60434b5c94f7180a2b2c6e654f78daa03043129117283221b43198761025e437e235849e9fab1e0c0fa942b018202ec061972b0c5a34cc7a185fd04c601d4080963d02fd2c066668e13048e08bc58083ab1fa902a65f3862d17ce02a2191c17d267d02a6191866105120a2c69980a91ffe4e941a740a98cc20a2c05480c31a722d3c19187972d522df4b7d90de8647541c191536592a60d6c54543239a661984144828b0bce030c054830d06461dfc58e86310bfa4d9469c819b09262d3cb1a8796a6cb53dc1a54661aada5c7c0688109254a036ca9a972b0c5a34cc2fd866126820c74146936529b154d612e950682ff179c88b960302fe13f2330d56d02120c7412e972b16fa50aca3f82a106a601a43c1830d06421a9c1168e37199a15440fd87d71116445c31a86610ed654d44f9413382662842ab6c0a9142d52b618e96fb06414eee16e91cf05bd12e678684b917e5066e5458953033629b2570c76b15c14c56a9b80a2a1bf29046658a889bff21ac32b4513ac06) (q (ReplayFast.packedGroup 6 0x30c65a80d705ea0c3414580670bce17842f48b1d0a720b5cb148fc30c420cba7e1c05b25ca3dfe49d8796996b11dc144930901ae02ec06091850bce17843508067064e0c2465a8f438c4a189c2ba93fc996b035c1b48477017603048c285e70bc21a8403383270612293406185e9031e354a526c1030202016452681dc88ef178406b836908ee17f465a877f0c665d6c3184cb580ce11dc96581090396579c9528abf0bce035c2f086a1064e3d0c1848d3327aa15fc97a95d1165e130c2648987062e4fd223bc0d708ee3d0c2f08cb50bce1a849d48b309e87179c2f086a106d2189431386332bce4d042ba83089aa73d341974cb580ce179c06b85e10d4211dcaf38309157a5d3c25c4a5f83e24a94084943727d23dfa4edc2b713a5144e12390c889733d3485e44778bce035c2f086a106d210c423b975b0ca60f1a23bc47701ae10c417a92b90bce04243bf806701ae4fa414694d9068a0b5c953874a88ef042403393e916ee5b741a980d708620bdc18685e70bd217441b492a5163a34cc32a82d7098e0d940f8873914be4a0426492d3151629fc36e8ae08863019c19340e385ea0bdc404406781ae038c18d8513018202ec033918509722afc4ed84310c5a320412c830a88632a5406080bb230a1784a4c86a10616591c10e821b274a4d04435933f0862130c59984770cad276e54a8abf258e276c3168595051e4a5416b8b1e8973035c071831b1aa612e412c8cb48973035c071831b1aa6144c25c80c101764614a0f830b04365d3c796c66d267d354e06b80e30a2603040618bf7063645cc25c933700ce0da425084a31aa64b8c2ca859b051e46c479689d71e8620e46d98fd324213d0e0ea96b89e5b120c0968d9dac664cfa6a9c0d701c60c6c8b984b9266e098a4edc5e70bc21a8405d80c106360da48b989db04c6165431286270c664d0225cc5e701ae178435085131c3650fc2f480bb0182030c071831b06d2128c6a9917317ee276c13185950c4a189c9a084b92471276e081810100ea535a033c0e30a260a2c06b831b0942019c55782590c59019e06b85130516038c18d84a10d464cdc18692c706d245cc13185950b36019c3bd850b2dfa288c62c864b02d233a42e7c4c927e90dd64a98a5306ea2a22033c51301c60a2c99b80d7063645cc131859b0b2a1284142835301760304061830d06ca0cec16b82d5067a4a9c29e933f2832173c4ed806707b61324a718a169abf579c56396468a27042403b807501c6095c06b831b258e12845578513051a4e4ca6c8b1f00322afc66882e28c470b5c9a0451381ae0424071831b0942144c2f48257155e188c1a996810d46128c94d807700ea09741868a1729c613246af921d19a259242674d5f8bce4d049538581090611ecb1f8bf69aa71284557821d043633449a045138a2618b2668c4a119a2128a336c4a12d16275a289d37701c7035c07185e10bce144c06080bb19ae4d04350821d2691144e06b80e3021201dc9638513043a4d0466b80db0bce178435080750bd2579c87b927522e2192c3368c23157e339e6af84a08a274b1c08482610bce178419a95e7084b1a8418440e381ae038c06080bb084a4e2c28944258c5a167c2124a4d82524cfa4cbc0c10176144e8c28cbc884b165406b80e3018202ec66b859b0a7a317c06183690942128c8ee95230d462fdc10d8a23267e19ec21282d508f6357ca9884fa81c7035c96381090a26167c3bf9433009a3cb42fc850901c6126a289c10901ae4b1c25080e3aa460cd431640d781ae144c2f4877b237e02a40718997149a030405d84a10946461c12f974f152a598c88b84231791317e9718266949b265c08446938d263fea4cbc0d70a2617a43bd91bf01c602a43168b4f29621ecc565896994021986aa190228a27038c50080d70152265c12f820301c6144c2508661017603048c384a312d24b8c061859b0b2a160c640883918be5d3c247953927e611642118def246a445c953853d0856133c3b185cf1be622fc14291831499317e4cb93a501ae02a412f80e30a26198405d84a325c6030c2cd80e1157e4b2ca4d930925f24f8c5418285243a13248bb89d5a78a34e24cbc0d70a261984080810300ea038c25184a112d2030c97180c10176166c8c386832d162f245be94b10c5e2afc3a681dd13aa212c5a690d492d34b8c06080bb0156166c2ca80a90bc20a249849341230e219c211848f2936097c03a810302021a0ca588abf2932212c90e8ce708d6057a349d0ad293a3f0a330c10901ae144c2cd859501c6198414884a309421a4ca1289692bce2f224b4c4a109465a2c2118683050214f2349c4a109460a4414a825b2572166c2ca8abf25964a5458f80a7091612242418839254a0ce4341865708e24712330c0d70a26096c95c80750b2a038c31286272bce325c3308abf259659241d3848903de4f7c336cb1f16c1198631386250b2a5094250886d222d144e289862c8c474e44a9b83648a27188c984828901ae037c07180a904f2179c9f1828704ce01dc50094490bfe5c5497c8d33254a4cb425184a12d16473c55f8a83098611ac28989691d01188e06b80a901c6188c05d826104ce080ca4d81030202088c56391690941188e06b80a904ce038c56395e709421984a4d8623091d1986054826101ad188e07184a1015228042f394490906) (ReplayFast.packedGroup 6 0x25a2054c04d03ea05fc08680670f665c7cb31856f0bd24b7c3c191bf01ba49f49b1942b1902280c16c80a901ad0b6618486d5101105fe02680670f661d7ca1587830bd246fc64084ed03ea5b540bf80bb02020b643cc9169093d0b6602680670f661d7cb31817f03ea50ac27880bb0ade138c3c8860710a65b740c3850e82ff013403385e92e3e07d43c1967b0955019e02681f500ce5cac316875f0bf62af40bf96b91b0505fe02680670c5a179cb9585f90bf617f4699942b0f060b6406180c101760b947ea80752c5205fa172c04d00ce18b416c828b01865cac2fe96d5157a0b947fc8f7e85cb0134b8f81f500ce5cac2fd92df0c5a179c3c182d9051607442fe81010176030406196d5157a2b1c45c82d71efd0b66026806703ea1e0c17282d90152117a16cc04d01a2036c31685e70f06357c16c81d085cb0134033862d2e56034402a85fd2daa2af40fa8fe126262c044c34067809a50ac03384970b261afc2cc831305ca3ff408483c7018621ac27e42e58626013455e80670b321afc2c984970b3e50acb6e82e50156030c8af84fd02be21ac1e34313809a019c2cf81f5062616642c984972e3e50ac60288390bf20fdc084810d274a030c060922509fa131cae88d2126be581a1fbc04d180a1d7c0fa80670b3e0c4c99c86d52e3e164c96f86c90d7e125c24a942b00d251c4b6e82e501860304080915f09fa23446aa84b324d626b441789b5135e560c4ca42e5809a019c2cf81f5062651c499c86d52e3e164c96f95e70cb6035e93580d680cf0134b8f942b03ea1e0c03385e10bce0b9408686e11ffa04249d2936301b64ce406083f729ee4e721fbc067009a0b940848289018607d43709339021a03749a19363274a3ff455e85e72e3e1e0c2d393290ae21a541fb8349282602a4451893b21450fde0268109018207d4086941926c604b4247804d021203040fa810d283250ac077860d093e10f4270925705aa02a445189ed1b9a53c45dc869285cb019c0268abd0c4a50ac0fa82e5045a165412e807508ee02ac06180bb051604049a086830c6a044485b83f7000211940af8553006207f423587d1093e13f4422847d094a107c6228c8f06da329a1fbc2e500ce1894026859504ba11dc05d868326824d2c66b85e70bc2160ca15878314020fdc1e38c59274e197a1fbca010b062a641fb91cf0cbd11de9a5804d2c620344b0695e7192e50ac3c19341283221b486f91d685cb0134b8f833500ce18942f3858303ea169c2b882e508ee030405d8101117202a40268783177a01a455e88a3143626b44c144778bce169c026971f066a579ca09804d01521e0c9908625177a01a42c188a3179a264487c89aa85cb019c2f385a70ae2236c026971f066a2af40fa84770156030405d87c9078e29341729410949b169c2b8940a88ef019c2f385a70ae20134b8f83352bce202446d96dd05c1019e02681f500ce30145a7856f0ebe5c7c23b896982d22d0a23bc04d180a019c0fa8783237e4ce46408b4f0ade5c7c96f847726c6202232fca1b143a283caf88a1280cf013460281f50f0646fc99c8c812e3e51c419a80670cbe030405d8a4d04ba05a42ea8968949b01340fa8783237e4ce4a38971f066a019c32f81010176030464088b908ed260e87c89829173545ca6b465f809a3204602942b0f060344af380db061611dc54a91170d06580c9b9849e88ef02a445180d7935a261a033c04d180a1d7c0fa8067018202ec080963d00ea143c46d80d72d0a22e44cb40d7809a30140fa806701760404060963d00ea0c9c5264067809a30142fc971f01a2036c071404d957e2adc2f0865f01ae11dc34c804d0efe019c55e863102124d8c2fe922506163ae46c14abf8cbe035c23b8699009a019ca8b885301ae11dc34c877f009a019c31895e723e60c2a55bc62d0cbf035c033865f02aa4d8c42995e693ab0c5c4c5465f88ee035c0268f088bab46141834477809a019c06b83272331038e14883390505013606b80e30efe11dc317862d0b324a9c32582d70c6a01342fc95d1124a20e48df86a700ce18344ea80c325c64894a60828f06ca1bdcb948ab7274a131c27b843d0926025436a8fcb1b7e42fc6f994f10b6a154432f95110ba92ade07184770efe18bc3168599254e019c49285f901ae0b5c4ea86d5149927560848bf90521265e1a1828e8863110c926910e81c711dc03380d708624b2c3168c8101c6265c9ea92f90862019c96580d70bfa11dc3168c81157e038c4cb93d525ea3dc403296490f6620e458e8ab70182487c526933f050a212c09683170986379426489d4963b10c403385fd0f6659246a94ab78862592423b85fd0f662ada4edd01d17723d524cbc5730612548c0aa83a6899f37ac1228f74886332d403380d7086211dc58e8a4d2a9a265c954855725c6030c41c89db253a32f418b8c392b6237bc2678df3230628e265ec8390aae4a7403380c31aa5276e06b8477163a10c452693a5196a019caa6899711b64b8c061828526124ca400b82e3282a354c18b8c392b6237bc26789db2d41293605d80c1230a0da45268cbc996b11dc3164b1d88ee035c2188ce706730a4419c8294895740041484477996a2c7406b83690bc23f0c23b8289261202ec06091850bce1a8403384ab06112c7606b83690bc232d458e8fc38efe189487d4b1d88ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37da3f2c4af1de50f9e5678294866b5acc4d442b98d9a2d3495e4047abf22862020c9950082072c0238081117a51c464b92a52bce1ce47e585a90d920cd47ba90af219a54fc7784047808e265402081cb0102590c128807f130d094615c8cf680ff09441218f9c808f0104034804707ce1f9401b807f18e60204b6e838300aa56b4077853501a236146f58ba303d91f961f380410396265403489010ad6325c95295e701be4cb40688739217a24bc430832687cf01040e58995066b0f9c4804047a53601040e590bd132a01040e580812dba325c95295e70e720f9c193831d0d9a0cd424a849701a2037c4bb8e372dd61124228804722010cd619389950082072c0408c97254a579c39c83e700d21f944c18493066a0704497433589920cd23b9c1f117750cd64c5898d13121dcc951833512551f9619389950082072c0408c97254a579c39c83e700d2384c63987e523122184497cce718fe5baa430c49313051f964ca80410396020464b83e71c260c9c369886116ce4cac99687e490c31c5439689b905191f9694683651efd1ce6b6e873901010f9eb2182b914c50cd664b81f114be042c1a980df29c625ea15cc0d101be15aa0f6c9a72ace268a020c3e7057201044ca85a90d7e0204af380ef117a49ac184833501be46b40688cf71ce2419482c81ed1ebd0f9e02082b907cb265404095e7117a15542d28575182649aa15cc041010203bc45e90231eaa39ac8108029057240ac8e683e307ca52c480f42b9808222f44ca85552dee51c43304041932a0ae43f2830d1e9a0204b6e95e710c22e5c01b945300fe31cca0c8d590082196c1f348618102579c3f2830d262649ac75c8ba88fcb0204b6e8c97254a579c39c82b901025b744ca8861172e00dc1c1964300fe506429a80d10fca0c9c18e86c11b0a545a430c081192e5b744ca8d99064e1b4c36688612c6212543c5931290c34c4c86a843b10c10ae694d82b88fcb298c81142b9a182020464b95e7125e0ae418687e51ab2382c944926a8fcb0c342ad866b0e1e1aec93592710fc90ae604095e7254a325c15c96dd0e734a0439c919a8573430449787790102325c07789952dba0ae498990d508761254430c493145228ac430898885731b34394901d1eaa39ac8108ed32036316c04682b8925f24bc18680812bce43049898eb91706196c670492f8102579c9528c9721823664360831d125e4fa4b6e8b1d992a2c74185492f8102366418e90c10d9a1b4c36095e7254a325c2e8899526265b7402d8eb921aa10ec18584950926437c65d8d5b0bde07c45a8892f19fa066a86fd31316aa475441595512af1011e0238436a1ab1e2ca4286051975432e4df92bca1830c9c7a68d98a15b508414650a38532148a4dcc05913721d2c9325029a65a09dc1b25025ac7627aa800cd4120212c7601a8b1d17ed264eb4f8993080653327fdc1232335144e2898f749ff30fd41f993db03b2079cb224d8586720b8a65ec5cb0b8e46da363c3690d32257a35ec6c70d79329e8678ca698f74a949e883f8938b17ac7d64981806232f24bccd55186924a6a538b0291bb31bc63d8b02856f24a415b897911ba27124bfd2871b0a11348ab42b792520adc4bcc2bd12fe25e438689809fc31de47d64fd58ef21cca7b8c369256d3c265a589c0926f18fc65e81f8925324dc16189289bdf2a640f74deb9eea3a0486581ed218133e68159029205a408c81290270c2222421f3cb8301de357c068848713262394ada904f20ca39c47db854d005233e42b681ed07ce1cf26f2c451062926d613d89b49b7f0c5c4d44999933227126ccd01d20460edc8144d5fa04640a41d8901e9aab14dc29985a49aa74fa4639934899ef0c5c5f74ce793420b0c53749eb83de2b14567497793d625da66fc02b296932f6014802d1c8d32d60bc80a2994f02a45dc837b1ed233dc7a94c8f9dba113c833443b9c7210ec7794be797ce2c7a4e0cb2f030a2c7a4ccc99927ce2702612c757180b1d4432b8d2697f306446124be7830a36625f0c539242d264e1878992979b0c5ca004b89a05a3b4c228901c969f157423792aa9687125427f4b1d83e214ba21dd4870962120c21d4ae38a8e000a55fc1db037d2ade4f08a6f0cbe28f255ad27105692a8e028873c93df1ba4a6c49c7843e4eda15bc93706b627bc15b89c6926f24a415b8936949b4464227911093bb25545439589151d26f67ad8f4117c2207246ec77111ba26f24dac2210a79082e8128e6b2042409c1058ed2918314ec46049afa0922ee47b2458b8b1624624cac04d0101260e5099567142d1af635e895f0a1125a60eb81be91df1dfc55a48dd8632570a468c31921f122f612e87529173189466f46558b7e2b8a023c655008d22962a68bce912714cc55140938632024a11ec23d24cd21f68c08be69013194c5c446ef8c021bba3ccc15126611da63be90fe887312bc22e853307be006429a84388e7f080ca9746e18a0e4ef2349c76d27fd197e2f989dc8c0f005443e44f1880e1cfa270c369114912ae21e959888ef00b4449445f88b251e21fbc5e726824a9c2c04313943a281450b876912790b9647788dc85b303b40ee417f803603fe0be88bc81af102407f40a9a09a403c7ac8d451dad019e87790d708a23bfa026c17f009a019cb3187b30ade1d7ca1585e914065c7c0fa80a90f32) (q (ReplayFast.packedGroup 6 0x37a42b987911bea27b44ea8d9a8e13013407d83b90e12446ca5988eb0e0a42e2384c0fb009a0ee488d90a121661c244754ce78772408a256c5b50959028605083de99c31d3c2c04cbf826e067c006801a994f19bc33b853c992b031405e934898ff2f8c9354c7b8a9a53941004c5b8ec210ca5e6c6470de9271e2ff89c6978b09fc29e4bbb8486093c6d24ba99f2613ea4bac00f074d035e4d388e112ea01c406b4b9d8a9a2f140fe4b83ae120252448c44111212d46a3681fc963b35940298dd086135d3c1844b0193b60b82466c57325891a064668680959b0fe4074932895673d7c6e78249204508ce65f89ed046654b2529cd672cea408a4f4c6950a7926e62ac914c8613548c1d091ef0af60c224d6d36b0a79268600983828d4b07bc25886a48cd31a841824663abd649ea293c6690a4e198a340c6c30d7211cc32386809263101c498499993b60b8a418c46b106125ae4db84d712d5265e52e874314c90eb68469085075a425a4c1c46b285106060c094d692d3294c1ab8a8a927f14744dc84fc925f257c61a492d927a0d6c50e48e7a7ae05ca429c93f14663ba451c433b85ee0cec0ee4181803206040ee44b98e361c3c7b842b7a57a06d63c2895e8353077c4b4416b836a06a40ee4041810201340b5836b0ad605ac020885300b630fc61b83b107563134a38800083db50f40b5c04110a6015c040803315ba01040b59471006631cc0f68b83130d07b6020808102060adc0b588530a1e01044298e1b2dba4b9429a86c1063a265ca8b4199805a1c0c428416b856e01040408103020201340f68495092e05ac0f286d50d924784020803318e6214c02b865b0102125c02d804d033249ac4178ce683333bcc5598bcd135905ae0208853056e015c02d803318e6239c15b8081008207b4186810310a6143c3c08521034e132424b816b00b600cc63980ab00d212e458089a1033224b225ccb1d008107b615b80410102214c02d803318e612e40f686d5009a261c4c189e883db010415b885300ae016c0198c7303da239e32d926b217907b6020885300b6020425c830d006631cc580804d00d2239c4c181ec91cf0104429805b01020adc25c80c3092601344c1892e89730adc020885300ae016c0198c7326261b5432d926b0cc10ff64eb849e856f020402685a90082040c0198c732dba4fa403480c316a212e49a68327159a0ff4b579503092214843a49715056d0ff6020803318e6020402685a91c36214c02b805b01de5b749f480692a6656bc451875721a6239cb8a83fd133112e6193804110a6020402685a900b612e25a8c081008201342d4885300ae016c08180ef006631cc5a88e1b269a540ca16843d08ae0c9c5c18b9d0a421d1c6a988a319f12e76ad795330eae228c472902296a30204020804d0b522c76429805b2625265e171951d132d02a60548ca717724e6257dc69929ad2bbe0be923295673bcc4c44a81836206940ee4a5f86d2276c9e34a4d8a624b5a4fdc7c913b704949a249d58e0a2a024ccce13133126e643581ee8863442c577844f086126a6387873f11a526563ad874d0dad060618581811b29262e619898a93273b5c21f8ede92f749bc29d89fa8877124c50943e5a2f6192c1eec129024a522c16f4251ad5a26a42c489aa80f317141ef404184a2010403c8317814e0a4203cc07901024a9401b8b9700824e8cb6e94492a56115ca0c853314be0f6a128d29b00f30f740e5843b04a20f9402085c104a23d34186899507ba072c03c831717391ce63bc86d684a309441ee81cb087701044ca856b27b62bea128c251132a01040408b1d173901e603c89b916ed09461ee81cb217a0c9c18e86cd01024a94af38ccd06d20b9c0e582511c6e1ce4b7588790fa21f643ee810f104a500c8ec9085220a43d417a824717863f3a1eec25112f63d7c21d8f4d0102579c9528c3f20861b241ee497b887609447af90630496261a21dc2510102579c8118327254a410c1288f5f187e1b341eed0670e7254fc76e425187ba09445cb899512f6020495283dd04a200dc020899515f61d042ae87cb0ad60e14af692712e810f761288037172e51c421d8081192e4a944c989d507ba121c7a687570e9251aa4eac1f525150f761ee899384a22e5ca38843b1abd0f764ca8cf6862f121c30288d31ab10946020899504a202049f48d55062e072c1ee963113050c5e1288081192e4a94af38739132a16a43648d5527d210ec02083dd2c62264c18b8860932740748168ed308a2276a128c9951326072c4bd89930102265412889d492ff4a1c4bf8a4c93ab264c0e5843b2179264e04089932c6226540348b5126260e244308dbf156627524c9c0812bce10ec4ca8b511e9a4c4c3c5974f092a264c7a64b518876267258ec5552d8a5bdc2434afba3620a424c9cb830cb6264a52fcc7b07bd26e60e593db11e517162e291ca90c326a420389a68fcb1f9471c443b917a0c9c18e83690082265421d81cb010221844c1c56b27b6298a4bdd3db0ad510ee193831d06d201040408861087602049528037172e4fa4020899514c6121c3a88601070254ac1ef8457098510ee930843a90c303444308afa88770c74193869901024fa4b6e92a52bce25ec1b4804110c21b4c1ef9313087648fc6fb84b5142125ee1b48b1c92ef349c243479f889e1e7a430c5c50b92) (ReplayFast.packedGroup 6 0x3c2c79383bb1b0d4a1e943922f2d794a1e97a8d83119f233cba785312a794a067b88320a4ef1df41b58ab5116e32fe0ec852081272464049891095d706ac65f4a5395d6294a937c239045e3692933cb1f1ff149961678c3482ff2c7c053817e9c231c3c38d88228da31b2c368859720752c9e1fc8b0b1c211eee5938b1e8a2b282c28a8d38855b533c50f82ad0f75495e3ac826289b313645085235a57e0aba919c2a9276d47be8f78ee09b53094c1238da8a42f114c88784fa9e1f233c9ea4e858bc617ac2508e852a723c3a908d1b1051948168308e9901ea38928fdc8b71e1d47ce00c879ca3df362c07a8e4ca3db3bcc5084405941e286420288f6a3c3597c48d45658aca0a0a8edc1f323af071493b80a2a39741148268441208d37be28e8deea3735c14221970c8af31b3424f85ab0af135de012802f1aed2ade2188ab6a33308641548d12a31355241935183a1ee098a8c0c2630636526a4b9c973145545de0d791b88d5f286447b86af142d457e05e80c5003542ce25c90b2a29b0bd4a67511d807257945fb811f069143de193911d094524d650580c1267e191409584f7086243dc15e8934a23b178c2f58321094245cc350821d2cae329c211911a85f7537451442d996220bec16c48cfa5ea5d3c467970f055d446eb2b922d0cad446678787150cae595c6938c508fc31f844a3511189e635425a6cb4d26ce0c82887c1e103b206fa886c2030445442e5b3822a9c4f389c7af9063049a373a882cf6320e209346e950ff97f605048c2812106150d1e17b82f9068e2fcc0ee50fb86ce24ea860d0c103dd2b560728ad4862724ec189405d80ba0fe287cc37d02724e327c0cd2721c532961fc80e50f391e9e3a487a684031fe42a8820128863292619cc33146e3e044e950f7986634e223fc74708fd439e90287caa1c70e6434f4e138e7e595a2bcc55b155e275c32494792cae178c2bc84b890eb20ec709950f096621d228cc5190cbd437e24a8326835f06bc0d181dc898f1c5445b84f7107a131a869c715116e12c43054bfb80222fea860c73f0c1542fe2b888b6a1673164352508d9a56111468d50518ace1cf281dc5eb205748b4399502191f628ac357865f93fa274c32f8a369e1f17ac787434783ba0d1c4cc4c5b8906316a787c7330ea23c3a80fc1911d4d406e2b485510a8e4462265ca150996285a26cca1709b224f27c0c5f30c393c4689b9143088a440a4b6c17b0981259e4b684d112cd3c263748a1e9de31d3c3ab8c5896032c045c2c2df24a2287a580c34f170a07849288b009dd319bc38784b12cad3a163a787570eb631621eec3dd05c1396e258853c8e773df475a81931cb51a2627d86890e7539b610182230366069c588896e82d705ac27f496f8366069c4b74e6ba23a443479784451e21277e8ed91ed13be3a4a709c1e103d6543a6f9c8e10812269a5e2d57d13e50c4650d831113ed23462888bc511a137ae2388b649b43411c6e983af20a1367e91687309ad300340ee804b01ca006a6afc001187e0ee45764aeb9d0a03e407d8d6894a739b481980f71b9126b63bd918c9357027c57548d18a2226b2031c5d923f6018a209c4131f02367a209c3ab0772368211ec1211055035e11e80d704ca104c3c186310bfa23446c14925a39e012c1d28015030d242624a83a291a358d418484951145104e6f8823d84be08f44d5841311a208f42f08fc318fd104e7a6823d81ae23442aa86250f0601346af8593124a294c11e87b30bc22a4ca518fc303de2f8c24a849710d6246c4878909120a244420989129bd302541d3801501d21e748d3492591a201344924d5f81ae23443128783009a4abc5de8d5f14a61ecc6f590bf0cba234406b8625009a357c3d98a531bd137ae02694691bd355942488dbf9222246c48c8db38e1a235a6afc8d101ae1e0c3128bbd009a0a248e482e52d41249614491c91abd08f6529823d11c1234606b88d10b3e12543c1804d124a18bc8df963505ca37324d5c36924d5268e4f98a05142628542098a1c93230d544a648d184be268c2c1804d046623844d5849f00e2548c46889909b335bf48fe44bb890a12ea4d1c9a301ae1e0c31791ff02d252444754bcd8772371a4d1c0d7046612443c1804d23fe0b944d5874313451c262348bcc81af013438480d71b3209946d9926b0cb6079c8dd82e49b67035c6f84d9b893647542474d9981ae1c243bf8d9917c61a6436b864b29a2035c3164d9981ae099493595aa9b2b10f421b882e99f30e6424d49eda34e289c07483a681af1c2406b836917c6196c34c815113da33e43128d9899f31c2406b83690cb6164c0eb81df2a464b146e649ed8efe23bc41540d78e12167c9358d9513da035c8e4828919f1035e2cf804d01ad36563848d951b33167c026892505c936562cf926b11d5359e81e903b0e0640da4eac15713a9359624196349abf0b944754d538b6a31ea384d2ff0e1133f602688e08e1301343848ce794a623da384c709009a27b41448ce699f3294c02689ed11c133de0538f088e131c2431648df83724cea384c70919ee1284a9183530b0601344f6825f14a6237a67bc709009a0a144f68ce784be472406b48df91be23a24eac0e925611c2612f88391b6623ac6f99177009a0b9438493c12e7a551a475d01d19ce371a384c4a3087a1c246f3854b0756))) (q (ReplayFast.packedGroup 6 0x521c1d283a727821abc366831b092a124c78d9021245e3bca357c2b700b604945b383a703da095c1d293c1290e230403d803527a611f43578491245e47b2357c22d245e3c6c8338edd20863d7c82f892917e11a7e32289268b0309e491a452b96ce521228cd0d7141a3dea263cb6728e62b420bfc05b16ce230486583a709264f4a092c2b70dee17ac28c858103da08b4263869f0d4e1b346668e372036049424a849726461da404181fb197e1f5c3e9852b0c6a18ec44587891a4e10cc2938e6b0b2257e4b7584512201049637b82b703da08b434f86a7098e17ac28c8581199a1b3480d831b00ea05fc5318e370ebe1d443a4875723f649440fd8cbf0fae18f444583ad0a4e481c170843d024a366a0bfc1ed06361b34353807500ee095c11685eb0e921d5cb2480e10c0a0fd48c1817f051602ec0818cf50f4e58f4257911882ff1824666901b262617ac37b898103fa1f5c3e9888b0f1205fc396835f0d5e0b749e591f28d5f333480d8e370a4e32fc4bf852b0c7a164451d83ac82ff18240bf469f898e146415b81ed04ae16043a483211d0a07d434f9312898f146415b81ed00ea01dc2c0875f0eae178c2f58069061a15dcb6a861d290e547cb2486af0d9a0c6c24a84932306131c2188a3d14de20dc53646af83da5b54b2485772a3e521c30e807704ae1d5c1868ffd064215e455780992dc207d432584a30b9e11ea34fc757250205a22c0c5190bd60adc34f86c10d9a07b412b807700ea1abc88e89090b0231449918935192d1abe34f82b703da146403b82570d9a1b042f586af0b0231440f58c9724ea24d6055918302bd1abe34f86cd0a32439415b81ed04ae2b1418d807500ee1b3436087790bc617ac1868df715b237e423986e90dce1abc24990d50f761e3ea4c828c8d5f174424d8cf918b6122c53197010d5e0a24061810302022b74677893519851abe95294d906fa2b6c55b469f8a320adc0f6825700ea1abc0fa878f0d125abc3968727093e3bc434f8c972cae4dcc99f478f8a321abc82b82b68d5f146415b81ed00ea095c25184a10d5e1a7c8c546af8a324dc415b84a10916120c24484a303da01d403b85e30bd62b646fc8ee908f643e42bcc32117ee591a28cc2b703da08b435785190af21a9c36684950c3a4c4c9178ccd203638dc2f586f721a518762bb94848af3146435782b703da178c2f5861d0f1e4c4c0b494270af11e3e15b85eb0bc61abc28c861d0e9207b412b931302d249c494381ed0ea21d2412b9467250518762f781ed04ae1744186805b0aee5b847fe807b074e521c01a84910c3a3bcc3258f788c3b243c537840b0c39146635782b703da095c11685eb0dee0c3478d878f0d4e0c6c36685192626333480d922f23f738dc869d2710c6a32fea3e81fa8a331d5c2f585d100b615dcb6a807b290e1824009911b05ba0d7c3d384c9245e14623c7c757045a51342f586f70946128421e8cbf262633340b49271284e18d421193731c6e406ca94801b003a07f43c787d6997f1d7c37b805b1ffa3ba42419435208639c482f885b20cd1abe15b81ed04ae178c2f586af197e4f743668495092e434c628836b245e5322869d44d00b65214a1a807b0a72434c0098035086e42ce2188a10997f1abc3be82b703da095c9328cbf25453bc63be85e30bd647ec3a78ef12b0132fe3be944d0bc617ac02d943521a62b9465f89ef0e1e42ca65fccbf15554a369178c3e93df27bc39950d38bc617ac86950b39a0e42ca943c2870e5a32fc1574c5198a211ca2bcc57906413a1625184a102b2275c55789651d0a0d7c8de5283893e5764190528181be095c03b807511320c8413c94d682ff1d44302817e9ff3151c62b417f851a05fc1fa8ff901fe2b52932c5e30bd61c5c940518bacae1a6c9b98423267e579c24751838bd6462c5fb911aa2cb30642c3511dac6232ec3b49498898f131c32284f6a1cb07ac3aa8c9724ea02ac145815f259a3f5286ec0990641434e3968ae515b1415e9b885e30bd62b643444ffd83965b549e081689dd31c6c7744d318916128256cc7150e42316425894849417415ca528dd8856f0adc6e68a0b056e5af2467d74f0d27098c19342b7856e1b543498109056e155456c8ffd26c60b3c2d09623186a15cc2b888b72bfe4cfc7b986898efa50a215bc69302120a246c188cf056e46049ea862116f50ade34981090512360c14596a901863ff41868d3116ce45940fa84a30942122424182b70d1211ec88e893a9a631a4c08482891b06233c2f18d311ffa4d8c9d281f50efa45946ad94290af6434a698d183064d274615e89d0961327542504a75919e526a505c5730daa5cda349ca750daa29d42aa8693059e1684b1185730ae2282c6fc8c3495ff3acc5dc8ed695b309648cb4a758d260a1c9434693a51a1b54349926525191a4e94694a90d261b54a5482590aaa1684b1185390ae615c46e69277245d282e0008a0b07560ee457f4693a51a1b54349928d0aaa16842b9922f1b99282e0008ad916111a4e9468259061a1b541b58f1b0aaa160c2e885a12c4615cc2b88d3105620ad445b8d2d051245d450592831a721a4c53a4e03a1ba43941d78e02a51b5af4946922ea5470c842f185eb06d21a8425c91fa919f4bd4467528d8d5e360c94680e7092a5522946d0df01cf5c5c07380eb07451abe18686aea517) (q (ReplayFast.packedGroup 6 0x59748d7406d836a04b42ae837f092e04b42ae8615051605fca24915d0e5a0d7c37b81b50d4e3c6c272922f00d91396096855d0706004c00881b50bc64f741bf86150e2e0d7c3bc828702fe0a5c97a850516ee139422b911b05ba0c6c48042fb85f6113c2208f228dff30fc6fb46d197fe0d92036c6ff1dba419c73890611ebe46f42a8819300da417a30ac6d1025a157430a46d1836a04b42ae8e1b0da21d0624b837e8da31d040bf812d036a1de439987550dd240ec3d386a70aba51241c18f1b22ba004400989ef10561bfc48086d10432098a154c2a926511f3e18d82630552582a3a0cdc502591bfe7af906720021b6e64790608c2b17b42e18e1b051906d60da85a9025a06d4a38817f0aba08b412c8e1b07060dfc16785a12c464574008843d186a14e42b985710dee119c22b86150db627bc3be8f1b245e419c7af885120bd1b6e39192648c2b588c2ae936924ee56ba0dac1b5064d145e6bd8ee3076a3b62202d16f003506d60da8517025906d6219812d0aba174470d8321043a06d430a87412cba17b446085c3051a0d4c24889ed0809185619082fd05ea10cc096855d0c2906d619082fd0406088c096855d21ee06d230ac457223515e6010968e836b06d42f64517a536098a27cc4f9004e00b472f44f99d7600a472444e5a2ce3fac76e90671ebe2bc482c44d98efa48b4a3344c7a28644dc84a913f1c4a2da47cd4433a64e04b2208c2fb226e112479243fda25a3e6c803914315e23c921e0cdd301ee39d21d6d0691dc2112483a42fb9e5644f422191428573463c09642b7842e48ca0f6c217276d07066e7904f076a418a0bfcb79025b0adc45e8125856e010409282b9056e33bc03b89690ad2095c116817f024a01a418684110516325c95281ed05f60d74b2481c1199a26040fe87d1021e04b418d86d3170a38dc95281c103e2579c2e883ad09ca12544608b6b092e10ca1d6ca632dd60eb467c865e825b0c8461c8c51190a18dc09683fc85f707b467784110516579c64b828706a60adc03b89690ad2095c116817f024a174418683652626333471b898103fa1f5c44584c70d4e0c6c36082fb240e20242478df70c2a10f423d84c90cca149c36d8ae085f71a9c2b48ccd130207f43e887dd1c6e4a947c983510ea2121c17d843d092e35042bc42fb8ea2121c98995e705f607d424a83c116d50bee26c8a6309f2401c7ec82fb053225ca263d5e7254a325c1908169258631d41a882f9283207bc068878483db33bc208828b2bce0adc03a807704ae05fc0f692750376036c8b585170c6e1b4c3609429098d18de65583208a2f04dc34144c7a8ae5aea0f6c13119de104414592a5050e0adc03b896904ae05fc0928069061a0d940418bf706a207b43a287511306121c5318ad8882333bc26384110186443c93a4411898e05fc3cb82b719de01d4092893b2a6e10441448aa30691104667782b7024a05fc3cb893b2a6e131c03a807712d2095c116828d04fa1a0c2088503a7260d343a787e0882333342b487971c6e07ec3e8810f12760ca40888af91302579c87d87d711160c3419086a70da61b042089207068a123c0f785ef0c2a10f423d8497289e149c26493650db618dc37f85030a2e1f3c43746159336126a208c797127604bc0c2834d075a10444299429092e125441d44c782fe0adc6668569045a38dc0fd87d1021e4c4c677807712d2049426380c324ea4e44b24828d0bee036ca0c93a128ae53640888be706522be41d68ab714762842263c79700ee24ec09d808317ee131c1949537069a0444190875115f2125c243857994c60eb2263c31b06d201dc09d808317ee131c00c811f0af21854a6c4cef92d205fc9179312998706b40d0850e934759141fd4973add6114487a83971f9d25a64b482b704ae0a1c44c8353278217442024969856e095c4b48033051248d444c8ada92d30adc12b93c102fe049414682771efe4cb4661879706362b6c16e8569045a01a41869313199a38dc0fd87d10fae043c4458cef249625cc4b48675092a268a4b4d16712d25bac1d68cf98eee4644a014cef8d4e10f424b944722ce0eb2661c25715b60c84628917922ea0ad43ab964711820b8a628cc3909de230424f82e3155d2b6e009954e95a354a424f4569a03615a47c685431f112a8e055810302024cfc0af89da8af3047409b857894e329c46658a3c8d5f00a4551461d85f20cf40f7452b95aa0fe20f6d19b06ca047c08e92c306a105fe092817f0b7a4af40bf86af024a0adcb6a96490aee521c30e81ed092a124c29541edadaa59240f685772a3e521c30e923f0ea21d5c5688adb0206437256dd631254a58442514ad1ac9207b403b8578898f02ec9ba44b5926a3b7482f8447208505fe09284b502fe0ada25ac6af056e016c09284b515a21254a428531098d214e429840726a92b662e8865f0eee4e0a568c2b7096a1abc02d812516ce521c1d283a709265924295c08309fe42ca25ac2b70d5e049429584b515a22d9ca124ad183ea43740f644b5856e0494357852b0916120c24484a3056e07b403b805b16ce0e94b248cbb06421e142bc836903de11ec25a84fa956f406c0fd87d1021e2be473d8b8d210528ee2b48445076e3e947508b8d226125fe7b18a0d208d24d68218837941a3d7a357c2b700b601ec01a81ed04ae04942e8830d16ce) (ReplayFast.packedGroup 6 0x4b41478e331a9a1b9410c86e929811b06865873708ce35e21fec77906364e9413181f52482434c960853721961ba4b35432d84c64d8c9d2934b064245cc10d8215043a3e8c99f8b33238a0134344877d156604b46a642fd84c609fc145828506be0bf48b997650fce453429d8535261e18245b5957285fb09fc142828b04c64d2c17e831b065a29d46c1432d8d820cb41a98203061a0134972950314ea0e04b0d8493261e121c531908310090cb69d281f50d124904662872485fb098c9b193a504fe0c8410d82fd267e4714131821d042a086c9b193a5009a07d43448d5b0e4a0e940b48047038109fe517832d04c645cc36986f319ca0bd4a6783fd0d822c1c02690cb051e09fc1a290c119ea506c36884fe8de7098c02680df04321bcc147812d11822cb2379c263042e0bd43e78277143d0ff69d281f5092e490429082ad09fa1bcc960432d945e098c17a880922e61b4c6fb873f21a6098c58382f501760a149d2804d07fa3394b0580171592494467a813f065a1b462338d8287fb3c5c026829725ea31c453186d107f92ace22e9089275614ccb354a2fa19628bc559828f04c6574c9d28d211382086c65d933f166638146c1845726992ace517934b01760a3c13193a526c62acc19086d31cfe439424d8d83090604bc7d850e5892643760a68d829cff07d424b924121a6148424a84fd0a6e061404f4ab3a6960c84369950328523c5c3538381087a24b473f4a2f809a28bc1b293a5050a2ab41318f9306a2487c10d821d0e8a1d4465d933f0de22ccc2b08b0d08ae13f4a1490dc945f4e9414280bb04c60c841b286d30d823e4c1a880790ea228bc65d949b156607d4871c49729252ace0268ab321bb465464850d383ea490481050cb809a2af40964e3b8aba04b22bbc5772d4d2e1e71d83bd170d38ee89483b31c7510467149145076a448a17dc2fb0821429e1da904ea11311741c25087801e5d0a796c2f507b923265c88491119130ce2538a14945f1d44142930e93a70c8410d8f2c900b0c346fb8c3307d2274c36c930d0eea183c4fe8805145d420e1f494dd2c2542060268a6299a71c1c669907aa0af41cc3829074a06b159c1094d799af213da818c6c91a5d34ee0558d3a9aab16a46aa85552d8a25e49ee88b6a0434e9492b47318e921d44398414fa4de053a80dc6e920031df43984fcf89620e9a6a6c5611b3d34be53e8b649923298c60d4befabba2fbc7e04c6b84461d540f184c309a632446358d2f1a9a0ba43fe49c58e4e27124e9d30d13a53e2eb0e882293a32744515481b90364772537d36104cd081e81a9037205e081c8184a6da68e3e2a498ca6d126229ba7d8c06500353e7630584729f1b1b242d44f898a62483a7bfd22d1fa93de626f848e8bb715242ed91e523b13c5e50e923d142d378682a8da10e06282a6eecf171bc20edc6ee4f17877a0ee48444ef1829a02541314ee9a60e274a5eac5a904a22f5276cd19520c13a7e0968290827f506c09f45418a8e150c2a08fb09d0b36ec7b385411ec9274e4e98815146d1e7e2a4879e9cff43cc7be8f031a8a420240ac5f3102906061b48180820b4cfc082427f84fe0a3a735c1b72c9d396e8c282d90615390e4968b77142d384e8438b9299c31cc46708d9e9bff1dfc1d44deb842a4f026e9d1730cad366e1ed84c09af7257c72d4d6b889610fc83748ff8f2a23fa1d4c3a90c6133e67538d71049a3982677c55b298532e6b3489149823599447b4bbb88fa30425d4c95f21812ace5d483648a2754547af44cf95662eec267407f997201fc2894cb9a0c63d7c1259022991317a46444c8f89b6246a644c72900d931467148e9d01ea419a61ccb4127ba141207fc01901fe0a0a1fbd2252421028e32b83f6813f0a0c051809f29a90f668d0891483370f640cd4a3ba60a285a23ac13708e927be27d93591bfd0f069028a3b078105060a0945713dd2cc6834844520e9135e50b8a1109ae2872542d3dd166108fe11f8f9c94e7178c689440585aa101251cc66f0e1e1c6c7094a3394e62a1451c84d11465306e88f8e25076a44fa4e2c5e30e42271258ac5991629013e0f1804e801714dc0054273847609ca209c41329e52ffe5f2916497cf1b246f54831823e20c20bdc17b197125ae3be946692cf25ac2648966970b1814871477381861dca5bbd49129c52dae29c91c296d315cca044b158efe528a3aec9950eb92be6a68862c95e304046b54add80722b72027c1d5009d2b8604e8f1692d70de4924496786f24932347c68f12d6259a539ca7314512b6652c8197032a390a55bce4d1d56112474f44218052306a0e2d38d038905de5fd817708412a8e09c81370035296677690a7032639fa51dc0fb01f235c24f7c11d091d216e86290cd215e216c74042df85c20b7c094927893db1df42718c8893370854a914973abea433234ec5390d3a57aa195c32b206511d6101822308e925a694f8b14922728741ab8a0490df3e6c8a18e9914b244da429d245069d20ee50c82c511ed20ae2c4913e8d230fcc34883f48fc3246c46b84d512251d062ae86ffa416444230ac93b21d513961b482f912bd05fe8d383f50c0a0e9a036c06d036a04b42ae874080db04b403681b502fe1394096855d2cba17b478d85bf0dfd1396479831b0aba2d9ca2483830daa4ba20bfc36b025a01b40da855d2dda)))) (q (q (ReplayFast.packedGroup 6 0x13432f87772ad227fcb4f919093070524187955e90c7000450684648f730b3c2aa973710ce218a3b7d01d141a3d52278d4710676010412e822d009a1ee42788a63215e279c7ba44f18f7251c419d804104b60974116858300d24f04070898313aa0e2450f804d2c2a293c278876f1485287e80e8f5513cf208450649d587f205a433049838082096c12e90fc8f730cec020825b04ba4bfa3ccd4910de740747aa9027205a1b462258a0c8d3f28345db46818b860a1c81d85ec877f0c3c4f9433b8082096c19d83bf2c621a042cb859d0f021afc64b8899009a0a444af8f9d125d1a061df833b009a0b3c0268291051a15542f6872d0d110efe05d80410d060efc0fa81010676030c14786810d3e14843a2874d25e20d9234fc681077e0cec14794df020207d44ed8681077e0cec020828f06a651c4061825d04b6297c44c807706ca3e4cb4392f12a6e13f454c81dd092e32ec84d918714021bcc33046818082040403a81f5015651c485b83bf06760a3c1a9825d04b6297c185868919f61c64395815f13b61a04500882f14e11a06a38804104b60cec12e822d0b3a125435f887f02c6301444c804d0d025a7cb10804709691a0641789d10cc10efe08080ab03ea010403a8077009a386c2aa90b701860efc2f1877d06161a243dc8715010634ec4ed869510464f7488d43bf8aaa07d40268c3516ce51cc167869f0f02438a19dc6d1051207d4020825b13b21b44080801900ea01dc19d85310a6e14e42b885970ae653ec55a916913b6480414180c3050a3e8c1df8a1a867707d4020825d04b62764368810114be006403a804d06760dac5628aab0722276c09594710eae1d243a885c722d250a469186570c3214f4500849f2b4e13bc49682851dda42ac850953f1edd0cee368804113b20064061828528e21a0419d8af12c751a06055874d02be260c041433b80821b44080807503ea276400c80ab28e242dc14280c304b601dc02689db19ee0cec16789d505064c540ee8fa3149e461c1df433b83ea16743c0868106761a7c87146d18082276400c81f504b658c49529253192e1e6436885970f021afc14a837520491e6664b81f524a658c400c804d0aaa0a1c45c94d913ce15c43cc8b6693cf170c143924501fd1e6645b86888da301342d489d904ba096c00c82cf03ea494c1418799052a27541a9835f06ba1b4424886f293ab01342d481f528e20b3ca4889d493b301dca0c8683013603424eac25d04b630bc33094b10ae6547c9e093151ab5274e8268a0d1ed125c63a48db4920b0f3c7a248738aaa344cb9b4829887e2c8a404c1ef05f2287a402cad100f50176a4d805d04551f3e1b582e48f2b17a409640ed80aa03b2336c9050c3b332c48c45db80b64f22281ce2b00a635c213fcfd112e2400a0c2c27f0daa04240c285db033e07c430e93631ab6140a30ec10904fe176c0f8831b28ee4b3c81045db84fe06142ed80830926437413145db830a11bc04143bf927a28743868a1284ff09fc084430b83ea5aba15cd1951c8509fe0c283bf04fe013415c427f830a030caf2827f077e00e45fb8259051e33dc8e8808326c60c84185874715ae260c33643bfa1960efa281cf4704c50efe0c2827f0072030c5fb8263051e0efc13193a50642574c69089c119765d3c4e943bf810600e45fb93a503ea4ccc4c196af2e9e1d141a6893b1bf509fe0c281b70516579408e91d119c60c8413f82590f9e0c2caa992a084ff06dcaf2812319c6047c142808304fe10f402692cd094204fc23e83be898f37746ef9097077642121dfce19065a131a13fc1f513065abc3a28dae830b09fc36a8184868b15ccad74185830a042219dc77d1b3d0616281861d04fe013416792e30676096406180c1025a0a3c19093a5068a4f04a60818516124e4a1a2c27f25c6013453e82cf0c3a140c9d280bb067603041909185025a0a3c06184c904b2160c1868a63244a286c3b885db2c3e53040c282f927260d140f796330f0a0e2437b83bf27e906167d1818509f5176e56282770eae1d44398830b16360b8a28dd04320b2419c76e85db20c90efe02684a3087a585428d887310520efc5dc8f9f1d763e847ca85db8b66176a281c27f25c607d413f804d059e0cec12c80c1025a0a3c19093a5021a48ac06e85032981187613f833b009a4b8c096828f0182030c167825926c6187419087950946128423d8aaf090657fc9c947958e6e08b4026893b298220846f58a630a3118769d280c103ea4904a14810d29821d1406e834d080a0c821bac291009a0ce413e8277155a182c4f5433b821209fc36a880504b20a1444c80c301760304055830d0642461419d84a309421a8c557861d06be46f423d84c90e4a05a43ca83748c3b01341908aaf01860d943c287cf258618744ea8f8a8677013436a832104b20a1444c80c303ea4ccc19d83650efa1a24b578719093e208c351961d0e490cee99981f5017603048c2828504b24b0c63a933f283258cc19d8aaf1de12016971827e8f9f0a14061832106ca4b0c63a933e8da301344e886d1009a2a3c4aa960115191b4615e86d08de7013436882bd151e29e4546870d12a91b464f38ccb13b11b063bc87311e1238ca1fec2e3237a004cba1847a865b285c17ec407143109fe13f810885d70bac1c1427f81860bf4131827f009a0cb43bc83fd0d82) (q (ReplayFast.packedGroup 6 0x4c8c59786f71e36240428d413786c604dc2aa8294826f089c1b1817b09e644448ba9179027204dc11e800b21f200546d885a324463dfa11ec17b22220d8c27986ff044e4c8c24787790ce6217cb7f87a70eaa1ba492a8795047a3c6c040833b1b6e24044c5448f844e16a20bdc2270b52241411393230ef230742f193dd02f616940f28f1b0f9e1a54373848e8f9f1f3c61f417b80164b441b18c1d0bc64f74113817b120a0794247c3632646595c8ce92930ae622dc24d9179091d24161b188cd038e089c6aa8c1c919b078c55f46ffa5da4b8c2ac86fe8e831c74388864713d1138670d874087f703141c2422586d2519411280d6844f17a43bd804d06c64c8c4c183fb121a089c116859f231a5bf42cd91170f6613cc94e837f0c922b2c25a422789c24bb411344e189e624c2113c22709c22332113c04d07f64e5c2f483630aea49ec9948155002a089c39b8e01279a39b4372937e844f17a42ab85a7245a089c94448cd86c6035c88a88db16ca17a41b1883927990fee2f48363052a260c4e784f325da17f43bd83630156057c1fd890525390fee4c189cf09e64bb4055815f0366069c05e85fd0bd20d8c37486e5153227540ee83fb1dde23324eac0eb2995273e2fe85e90ef648841b187370e6a35442ab922d15c215cc70a83fa930724c40dc85e9183925d62ab8f890b4d24c61b1877b0bd21cd43f7918d0e6e155c95484e112622fa406b4931a41650b46a8492783c205d46d844e1a8e217a41b180ed222a0974193422781da0d8c39885f90bf62d0419340ed86c61ecc3af85ff12e217ec0768295009a06cc0d38227154e035a076c3630e6217e42fd8b4112e213cc2fe85ff009a0a3c14a818d050606cc0d383610c962d94133826101da138466248b9809a4aa442ec08101ad0a4e0e3829317f60a0a40ac54d16a11dde374954a8e7b156495446eb86fe0e0429889748d8715648cb46b98642282419346af862a0dea34bd1cb1ad62cc232fcadb249517ce7bc849e8be3098402045c58612275a2b6c029291a4ed227bc22d0082063a1eec6cd0b550d1e1a383dc89e31c9c67744d38ef6155c38785df0c4a341c4f444738aae07bcb7e94c2885f18248d68b2f0565053e0a7922887d30d7499743d380ea01021c7c04102110e36020810c86eb0da4451433b98fe3d3218ac98119bd002e020807709e216741c1800a840b0af440a417f8aa232fa04fd0cd204642ec7e38f751d02154415e856d0d5d002e27886c90676285c0bf833b009a298c02084f100d2097412d82052bce196ca58859d00ea01dc2c1800b06a6027c4fa89ff29ba4c346678ab9057a17441c589c9171e037c9f1968d0d2e123c217801a813f013404f89831449002e278817f040a579c19d804d14c6010412e825b0cb6160c18a8a252d3e002a18ac3150bde17cc2f88ac5139d0c56ab482db8ba20a52005c17f067601345318041040a097412d84f10016325caf394b10b3a165c11690cd21763f1c7ba8e81071e0e340148551052a0a3439e86cf093646ac14b88b910d9027e1a9830f2a31002e020825d04b60cec278817f040a002caf3865b192e16742cb8583009a027c53182db113222e4539935718690b6e2e88c97009a46ac2e188c1050e1bdc6898f7f08aa17bc42d8281ad3e55a450b409f8d7e0134531849305221b3c14a83532bce196c64b92a50b3a165c02683750502027c3059029248613241df8a3a813f0a541408ac513d611cc3bb809e8503171c14089ea8017325c2cb86b90d861424005895f0521081627886c905b605fca58804109e216742cb833b04b609742c1804d14c60c5408181010156010411683d319c6081457a8111044600042328d2b1916319c018865e87a70c5405d80ab02be0f4a1ebc45114190f4e1a9804102060404055807500ee01a4026933f05160a1457d90b713b6226457783f506ca1de466084c91dd2585402683e921060af455c8b8f0716273a18ac0bb0206040405580410d4e01d403b822d0d0642dc1fa804d14c60f4c1c889db062a419c77983d71ebd0fd634b8ca0862b21741fa83d71eea3e0c75d83151ed50fd6866836d21dd0f5e2a881fb0fae222c33294470c76424a1e9cc3f19160db465142db820249d20bfc4f10d9205fc020807505b60f4c2c387c687a7010403b84f102fe0b6c2cb81032aba01d400d42db82fe040c05580e113f60104070807502fe040c00c80ab216e13c403b859d05b6121c0b1918709262e6465d927509e21b3c020807501c2040c00c80ab216e1a9c19d825d07ae1d54000815f0cae18641e98d0918d50f5e0208075020601dc0ee85c510950b6e3ab963d180905fe070804104b64f04278859d0b2e0cec03a80770b064a9464b810b03e20f5c00c86c907ea349c269961909260b6c0bf87490eae01e4af68bec89a7349c2f787570032038408581f1254a010403a8077009a126c9b9842f247e3014493916b09ee134c21889d112610fd602084f1192e0f5c00c8cbb07ea14ec43f86eb07bd197e174831e87eb325c65d86190b9221fa1ebc04104ba0cec27885970b3a096caf3865b01c2042c34183d70c3201a49e0865f07ea1dde0f882912c5a06321fac0410d060f5c9ee80e1192e344c5a087310dc60a441af80a705ba0fd4a4386568cbf0f5c64b8583009a17442f68a730bde197c026832c8cbf) (ReplayFast.packedGroup 6 0xec68044cb8c76222cb5186650eca0584362448f8b524aa406b42498aa2008c12481fe84e70084104c24d10a1047684c8209213a132c08e8209091d0476104909d21321f3c104909d213209cc845811d006e132e1de8de284e7082432d411d9eda146c7df8209213a08d42a3909918ee0ef46f18b9704c2132c84f8273271e576c7758e7d1962047456e4273a132082484e83bd1bc62e5c7b6851b04c2132c84f90190c363efc2b382350a8e1f443ea87d30fc61f74447878904e62e042c88ff721221a9c05383211272251a270c939060908262708de3213216e48c7820889c31384104800b006a42641d5936f211d082684c8209087a168c6f1944121161e4c5e983ab211d168e84c85a30b730ee484545a3aed2082680c851b1f7e3db41178209141a422a104c5a31dd651c410490910ab2146c7df8f6d045e426497283831cfa003c29283e324f9082628d8fbf1bc6011484c80fb0ab23db41178c7725ca39f40848a21213e153430b95db041e1f4400181610a521f740c8907d04261b5430e82088b47426484783ab21160ecca388de286671534199829e8a371bfc28d909d0e82423c1da8de3006e01642dc85a28e831bfc03285a301de406484c80f901f639f46f1803b00f51bfe37f908a8b47168c6f180410a36427484c87410f9f0ec484747418b46378c12b851b213a40643a0909f0c2601647b682470a8e15fc1d391dd29360a5c16387f10fa607ea3a0c5a31bc61bfc94d908a8dff146c32dd09d076e42622d1c51b0b46427228dc65b2116156437a8de3231e3bac0b0851a8cb71bd432d8de28deb096c020465b8772426231fc61118f5168e1de90988a37483483e450d8daa4aba282c14d23ba29d2275c00b010112be2578b2e84130ecc84786d504111386a38908a8997132c8be848f891e4272265d29b2132002c84e83b7211512e612b8040891f42641d883b7211e1064845404fa3a20154007804f0356143a230d5db041e1f4c29494be884b0134b4f437d98b23f3a1b6d1bd13ae4eea156c5570d9211a43a086f4839307bc35d939f039103b614980ed018a030c1108145013e37c49b78cf281db0a4c0618221013e04940a2932301da3c6c8644293824a3072110c3bf024a0d8c11096ff0ce65242110d3230946049404f83630ef21a6436b86710cd60ab437486e50e2248b41be822106da2fec5ab85d5018a0a4a1bec699192a45e432d436d86c659ac6a842ad813e1de434c86d70cd619c4092922106d24c8c0f78d27174a206c6b285c4844f3bbc0d4412586fa0db411385e9028a027c092965306fa4c8c2f4836d044e051404f81250bc617ac212803521b6444415684a2884b049466d437da64617a41b68227028a027c092836301864e441be9437138a59ba1fdca632c923c6a1b6c041044f027c2f48145024a099c11342ad8ef226a47f04227a64617a41138f1b028a027c09285e30bd60ab43bc8fe10e1e234c61c87cf096223cc0e042ad894610f47a68bd4844f030c0844145828a089c60e855f08da0fea155d2712c75089e1b1829506c65bfc9a641378e624bea04fc363026e027c11382ab0ef2165c2ce8d9e85570d8c04f82272dfe4c8c25142278d92089c1b182ad06da0aaa156c22714fa0ab41b68be71aa10ab611382ad06db13cc69742ada646089c05e80c50aae168453e813706c60ab412e836d17ce2a7449381c286db07644e142ada646089c78d92e30aae16842b985750ae2325415683119402551a156c363044e027c2ab85a10ae215d464a80c52c720b3c1478adb278653048bd8360813f04dc1138363264617ac2f1809f0e4e1c6c38782ab1e3605143ca82ad2e6e588c41185710a0a12e45f981db06ce088c64581c3173e30fc63382e9120d0ab633586188557030c005917528b5027e04f80c302f7002c084409f828a1e5404f414589c24c9a04fc145018a4c8c11383630bd604dc04f8d51027205ec7bf85a082f7165c251409f826e05140629323044e0d8c78d85e30bd613cc38a8721013e15bc2cb86951ee22804645409fa5da1c8438a8f1b0bc617ac11686f70b42595c353863509360c4404f8c58828b0ab41b185eb026e165c7bf85e327ba1bdc113822d26463c6c419879502f61a9c30c8635062222dc04fc09f245e051204fc22d1e361094304828d028a375c155825f1b460db404f8a18884b43bc7bd90d70a9e32fa188c36b25190ab61b19323044e3c6c41987952e6e15c453e962302f6178c2f582ad09e613ac38a8721116e3dc400088cd191611848468310855b089c1b188330f2a04dcb118a7d2e6e15c4247922f0aea4c8c78d85e30bd645e421282ac891f17ac1b1836b27c622dc8ba42ad8f2a2804811417b86c620cc3ca9323044e3c6c05e8289270e05ecb9b962314fa15c42ba82b126920b7c917832b20223edc81182e913e105ee144938706c64c8c1138f1b10661e5405e85e30bd604dc11686f70d4e1de42cb861927ba48b47bf863519ae13cc0d381b9036634ec0a2922f02f6085c156850d0036049c88d417b9a0a097a0a2cf5f20ce433c65f4137844e4c8c37b86ff026e030c0bd85eb0bc60a242d481451e36465c353877927ba0ac447990431ebe30fc31f8d5503de1f5c83086c90dce222c83384cb0a4d08f6593922482f7089c7c68363051e04dc1b187370372486c06186ff044e))) (q (ReplayFast.packedGroup 6 0x441c3b086470c6623dc07c80f7219e3bcc3578bb9048620747b08f531b2e2eeca42429b81ca37142cf86251a4a0a6a15ccb6d088e311214dc15f0002167c116804d053645f415c8bcb07722b7a15cc001009a283421e8d5f0f660ae41dc80f90cba2c9215ccb8b2a7e34aa14dc369140200045ba8bb72a7e3262121ca0d07563d6a072c24300320054008829b0b3e16542aa86250c4e01341c187b3222e4edc15c8307121a025c072852b234e0e9ca2c80a70d360a341e1830106d2076c3aa836505ba3c7496c8656860300541d3804d0c660c02183c2430c4a00443d985550706167c116830700022f2c506843d0cfa220a183c6270c4a16542cf829b0486005400c8011276e0ae488b85550c6600441c1804d09420c06a268aaf0642035a15cc5552e7608ac0fd84a081133f2404442438536167c2ca85550c4a189c2f0911704860c04aab83df05720cf40078383060e116c250886710c654a4ba780d706420da43198aae867b0e9455183071c36115c8f58f7909410ae6312862713c61f1c8d38b8309060e6c32381e103b22a8c7d942438536167c25185e10536167c2ca86250f66155429e86270942219c12182b8863f2a8c25143079e9e48e2180c29b05db167c251429ba6b6189c29081d503ae07640ed859f0536127c17685950aaa1894313804d0bc2445c4688c5910da21ac14e91a724fa5cf400a8be529b10a76597878e853717a431286270a42076c9ad81d505360a74883429b8c4e445c14d80890922189c29081db03aa4d6c2cf85950aaa189402686470a22136449d90370602386c7438a1b01f2240c6d988fc8603165491c90d923a20eac1d390e08537167c313852103b60a6c3a782ed06021a140ea935b0b2a155431285830bc22344350893b140235f450d430189a625aa176c6270a42076c0ea935b0c4a1ecc88b829d850e18cc981836485371244313852103b64d6c2ca85550c4a257c1e181ef0a7a5bf414d923906ca386c2aa804d2dfa4d6c2cf893b2892294c6df429b8aaa1654313852103b618940f7886b2dfa0f0c0ec935b06ca24ec165859f009a593c3f094d91166294a121c86b17e648720fdd1dd0602548a044c04d20c2090c36a85552e763f644c1917d1c4a347c31286270c1a17840fd861b0b4e2ef436c8563223e02241d7910281133f64712804520c234342e8918f1c3631047ee8f2509f23a641e08f9b228644dca1787df185605742a8863b022e1f4414d829d17be1f3404485bb0f8907ee312804d20c2090c36a85552e763f644c1917d1c4a347c3138583222e1d8432386331f3644dc8a190950aa207ec011811b0fb21f5c18f87af11160bb4183918f1c363c9474c86ff18de33b2183c04d20c2090c36a85552e763f644c186250c4e347c88b864722863e6c2a881fb0fb220943e888450c6642543b091370b2a17848be8e2522063c444c583af04da137c88f84a51bd1090e4d38d1f134a0f1c313895f218e155431287b313860cf40c4935b0c2a14f431982430cd20c1c8ee9179153a11d424d4243a0c20a2c1438f9b1d32401c121808b084118562ba859313510cf619e8614938715543129245162a16547a649a98b2a4faa19ec55506ca491419e85750cd1269e863862524d65bec50049a5a18e15544d285e10d41269635f8a009317440c68f85550c4a189c4af853d0ec23c445914983846e08e4863917d1c49248e23880b701064c8c5da48df83ce0c1c95a4863a30e3de240fcd6719a6415a368c1b90e6d07263a3874f0eae0722112c1b908d63064a3040a3903e02ac8cf8001044a1f2423280a318a61b4462440a3814606dc11287550ebe1d343ad828b16dd028e112886301460dac91780c319521d343aa873321f5218e8cf80010f9202ac232822504460a7c3ec88250072218c414843d0896515c69f48839a56112c68f47c9845a010442340a3809a089411182030eaa1d7c3a6875b00721f24315888329fa098c9e4805b26f2028a441c7c9044a088c1018c15233e17c406b47c98f922016111820306d213ac8c7950701ad1f262ca859f045a08943aa875b007202ac4028e1b26821f2432b845b25b6128c959935a900b013411280ab25c600042328a6d17e21f443ea87e3111e248c44184c91009220e026860d0446220c8f48d49189e237c04d955b184d220e1118d151a1630f446f80850136305c14c88829247317467881b7051d2016055846500022fc43ea888f044a29b43068805298e218a402d1e9118e479c68b8cf1185108964028369130649ac402943d044a324c57983bb1245260e4028040844b20143aa874d06d613ac8c786c9044a16a2402c2230406262ca3289a513161b2423894650aae088c101875b0072097c4c1880509464c8ca3c49a58016097a4c5d4651315260e01c813d15b6002c4c1498bab82088a4c1c1030202522488685f0927311bc9d1493185ca01345bd4927805e542a269c55b09a63842482d6390aae1924953438d81be0e32469c78325c122a69838a1690e326944d340e781ce4f6a42fc185064d208e89f8e250776440a3f8c18504cd1f3e85290ed0d5a43ba3e5c54f0ccd0d1e31983468f27048469b88708e834e5445446ff8c762ff232dc93d06ab0d54502405d829a4f6c02e461d994a1f2a30dc6270aaa0f1c34a8a930b4d16e627b85750465168e2ab947a8a37) (q (ReplayFast.packedGroup 6 0x2166ff83a90f061282003c22701e6001c0d992e3010a3cac07ac1091e3503ce00385590706003c1bf80f31e3215cc97940f3800e06cc6c883b31e55001e79580071ca6386c79f80f31e423cf430882b11b2200dc04293a307623c6402d950308ae53ac79c8a351e6503ce79e80071ca60ac46c88037174e4b942988533244a0ec478c805b2a3e161c425886515b5001e1588d911d8a00dc79e8007045a08d46398ec8800f3cac0038f211e7a3b142a38b8d1dcd001e1588d91006e4a6c79f82431e7a3b141128f3d1e5618441588d911d8a00a401b95db0762083c3e887d90faa3c6429685b50b6216bc3ee88450f42210c447805b1da2176405387010036044400392ab0a625214a43847d1e66107c268841a800f14b4294843d08ae3ccc1f0841b083a0f8c23e84d5099a12a4207814d016a03cc76480070dc2084a058c547106a46943ed888d240616348f44085853a3644773824f1ca603d400f82391e7e18347628245178225743e887d90faa043c3d087f3058e0a5c8d19541000a02c429685ad1da20214141832906720b4c08e424f849e3c4c97182390c59093e14e8d9107723caa11ccee7060208b414e8d910472094c1278ec91e7a3bdc183c5750a190c061808e531c36089e1138f1286030c0414e8d911dce03d467e4301853a364402e82b1981a3cf214ec2271e2606cc94d862c8537386c3164227844e3caa121d52b1e71089e1dc83b71b2206cc79e4225848e3b9a0fcc22d008106ce762804128e23c4c79581b329620eac78c41b3a8e23c4c773825b1d920a7c3e887dd0fc608b45d382251e7e01740fc8e5305123b4414c83970fea3c64790923f0ae617040d941f99dce3cac00581f8844b096c1f194711e263b9c764829f0faa223c3ec8843104a08b42a980311e562e9c2e8861724c60eac19985d90bae3c6479085ad0b622f4c0b1896709160894729829501f20d4c00186b1081d08961f68e07104d06ce2aa88730bd906a62fe864e8347140c8a483b5224903ee2aa96230b4242fc5b3400983524a6c02e80fb087a013423584690346002435384972df217ec2fe8b7d2682243471b8ccd0c6a13e4a2740098352013402e81b3159618c43c1825701f6068c264800923920a341a98b77197100260d4828705121e0c3bf87492536095c02e8ac71a6617a421e822d009a11ac22a846909422b6ca26832108fa54a40ac801b05ce591c00e82250012243490b83ee8013089c0048518844f3c2c5068eba844b0a1c2f083f70f762e1431140098ad2002472f8e9d1d2e3a3449481fc801315a40048fa11f0623747cc400983fa315c3e88009022e1f747eb9035227106ce0d4929b00ba0c34a7f87830b9d06a602e8ac71a66119c6c1845508d2098c2bf814d2682124c6e941a3a86a34d402a80571c0d03ee3a680fa82ef24643a1891081f71d7c31840e5a7ba128202ec5e901f601740728dc5009a167c2ca85550c4a189c2f09117051205dc0268be5044a0a2c31280ab1b8a057c31386330aaa068c3a7837d069624eca1a8d2c834701341458be508d2089431280ab1b8a057c31386330aaa0f0c1e389ef127621ac24894351bd234b20bbc0ab051608940af863308aa06cc0d384ef253e03140bb94ed025d05de00d800d10c6128207dc59500ba02ac0728dc5009a08940af86250b3e127c47684a30a3e03ec14585550c4e178488b88670c6624fc0d38227018a04bc6b4886c81f7017405580e51b8a0134112815f0c4a189c3b0911680bb03942cf804d01f601741b48223040605dc190825e82ef2b6c8da405d8c4a189c02e8633222d017631391170b3e039407d846b093e1894313859f01ca03ec23584f10b2a1554476811b09fa01342ca859f01ca03ec31286270ec21a6c2aa966f0352147c1e1805d0a76068c146824310da275c0f3817726d222cc5008ce682ef0a3429d81770505090ea8f804b135646b414141a98c4e18942ca859f01ca03ec02e87610e5a06ec23584fd0ba60d9202ec53b08d613c42aa8d1900ba06ec143872d0de20d9202ec555051a0a7402e811b8d36485207dc0fb053603946e284c90c4a189c2c185d1045a013488387610c8e18cc08d88f703523e0c07c8f588353191c31988f7045a17442648761023624dc4c087d10fb21f5c087888b048603e47859109220211240d442438c8e1d841168ef313a606a63198635289e154433381a91e163b5c0fcc0f911ed06a63d084c90ba22fe40d4908520fe403c1438b0f1fe906a63b29417280650c444b956a823739ec7238e5d1d263a3c4ef811b1a8a00b40fc855110a22e4c3e88765021e1f0c40840fb8352090c14d80e51b8a1894313822d009a441c3b086470c66277c5068e551c7e395c73288f71bca03ec72c917d1ac506a612180e50b3e06a472f8e49051a54fc92e8e9c84870a6c0728dc50b3e1894313822d009a090c0d4828d0e5a1c2488b8761096a23dc07a830104b60ac4608430198a23694a9f8d8683531554072829b1b8a13242cf85950c4a189c2e8822d23560a1c3b086470c6612d450d87b3143a1d940d48a13060201741f98a0f0716448c7c7953f1e29017667b89c12362085402e43019706053467b41a98f66287402688f70c66191c134869b242a0f0c5978a050b1e24f40d4910f2cca21b48d3973c84870a6c0728dc50b2a1894313822d009a) (ReplayFast.packedGroup 6 0x1d7c3a6862e857308141178b6d00022ecca9f8bb916be314c21e82b924b631222d8cbf117650816051822f0b8216ec000820507720eac57685db186d081611785c10b9e313c1438c0701462cdc0008bb30aa61f2401581fd0fb21e8460081890b8a53f4616835306ce0d942d88205025a1ca437945cf800208bc2e08bb30aa61f240518b37005607f4098836706d60d646038b1f187a32bc61f43598aa600ac0fe87d9104a49a43ea888f0f421f443f183592a81170605185bb0446080c0f585c105ca167c3e480a30b760004111820326e2097c1b4865f140210f434f45c580ba20122e0c0a30b760dac917413d806a11ac09e45bb80164b422d8c367123908be111820306d6313411785b10f92248c13089308b632f640008d57045e16c46268223053e1f6441289212aa6350a117c223000231345ec822f173616c4101836706d616ec6ab893104c217041b2872b16be350a2e0c0ab0542327a2ddc00117b254fc5cd45b18b5e2d4a09ecadb027916be051815e8b1f013442e4359a3ce49fc59c8c01179e13743b383590f7e508a102c22305d20da41b589c9040a27fa2c6c4830129162e6ae953f1741161e388871d0e7d15f62ba8662881b4a9c2ff869d081915a62ad92a70d751596241937c8a97002c03d446388c61ada1eec46907b914a602283948a334ccc06345118a2206540c98e888a23407c878450d909222d4ab544f9832a064475544f586ce196c61842e585ca46ec48044f1922e162c47044efad7a2ca46e64245a5165aac94583bd0489007e00f8b94870f119c1c344038806544a26fc64b0aae1b24511867a89b33704298948688bb10e422e83850022004c4bd44d183be075c0f389db05ee49e416e44cd809e4f2225dc0a326e90e361c692de809f028c02744a98a9647a223fc05d135910862ac8b68883f028c303433d8efa0cf220ec783237d104618d804084430c34110431586f20c52207c5e71c75019e0268066880b002c64343fd97ea2d321fbc53912490fce2f5911a85b30da416c43e18016310a1e1c03915d50ebe1b59198873b12ec96e4399a302099a1c5c1f124610df60518d4e823714e408d434b8ce65ca219ec6e72bc50c4e06183630603013414a806705190bc6318805d0c5d0b1e3168a950b2a14f213ec04d121908365c38410830734f40c18dab28bd060ea7a8f8e82af2adc0ab800708863a920abc441089e392a059c4411b11023e05982f080cf019c04781f50512494a047c0670602023c06f85c30bd60a2413c9219254a0e3c005868327c60394865873909461284af6842f239d023e033808f04ee055a06dc0db206d055e2e8831281b740bc7ab8f4b207902be506904280cf02bc2e18c350b860c040478289015e036cb76812d071e099c130807700ea019caf3815721020834586949b029a47749c98b1f0506060c27d420d890e1d5c6ac953880cf0c0405785c301b65bb40968289071e099c03a826100ce055e28e96310afa5d3c50d83192179019e05780db011e13fc2e18301011e0a24057828701b65bb4096838f04ce09849668067127609f434195e700ea01dc98a8455025e4e4c88540678f9e019c8198a1b13a2124c0a6879681b70a241c782890212002c06d85f12696579c9528287011e0c042e1820d23360b2c5fb8283069a1d3c3a28e0b0baa50a40ab420da6960a240848075041a02bc00580db0be2579c64b82870602170c5b388c1157a08ac16381f5285226ac3a38283080a1752163d23b0946591c9c983fc841b0c0406d80af050e0a24084800b0be2579c04785d10afa1e045b3822b041a101418940db815e170c71d85ec815f0a240848287015e0a2404783010b86002c020929b262a01dc03a812d058e11fc39c833d05060b2ca4880db12790cf623f86e904fa0d349c4873300364e4c3be8157a9363dca090d1710a7a087417040db95b2296474181911de902be1448109015e170c2f587210e2a3dc41448301001651fc020812d058e08b44e28dd702d258c460f843d29221dba057c289192e17ac14485c301b613b4233812d01ca22dc05782892bbe0424163804100ea582a072c4df01c9036e2f585c301b6137c9ee849e81b71c8438a82890b8622dc99380db2c620424b688ba9058d036e993812d0512128c057c17b1389023e0928287011e037c1b581f10512516c13c80410d060e449fb408f851202bc0478108815f170c65a8289050e17da047c34b00160a240f883010b864b24047828723ae14742f68b671c760b1c02089692c624a9464b80590eb22764091857d0b8a127a047c28903e2170c24d8157067a023c06d810a811f0d2c9c68041051207c42e182870d060a0c0478121015d0d2e2e18011006a1dcc141415783e2005406e81570ac90cf6143828903e2170c27a91d68603170c2ad85ed0602002c2ad85c30e360cf429e8ca716820d2c101890b1bae0a24b1884a286970c042ad85c3067a329c955800b058d0cf638d870f0602002c39f929b058d0c06144810885a7037c55a42c7825a17c2158cc4102590a7606f93e284a70b2c8b5424f9c3604b2122cd8d076e3602121c023005a361a11cc5b3169247348d2840b23bd089e77c8225876e3c12109c7750ed62a3a0dfd3c9037d06ce14a899f0521021630283f307320e740d98573010906ce3028cbb235a48ba079d0db04c9))))) (q (q (q (ReplayFast.packedGroup 6 0x167450040ff8ae63b5475a80f91afe021400f8f07051e0a540c68b2101fe173477e83330c1a48ba07fc53d05061bb407f41e39d8e0a5c9e0839729623bea042c0851df2078c6bf800b03d3089477f41e3810a3be407cc3b91dfd024e2ac96f6810b0214782855925ca0c02042c04d003e3c1c77f86111431007e77f801f010a07ac77c4085803e088c0f1401f9b8a3bfc0008ed503d2386c72280f91e0a51c46bf80930aba042448683e3045e3bf4042808d003e1e6c8d283cd079616b4462853d0c9a19441e396c3045a089a117c00128e235fc51083b31df5089e2928eb481f307a494d8d7f077a3bfa049c1e91c36391476a8eff01f2157494d837f157a35fc24b83bd0922024a0f4c1e91dfe088e77c8ed50772089c1d58d7f00ba072c77d41e99df23bfc0f48f1b03d70ee4113800b1afd07a677f81e30d1250a45b387812e6e089a0f1cef91daa48bc48083b9044e0eac6bf825b1df64f04a5840cf84ee0acc15782170ea2033c191834e83b717a409b4199891a1482037c7b10f461f6c67f806f175505c631d84491669057e8ce8d58822b0d7c80d410b84ee0d240f08740819f09dc14640cb831a599c14a40b5a32a24b487540a3a0c6408c6309066812f15342a39076811f2d743eb888b0d5a113c381852680a301c4471402b8fae222c37f4001800207ac0ed8051016a00ac0858e1b0146023c116875f293e032c84091a7012e47e497240cb80a2000422b846d08ce10f45e58d291a3e34ac5c581991a3502d6000874d03b65282015c02b06d61d7c047874d05e20da4483814900a2000411182030eaa07ac478846708da02d41308263061a01b403484190e5e0fe48f09167269d02d63af808f0e9a0bc40008223040607a43ad8559016a097c36a83450b4102d6a388000811f0dac015808f11e602d4028800106ce076c0f180cb0bd25d0c00894d908ce5d4c1b240cb811e00ac1b585c111e502d60008e1b06f9023e1b5802b009a15aa028c02b00020dac047805111e601049a692d080a30144000822304064e8c131408f80a200043af874d1895014697680008057088c5d9802b046a02d4626402b811e314c000945300a2032c353802b185e088c10186928197160c015808f18a60004680851b0d66004445a881915ca0d4c1b84051805630bc0478c5300a21b2c50d4051844631342b38bb30a8e01445b6802b185e023c6299505185a00b490187d30f1216443e887dd022a00042af820303d6076ca29942d0d9a2bb4131889d166e01145d788e9072a032a047cbb300a22db40168001044615440478c4d0ace08d490187d71116033c6229475185a18f40af8665089e3124b9f8c4f17ae117461e415f8d4e00040678c450446023c626802b185e080c1b4832504c6136461b83b1187d033e1118bb3011e313411a805116da00b490187d90f5e1f4442280010c7611244288db923a61bdc25284d503124aec624408f976601445b68551005a00ac61782230b0602d4a848bab15da1f443eb87dd108a222c0678c2d28ea311431d81170892214437f841b0eca132c0478bc2819f2ecc0288b6d016a2eac3eb888b0fa2211408787dd044600ac617950915da01142c18551005a2b0c08a863d2806057c622844910a252f46dc94510dfe1d940b884cb0a1a033c1cb415f844600ac617950915da01145d9805116da02d45d587d100021544016836706d6115ca378b3717be30f458f8395180d02d60009471108d01468cf80008057534c0158c4d00a2314c000830d231e2db43538223176621f42a88bab0fa21f5c087888b0dfe3114a3a8cdd185901460158c4d0d9200ac6268001061a088c101837528e2097a015c0010056464c2c1830d18a62654630402b8b060c34000874d0eb600aca35805118c2314a015c02b16d90146a2980008057058457640018056088c0008583040617c40288d5e800302d40af812d0c1a0144111802b0ace00042a28369176608d45f887d30f120816a2e859082bf01446278001166e00ac2a2822306ce0dac5d98291052a08d45f88b1f0faa30f4447856d289646ca028c0b5040a0dac1b38051163e00ac111823b000215141b4815f00ce0c8435386cd045e2d645ee8d150ada28342c58189259a531a117c02b044608ec2b380010a8a184c2c88889110a1f6c447829f0b89057e0af805106ce0dac1178287289a5362117c02b0b060dac3af874d0c5648ba0afc02b0446160c101826328790146000822f08ca2ec402888870f422c5c5e5405184460144015823b0ace00042a2836902be0c82117c05106d20c84111802b0ace000414f87d30f12014411d854502bf1a9c2c8860d1d3d0146117802b044608ec2c1820304c2057c6058b3b176e072c14c8050845f0c3410240518a46014464142058056160c11182030be2057e01585830446080c1b5826501ae4b44479402b840a057c015822f184202d45a9836b06ce2c7c6878cad0f922f64a6283550ad908be05a85bb06d60b9414a40b5815616ba015c15f040a301c1b58367163e30f4000822f01462cdc015808d09ea062405a87a10fb200043e485b0845f30c41b3865b2e4623320afc22f04d208140af80ab051908be134820501460a32102c22f040a0ae41b5815f015616ec2e782e5a45e088c10181eb00ba0b922e7c15f015616ec1b585c1245d17168f48bc68b83) (q (ReplayFast.packedGroup 6 0x3e72246c00114dd11960008d7a88bb000472d443b800229ca1e1c001078510a60008874880700048bb43f7800237ba1eac00118b505ae000816a879f000458041af800206ba1cec00107390f3600083f6879700047a243c7800225ba1dcc0011c0d0ece000892e87570004352439780024b721c9c001133101e60008078872300044ed438b80020e2a1c3c00119790df60008a8086eb00047e14373800237e21b8c0010d790dae0008c5886d300043924367800248e21aac00126210d460008628869300048ea4345800246da19ec00116210cce0008af480970004025400d80020032198c00114c10c9600084b086330004511430f8002257a183c00111850bbe000886485cb00043fd42c980021d8215ec0010c8d0ae60008758856700046ad429f80021a5214ec0010c6504ae000812a84fb0004297423b8002143a11ac0010a15089600083ce843f00041c9421780020e420f7c00103dd077600081dc83d700048f141d380021dec3738694839b1a3c55489b7154a136c54f41bf941a3aca0bec00113560a0a0b9c2df1f0d05b6000887e823f09f453140cf84b20c1a002c005046a07ac06785ff023e027c112411f83d6033c002823502da047c10a91c913ca07640f085ff043e01343168289050e06fcae9411f800207ac067823502da08544f281e7112617fc10f8deb023e16542cd93670a7a18cc3c18cd082db033c0b6878303d600143a29689046a1d8c08f8a01009a244c50b8373102e21dca07866c82db07ac06785ff05e208d20b2c0110475052e2a3905082932504980411f846a07acbaf80cf83d60a7c00240b586ba042a002c005016a0ae44f940b5800a033c172804d0292084c0f5811f029605940b680b5148e29149f68a3f0dbe3024283868b102e203c0e99439100e073205ac2e5009a05240678213046a07ac10a80b5100e203c1b9830d11360aca05ac2e503d608d410a889904d2052c0268149019e001408f80b502cb084c11a81eb12aa25644a28957129e37ac18c96250a0e1a2c4a593fb101d052e172823503d6052c10a889904ee28120a5c00513e5047e00282e5046a07ac08f8a0504ee226410a89f2823f059408f8005019e0b940268149042608d40f5814b06e625144078215155e201c60788988297059408f8005019e052c1724165829228720a5c16d046a07acaa28817101e21dc3e08807262e4d741348899042a291451e91f70922290208fc23503d60c344cd8a00800b033c172804d0292084c0f58235061e0dcc409880f1002201c0b2800504d224f450280b5a6ba2872002c1eb046a0b94187804d0292084c0678373102620040b28b61061e0b9402681490426033c1b98813100207ac44c8235042e059406080bb267e00140f592f5261e180c912830f009a084c1b9881310022264101940d0ea2037c1b2811f03ea10a458d8a630169047e00081dd230e284a002c30f05ca01340a48213019e0dcc409880103d62264101940d046a05940a5811f06ca001449e843b0265059613b933511321d44101821705de0b241a8953702fa4cfc08c40cf85ca08d40f58353019e196a0a5c30f05ca01340a4821303d60dcc409880f115e201c0a593c111322b1413482770bde05943468173053a2524afb894a853b01349ae8cd514a905ce0268cd5151d05964ab8a9126ba295a0a5c203168a286a0a4c32505ce07ac11a82e5057a196c026893d14321dd41df814906e6204c3da88010296080c5a2940d1436284c249813302c9052e17383bf009a28643ba8373101e201c40988af03d608d415e8a0511322b1413480670e921d440b98a150296335450d414b846a07ac14e972909ce1324099814a864b07ac11a82e5057a196c02689f31bd6085415c8899158a31f4a48826900ce1d5c192895512ae25244a58941102e203c43b8807080605cc4a989512aee0cf4271842d2af50c9617281eb046a27cc10a889900ce09a415c9491158a37ac15e865b009a286450d8a0f140a25040b68817101e21dc40384030662285c16488ad19550c8e52683d485cb20ec161c2c3046a07ac2ff82f10f061ecc78b8e42858708d4baf81ea858300046fb42bd86be033a14ec6710cd60a7215cc23503d60c6c10a869911364d4c159883a819f037c06742b381be4ecc10a8a5f04f21a0c915429fa65a20ea14bd435051908ee00c858083db07b49e14235846a01344c382c111ed08de249881a846b261c1618a18845f19ac33889b50639089e2e8862c844b17a4a0f80010bd21decab0862a84471e0c17841eb83d6013460841eb939a0af450c41e9821624ea0f1cb1f1345072e11680410c4103fe173920681f329a46dc40858bfa4f6c5664005810a3c1407c8ef925c6021478280f91df2391400294711afd001675a801f1e0e00144ae8ed4800b1f643d0801f1e0e3bfc9278ecd1d6a15340148caf1dfa03dc00287d5111e1f5c44587d1108a03e477c80851e0a15641d98efb0ae64a5431a80ff001e0e141c38d01087a115c78180071e0231e438188c708361db458c95fa81ff021478280f91df25154a2c847d1e025da420d40859dfe02141de8d7e810b03e477c80851dfe0ec420c8efa81f307a407c8d7f0dea07a407c8d7f117a03fc77d83ab1dfd03fe07c8d7f1d8e3b5477682371d6a0a7c3e887dd03c6058ca918ed501f235fc0e58eed01fe) (ReplayFast.packedGroup 6 0x524211ad3b920aa36845058bb90e06411458c8dca845f1114506420b834206b419e831e83db54a4a1a4199833208b4065843d117a514c002876f0d9252420e4c0050edd0666a2988bd0aae1b2445c40cb8d9225d40ea80cb00ba161420e94b10aae07242ca86c90aae0c6411a86490332075c2f940cb80ba01340ea809b0e56032a0eac59f0cf9060680790451f6a1fdc81f40df879619f205bc6c91a460b3c53e82ac8033153ca904001800214c42ab86710cee0c848b98327037a0be417b807500ee00640c081f5016d006603b80e12832509416a836d093d00060da80df0002192c37487e705a60b8c00c8129a6da0a3a000c1b5000204a40818300825304a43bc874701be00040fa81d7037a192c33f845909be12842b98bc8837b45cc3494129836a037c1ee873481bf00040eb81d5036a192c38d870f00ce0b7c1a782f905ea13948de84f508ca3de48ce81f50416040c1174001836a013432580df037a1c9c38d870f00ce07b41e7800105f20bd4272846503de5b4409481dd069e46f47bc852104160404117c26324c1082e0848411094104a617a806703c204a41c9822f1b3a04620dec64b036a06f41f2839305ee1ba40ee8343041608be7ff8040841706d410583dd12e1082e0de83e50c960e4c3748f2d009a0d1c944877d064e19fc13184d32a4d06f632580df036a013406e820b267e0a3c366832122e60c9c0de82cf0af9082e0da830081bf0b4c06f8f2c83db349c0708346837b006416a8282836b1c4c38f872b045e06f4a1481ed0e9606d20f6c71f0e5606f4a14804d045e1ca4389864b1a4607b4693927104160d2c366849b0612272ca9182370e7e489c98c420b8942128c4b28325284a233c18441ed8ce219dc25141bd845e1cac38f87290e26192c04d81bd03da0d7c5cf91bd05c610b400c820b05f213d403c8005047e19dc1558290847f176c2c0420b8e520d7c395842d237a2e7c0f681bd01361c4c1488b2f000a176c105834b0b01082e0029491041508be1af8c02843712241d541ed8c960d7c171801327dd076e0c98edc837b0d7c325809b149506d625086a3026d01f603e887a834f01f43d2414580fa220209bc71f0e2607ba07ecee5089a41ca076c0ed27323d62076c031005a3b5a04dc005013603b407e813706420c9c092809f06c60a540c68263037206ac062819f04fa4e049c290fe813703b404d80fd026e0c84193812506c6256c14a821506c211d4147939f298104de07686cd013503f6076812506c6026c14980bd051e04dc3bc866b028a069c98f83610eee511407e41a781360e1c3358671055653041a282b50e2238520a2c09b01da0e1c5a086710ef204942c3873f0eee4db41d7822e826f03b409b84b9024a0d8c1478293017a031404f809b064e0c848b9957504360d849c6801b29822ccc22c939e826f049404f862d2646026c0a2809f03960fec25a93132d16159207ec0ed0526027c0a2809b06261c441dc834501fa5d8c1e340fd80be0154a03409b81da0d8c04d8295034e0c4c2f481b481370d8c04d40c99ebe404476e86db1b76385a04dc1bd034e1cdc0ed809b01920ee419080c52309032606481bd0e6e132409b80ab034e0c341899323013e031407e922f257e2b6c11f40fd94363c6c3b880fd11fd076e14781bd826e069c18981b4826f17a43bd81db026e3664b7e8ec0826f1dec09b81bd0c55069e09286d5028a076c18d87790bee0d8c2b08e330a0e1b8c37283631b3e1cc4b7f8737243618140ed8295051e03140d394c127c607b410c81e7025e0f5467046058dd257122fbc5f70b1e3072301c057279117de5bc87948443072c4c341db824a0d8c04f8737099208840ed8313264624049fa45dba372264cb8245939c163f522c7c1b70da115f608082628ab70014989449d81064c8c9e7849c8a5f1c3c297440d8bb615f42ad877f009a386c36496f903a2192cb2a840d0b1d15f63bf8e1b0bc2179c9ee85db0dae308c2c983750b1e237c9d7857c8bb7386c3bf86d5000a53fa2ebc1931dbd159622c85648ba7120c24f44d38aae5c42112c4d3233a0892269cb670ba50896269870f0449174e8ce85572e6e14f42df82248b9f064c65988788b973feca26850f10d1104e2df816d059d05fe1168a0c80fb001403e415f8b9605b2060c22d0016013470d80bb018204b412f865502be01342ba9737025a335c8ce816c82bf01342ba97370caa386c096828b0186019c005855514ea4e9442984130cb61a9c2aa86c902da380c0af965d0c6a1bdc0bf45c592c647f22e0ca0706ae28b22ddcd830b62383c1c045b19b062b046ea41e392c2078a2d7d4bb0521164609682948b172b2c1784581ad9a04cc4a6456d94362d144fb43cb8ef60f2a2b5cf411ec239547ae8f530f1a365a1d6c3ad04963b7c22080068ad332dc76e454591f628ac64e89f68167496400380b31b151346710807a84970eb4221844f20dd08feaba890084635b7c11f823104963f6a11fc23f1e91000600084d08a5f00042b444df8002137a0e4c00103911496000958a835300040d441438002050a291c0010fe1146e000885e89a7000426940fb800203ea287c001198514360009290855b00041564473800211ca0c2c0010309142e00088728a0f000436044f580022022273c0011f9d0d1e0008346899700046aa44b18002))) (q (ReplayFast.packedGroup 6 0x190400284ad1eba3d441428cf683fb01740e4c0051ecd03b600280cb830200c406580310032000c025805d045a1834506843d01fa075437b80628197365c75981611ea900c600c80d30302072449180d6804b00642cf890508b20c4a00cc60d00ba06040018031019600146cb8f671ed2009446391e50031032e018804b000a3d8a018c031045a000c5f887d5111e1f6441280d30302167c30680cb141a231c4148005087a282c2e9906e8197012c065800520e9032e306822d00062fc43ea888f0062167c50697490bb100c602e804b006200148394031845a000c5f887d9104a00c400c80cb00ba000c025859b0b3e1654116907b000e2b2c506843d087e128c8a9878304fd032e11680030096034c02e91131419000e02580d3030208b406580ed03fa00148238f591b9639bc2a68193000603dc82141fd81a6017417840ed800a03b20dac04b1fa606d423f41ed8b3e037a076c0cb0262012c06981810b36167c02e822d0c1a411c7ac904b1b9603b42a681fd0fa2211415a830703da058480e430781a6032c09880ed00ba412c7ac804b045a183437b847f102a0a142da8fe683db411c098845f03da3f4c2ed9045201e470413642b59eb2153409880ed03fa1f5c445904d0e06232c296881483db3d64098845f1fa6176c70940cb8196034c0028f588197012c069818100ba0ad420e80cb0392035c49181ed05e30014825427f82460c1a0f6ca6d045a183417887f903fa1f443ea87e3111e07b48d88d4a83db183413f800503d909fe823827f1d210bc6116804d0c1a39ac0028dcb103e008ca4b881529564102065c0d301950ad615a80050096034c0c0859f00ba08b48238ed72096372c0e4854d0046035c25084a303fa248c23e843d08b61f443eb904d208a211444594511542403c671902e856b012c069818100ba08b43068005208e3b5c8258e6f0392576c06b87d51246223c0f6c8c72099032e0028ed68097001406981811b9a01740258595009a032c15a877b237e07b215ac59500ba034c0258181056a17f4065951f107211a422a846b087a08b402682ed067e0bc21a1d045141a3d8219fc18914da16bc59783ef063e2b540888aff1726249c7ac431f818a00fa178c04d08aa20e4a8f80cb0bfa13ec176c4e908a62bdc0fb84b703b90ad62ca805d00960ad4065c41d29f1012e17680d30f060bc40ea805d0b3e162c28f841d0302165402680cb1b9a49f41d084830096003c4188ef3121e100452d42f180ba034c176859f0f06162c20e8181009a026c1788be524fa3732178c0d305da167c3c1858b00ba1074271809b0b360bc4953851f030216546e683a100960cfc1e64319a1d643bc87482d31ef50c4e2cd859f08e61deca3c42d3805a0b4a183c39d072e0c1c5bf848509790b8e772906d00420b8a17cce631ca23ac48ae82d31d450bde2208443000d0b8e26483ad1dca41ec1698f6685bf3e5c78f82d397561f643d787d1108a21443db84d523a509c614e8d8481a7463c9718fdd14063104419801101a6017441c8c810b360ad43c182710c5e17e40719126856b01340f6c90d0195034e02e8839009a36640c0859f083a07b415580d324263f22069c42b232a506c15a941b1a72034c52942b58cb61024add42ab87b2484c46b8c8f122907b620e804d0782245400290751dc239d48349073167a4a5a0c0c05d1902096c12e859b0b3e0134a268181006650d4202805700b60aac25184a12b5e07b422d8a0105690aae02681810b360174a26825d04b600cc202859f0f06162ca3882d314020aaa169c04d09990606026944d00ba32040cc825b04ba166c2cf829505a6060401a93c90b961e4ca94912704461282169c2911902548c182935309420ce43c1963b0c5d0b3e01a93c90a1e04ea107d01d1eaa40b41eb8ed2837f01541be4181a8e20174116860d000a06040df82cf1cde412c7ac820f033216cc2da8e391de641042578fe6859f001422882cf03323da2167c05d000a0b4c228947101da08b43068553271e1f544478d53059e06647f942d383325b22167c43d000a08b4306806309521bdc0ea905d0fca2cba0dfc181000a51c402e822d0c1a160c76b8ee51d663904107819906b216cc71c8ef31d9612bc76d4181a8e2001407682cf045a06040df8ed683030014a38825b04ba0174116804d0c1a160c1698e6f20963d64aed8199041e1f644e98d5300c62fe429685ad0b663f9c3819163208225fca268b4b01c612bc0c084e117890b4e002947104b60174116860d141a3d9c0cc8641095a274c7ae8f511bca1eec19c8f52859f51c412e82b5800a0aae7698f55203a54fc0cc902c819708b400282cf0556097481180cb00ba32042cf804d0569032e8218f5f1dba283421e84510196419a167c00500ba41947af859b0b2a08b430692e324164bb47388edd087a083caed852d0b5a16cc2da87d10a7a41647f58845165e12942138db920bd0aae0028dcf00ba41947af859b0b3e08b4306893517a2373421e85b30b6a41647f591b1083a126424184b505560014116920b126a0b3c6e6843d0ba6417a167d043126a11144919066856b4f246a38a008557408c06b8dcf03920a4e0b08edc846f275c19041c9a31e167c2cd973b045a08dc14984a3087a0722149c237231e167c2cd973b04b6017420e974f047f0014b5042378b3e) (q (ReplayFast.packedGroup 6 0x14c41d2848b0922124c03e8041045a10f400285d10ad101f6070804100b600dc177838b109619148d68cbb19d205a476c4049809201f49a682da80fb039c0248ac106fe14c41c0800f074e120c7cc8c4101ce01249a68ac125da2e441f1837f0a620e0400783a7090644f4244951f00225c0c8ae8e9700fa44ac68183eb011e0fdc043408f9d2e0bec07b9136810f0da40b5407d969220d43ed80b110f23cba024c04901ce00147af404980924b94298951f0472119c2378457087a039c620807c8087010c04896f280fb01f4791913d1c4644dc89c870316e2093404787d70faa222c44788cb052614b434386390d56021c18c94b90c1e184c0699692810f0a14452900480fb090c97285330a7e02ac1c4807d010e001c8a28e29022e09340ff8b930fa2065442290ef019a26ec61d8db9225e129490f40cda5ca14d4a8e80cd225e130461940cda5ca14cc29880cc810f0e2405592e50a7e01f41218703010e361c1048f26819b340c90f837d027d021e71382d280fb090c89f8e2522863c9412681ff04e618ec08b8b930fa21f5c382884511161edc20d86ff02de50743de819c809308e4233846f08ae10f407385d118820e248ae8107044e44fc7cd8e2522863a64792854116e20934139863b022e1f445c9886f0dfa1be4422818b02ba1aa420d848108fa216442b814d034e01f47ec80f1010e012406682a301b1089e1138e9b1cbe35b474e8e49049a0b4a113c00520ce3d7c38180052d2a3b72083c46708ae039c89b8c41087a115c23780e71d2e03de7918f990b9e44f2073c0f70472039c08382271e35041e073811f05d603dc11c846708de041c1cd8109006e0104189822d127a0014026847906a63ebc1a29071252e247a1a2c0051cee184454384db00c50c4e0f88f1c820f0bac128810881cf0bac07b84911192039c070810704a35124298948481cf03dc248814d0472106413180f708ce106424885d104720d8424b88c905d60c4c237843d1882174407388f31d0a0d14128834a868b0f04278907085d70c4c07b823908ce11bc2e88c4100764b94298951f068a18b41b1849111920534a4282eb01ce098c99980e917ca23cc0c4837d1ec641d4770881f19910d8e07b82390ba218b41a292e50a6214cc01d846708de310408f8f1b06da148c1b19485068e16cc249860902d23d8c8388ee1005a18fa1b6c04110c2001488243639e36047ca8f852300b652141a382ef1096124c304816920b50d8662a88c886b31d248d3434f8922125c53c874315190d16972853f062603dc11c846f087a3104002834506973d94771907905a6045c381863b2d46072c450814d108a2b4a1a2c00525ca14cc298803b062603dc11c84670ba23104308834b068a2a3c1de8ce9068e22446ec4347aa3e0d1a1a5c611000a4b94298951f007603dc11c85d118821bdc381862d077a376402d9485284a124478d926d0c8a0bba1a3c05b290a50942488f1b05de212c65d4345809a171448d84010812299c62a8a8a862703dc11c84570ba20c4c1a2800520d60ef46e84345a5ca14c4a8f85330076119c22b8c4100b60104a4294250922124c20c810105de040c04c838b0c8a212c2178cbb293633a47fe919520d10c4e07b845706260cfe0028e72862703dc22b80051ec2001407b845708ce41a40148c4101ee10f422b846f08ce08e418983bd0c2200148378b9d118e08b444a80410fb621e46c443139f4a3a8479791490b9e454211cc5590ae620cc15e800f0926515207bc381001e0dfc29883a709065c0c9d1934d22ba4bb45608c4106260cfc11c80f6867f0cfc1268247163908e656092ed27460e04007837f0a620e9c24183130912547c5c880110a7e5c0c9a6915d188208e419fc00520d508e61f183bd0c2235bc718823900c6387437b870507d60fb41fb816b1bf90c4e6d383bd1f4903de1898ea11e5e4524716915101ee1e7a189c3bd0c2238ac5ce8e30860f31048a39141060e10f422b846f22760b4c794430786fe0e045608531001e523c89d42f19c5e363c71e82d31c690af62d380030b41063601d80c71c36063215ad3db24cd0a4e2a485270cca1c0c31d913684ff09fc1ff8abb0e862ac213fca9b0e862a5a103c7eb05a107f62dd8d830b6254ac1bf84390966004c29a94ae83df071c49e41ed8ae607520b2c165169507562d180030f2107160028ed2837f47acad741b5a92206d429d8539061a04e43bf85351f5a520c4be82bd000a2d520dac139061a2be209cc0031f9502fe0f89385017e071c09c81c48303000c316415fae66177c2f285390a5e3f820a2c7ef02d903f602a8057080503e6001826281db057c30c40dfa0460a4c6e740c1809a0304b6140d390320512065c0051226081a02ec40d1366000cb17943280972f9402b81be8063000c133402583de21ac03c40198b8215b2001c005019603e400c81b504b2009401880030096034c0c0859f00ba08b430680df159624142ed80ec81f300640da8259000600c4012804b03020174116860d087a1164076ca0d062a00147b18f671d663d4c7b092630ad612b4321881d1ea2211407c402580620064001804b0b3e0174116802501da283421e80fd159607b2076c0250032000c116860d141a018c21e86f703a900960fe8181000600c46bb801901da06d412c804b00ba183464080251d7a) (ReplayFast.packedGroup 6 0x26c202ec4c309821d4404e848707b5014e0618048808700ec9f78049030a010c03e832680870124971800700a6026c4168e190085014e02480c3000e012401d93ef030a4b94971853100a613ec021405390e246540e581f1071901269a6846f08ae10f401d80871c36031c04d808b25c6014c131950300de001c97285310a7e14cc29a8045034a06c4142835d067a1f9c00d8b3309420ae402e92f51e36366c7e48c1a808b026c11682c703123c6c0248fc90089021e97180530116021c03780bd03ed022e003934d08ae124c11b406f807601f4a95806e810f0b94b3091a880fb125c9a6406f80a600ec9f792e3000e01bc1458e6b269a10f422b92e50a6614d411682c7231248bc6ea8183041a145c16994b680df06340f9803b000e467c70a81c30d724e32029d34d19364b8c0298e1b061a18b478d8e2706a63f02029d2e50a6614fc9a68457087a386ca81919f00764fbc9718007031a18b40c487371e360124713887100890126909896d0ea208f2022cf9b1e4a56cc89b4043809a33d4648402985ee45442278f2e800f00a400392e50a62547c299934d1c36540c01d80ab188218b4021805b04a21064081942502020e2c24982b300fa19141a3808719d24652021c0071c3602ac0248dad008650141238dbc8087310402480ab000e386c0148dad0c5a540c1838f1b0a462182014c8c9000e4b94298934d09220e9c074801504a2547c29995030076467c28c837d03e619d4290921f06b1001e024808f000e119c5609327000a41b2003d19f011e3104014855d264e4a6c1c1800f0086001c281806f008a014c3c183c1009a0014770816111fd0116014855d0706003c993929b0086001c03780450156482405591210c6101be391871709ce0d24244849106e618242fe81091e3648bc8304007805215741c1800f00864c9c04780070e461c5c04d84e7064a0d24244849106e618242fe8577191a3862003c0290aba0e0c00780ab000e01141d480290aba0e0c0078007008a4c9c0558c41092201bc29c81d080df0e949a085fd053a046c7e4404596ce17b41d38489061d001e014855d0706003c003929b264e02ac0478c41008a014e5b383a70922124c3c240458e8a15741c1804d0f060aac28980051eca0ef458e40079882467c0458007008601bc014855d07064a6c8ae9327015602341438ae7022e0244029804524061f440028ff30a523ef2022cfe320f2402c02290a281232b9c6ba8eaf1cf239a473380450532052a046c43d029a5d3c23e808d04ce0a1c97a8a7519ca0b9c103811c8117010c03780290aba4c9c21e80ab01160b4c11681cb011b0a1c787408ba33e022c0028e40811700a4037808b188215741c18053233e00141de8edc811702ac8cf80051dc5010e03780290aba0e0c008919f25364574993843d0156023c0248c410086022c04680910aa22a843838beb114e21443ed8d111ac209347274091800e13e408b81350f5a1f5ca17809108ee2f6c252879d0f5102466ba824d1d5d0236620919f015600a494d806f0092023c021808b038e4c9c00f808d01223a2a046c43d01560b4c11682551f9a053424983268117071c045873b1279022e0468e3f032e24f2021c1c70aba0e0c0089327087a140c0218e611efa3afc0c8893c808745741c48043003e538487990f1022e2eac428863b0aa21f443eb884511161edc20d86ff0dba507435592ad10a9010e021800722ae3aac08b8ff8808745741c485510116045c0218c570f5a3a9c3eb8b708117154431d81c722ba393479a8d11049a458c6e187d110a21aac35487e30df602c41ab80cd1d9e022c13a826f015a16dc06982ba819b1bdc03391ef2a0102c61ad8850808718ec08b91d318de044c2888cf902ba2dc43e88845289e1edc20d84a5283a1e7442c8e950086069a037c08f00de3104014929b0aba0e0c28180ab22920ef489b408d832a24f2037c06f011e0cfa037c0ab011e0014835806f011e467c002808d0bae24f2046c08d000a00a4993843d233e023c0c48edf19662dc2046c005011e3d82037c005005215741c1929b011e310458e40298156467c0478049188202340148ea322a63e9c798844f229e01bc7178041045a2eac3ec87af0f4210640778cfe80df3e9c126806e815708e4976406f9f4e3a8c798844f17561f643d787a100e233fa014c049158208e401482511b5a2b04237843d00923104046802904a2023c11c814d113e0bc400282e280532b0411c846f087a02340478049188200a40e4806f1d5a35cc12682f880df3104024808d158210f4237847d005208e40e4806f1b1e38f408b863b0f562bf2037cac1087a01bc595915a80df0014772863b022e01bc5244029958211f411c846f087a02340248c41006e016c0208419062602ac0148e6301223b0a055ceb1000e02460c9893c805308b4169863b1e76394401480910fa2211420d84170222129c00d831705bd024620a8ee4811b023c0248c411d523eac8ac914b158218ec21e846f04723cdc8aa8117011a11f420d884f0fb62dc45d581f91c69023608b8fab005205341288fdf048238d40228bab0fa221141ca87870f6e402404684a5165e44ca047c48308ae1baa043c049188245647d593a312721364128843d1e6e452c23e8b048093012449c96d92746106402d94491882174407382510a66)))) (q (q (ReplayFast.packedGroup 6 0x5242050c5550579027eb4f8a17080e0a02048c7150e42024404789c52921024614f800b0121023e3908715011e027c2aa8078813f17ac2f1872d0e421c5439386f71b8a42f46f883252a3e521ca4294250a0211f4244836b07c618d41f9883d07e2027c27689ed2646147ca4081dd038a20bcb6b8fc50142029485a90b92162150c08b841b109a17d2052c3b72152430c4c888b0814320bc0e290cd215e43143e583d11605027e6e290bd0e2a1c841928df1290a521c23e8727011e3714b378005133a4baa047c9c50142160c2e880a50bde189404f800b013604f4047409f814a18942f780a10e421c5414f85830ba2027c0488083011f0714acc808f0c3d029638a816c8143371427984ed0e421c5414f87270dee124c0b684550142058c0028660814318940488f1b2a8e51545f2885a8123030408440898c4a0512030c483262500fe3418101072100b63398592804b089453e866b1181006604881df03ae0d54012802d0112023405085dd03ce080c01f8013024e0e44030809f016a029400c4061943607142c195990eda0184052d6e9105d018645f89f6807f01840488025005a02242ee80a1040600fc8af81c50b06286cacc876d117e564a01fc061012220fc0ef81d706aa00940168089014215d4b9b803e8123024410a80cc812305440ac8025005a022404680a10bba26e45f08d95142102260308575000657cc114402d804a01842ee81e703ae15d4016804d00061dfc2cc8081265208a42ff82e702b20bfc0f59739014900b60128a11004a02342ee80a1038a01840448495005a20fc0ad859d0026049c1c28e0c805b022424a806103ce075c0a886f5012204140164091811a02842ee81e50d863652016c2e7005a02342ee80a1038a08b410a80c88113009404481590935022604685dd0142071403081e703ae20fc636859d0112383444e8f1b12e5022603081272ced00b63538025011a177405081c500c2079c0eb81df05fe0e441708c63240e0b746368355012218d432984950fd25a2427f802d011e092a016c1c509fe130c04481cd005a3dda044c4c3039a3ddca2790d0804b02c401286f50aea1774a8f873d047d00962ee80610142023405885750452054417f81d703ce1bd40829329087a07140ef86a7004a240405640258aea271c97b85ff028a1dfc2cc849702da26d4435802508ce47fc0228088804b004424b8575063e0d9c0128f0c816302c450d80cd042a000c37a808d0bba028403081470406160c05c868d05e61ffc45580d312861ad451b40d3828e080c2ee80610142023437a80b1019a085450d80b90d1a0bcc3ff88ab0006160c24880d314621dc4ae540d38d1a1ad205cc22d038a000c2c189ff0eda034c4fe849118c602e416288f5266609aa069c00313fe1db40eb81470b06034c0a9809126a223d2069c9f90d8a2d6c40540cd800608b437a808d0bba02840e2806103ce075c0ef857505720b9c0a882ff020a032691780b99b8e40347aa8579205902c605880030dea17740f381d70aea547c24b810d1e36551a058c1d70b3a1a9c00186f5087a02342ee80a103ce15d444e80b1042a167403084931342056a058c1c503ae077c15c82ff245e02b66e3900d1eaa40b40108d40815715d415e40a583aa0af402986a71bea376c6f387fd1bd902862ee80a1231e15d453d951f047d0286002825b0bba15d4a8f918f2d4100fe12d857505220af415b8559007d024699f96d2811f23541629598811b15d40ea408b83b639c2043c5370a660af203ec16d00f30a7c15e40258d9e1afc012406f8daa0176001832680a701ccba84047acba104a022c005008e0134022811f0922125c0bb8401132d0116023846708ae001c2fe975507f2078402986ef243a01140f084c30e9e079c003975b2b5d014e00380470bfa0fe44f180a10a6e14cc2e4805302da0af2029c047000e278c2fe861d0c59011e02980471e35014e023803b08ae119c003811f2c86121c3ab87490ea201bc1e2800508de11b402984931ab20c34084929b006e0104397807506260172037d4711066046400884c300f10176109893d13ba0ddc2038813102e2a2c53b87b5101a4c9498d806914fe046426140538eae00ec00395e72b5d011e0028467000e124424b804700a650a41858749090e5a6c1a7827f07fe29943868a5c80a7125c2488005069e102c0bb404788de119c01d8007190a2c2c3488005254a23e41a740458c5a34cc25f84c303c248dc0524043a0be419c7af82d31db900ee02196d925ca4e8c22b803b000e14cc022805300ba010403a94eb009a4a6c971804700de28642c48a1b092e3864663406f800a418a023c0070076010c9d1845725ca011402e96d90a66014cb21804d008d0176022804300765252029cbff243e010402e80750c89011602292e3053501160c480432746115cb6c929b127200ec9f78007008a01040818101017208b49c8868300ba0e4467a8005008e0322022c04325ca14d4299853f2746115c21e96d9253624e401d8007289a014c8fa8adb00960a3c02281f3047632d4abf971480a70204021d2e30086317c0c78986809307d4b57934c80870124021807d00764fbc28d4043aa06010c024803b27de014c3738e1b2e52146a029c053008600ec9f78049030a0c34971800706f24e9402e8457065e066c8828da91f52) (q (ReplayFast.packedGroup 6 0x2dc05c80ad000a003c24a80c1a8aa373205cc0b7006a097c2ba855500625614002803d001e02e404d92ef074e373205cc035006202dc12f86550aaa5614b2e816c816f00f401a80b5800a5af2058cf591b2e0eec7b2402f852209a41ae809b06a60fa45678b1f0a7626fc262802f14a229ac473836e815f14ec07140ad8aaa123a052c28d29b2170c0bc924502420d3204fc259030a1b2c01b8321149a0004a09408d91f628a415f8a2a8117002c0018080804f260472e80271d6d01fe0028dc680f73c6c4f1890c80d717fc2fe95a080c3001481c405f8a9a1182028c005004500ae0158baa806f155c15e4023806e0144011808b231e3732011c02300a2010c0458455250a14e4a8f945900be100a028c061006e0144011809f00f5018676e8f5f00a208b4821807f17e21f6441280a500a2000c05b804380a200dc03090670086099c00186c90aae5612021c06120ce010c03090670d9a008c2af846280c301ac0468061013f3f74011408d800e01ae0358edd20c2113c056805080d701ac045c051004600dc03dc263161a0182035c051006e000c03590670d92155c491958480d7463c821802308b6418401b844b00f61b5424f84831b990146011806b1fba008c028843d00d6022c01b8dcc811715cc24194590742005c21b85350ca2236c5b1816c80d701440358edd00c2022c8338451000e410a045c0370046159400993ef2d79018601b81c080a3014476e806100d501fe01b96c080c3014476e918f00c201ee011803701823732030c03700a23b748c780230daa373446d928480a3008c01b8dcf02c2408c03086d500a215cc24183a1094216a4050841c80a300dc6e781612046018436a80231b9a115ca37873d0212053c0284061806e373c83190a700f64044011848320c600dc6e7816120463d7c030854711165b0422b849f0d4e1b34a23906680f7008c24180372532115cb6040618fae008c01b8dcf1ebe018483384590c92010c2af8b7120c61b2468085a90cf2004c0ea81d3168d01867af87d7006e008c5d58e27029e133c36a873d161a3732011c0370042008c833846d087a0184713893480c30084011906708e211b476e81ed0169008e01080371b9e01847af82492046008c2378edd175608b4713814f0daa1cf2011c06120be18ec010803700463b7405896c0804700dcb60846b20c200dc6e78f5f0492408c821802317e2387c0a780cf20c901863ec8825004210f401b8dcf1ebe008c2a8806106f6410a030c551006e373c01187d711161f643d787d1108a417c31d8021087a11bc2338edd15d24182010d05f006e373c01090670c763d7c011855100c23b7408b844900f61f443ec87d7108a1ebc4458db9026a5a8c252818909aa1bdc27e906080f7018476e8f5f0042419c01b8dcf04922eac811822d1c4e053c36a873d01610186030806ba0c600dc6e7919f2d7d0186010905f20ce463c821844514210086010902320be00dc7af84cf00c23b74035918f0d92155c82185ab20222fc43e8810f05a20ba40468fb680d701fc8c9904280c300dc6e780af0043018482f80371b9e248c76e8021088e045c221904320c2157c97682a122c20f748318e71011640447af8b710a8e1f443ec82cd0f420ca4195806b20b246c458f800727b5018601b8061029e0234713406180c23b748c9892301921b24491902317ce192c05c4061806e373c057905f00c2410c03d92ed20c501ee03090431ebe157c2a395b322c2022a030c379008700dcb6081ed1b9900de0fc8037126a00dc821809f00f63b7421e845120ce1b3424f809f00f63b7445e80372086111c030905e806f00dc42080372aaa027c0fc807b1dba3d7ca29906717561f5c44587d1108a22f4831854720be010c0b8846720c1027e04f9471013e514c8338f5f0aa201ec76e9023006e418c5ae86ad0fae222c37f955520bd027e03d8edd2086027c03f407b806a01ec00580cd20ce24e482180d3088a4de482f40d39ebe010449c817f2085033649193ef019301fc821407b806a01ec675843d08de410c020822d106d028e23580fc80ff3d7c1bc807f0146032402085f100b24c4c9e4857f2e9e547c06692a50a4a543450640cd883e12ea064c3792d79028e03f80a31db9030649a807f17a6133a05cc49d0cf9022e73881310116064483082a1206502d604f8dcc8163417c04f80b12086111c49a40b180e6373a057c1612045027e04f80412086417c22380ad845a24d204fc1f91ebe410c45e902317a6413c5f880ad0fa215d43ee8fb7013e2f0c07f9010815b410c7af81d507ae419a051c0af014602b2057c13101bd02b67af9043015e111c82f9487262502968ec906681475a742bf85f0813f0ba48218bf10fa21f740878bc305a2413c5e9905e805f10f471c92930d2d007e048808f0136007c39687210e2a1c9c2e88a0119b2178c4e28583053e142c6e292cd0bde027c27689ed0a3e125400285451de610d42148adb1b99007e2f5808f0e42007c3639490803f024439087151ee2007c8ce853d043a03ca00fc72d0d42024405287150e423dc404d822d0e4e1bdc05684ed1e36007c7f0959502d2028a00fc43d0bde13242e885831b8a4b3422a865705ae145400f90e921ae43bc01788511ef502b604880a50136020c002893d02663b7450c840b11ed0296047800302be) (ReplayFast.packedGroup 6 0xe49bc80ad007212449d084950136030c0d5819f036e3bbc0ee803b017a06e404b916d0a4102b605e80ad09260f0caac8320815b030c26681ab033e3bbc0ee80bd00724e8425186d507ea02b43858ba2815b0c6c1318399054e29d204bc4a30a421d143a3849f27420c849bc8327028218dc10a809715ee0fb406540a5833e06ac10b81dd22be055419040a3835606e436985211e361b5401d84cd124602f4127858f1b060f0c26b8822813b127c55183c301d21ae204cc5e9086502160018084804f0c54013404b87a6012a035c04d00d5025e22e85d481173d0c93d40598bd610ea027c5311f0100d603d803526f24bf49e4860300b6028c6758471009e17842f3808b1ef24d6c250404f808201ec9e4805904c24bf404d93c90a1e013c2aa90ac80f72d3c25c93c9002a016c02a80a3099a00d49bc91d10a1e164414685e12376476c141941b0f3a01ec028408b8bc2179c0458a8480e701cc02682fc80e7102447b4071a90a053406b4063a3a20044129403f927a020c01f405dae9e03e2021c005004601149d1403f82660712014c00500524bb45018045008500a600e803b000e3104014829506a6001450b803f11ee1024986403f942e3564002804d261a00f601e811e805331040038497092a4e8c9768e0b03fa125c24a838100260dfc29a843725da31047058ac1274600ec8cf8007003a5ca401f81a3142228740ab80b309ba00a4039807115c500fe7c88fa5076a369a01ec4871e3500de394925e8063001423c81ee803b0014011855d008a0dfa00dc0bb003a0efc020801d061a00cc03a801b020604041089490803b010400e809d17fe040403a8103006e00f41998030807b04ac99f4037820600fa018c01d17fe0274020803104ae2d2c865800b009a08b401e80050046025c01b80631d963fc47f28fed271e18441d887d1095601747f4406380c63eec30885b527f1018e04b856701324e3c03187d12026405c58983b7023a50b48074099876e00ec76b40638ace02749c787d1108a018c83686430f9a16b41ef84a504da10f422393a32095018e9c787d10ace16d41db803b18ca411201bc09720ee3fbc7dc901520d63b8ca1785b50c861f4406a884520a600dc21e93a32e0d01764228036807b0a144e04037a8a209b423e84a52a4a5212018c00b000a008c01d899c803b34d401d803121aa040c0208101001600741168033000a41242418a0d087a050cb834031807600be005855a803b160c01d855b0082160c01d8d350206007412b8075020200cc86a8ad7005e056417294d6805f010469a85830076040c00e802f197650942a3822d2196200c3ea87d3111e1e240188037004641045c0904a806f158c2c1822d167e0812017c0411a6a160c01d802e80630edc028402f82060074019810300ea040405d963d21962b5c86a848328c65b5430087510ac2195cb70401d80ea42f413090d52e9e32ec8d680992c1500460028035007a00e4018803700c6004414a9553003a00bc5b988d913a625fc02e81bd0149017650680b0803b00f40028039002200c414a955300c600dc8678035003a004c007805d045a09640018a7d1b0a0c8431b82e7155e10f4a2a89d312fe02941bd8a0d137902967ac904b0e060804807405d8ea600c2017c0310022018c01a9189005d00460318031006a00f401c80130022003c096840f009a0174193832100de03e4aba821d014a06840d682d92e5a082a02ec03d006204b42f0840f00c6020c0028035007a003c060849100ba02b2060c45b000a00d401e84a101ca02bc2fe96bd014215cc1e440af800a047c01140adae5a0e8ca03402f806200e414a830d000a00f4008800f154606840dd802e80c700c436a80b6806f248c018c031006a018c12f8039015a004c008833905ba361410a80ae806300d4031826704be15d40188039015a0a4414a8011006e171c985860b07d2020c060859d0a12116c6124037806a018c133825f0aea08b401c80ad052a032410a80cd006e001401e8a012aa61bca066c03500c6097c01c80ad05220324153827b04ee08541338031052a0d4c0028011001e0cc42ce86191a3a0d94551947706a2125408d8f1b146622a2064c03500c6099c01c80ad052a0a440088acf02da030601a806304ce003c12f857504564774a2a8039015a0a54002803d0022021c01b83e901065a8423580c080c700d4031818f0466003c01c80ad05220aa400980c904e236143a2816d11b5030622d80c0819300d4031818f0466003c41f91dd001e51540028035007a3732060c6970469018e03180b681734b9c5f14063807202b41488005006a00f4009800f00c60aa406b85a903ca361405c9455092a03d401140b986765a82031c039015a0a441348295000a00d401e8013001e02e437b809b06be018c0b681450db2263449583371309018e2d488db0c1a035c6c2883f23ba515482a8063277102e601c80ad05220a540028035007a004c00780b90b52236c06b8d85107e477406040b98d9205b41a0898f06ca001401a803d0022003c55181bb13123784a2c8696815b001401a803d016e02e4b6280ad0d921afc0b680c901ae08ccb6284cb12f2026c1b986e92bba036a064c0c9016e00f401a80b9015a5b140b686cf0aaa001401c8011001e15d441f810910d607ec3ce945500f6008a064c03d006a))) (q (ReplayFast.packedGroup 6 0xad44e0937b1fa5007e047806f001f07542ba800e80334ccc196401182720062007c1991882035a004c01f081e00440198003158e003c0048e1b264e482c6e280072aca06fa004c033003e0084004805d007d002600f80210022003c190840f0066095c0048749254e5b5402b95d92ae1002600f804d00f6003c01982230012128a007c033003e000c699802106365d7c160800f2c16448402a855a8043007c01980032e5a17f4008804d004e386c1458289081a031405e803925ea34cc2ad803727c234c407c8021229a05d48e2403795b6128414b839b0a55009e007801f009a00cc013840f2416000c9e480b4804f00cc023801f000617f4623972d004e012c9934027808e01940ac801f006e4d0431a803305ce103c2fe8c4700062b1cb9680110136062401384a3087a108c02c847b17ea591c1229247098d019600f8033008e000cb9691f0806f00cc023801f00065cb401b91f0808f007c2fe94ac801f011c007801f006603e40329743007d011e843805b007f00cc00f80030ab5004600f804d007e0044023806d03ee04ec10f806b188d01b601f8011003e1784207803300062fdc165813b0642048c3508947043a4d0469989230cad015e08f858b0045011e00f8033000600fc008804d081e482c11185fb01064efc8e884911f0900fe00f82c3007d002600f8033001217a420780032536095c250855b1a62120c1fe847a807f007c0238023008a10f40268033045a015c69a893d00b225fc7d78a0d007d016600f80090065015e00f80470046011401980032d79015600f8033253603e2027c2192781011e508801f0066000c99385e9008e5bec4be8bb50ab63594b1a8b430861011e00f93270bd2103c0198003008e20843c181d10b162364779967f09f9011e04c867c806f14e410e804e803f103c01b8033049e0c04036801f006600dc127812d06024c9c94d828d04c601b451c9420806f04b49938abd00da322401b8b6706e100fe73781931dad00ce01f803300da0ac4019c06f0066011c01980050f0653fa019c051007e3c6c037811f007e3c6c2fe80328097128400394ee808f326c993403f871e386c0028041009a13ba01acdf3009a2182018c6cd030900b60168007006100ceb7c8326806318b42f385e10bd234cc026822127aa45fc787974f2a7605340328eb911a649cc13c89b511760564541832717ea4e6c05b808c805b18b400e855a804303e418f8fb0803f000c012401389d6002c00b822d012a22f4a3880130efa1e0428e800506461e62009c25b278200840b1800b289a22f400f8013006200b43ab86bf010e29f407193d92e620c0a010c095117a008412d84950922548c500803e8063002ca26801f00260a7c1f38290805b096c9e0800b289a08b404a88bd003e004ca3881d5005a125c04380e3052a02241828a01245e083a016c49f0b3a075412d93c10016513445e801f002651c41488295159e022403e85c701c60c140028545077e2e22010c01f0026025400580810dea2b6ca26802d0f02125c24a80212782589c148853b0b8e03b2010d31d086a001489a8020805b002ca2686f5003e004c04396272782005a00fc013012a002c01986f5289a031c0f994350476015c02d8055009605e414787bb03c6005e00280b0802715540098017186a597402c8086802f01042a58015012a009412e825b008e007c3be80170e661e9c374807129b1005e04a877d008209742a5801f002e155412d83e1001600d40129471050e1c5c91a8079092e48bc71c85448027002c0208035012a009412e825b0aaa51c400980310eae1d242b795df2cba16f400f902b005a1a041af8521092a125c2aa81d703b2304c15782dd09620fcc3488435245e1f942a240318062016602080950f02165c35f8059076500c60058035008e021c07d80a5186a0dcc01840478142155404a9323008e30d2050c28900162f941458296812b002c047cf1b00a102362518b0d05da11ea044cadb059d01c656284d0805b026c03887790e2e0c9401683a7001e4b243bc8717064a00b40468088805b125401640898ef21c5c1928d5900b101c63bc8717064a124c044814d290a01c424b808d04ca3c6c1188986811b01c4a42814d04be5b0a044c77909261c5c1929087074d00b69938bad01061de438b872d005a1b5c1b981a90936160c3048483086202344f0402d805a1de43ae84210b1a02542b9927d0112124cb618ceb003e42ca016c08f06125b54a12857b06e600b450093230f16124401f408f81225d3c1328d93130d00b60488309011e128c016890d0942120c2f4812521ce31a450d8e1910562862047c08f003e228a048c573014100b61848091005a1c6c33b866f0ce61c3c05680a3043500b604880b30942025401640b381225d3c1848067009a124c245848314021ee40598539073e05cc05f85f1009a09946c98bee8167026c1d2809123a2001c23d40ad8e3619dc337870f08c902962b880a0801b005c0c3800c81474a3cb70409d8d92075452685710ade04da04bcbbf165d00e601c8097013a4eac096409d881a127a01cc1ab036e06e49c2819f017a09f423a80970072027407c84a10ea602b204ec0c3012e028c2504039835606dc0dc9385033e030c05e827d08ea025c01c84971936029404e80f9257e48bc058d135004502b6206862c812f) (q (ReplayFast.packedGroup 5 0x794b7b8976803b003c00e81f5001600ec0088026803b00740fa800b071a16e4012401d803a0084012c00b004900ae0059332804b4ccc026833500a10086005825e803b002c119401b800a372200cc0052039004e9358011809a001400580511b9a0064184400f8212002e00980090022010400580430ac2003c012825706020d4c03a95e7254a001401c91b10b9a029c0b280e12c62592434180e303664d9c19086a7003612bc0b5846b025d006e05388d9012e21a4054401380260104028800b008a00f2009c00b0be2003c020822d00220144002899d26265d3c58696490026019c00d83b71eca41ac1179078803741247ac904d1cde412c356861100bd004e28280631de6274c4d78aff06861ab41db802b1eb1003e02880050016006c7b2803b001d0046009942d00a20014005801b0021004e0098051001600742f8974f2c6201cc50b401da8a600ba009d45300120a541a982910082095c36682a10072059404b8b2f236258c49f940119eca003e1db8f588007000c31640078302000e0288007001217a42f385e1003a004c00186250c4e003c03e80410e9e035c2478085011615d41ba975b11de047c46f82c9092e4bdc1438d2d03d21704008935b035e3822009c01d0ab6001e026800900265d3c00380d72962436a009c5fd0042010401680032df205342f480090bce004c0258046802700b42f380210082000c2fe96f9029a17a40048013009747745fa804a802700b42bf9341004201040018d330bfa5be4b96929b045a17a4004949b01d64ec421781a9087a555c500893b0025012e0048021009a016c9e48041045a4a6c00281b5041d00b601080410006013400480f2804300b40018020805b17f401680090aaa189c03e80910b7e0dd405c917f003a035a023c00904c20a1c53a402b8aa200aa01fd2f5015d00f69d18266807305ec002804d00720cb4011403980720014b18855b061207d42ad8023254a26742868a008073156c01c96312e9e07d40269253021201043c5942500ee579c0688e9f092a124429b941902fa0c8416a863680730014011811f01c246b48d385ef021201341868149101e1fb440987b500d2059c74f81cf04d20a944e640378076501a019c5590155006e061801a804f4e94915848c803f007c212402580120a42010c00904cd007e2038a1680273dbc50690a0801f003c00986c9009a16a40058017a6c6027a009c00f009a1b240ea856f0016021c29c82ad03da40c4526804d18821a2401e84a112ca0c42007c09d03aa15bc36480870a720ab40f6801f0026003c3c180090c5d004e2ba80130b520094147825f002e14e42ab804f144e) (ReplayFast.packedGroup 4 0x500020b14011840b0009000650c80070082000c03781b5000e01fc0008052800b23dc000c00b0212030c006804d00022a1c002800b002200240c28659061a003c54485891265003e008800b00620022006c07300a10026008832700221b540068011063a00240e582f5001e042c32d8018801f0024009800e801b0034007801100121b54009c1cb27aa00ec2ad400d801e0a14000803e80130094000c00b0212004c3b486890efa07d4008800b009200240c280170e22156c192800100560e9400a800c8003004c344800b002200240c287110542000400d400980260044004800b03ea4d8c1729241003e498400e401f801607d408680dd26661a2418580110e320c9c86f86d5121207f200ec11502524002009c01d03ea471c0059333021a037400f849100260e8c002800b006e042200fc00b002219f428d401d80260014007800b2a065af200dd3a506990066028800b0032006a009c0110016013400b94a88023004c005810900760042009c013003a007c0284019877a0182009c0190052002c009826704be00cc00cc01900a200140058bcc8027002c013804d003a014407780130ab2024cb6d85a50b722392009c013003a014408f8027001600842ac800511d5009e27b801d004b00d40284021809a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41160 : (runProg 6 (evenMask 217) (s41160,get4 s41160 0) p41160).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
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
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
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
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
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
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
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
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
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
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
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
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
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
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h76 h82 h86 h88 h90 h96 h100 h102 h104 h108
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4385 u26 26) u38 38) u90 90) u102 102)
  have u81 := (R (R (R (R Z4386 u26 26) u38 38) u90 90) u102 102)
  have u33 := (R (R (R (R Z4387 u26 26) u38 38) u90 90) u102 102)
  have u97 := (R (R (R (R Z4388 u26 26) u38 38) u90 90) u102 102)
  have u12 := (R (R (R (R (R Z4970 u26 26) u38 38) u76 76) u90 90) u102 102)
  have u32 := (R (R (R (R (R Z5533 u26 26) u38 38) u90 90) u96 96) u102 102)
  have u36 := (R (R (R (R (R Z5542 u26 26) u38 38) u90 90) u100 100) u102 102)
  have u16 := (R u32 (R u15 (R u12 Z764 12) 15) 32)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s41160 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3575,(R Z7437 u104 104),(R u1 Z3 1)⟩,⟨(R (R (R Z889 u17 17) u22 22) u26 26),(R (R Z5519 u26 26) u90 90),(R (R (R Z889 u17 17) u22 22) u26 26),(R (R (R Z889 u17 17) u22 22) u26 26)⟩,⟨(R u36 Z2037 36),Z6282,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u127 Z2846 127),Z6836,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3774,Z7584,(R (R Z192 u76 76) u100 100)⟩,⟨(R u86 Z1059 86),(R (R Z5808 u38 38) u102 102),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z2214 u44 44),Z6456,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3016 u90 90),(R Z6975 u104 104),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z380,(R (R Z4823 u26 26) u90 90),(R Z7748 u104 104),Z380⟩,⟨Z1382,Z5995,Z1382,Z1382⟩,⟨Z2401,Z6598,Z2401,Z2401⟩,⟨Z3191,Z7122,Z3191,Z3191⟩⟩,⟨⟨(R u79 Z658 79),Z5221,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),Z6134,(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩,⟨Z2645,Z6738,Z2645,Z2645⟩,⟨(R u127 Z3296 127),(R Z7248 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3635,(R Z7504 u88 88),(R u1 Z37 1)⟩,⟨Z961,(R (R Z5561 u26 26) u90 90),Z961,Z961⟩,⟨Z2110,Z6338,Z2110,Z2110⟩,⟨Z2883,Z6862,Z2883,Z2883⟩⟩,⟨⟨(R u65 Z233 65),Z3842,Z7633,(R u65 Z233 65)⟩,⟨Z1142,Z5844,Z1142,Z1142⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6502,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R u127 Z3062 127),Z7024,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4889,(R Z7779 u104 104),(R u65 Z440 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z6023,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R Z2504 u104 104),(R Z6639 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3217,Z7151,Z3217,Z3217⟩⟩,⟨⟨Z703,(R (R Z5278 u38 38) u102 102),Z703,Z703⟩,⟨(R (R Z1812 u97 97) u100 100),Z6162,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R Z2694 u100 100),(R Z6755 u82 82),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3378,(R (R Z7277 u82 82) u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z88,Z3692,(R Z7523 u88 88),Z88⟩,⟨Z980,(R (R Z5621 u38 38) u102 102),Z980,Z980⟩,⟨Z2142,(R (R Z6375 u88 88) u104 104),Z2142,Z2142⟩,⟨(R u49 Z2930 49),(R Z6887 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u86 Z285 86),Z3876,(R Z7660 u104 104),(R u86 Z285 86)⟩,⟨(R u32 Z1199 32),Z5883,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2343,(R Z6544 u104 104),Z2343,Z2343⟩,⟨(R u108 Z3107 108),(R Z7050 u82 82),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5112 u26 26) u90 90),(R Z7828 u104 104),(R (R Z509 u76 76) u90 90)⟩,⟨Z1482,Z6063,Z1482,Z1482⟩,⟨(R u49 Z2542 49),Z6671,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3242 63),(R (R Z7174 u82 82) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z719,Z5307,Z719,Z719⟩,⟨(R (R u36 Z1843 36) u44 44),(R Z6198 u82 82),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u113 Z2732 113),Z6789,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3456,Z7332,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3741,(R (R Z7548 u88 88) u104 104),(R u65 Z128 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z5792 u38 38) u102 102),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2169,Z6414,Z2169,Z2169⟩,⟨(R Z2987 u26 26),(R Z6913 u82 82),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4775 u38 38) u102 102),Z7701,(R u79 Z335 79)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5963 u82 82),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2375,Z6570,Z2375,Z2375⟩,⟨(R u63 Z3140 63),(R Z7091 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u12 Z579 12),Z5175,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1536,(R Z6103 u82 82),Z1536,Z1536⟩,⟨(R Z2593 u82 82),Z6713,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 Z3263 127),(R (R Z7209 u82 82) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5474 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1923 u97 97),(R Z6230 u82 82),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u86 Z2783 86),Z6815,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3501,Z7395,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3591,Z7484,(R u1 Z9 1)⟩,⟨Z935,(R (R Z5528 u26 26) u90 90),Z935,Z935⟩,⟨(R u36 Z2048 36),Z6298,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u127 Z2852 127),Z6842,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z199 1),Z3800,Z7594,(R u1 Z199 1)⟩,⟨(R u86 Z1112 86),(R (R Z5812 u38 38) u102 102),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u108 Z2223 108),Z6462,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3023 63),Z6989,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4840 u38 38) u102 102),(R Z7753 u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1392,(R Z6002 u104 104),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6608,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3197,Z7128,Z3197,Z3197⟩⟩,⟨⟨Z671,(R (R Z5228 u26 26) u90 90),Z671,Z671⟩,⟨Z1765,Z6140,Z1765,Z1765⟩,⟨(R u36 Z2664 36),Z6742,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3320,(R Z7254 u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3654,(R Z7509 u88 88),(R u1 Z41 1)⟩,⟨(R Z967 u81 81),(R (R Z5568 u26 26) u90 90),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2116,Z6346,Z2116,Z2116⟩,⟨(R Z2906 u104 104),(R Z6868 u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z244,Z3854,Z7640,Z244⟩,⟨Z1168,Z5849,Z1168,Z1168⟩,⟨Z2302,Z6518,Z2302,Z2302⟩,⟨Z3073,Z7032,Z3073,Z3073⟩⟩,⟨⟨(R u65 Z449 65),Z5058,Z7795,(R u65 Z449 65)⟩,⟨Z1447,Z6028,Z1447,Z1447⟩,⟨(R u49 Z2514 49),(R Z6646 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3221,(R Z7156 u104 104),Z3221,Z3221⟩⟩,⟨⟨Z707,(R (R Z5282 u38 38) u102 102),Z707,Z707⟩,⟨(R Z1817 u97 97),Z6167,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R Z2698 u100 100),(R Z6760 u82 82),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3397,(R Z7287 u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3701,(R Z7528 u88 88),(R u1 Z100 1)⟩,⟨Z984,Z5644,Z984,Z984⟩,⟨Z2146,(R Z6386 u88 88),Z2146,Z2146⟩,⟨(R u113 Z2946 113),(R Z6894 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z300,Z3881,(R Z7670 u104 104),Z300⟩,⟨Z1235,Z5911,Z1235,Z1235⟩,⟨Z2348,Z6554,Z2348,Z2348⟩,⟨(R u108 Z3111 108),Z7067,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z5129 u38 38) u102 102),Z7837,(R u15 (R u12 Z518 12) 15)⟩,⟨Z1494,Z6070,Z1494,Z1494⟩,⟨(R u49 Z2546 49),Z6694,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3250 127),(R (R Z7181 u82 82) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z723,(R (R Z5418 u26 26) u90 90),Z723,Z723⟩,⟨(R (R Z1892 u33 33) u38 38),(R Z6203 u82 82),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R u113 Z2743 113),(R Z6795 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3463,Z7340,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z141,Z3747,(R Z7553 u88 88),Z141⟩,⟨Z1023,(R (R Z5796 u38 38) u102 102),Z1023,Z1023⟩,⟨(R u108 Z2174 108),Z6426,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z2991 u26 26),Z6945,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z344 79),Z4782,(R Z7712 u104 104),(R u79 Z344 79)⟩,⟨Z1343,Z5970,Z1343,Z1343⟩,⟨Z2381,(R Z6576 u104 104),Z2381,Z2381⟩,⟨(R u127 Z3154 127),Z7101,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z5184,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6110,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2607 49),Z6720,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R u63 Z3267 63),(R (R Z7214 u82 82) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z752 79),Z5485,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2002,Z6242,Z2002,Z2002⟩,⟨(R u86 Z2794 86),Z6820,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3524,(R Z7402 u88 88),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,(R (R Z7494 u88 88) u104 104),(R u65 Z20 65)⟩,⟨(R Z940 u17 17),(R (R (R (R Z5552 u26 26) u38 38) u90 90) u102 102),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2083,Z6311,Z2083,Z2083⟩,⟨Z2871,(R Z6849 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z207 1),Z3814,Z7611,(R u1 Z207 1)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R Z5816 u38 38) u102 102),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨(R u108 Z2269 108),Z6478,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u63 Z3037 63),Z6997,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z406,(R (R Z4870 u38 38) u102 102),Z7763,Z406⟩,⟨(R u32 Z1401 32),Z6008,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6619,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3209,Z7134,Z3209,Z3209⟩⟩,⟨⟨Z688,(R (R Z5238 u38 38) u102 102),Z688,Z688⟩,⟨(R u36 Z1773 36),Z6147,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2669,Z6747,Z2669,Z2669⟩,⟨Z3325,(R Z7259 u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3665,(R Z7514 u88 88),(R u1 Z45 1)⟩,⟨Z972,(R (R Z5574 u26 26) u90 90),Z972,Z972⟩,⟨Z2128,(R Z6358 u88 88),Z2128,Z2128⟩,⟨(R (R Z2910 u88 88) u104 104),Z6873,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3861,Z7646,(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1177 u88 88),Z5861,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2327,Z6530,Z2327,Z2327⟩,⟨(R Z3094 u44 44),Z7036,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z459,Z5070,Z7805,Z459⟩,⟨(R Z1468 u31 31),(R Z6035 u82 82),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u113 Z2525 113),Z6659,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3225,Z7161,Z3225,Z3225⟩⟩,⟨⟨Z711,Z5288,Z711,Z711⟩,⟨(R u36 Z1824 36),(R Z6174 u82 82),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2705 49),(R Z6765 u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3420,(R Z7292 u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3713,(R Z7535 u88 88),(R u1 Z104 1)⟩,⟨Z988,(R (R Z5673 u38 38) u102 102),Z988,Z988⟩,⟨Z2156,(R Z6395 u88 88),Z2156,Z2156⟩,⟨(R u113 Z2955 113),Z6899,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3885,Z7684,(R u15 Z315 15)⟩,⟨(R (R Z1259 u17 17) u26 26),Z5951,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2354,Z6559,Z2354,Z2354⟩,⟨Z3115,Z7081,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5160 u38 38) u102 102),Z7841,(R u79 Z550 79)⟩,⟨Z1499,Z6088,Z1499,Z1499⟩,⟨(R u49 Z2550 49),Z6702,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3254 127),(R (R Z7188 u82 82) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5424 u26 26) u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1897 u33 33),(R Z6211 u82 82),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2753,(R Z6800 u88 88),Z2753,Z2753⟩,⟨Z3488,Z7358,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z3759,(R Z7561 u88 88),(R u36 (R u12 Z159 12) 36)⟩,⟨(R (R Z1045 u17 17) u22 22),(R (R Z5800 u38 38) u102 102),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R u108 Z2178 108),Z6439,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3002,(R (R Z6952 u88 88) u104 104),Z3002,Z3002⟩⟩,⟨⟨Z354,Z4809,Z7727,Z354⟩,⟨(R Z1364 u31 31),Z5978,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2390,Z6586,Z2390,Z2390⟩,⟨(R u127 Z3165 127),(R Z7111 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z633 15),Z5209,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u32 (R Z1628 u31 31) 32),Z6118,(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨(R u113 Z2622 113),Z6727,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7228 u82 82),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5509 u26 26) u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2022,Z6254,Z2022,Z2022⟩,⟨(R u63 Z2814 63),Z6826,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3546,(R Z7409 u88 88),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3619,(R Z7500 u88 88),(R u65 Z28 65)⟩,⟨Z950,(R (R (R (R Z5556 u26 26) u38 38) u90 90) u102 102),Z950,Z950⟩,⟨(R Z2105 u33 33),(R Z6322 u104 104),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z2877,Z6854,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z225 65),Z3829,(R Z7617 u104 104),(R u65 Z225 65)⟩,⟨Z1130,Z5828,Z1130,Z1130⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6490,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u127 Z3051 127),(R Z7018 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4874 u38 38) u102 102),Z7767,(R u1 Z424 1)⟩,⟨(R u32 (R u12 Z1413 12) 32),Z6018,(R u32 (R u12 Z1413 12) 32),(R u32 (R u12 Z1413 12) 32)⟩,⟨(R Z2478 u16 16),Z6628,(R Z2478 u16 16),(R Z2478 u16 16)⟩,⟨Z3213,Z7144,Z3213,Z3213⟩⟩,⟨⟨(R Z693 u16 16),Z5244,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1808,Z6156,Z1808,Z1808⟩,⟨Z2684,(R Z6751 u82 82),Z2684,Z2684⟩,⟨Z3345,(R (R Z7272 u82 82) u104 104),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3686,(R Z7519 u88 88),(R u65 Z66 65)⟩,⟨Z976,(R (R Z5583 u26 26) u90 90),Z976,Z976⟩,⟨(R Z2134 u97 97),(R Z6367 u88 88),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u49 Z2917 49),Z6881,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z275,Z3868,Z7651,Z275⟩,⟨Z1188,Z5867,Z1188,Z1188⟩,⟨Z2331,Z6538,Z2331,Z2331⟩,⟨Z3099,(R Z7044 u82 82),Z3099,Z3099⟩⟩,⟨⟨Z503,(R (R Z5102 u26 26) u90 90),(R Z7820 u104 104),Z503⟩,⟨Z1478,Z6050,Z1478,Z1478⟩,⟨(R u113 Z2531 113),Z6664,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3229,Z7169,Z3229,Z3229⟩⟩,⟨⟨Z715,Z5295,Z715,Z715⟩,⟨(R u36 Z1831 36),(R Z6190 u82 82),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u49 Z2719 49),Z6775,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3439,(R Z7317 u88 88),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3724,(R (R Z7539 u88 88) u104 104),(R u65 Z117 65)⟩,⟨Z1005,Z5683,Z1005,Z1005⟩,⟨(R u108 Z2165 108),Z6406,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2965,(R Z6905 u82 82),Z2965,Z2965⟩⟩,⟨⟨Z323,Z4763,Z7693,Z323⟩,⟨Z1277,Z5958,Z1277,Z1277⟩,⟨Z2361,Z6564,Z2361,Z2361⟩,⟨Z3124,(R Z7086 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5164 u38 38) u102 102),Z7851,(R u79 Z557 79)⟩,⟨Z1510,Z6094,Z1510,Z1510⟩,⟨(R u113 Z2570 113),Z6707,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3258 127),(R (R Z7205 u82 82) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5434 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z6222 u82 82),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6805 u88 88),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3495,(R Z7379 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3763,(R Z7565 u88 88),(R Z188 u76 76)⟩,⟨(R u86 Z1052 86),(R (R Z5804 u38 38) u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2182,Z6448,Z2182,Z2182⟩,⟨Z3012,(R Z6958 u88 88),Z3012,Z3012⟩⟩,⟨⟨Z369,(R (R Z4818 u26 26) u90 90),Z7738,Z369⟩,⟨Z1371,Z5990,Z1371,Z1371⟩,⟨Z2397,Z6591,Z2397,Z2397⟩,⟨Z3182,Z7118,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z647 79),Z5216,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1712,Z6128,Z1712,Z1712⟩,⟨(R u113 Z2633 113),Z6733,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3291 127),(R Z7235 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R (R (R Z885 u17 17) u22 22) u26 26),(R (R Z5515 u26 26) u90 90),(R (R (R Z885 u17 17) u22 22) u26 26),(R (R (R Z885 u17 17) u22 22) u26 26)⟩,⟨(R Z2028 u104 104),(R Z6266 u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2834 127),Z6830,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3557,Z7423,Z3557,Z3557⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3578,Z7449,(R u1 Z4 1)⟩,⟨Z917,(R (R Z5520 u26 26) u90 90),Z917,Z917⟩,⟨Z2038,Z6290,Z2038,Z2038⟩,⟨(R u127 Z2847 127),Z6838,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3794,Z7589,(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1075 u81 81),(R (R Z5809 u38 38) u102 102),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u108 Z2217 108),Z6458,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3017 u90 90),Z6978,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z390,(R (R Z4825 u26 26) u90 90),(R Z7750 u104 104),Z390⟩,⟨Z1388,Z5996,Z1388,Z1388⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6599,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3194,Z7124,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5222 u26 26) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),Z6135,(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,⟨Z2647,Z6739,Z2647,Z2647⟩,⟨(R u127 Z3298 127),(R (R Z7250 u82 82) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3637,(R (R Z7505 u88 88) u104 104),(R u1 Z38 1)⟩,⟨(R Z964 u81 81),(R (R Z5562 u26 26) u90 90),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2112,Z6339,Z2112,Z2112⟩,⟨Z2884,(R Z6863 u104 104),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z237 65),Z3847,Z7634,(R u65 Z237 65)⟩,⟨Z1148,Z5845,Z1148,Z1148⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z6506 u104 104),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R u127 Z3063 127),Z7025,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4892,(R Z7781 u104 104),(R u65 Z441 65)⟩,⟨(R (R Z1444 u76 76) u90 90),Z6024,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2509 49),(R Z6640 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3218,(R Z7152 u104 104),Z3218,Z3218⟩⟩,⟨⟨Z704,(R (R Z5279 u38 38) u102 102),Z704,Z704⟩,⟨(R (R Z1813 u97 97) u100 100),Z6163,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨Z2695,(R Z6756 u82 82),Z2695,Z2695⟩,⟨Z3380,(R Z7279 u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3694,(R (R Z7524 u88 88) u104 104),(R u1 Z89 1)⟩,⟨Z981,(R (R Z5622 u38 38) u102 102),Z981,Z981⟩,⟨Z2143,(R (R Z6376 u88 88) u104 104),Z2143,Z2143⟩,⟨(R u49 Z2932 49),Z6889,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u86 Z287 86),Z3878,Z7664,(R u86 Z287 86)⟩,⟨(R u32 Z1200 32),(R Z5899 u88 88),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2344,Z6546,Z2344,Z2344⟩,⟨Z3108,(R Z7051 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z5114 u26 26) u90 90),(R Z7829 u104 104),(R Z510 u90 90)⟩,⟨Z1490,Z6064,Z1490,Z1490⟩,⟨(R u49 Z2543 49),Z6690,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z7176 u82 82),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z720,Z5308,Z720,Z720⟩,⟨(R (R u36 Z1844 36) u44 44),(R Z6199 u82 82),(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨(R u113 Z2733 113),Z6791,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3458,Z7333,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3743,(R (R Z7549 u88 88) u104 104),(R u65 Z129 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5793 u38 38) u102 102),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2170,Z6416,Z2170,Z2170⟩,⟨(R Z2988 u26 26),(R Z6915 u82 82),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z340 79),Z4777,Z7702,(R u79 Z340 79)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5964 u82 82),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2377,Z6571,Z2377,Z2377⟩,⟨(R u127 Z3151 127),(R Z7092 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z5177,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u86 Z1546 86),(R Z6104 u82 82),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2594,(R Z6714 u82 82),Z2594,Z2594⟩,⟨Z3264,(R (R Z7211 u82 82) u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5477 u38 38) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1977,(R Z6231 u82 82),Z1977,Z1977⟩,⟨(R u86 Z2788 86),Z6817,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3517,Z7396,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3596,Z7487,(R u1 Z12 1)⟩,⟨Z936,(R (R Z5529 u26 26) u90 90),Z936,Z936⟩,⟨(R u36 Z2049 36),Z6302,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2855,Z6845,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z200 1),Z3806,Z7596,(R u1 Z200 1)⟩,⟨(R u86 Z1122 86),(R (R Z5813 u38 38) u102 102),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u108 Z2224 108),(R Z6466 u104 104),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3024 63),Z6991,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4843,Z7755,(R (R Z403 u88 88) u104 104)⟩,⟨Z1393,(R Z6004 u104 104),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6614,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3200,(R Z7130 u104 104),Z3200,Z3200⟩⟩,⟨⟨Z676,(R (R Z5231 u26 26) u90 90),Z676,Z676⟩,⟨(R u36 Z1770 36),(R Z6142 u104 104),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2665,Z6744,Z2665,Z2665⟩,⟨Z3321,(R Z7255 u82 82),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3656,(R Z7510 u88 88),(R u1 Z42 1)⟩,⟨(R Z969 u81 81),(R (R Z5569 u26 26) u90 90),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2119,Z6348,Z2119,Z2119⟩,⟨(R Z2907 u88 88),Z6870,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z247,Z3858,Z7642,Z247⟩,⟨Z1171,Z5851,Z1171,Z1171⟩,⟨Z2318,Z6520,Z2318,Z2318⟩,⟨Z3082,Z7033,Z3082,Z3082⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z5059 u26 26) u90 90),(R Z7797 u104 104),(R u65 Z450 65)⟩,⟨Z1452,Z6030,Z1452,Z1452⟩,⟨(R u49 Z2515 49),(R Z6650 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3222,(R Z7157 u104 104),Z3222,Z3222⟩⟩,⟨⟨Z708,(R (R Z5283 u38 38) u102 102),Z708,Z708⟩,⟨(R u36 Z1819 36),Z6168,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2699 u100 100),(R Z6761 u82 82),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3412,(R Z7288 u82 82),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3703,(R Z7529 u88 88),(R u1 Z101 1)⟩,⟨Z985,Z5647,Z985,Z985⟩,⟨Z2153,(R Z6388 u88 88),Z2153,Z2153⟩,⟨(R u113 Z2947 113),Z6895,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3882,(R Z7671 u104 104),(R u15 Z308 15)⟩,⟨Z1247,Z5915,Z1247,Z1247⟩,⟨Z2349,Z6555,Z2349,Z2349⟩,⟨Z3112,(R Z7068 u88 88),Z3112,Z3112⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z5157 u38 38) u102 102),Z7838,(R u15 (R u12 Z519 12) 15)⟩,⟨Z1495,Z6078,Z1495,Z1495⟩,⟨(R u49 Z2547 49),Z6696,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3251 127),(R Z7184 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5419 u26 26) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1893 u33 33) u38 38),(R (R Z6206 u82 82) u104 104),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R u113 Z2744 113),(R Z6796 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3464,(R Z7346 u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3749,(R Z7554 u88 88),(R u12 Z146 12)⟩,⟨Z1037,(R (R Z5797 u38 38) u102 102),Z1037,Z1037⟩,⟨(R u108 Z2175 108),Z6434,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2992,(R Z6947 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z346 79),Z4783,(R Z7714 u104 104),(R u79 Z346 79)⟩,⟨Z1355,Z5972,Z1355,Z1355⟩,⟨Z2384,Z6578,Z2384,Z2384⟩,⟨(R u127 Z3162 127),Z7106,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z618,Z5186,Z618,Z618⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6112,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2609 49),Z6721,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R (R Z7220 u82 82) u104 104),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u79 Z754 79),Z5491,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2015,Z6244,Z2015,Z2015⟩,⟨(R u86 Z2797 86),(R Z6822 u104 104),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3525,(R (R Z7404 u88 88) u104 104),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R Z7495 u88 88),(R u65 Z21 65)⟩,⟨(R Z941 u17 17),(R (R (R (R Z5553 u26 26) u38 38) u90 90) u102 102),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2084,Z6312,Z2084,Z2084⟩,⟨Z2872,Z6850,Z2872,Z2872⟩⟩,⟨⟨(R u1 Z211 1),Z3816,(R Z7612 u104 104),(R u1 Z211 1)⟩,⟨(R u86 (R Z1127 u82 82) 86),Z5818,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u108 Z2271 108),Z6482,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3045 127),Z7000,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4871 u38 38) u102 102),Z7764,(R u1 Z411 1)⟩,⟨(R u12 Z1402 12),Z6014,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2454,Z6620,Z2454,Z2454⟩,⟨Z3210,Z7136,Z3210,Z3210⟩⟩,⟨⟨Z689,Z5239,Z689,Z689⟩,⟨(R u36 Z1774 36),Z6148,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨Z2678,(R Z6748 u82 82),Z2678,Z2678⟩,⟨Z3326,(R Z7262 u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3668,(R (R Z7515 u88 88) u104 104),(R u65 Z62 65)⟩,⟨Z973,(R (R Z5577 u26 26) u90 90),Z973,Z973⟩,⟨(R Z2130 u97 97),(R Z6362 u88 88),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R (R Z2911 u88 88) u104 104),Z6878,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3863,Z7648,(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1179 u88 88),Z5863,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2328,Z6534,Z2328,Z2328⟩,⟨(R Z3095 u44 44),(R (R Z7039 u82 82) u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z5088 u26 26) u90 90),Z7813,(R u12 Z472 12)⟩,⟨(R Z1469 u31 31),(R Z6036 u82 82),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u113 Z2526 113),Z6660,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3226,Z7162,Z3226,Z3226⟩⟩,⟨⟨Z712,Z5289,Z712,Z712⟩,⟨(R u36 Z1825 36),(R (R Z6178 u82 82) u88 88),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u49 Z2706 49),Z6767,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3433,(R Z7308 u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z113,Z3716,(R Z7536 u88 88),Z113⟩,⟨Z989,(R (R Z5676 u38 38) u102 102),Z989,Z989⟩,⟨(R Z2157 u44 44),(R Z6398 u88 88),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u113 Z2956 113),Z6900,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3886,Z7685,(R u15 Z317 15)⟩,⟨(R (R Z1260 u17 17) u26 26),Z5954,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2355,Z6560,Z2355,Z2355⟩,⟨(R u108 Z3116 108),(R Z7083 u88 88),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5161 u38 38) u102 102),Z7842,(R u79 Z551 79)⟩,⟨Z1500,Z6090,Z1500,Z1500⟩,⟨(R u49 Z2551 49),Z6703,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3255 127),(R (R Z7202 u82 82) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R (R u15 Z741 15) u16 16) u31 31),(R (R Z5427 u26 26) u90 90),(R (R (R u15 Z741 15) u16 16) u31 31),(R (R (R u15 Z741 15) u16 16) u31 31)⟩,⟨Z1911,(R Z6218 u82 82),Z1911,Z1911⟩,⟨(R Z2774 u38 38),(R Z6802 u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3489,Z7359,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z3760,(R Z7562 u88 88),(R u36 (R u12 Z161 12) 36)⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R Z5801 u38 38) u102 102),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2179,Z6440,Z2179,Z2179⟩,⟨Z3003,(R Z6953 u88 88),Z3003,Z3003⟩⟩,⟨⟨Z357,Z4810,Z7729,Z357⟩,⟨(R Z1366 u31 31),Z5982,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2393,Z6587,Z2393,Z2393⟩,⟨(R u127 Z3166 127),Z7112,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z634 15),Z5210,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u32 (R (R Z1629 u16 16) u31 31) 32),Z6120,(R u32 (R (R Z1629 u16 16) u31 31) 32),(R u32 (R (R Z1629 u16 16) u31 31) 32)⟩,⟨(R u113 Z2623 113),Z6729,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3272 63),(R Z7229 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z788 79),(R (R (R (R Z5512 u26 26) u38 38) u90 90) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2024 u104 104),Z6255,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2815 63),Z6827,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3547,(R Z7410 u88 88),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3620,(R Z7501 u88 88),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z951,(R (R (R (R Z5557 u26 26) u38 38) u90 90) u102 102),Z951,Z951⟩,⟨(R Z2107 u33 33),Z6326,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2878,Z6855,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z226 65),Z3830,Z7622,(R u65 Z226 65)⟩,⟨Z1135,Z5837,Z1135,Z1135⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6494,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R u127 Z3056 127),(R Z7019 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4875 u38 38) u102 102),Z7768,(R u1 Z426 1)⟩,⟨Z1429,Z6019,Z1429,Z1429⟩,⟨(R (R Z2479 u16 16) u44 44),(R Z6630 u104 104),(R (R Z2479 u16 16) u44 44),(R (R Z2479 u16 16) u44 44)⟩,⟨Z3214,(R Z7145 u104 104),Z3214,Z3214⟩⟩,⟨⟨(R Z694 u16 16),Z5245,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1809,Z6158,Z1809,Z1809⟩,⟨Z2686,(R Z6752 u82 82),Z2686,Z2686⟩,⟨Z3372,(R (R Z7274 u82 82) u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3689,(R Z7520 u88 88),(R u65 Z68 65)⟩,⟨Z977,(R (R Z5585 u26 26) u90 90),Z977,Z977⟩,⟨(R Z2135 u97 97),(R Z6368 u88 88),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u49 Z2920 49),Z6882,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u86 Z276 86),Z3873,(R Z7653 u104 104),(R u86 Z276 86)⟩,⟨(R u32 Z1190 32),Z5872,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2338,Z6539,Z2338,Z2338⟩,⟨(R u108 Z3100 108),(R (R Z7046 u82 82) u104 104),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5103 u26 26) u90 90),(R Z7821 u104 104),(R (R Z506 u76 76) u90 90)⟩,⟨Z1479,Z6054,Z1479,Z1479⟩,⟨(R u113 Z2534 113),Z6666,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3233 63),Z7170,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z716,Z5297,Z716,Z716⟩,⟨(R u36 Z1834 36),(R Z6194 u82 82),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2724,Z6776,Z2724,Z2724⟩,⟨Z3452,(R Z7318 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3735,(R Z7542 u88 88),(R u65 Z118 65)⟩,⟨Z1006,(R (R Z5789 u38 38) u102 102),Z1006,Z1006⟩,⟨(R u108 Z2166 108),Z6410,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2966,(R Z6906 u82 82),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z328 79),Z4769,Z7694,(R u79 Z328 79)⟩,⟨Z1280,Z5959,Z1280,Z1280⟩,⟨Z2364,Z6566,Z2364,Z2364⟩,⟨(R u63 Z3125 63),(R Z7087 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z562 u76 76),Z5167,Z7852,(R Z562 u76 76)⟩,⟨(R u32 Z1516 32),Z6098,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2572 113),Z6708,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3259 127),(R (R Z7206 u82 82) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z745 79),Z5440,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z6224 u82 82),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6806,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3496,(R Z7380 u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3765,(R Z7566 u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨(R u86 Z1053 86),(R (R Z5805 u38 38) u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2187,Z6450,Z2187,Z2187⟩,⟨(R Z3013 u90 90),Z6961,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z372,(R (R Z4819 u26 26) u90 90),Z7740,Z372⟩,⟨Z1375,Z5991,Z1375,Z1375⟩,⟨(R Z2398 u102 102),Z6592,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3184,Z7119,Z3184,Z3184⟩⟩,⟨⟨(R u79 Z648 79),Z5218,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1737 u33 33) u38 38),Z6130,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u113 Z2634 113),(R Z6734 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3292 127),(R (R Z7241 u82 82) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R (R (R Z886 u17 17) u22 22) u26 26),(R (R Z5516 u26 26) u90 90),(R (R (R Z886 u17 17) u22 22) u26 26),(R (R (R Z886 u17 17) u22 22) u26 26)⟩,⟨Z2029,Z6270,Z2029,Z2029⟩,⟨(R u127 Z2837 127),(R Z6832 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3560,Z7424,Z3560,Z3560⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3579,(R Z7468 u104 104),(R u1 Z5 1)⟩,⟨Z922,(R (R (R (R Z5523 u26 26) u38 38) u90 90) u102 102),Z922,Z922⟩,⟨Z2040,Z6292,Z2040,Z2040⟩,⟨(R u127 Z2849 127),Z6839,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z194,Z3795,(R Z7590 u104 104),Z194⟩,⟨(R u86 Z1110 86),(R (R Z5810 u38 38) u102 102),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u108 Z2218 108),Z6459,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3018,(R Z6985 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4829 u38 38) u102 102),(R Z7751 u104 104),(R Z400 u88 88)⟩,⟨Z1389,Z5998,Z1389,Z1389⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6600,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3195,Z7125,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5223 u26 26) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1762 u97 97) u100 100),Z6136,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R u36 Z2655 36),Z6740,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨(R Z3316 u96 96),(R Z7251 u82 82),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3639,(R Z7506 u88 88),(R u1 Z39 1)⟩,⟨(R Z965 u81 81),(R (R Z5563 u26 26) u90 90),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2113,Z6340,Z2113,Z2113⟩,⟨Z2886,(R Z6865 u104 104),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z238 65),Z3848,(R Z7636 u104 104),(R u65 Z238 65)⟩,⟨(R Z1153 u31 31),Z5846,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2295,(R Z6508 u104 104),Z2295,Z2295⟩,⟨Z3068,Z7026,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z446 65),Z4893,Z7783,(R u65 Z446 65)⟩,⟨(R (R Z1445 u76 76) u96 96),Z6026,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u49 Z2510 49),(R Z6642 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3219,(R Z7154 u104 104),Z3219,Z3219⟩⟩,⟨⟨Z705,(R (R Z5280 u38 38) u102 102),Z705,Z705⟩,⟨(R (R Z1814 u97 97) u100 100),Z6164,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R Z2696 u100 100),(R (R Z6757 u82 82) u104 104),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3382,(R Z7280 u82 82),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3697,(R Z7525 u88 88),(R u1 Z91 1)⟩,⟨Z982,(R (R Z5623 u38 38) u102 102),Z982,Z982⟩,⟨Z2144,(R Z6378 u88 88),Z2144,Z2144⟩,⟨(R u113 Z2940 113),Z6890,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u86 Z290 86),Z3879,(R Z7667 u104 104),(R u86 Z290 86)⟩,⟨(R u32 Z1202 32),Z5903,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2345,Z6547,Z2345,Z2345⟩,⟨(R u108 Z3109 108),(R Z7052 u82 82),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5118 u38 38) u102 102),(R Z7831 u104 104),(R (R Z511 u76 76) u90 90)⟩,⟨Z1491,Z6066,Z1491,Z1491⟩,⟨(R u49 Z2544 49),Z6691,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3248 127),(R Z7177 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z721,Z5310,Z721,Z721⟩,⟨Z1871,(R Z6200 u82 82),Z1871,Z1871⟩,⟨(R u113 Z2738 113),Z6792,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3460,Z7334,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3745,(R (R Z7550 u88 88) u104 104),(R u65 Z130 65)⟩,⟨(R Z1021 u88 88),(R (R Z5794 u38 38) u102 102),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2172,Z6418,Z2172,Z2172⟩,⟨(R Z2989 u26 26),(R Z6916 u82 82),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z341 79),Z4780,Z7704,(R u79 Z341 79)⟩,⟨(R Z1287 u81 81),Z5966,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2378,Z6572,Z2378,Z2378⟩,⟨(R u127 Z3152 127),(R Z7093 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z5178,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R (R Z1549 u90 90) u96 96),Z6106,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2597 49),(R Z6717 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3265 63),(R (R Z7212 u82 82) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5478 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1978,(R Z6232 u82 82),Z1978,Z1978⟩,⟨Z2790,Z6818,Z2790,Z2790⟩,⟨Z3519,(R Z7398 u88 88),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3613,(R Z7489 u88 88),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z938 u17 17),(R (R Z5531 u26 26) u90 90),(R Z938 u17 17),(R Z938 u17 17)⟩,⟨Z2050,Z6306,Z2050,Z2050⟩,⟨Z2859,Z6847,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z201 1),Z3810,(R Z7598 u104 104),(R u1 Z201 1)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R Z5814 u38 38) u102 102),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2229,(R Z6468 u104 104),Z2229,Z2229⟩,⟨(R u63 Z3025 63),(R Z6994 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4868 u38 38) u102 102),Z7756,(R (R Z404 u88 88) u104 104)⟩,⟨Z1394,Z6006,Z1394,Z1394⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6616,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3201,Z7131,Z3201,Z3201⟩⟩,⟨⟨Z677,(R (R Z5232 u26 26) u90 90),Z677,Z677⟩,⟨(R u36 Z1771 36),(R Z6144 u104 104),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u36 Z2666 36),Z6745,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3323,(R Z7256 u82 82),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3661,(R Z7511 u88 88),(R u1 Z43 1)⟩,⟨Z970,(R (R Z5571 u26 26) u90 90),Z970,Z970⟩,⟨Z2121,(R Z6350 u88 88),Z2121,Z2121⟩,⟨(R (R Z2908 u88 88) u104 104),Z6871,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R Z268 u22 22),Z3859,Z7643,(R Z268 u22 22)⟩,⟨Z1174,Z5853,Z1174,Z1174⟩,⟨Z2319,Z6522,Z2319,Z2319⟩,⟨Z3086,Z7034,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5064 u38 38) u102 102),(R Z7799 u104 104),(R u65 Z452 65)⟩,⟨Z1464,Z6032,Z1464,Z1464⟩,⟨(R u49 Z2518 49),(R Z6652 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3223,Z7159,Z3223,Z3223⟩⟩,⟨⟨Z709,(R (R Z5284 u38 38) u102 102),Z709,Z709⟩,⟨(R u36 Z1821 36),(R Z6170 u82 82),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2700,(R Z6762 u82 82),Z2700,Z2700⟩,⟨Z3417,(R Z7290 u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3704,(R Z7530 u88 88),(R u1 Z102 1)⟩,⟨Z986,Z5649,Z986,Z986⟩,⟨Z2154,(R Z6390 u88 88),Z2154,Z2154⟩,⟨(R u113 Z2952 113),Z6897,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3883,(R Z7672 u104 104),(R u15 Z309 15)⟩,⟨Z1248,Z5931,Z1248,Z1248⟩,⟨Z2351,Z6556,Z2351,Z2351⟩,⟨(R u108 Z3113 108),Z7071,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z5158 u38 38) u102 102),Z7839,(R u15 Z530 15)⟩,⟨Z1496,Z6079,Z1496,Z1496⟩,⟨(R u49 Z2548 49),Z6698,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3252 127),(R Z7185 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R (R Z5422 u26 26) u38 38) u90 90) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1894 u33 33) u38 38),(R (R Z6208 u82 82) u104 104),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R u113 Z2745 113),(R Z6797 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3465,Z7350,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z3756,(R Z7555 u88 88),(R u36 (R u12 Z150 12) 36)⟩,⟨Z1038,(R (R Z5798 u38 38) u102 102),Z1038,Z1038⟩,⟨(R u108 Z2176 108),Z6436,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2994,(R Z6948 u88 88),Z2994,Z2994⟩⟩,⟨⟨Z349,Z4800,(R Z7715 u104 104),Z349⟩,⟨Z1356,(R Z5974 u88 88),Z1356,Z1356⟩,⟨Z2386,Z6579,Z2386,Z2386⟩,⟨(R u127 Z3163 127),Z7107,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z621 15),Z5189,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u32 Z1617 32),(R Z6114 u88 88),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u49 Z2610 49),(R Z6724 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3269 63),(R Z7226 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z755 79),Z5503,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2016,Z6246,Z2016,Z2016⟩,⟨(R Z2800 u102 102),Z6823,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3536,(R Z7405 u88 88),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3617,(R Z7498 u88 88),(R u65 Z24 65)⟩,⟨Z948,(R (R (R (R Z5554 u26 26) u38 38) u90 90) u102 102),Z948,Z948⟩,⟨Z2102,Z6314,Z2102,Z2102⟩,⟨Z2874,Z6852,Z2874,Z2874⟩⟩,⟨⟨(R u1 Z213 1),Z3817,(R Z7614 u104 104),(R u1 Z213 1)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),Z5825,(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨(R u108 Z2274 108),Z6484,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3049 127),Z7012,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4872 u38 38) u102 102),Z7765,(R u1 Z414 1)⟩,⟨(R u12 Z1404 12),Z6015,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R Z2475 u44 44),Z6622,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3211,(R Z7138 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z690,Z5240,Z690,Z690⟩,⟨Z1783,Z6154,Z1783,Z1783⟩,⟨Z2680,(R Z6749 u82 82),Z2680,Z2680⟩,⟨Z3327,(R (R Z7265 u82 82) u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3670,(R Z7516 u88 88),(R u65 Z63 65)⟩,⟨Z974,(R (R Z5578 u26 26) u90 90),Z974,Z974⟩,⟨(R Z2131 u97 97),(R Z6363 u88 88),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z2912,Z6879,Z2912,Z2912⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3864,Z7649,(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1180 u88 88),Z5865,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2329,Z6535,Z2329,Z2329⟩,⟨(R Z3096 u44 44),(R Z7042 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z484 u26 26),Z5095,Z7816,(R Z484 u26 26)⟩,⟨(R Z1470 u31 31),Z6042,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2527 113),Z6662,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3227,Z7167,Z3227,Z3227⟩⟩,⟨⟨Z713,Z5292,Z713,Z713⟩,⟨(R u36 Z1828 36),(R Z6182 u82 82),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2707 49),Z6768,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3434,(R Z7310 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3718,(R Z7537 u88 88),(R u65 Z115 65)⟩,⟨Z990,(R (R Z5677 u38 38) u102 102),Z990,Z990⟩,⟨(R u108 Z2163 108),(R Z6399 u88 88),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u113 Z2958 113),(R (R Z6903 u82 82) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4754 u26 26) u90 90),Z7688,(R u15 Z318 15)⟩,⟨Z1273,Z5955,Z1273,Z1273⟩,⟨Z2358,Z6562,Z2358,Z2358⟩,⟨(R u108 Z3117 108),(R Z7084 u88 88),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5162 u38 38) u102 102),Z7849,(R u79 Z555 79)⟩,⟨(R u32 Z1503 32),Z6091,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u113 Z2568 113),Z6704,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3256 127),(R (R Z7203 u82 82) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5428 u26 26) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1912,(R Z6219 u82 82),Z1912,Z1912⟩,⟨(R Z2775 u22 22),(R Z6803 u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3491,Z7367,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z173,Z3761,(R Z7563 u88 88),Z173⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R Z5802 u38 38) u102 102),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2180,Z6442,Z2180,Z2180⟩,⟨Z3005,(R Z6955 u88 88),Z3005,Z3005⟩⟩,⟨⟨Z365,(R (R Z4813 u26 26) u90 90),(R Z7734 u104 104),Z365⟩,⟨Z1369,Z5984,Z1369,Z1369⟩,⟨(R Z2395 u102 102),Z6588,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3175,Z7114,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5213 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u32 (R (R Z1630 u16 16) u31 31) 32),Z6122,(R u32 (R (R Z1630 u16 16) u31 31) 32),(R u32 (R (R Z1630 u16 16) u31 31) 32)⟩,⟨(R u113 Z2624 113),Z6730,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R (R Z7231 u82 82) u104 104),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z5513 u26 26) u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2025 u104 104),Z6256,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z2824 63),Z6828,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3553,Z7413,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3632,(R Z7502 u88 88),Z35⟩,⟨Z952,(R (R (R (R Z5558 u26 26) u38 38) u90 90) u102 102),Z952,Z952⟩,⟨(R Z2108 u33 33),Z6334,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z2880,Z6857,Z2880,Z2880⟩⟩,⟨⟨(R u65 Z227 65),Z3831,Z7631,(R u65 Z227 65)⟩,⟨Z1136,Z5838,Z1136,Z1136⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6495,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R u127 Z3057 127),(R Z7021 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4883,(R Z7776 u104 104),(R u65 Z434 65)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z6020,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u108 Z2492 108),(R Z6632 u104 104),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3215,Z7149,Z3215,Z3215⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z5249 u38 38) u102 102),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1810,Z6159,Z1810,Z1810⟩,⟨Z2688,(R Z6753 u82 82),Z2688,Z2688⟩,⟨Z3375,(R (R Z7275 u82 82) u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3690,(R Z7521 u88 88),(R u65 Z70 65)⟩,⟨Z978,(R (R Z5618 u38 38) u102 102),Z978,Z978⟩,⟨Z2136,(R Z6370 u88 88),Z2136,Z2136⟩,⟨(R u49 Z2921 49),Z6883,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u86 Z281 86),Z3874,Z7657,(R u86 Z281 86)⟩,⟨(R u32 Z1191 32),Z5875,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2340,Z6540,Z2340,Z2340⟩,⟨Z3101,(R Z7047 u82 82),Z3101,Z3101⟩⟩,⟨⟨(R Z507 u76 76),(R (R (R (R Z5106 u26 26) u38 38) u90 90) u102 102),(R Z7822 u104 104),(R Z507 u76 76)⟩,⟨Z1480,Z6058,Z1480,Z1480⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z6667,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨(R u63 Z3235 63),Z7171,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z717,Z5300,Z717,Z717⟩,⟨(R u36 Z1837 36),(R Z6195 u82 82),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2727 113),Z6777,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3454,(R Z7319 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3737,(R Z7545 u88 88),(R u65 Z126 65)⟩,⟨Z1016,(R (R Z5790 u38 38) u102 102),Z1016,Z1016⟩,⟨Z2167,Z6411,Z2167,Z2167⟩,⟨Z2977,(R Z6907 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4770 u26 26) u90 90),Z7696,(R u79 Z331 79)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5960,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2367,Z6567,Z2367,Z2367⟩,⟨(R u63 Z3127 63),(R (R Z7088 u88 88) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u12 Z567 12),Z5173,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u86 Z1534 86),Z6099,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2573 113),Z6710,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3260 127),(R (R Z7207 u82 82) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5445 u38 38) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z6226 u82 82),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6808,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3498,Z7392,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3769,Z7577,(R Z190 u100 100)⟩,⟨(R u86 Z1057 86),(R (R Z5806 u38 38) u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2189,Z6454,Z2189,Z2189⟩,⟨(R Z3014 u90 90),Z6970,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4820 u26 26) u90 90),Z7744,(R Z377 u16 16)⟩,⟨Z1376,Z5992,Z1376,Z1376⟩,⟨(R Z2399 u102 102),Z6594,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3188,Z7120,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z656 79),Z5219,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1758,Z6131,Z1758,Z1758⟩,⟨(R u113 Z2635 113),Z6735,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3293 127),(R Z7244 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R (R Z887 u17 17) u22 22),(R (R Z5517 u26 26) u90 90),(R (R Z887 u17 17) u22 22),(R (R Z887 u17 17) u22 22)⟩,⟨(R u36 Z2035 36),Z6272,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u127 Z2840 127),Z6833,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3561,(R Z7427 u104 104),Z3561,Z3561⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3589,(R Z7470 u104 104),(R u1 Z8 1)⟩,⟨Z934,(R (R Z5525 u26 26) u90 90),Z934,Z934⟩,⟨(R u36 Z2047 36),(R Z6294 u88 88),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u127 Z2850 127),(R Z6841 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z195 1),Z3799,Z7591,(R u1 Z195 1)⟩,⟨(R u86 Z1111 86),(R (R Z5811 u38 38) u102 102),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u108 Z2219 108),Z6460,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3019 63),Z6988,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z401 u104 104),Z4835,(R Z7752 u104 104),(R Z401 u104 104)⟩,⟨Z1390,Z6000,Z1390,Z1390⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6604 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3196,Z7126,Z3196,Z3196⟩⟩,⟨⟨Z669,(R (R (R (R Z5226 u26 26) u38 38) u90 90) u102 102),Z669,Z669⟩,⟨(R (R Z1763 u97 97) u102 102),Z6138,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u36 Z2661 36),(R Z6741 u104 104),(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3317,(R Z7253 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3641,(R Z7508 u88 88),(R u1 Z40 1)⟩,⟨(R Z966 u81 81),(R (R Z5567 u26 26) u90 90),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2115,Z6342,Z2115,Z2115⟩,⟨Z2896,(R Z6866 u104 104),Z2896,Z2896⟩⟩,⟨⟨(R u65 Z239 65),Z3849,Z7639,(R u65 Z239 65)⟩,⟨Z1167,Z5847,Z1167,Z1167⟩,⟨Z2300,Z6510,Z2300,Z2300⟩,⟨Z3071,Z7031,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z447 65),Z4898,Z7784,(R u65 Z447 65)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z6027,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2511 49),(R Z6644 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3220,(R Z7155 u104 104),Z3220,Z3220⟩⟩,⟨⟨Z706,(R (R Z5281 u38 38) u102 102),Z706,Z706⟩,⟨(R (R Z1815 u97 97) u100 100),Z6166,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R Z2697 u100 100),(R Z6758 u82 82),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3395,(R Z7281 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3699,(R Z7527 u88 88),(R u1 Z92 1)⟩,⟨Z983,(R (R Z5624 u38 38) u102 102),Z983,Z983⟩,⟨Z2145,(R Z6379 u88 88),Z2145,Z2145⟩,⟨(R u113 Z2943 113),Z6891,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3880,(R Z7669 u104 104),(R Z295 u102 102)⟩,⟨(R Z1205 u22 22),Z5907,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2347,Z6548,Z2347,Z2347⟩,⟨Z3110,Z7057,Z3110,Z3110⟩⟩,⟨⟨Z512,Z5124,(R Z7832 u104 104),Z512⟩,⟨Z1492,Z6067,Z1492,Z1492⟩,⟨(R u49 Z2545 49),Z6692,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3249 127),(R Z7178 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z722,Z5311,Z722,Z722⟩,⟨Z1891,(R Z6202 u82 82),Z1891,Z1891⟩,⟨(R u113 Z2739 113),(R Z6794 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3462,(R Z7336 u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z139,Z3746,(R (R Z7551 u88 88) u104 104),Z139⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z5795 u38 38) u102 102),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u108 Z2173 108),(R Z6422 u104 104),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z2990 u26 26),Z6931,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z343 79),Z4781,(R Z7705 u104 104),(R u79 Z343 79)⟩,⟨Z1341,Z5968,Z1341,Z1341⟩,⟨Z2380,(R Z6574 u104 104),Z2380,Z2380⟩,⟨(R u127 Z3153 127),(R Z7094 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z5183,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6108,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2598 49),Z6719,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3266 63),(R (R Z7213 u82 82) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5479 u38 38) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2001,(R Z6238 u88 88),Z2001,Z2001⟩,⟨(R u86 Z2792 86),Z6819,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3521,(R Z7401 u88 88),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R Z7491 u88 88),(R u65 Z19 65)⟩,⟨(R Z939 u17 17),(R (R (R (R Z5551 u26 26) u38 38) u90 90) u102 102),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R Z2054 u38 38),Z6310,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2860,Z6848,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z206 1),Z3813,Z7604,(R u1 Z206 1)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R Z5815 u38 38) u102 102),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2241,Z6470,Z2241,Z2241⟩,⟨(R u63 Z3035 63),Z6995,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4869 u38 38) u102 102),Z7758,(R (R Z405 u88 88) u104 104)⟩,⟨(R u32 (R u12 Z1400 12) 32),Z6007,(R u32 (R u12 Z1400 12) 32),(R u32 (R u12 Z1400 12) 32)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6618,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3208,Z7133,Z3208,Z3208⟩⟩,⟨⟨Z678,(R (R Z5234 u26 26) u90 90),Z678,Z678⟩,⟨(R u36 Z1772 36),Z6146,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u36 Z2667 36),Z6746,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3324,(R (R Z7258 u82 82) u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3663,(R Z7512 u88 88),(R u1 Z44 1)⟩,⟨Z971,(R (R Z5573 u26 26) u90 90),Z971,Z971⟩,⟨Z2125,(R Z6354 u88 88),Z2125,Z2125⟩,⟨(R (R Z2909 u88 88) u104 104),Z6872,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R Z269 u38 38),Z3860,(R Z7645 u104 104),(R Z269 u38 38)⟩,⟨(R Z1176 u88 88),Z5855,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2326,Z6526,Z2326,Z2326⟩,⟨(R Z3092 u44 44),Z7035,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z455,Z5066,(R Z7802 u104 104),Z455⟩,⟨Z1465,(R Z6034 u82 82),Z1465,Z1465⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z6658,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨Z3224,Z7160,Z3224,Z3224⟩⟩,⟨⟨Z710,Z5285,Z710,Z710⟩,⟨(R u36 Z1822 36),(R Z6172 u82 82),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2701 49),(R Z6763 u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3418,(R Z7291 u82 82),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3706,(R (R Z7532 u88 88) u104 104),(R u1 Z103 1)⟩,⟨Z987,Z5651,Z987,Z987⟩,⟨Z2155,(R Z6394 u88 88),Z2155,Z2155⟩,⟨(R u113 Z2953 113),Z6898,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3884,Z7677,(R u15 Z314 15)⟩,⟨(R (R Z1256 u17 17) u26 26),Z5943,(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨Z2352,Z6558,Z2352,Z2352⟩,⟨(R u108 Z3114 108),Z7078,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5159 u38 38) u102 102),Z7840,(R u15 Z531 15)⟩,⟨Z1497,Z6086,Z1497,Z1497⟩,⟨(R u49 Z2549 49),Z6700,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3253 127),(R Z7186 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5423 u26 26) u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1896 u33 33) u38 38),(R Z6210 u82 82),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨Z2750,(R (R Z6799 u88 88) u104 104),Z2750,Z2750⟩,⟨Z3467,(R Z7355 u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3758,(R Z7556 u88 88),(R u12 Z158 12)⟩,⟨(R (R Z1044 u17 17) u22 22),(R (R Z5799 u38 38) u102 102),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨(R u108 Z2177 108),Z6438,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2997,(R Z6949 u88 88),Z2997,Z2997⟩⟩,⟨⟨Z353,(R (R Z4804 u38 38) u102 102),(R Z7717 u104 104),Z353⟩,⟨(R Z1362 u31 31),(R Z5976 u88 88),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2387,Z6580,Z2387,Z2387⟩,⟨(R u127 Z3164 127),Z7108,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5208 u26 26) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u32 (R (R Z1627 u16 16) u31 31) 32),(R Z6116 u88 88),(R u32 (R (R Z1627 u16 16) u31 31) 32),(R u32 (R (R Z1627 u16 16) u31 31) 32)⟩,⟨(R u113 Z2621 113),Z6725,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3270 63),(R Z7227 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z757 79),Z5507,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2019,Z6248,Z2019,Z2019⟩,⟨Z2806,Z6825,Z2806,Z2806⟩,⟨Z3542,(R Z7408 u88 88),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3618,(R Z7499 u88 88),(R u65 Z25 65)⟩,⟨Z949,(R (R (R (R Z5555 u26 26) u38 38) u90 90) u102 102),Z949,Z949⟩,⟨(R Z2104 u33 33),Z6318,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2875,Z6853,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z221 65),Z3823,(R Z7615 u104 104),(R u65 Z221 65)⟩,⟨Z1129,Z5827,Z1129,Z1129⟩,⟨(R u108 Z2280 108),Z6486,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u127 Z3050 127),(R Z7016 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4873 u38 38) u102 102),Z7766,(R u1 Z415 1)⟩,⟨(R u32 (R u12 Z1411 12) 32),Z6016,(R u32 (R u12 Z1411 12) 32),(R u32 (R u12 Z1411 12) 32)⟩,⟨(R (R Z2477 u16 16) u44 44),Z6626,(R (R Z2477 u16 16) u44 44),(R (R Z2477 u16 16) u44 44)⟩,⟨Z3212,Z7142,Z3212,Z3212⟩⟩,⟨⟨Z691,Z5243,Z691,Z691⟩,⟨Z1785,Z6155,Z1785,Z1785⟩,⟨Z2682,(R (R Z6750 u82 82) u88 88),Z2682,Z2682⟩,⟨Z3342,(R Z7270 u82 82),Z3342,Z3342⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3683,(R Z7518 u88 88),(R u65 Z65 65)⟩,⟨Z975,(R (R Z5581 u26 26) u90 90),Z975,Z975⟩,⟨(R Z2133 u97 97),(R Z6366 u88 88),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u49 Z2914 49),Z6880,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3866,Z7650,(R (R Z273 u22 22) u38 38)⟩,⟨(R u32 Z1187 32),Z5866,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2330,Z6536,Z2330,Z2330⟩,⟨(R Z3097 u44 44),(R Z7043 u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z492,Z5099,(R Z7819 u104 104),Z492⟩,⟨(R Z1471 u31 31),(R Z6046 u88 88),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2530 113),Z6663,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3228,Z7168,Z3228,Z3228⟩⟩,⟨⟨Z714,Z5294,Z714,Z714⟩,⟨(R u36 Z1830 36),(R Z6186 u82 82),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u49 Z2713 49),(R Z6772 u104 104),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3437,(R (R Z7313 u88 88) u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3719,(R Z7538 u88 88),(R u65 Z116 65)⟩,⟨Z1004,(R (R Z5678 u38 38) u102 102),Z1004,Z1004⟩,⟨(R u108 Z2164 108),Z6402,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2961,(R Z6904 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4759 u38 38) u102 102),(R Z7690 u104 104),(R u15 Z320 15)⟩,⟨Z1274,Z5956,Z1274,Z1274⟩,⟨Z2360,Z6563,Z2360,Z2360⟩,⟨Z3119,(R Z7085 u88 88),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5163 u38 38) u102 102),Z7850,(R u79 Z556 79)⟩,⟨(R u32 Z1504 32),Z6092,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u113 Z2569 113),Z6706,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3257 127),(R (R Z7204 u82 82) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5430 u26 26) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1913,(R Z6220 u82 82),Z1913,Z1913⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6804 u88 88),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3493,(R Z7377 u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z179,Z3762,(R Z7564 u88 88),Z179⟩,⟨(R u86 Z1051 86),(R (R Z5803 u38 38) u102 102),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2181,Z6446,Z2181,Z2181⟩,⟨Z3008,(R Z6956 u88 88),Z3008,Z3008⟩⟩,⟨⟨Z366,(R (R (R (R Z4817 u26 26) u38 38) u90 90) u102 102),Z7735,Z366⟩,⟨Z1370,Z5988,Z1370,Z1370⟩,⟨(R Z2396 u102 102),Z6590,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3177,Z7117,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z646 79),Z5215,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u32 (R (R Z1631 u16 16) u31 31) 32),Z6126,(R u32 (R (R Z1631 u16 16) u31 31) 32),(R u32 (R (R Z1631 u16 16) u31 31) 32)⟩,⟨(R u113 Z2632 113),(R Z6731 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7234 u82 82),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z5514 u26 26) u90 90),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R Z2027 u104 104),Z6264,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z2826 63),Z6829,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3555,Z7422,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3633,(R Z7503 u88 88),(R u1 Z36 1)⟩,⟨Z960,(R (R Z5560 u26 26) u90 90),Z960,Z960⟩,⟨(R Z2109 u33 33),Z6336,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨Z2881,Z6859,Z2881,Z2881⟩⟩,⟨⟨(R u65 Z232 65),Z3832,Z7632,(R u65 Z232 65)⟩,⟨Z1141,Z5843,Z1141,Z1141⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6498,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u127 Z3061 127),Z7023,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4884,(R Z7778 u104 104),(R u65 Z437 65)⟩,⟨(R (R Z1442 u90 90) u96 96),Z6022,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u108 Z2493 108),(R Z6638 u104 104),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3216,Z7150,Z3216,Z3216⟩⟩,⟨⟨Z702,(R (R Z5277 u38 38) u102 102),Z702,Z702⟩,⟨Z1811,Z6160,Z1811,Z1811⟩,⟨Z2691,(R Z6754 u82 82),Z2691,Z2691⟩,⟨Z3376,(R (R Z7276 u82 82) u104 104),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3691,(R Z7522 u88 88),(R Z87 u82 82)⟩,⟨Z979,(R (R Z5619 u38 38) u102 102),Z979,Z979⟩,⟨Z2141,(R (R Z6374 u88 88) u104 104),Z2141,Z2141⟩,⟨(R u49 Z2927 49),(R Z6884 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z284,Z3875,Z7659,Z284⟩,⟨Z1192,Z5879,Z1192,Z1192⟩,⟨Z2342,(R Z6542 u104 104),Z2342,Z2342⟩,⟨(R u108 Z3105 108),(R Z7049 u82 82),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5111 u26 26) u90 90),(R Z7827 u104 104),(R (R Z508 u76 76) u90 90)⟩,⟨Z1481,Z6062,Z1481,Z1481⟩,⟨Z2541,Z6670,Z2541,Z2541⟩,⟨(R u63 Z3241 63),Z7172,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z718,Z5304,Z718,Z718⟩,⟨(R (R u36 Z1839 36) u44 44),(R Z6196 u82 82),(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,⟨(R u113 Z2731 113),Z6781,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3455,Z7331,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3739,(R (R Z7546 u88 88) u104 104),(R u65 Z127 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z5791 u38 38) u102 102),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2168,Z6412,Z2168,Z2168⟩,⟨Z2986,(R (R Z6910 u82 82) u104 104),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z334 79),Z4771,(R Z7698 u104 104),(R u79 Z334 79)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5962 u82 82),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R Z2369 u38 38),Z6568,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3128 63),(R Z7089 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u12 Z568 12),Z5174,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u86 Z1535 86),(R Z6102 u82 82),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2575 113),Z6711,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3261 127),(R (R (R Z7208 u82 82) u88 88) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z747 79),Z5447,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z6227 u82 82),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨Z2781,(R Z6811 u104 104),Z2781,Z2781⟩,⟨Z3500,Z7393,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3773,Z7578,(R (R Z191 u76 76) u100 100)⟩,⟨(R u86 Z1058 86),(R (R Z5807 u38 38) u102 102),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2212 u44 44),Z6455,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3015 u90 90),Z6971,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4822 u26 26) u90 90),Z7747,(R Z378 u16 16)⟩,⟨Z1381,Z5994,Z1381,Z1381⟩,⟨(R Z2400 u102 102),Z6595,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3190,(R Z7121 u104 104),Z3190,Z3190⟩⟩,⟨⟨(R u79 Z657 79),Z5220,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),Z6132,(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,⟨(R u113 Z2636 113),Z6737,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3295 127),(R Z7245 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R (R Z888 u17 17) u26 26),(R (R Z5518 u26 26) u90 90),(R (R Z888 u17 17) u26 26),(R (R Z888 u17 17) u26 26)⟩,⟨(R u36 Z2036 36),Z6280,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u127 Z2841 127),Z6835,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3572,Z7431,Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41160 ok41160)
