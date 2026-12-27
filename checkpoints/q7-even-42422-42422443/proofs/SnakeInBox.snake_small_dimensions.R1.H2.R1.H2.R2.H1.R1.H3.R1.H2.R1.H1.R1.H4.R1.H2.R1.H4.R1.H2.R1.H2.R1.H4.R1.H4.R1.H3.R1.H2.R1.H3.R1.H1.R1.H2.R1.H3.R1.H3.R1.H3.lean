import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s29702 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293509) (lf 7969876220142187741192) (lf 90117)) (node (lf 30239321546759) (lf 131956429316208) (lf 9002956972751445442630) (lf 30239321546759)) (node (lf 5436399625) (lf 123157785034796) (lf 5436399625) (lf 5436399625)) (node (lf 136905372803303) (lf 1004411577950584844) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11476885643) (lf 3416479) (lf 909804095912099852) (lf 11476885643)) (node (lf 32439284441139) (lf 1116971880478834704) (lf 32439284441139) (lf 32439284441139)) (node (lf 61028197556295) (lf 9150449850652492824628) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846315699) (lf 860290894329774122) (lf 16846315699) (lf 16846315699))) (node (node (lf 1482899) (lf 131952334995496) (lf 6936741474914936373286) (lf 1482899)) (node (lf 66524816023607) (lf 864776898684125212) (lf 66524816023607) (lf 66524816023607)) (node (lf 135804116066455) (lf 1008923977160769600) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615707) (lf 107757508788287) (lf 8389615707) (lf 8389615707))) (node (node (lf 121508719730829) (lf 927843788759089210) (lf 909828285167910968) (lf 121508719730829)) (node (lf 105565801365684) (lf 864793387331960872) (lf 105565801365684) (lf 105565801365684)) (node (lf 1827031) (lf 1117015867252473942) (lf 1827031) (lf 1827031)) (node (lf 3293449) (lf 990910671653404760) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597579) (lf 3162451) (lf 8560280116893024223240) (lf 1597579)) (node (lf 57728185999399) (lf 810727101253877776) (lf 990910671452045392) (lf 57728185999399)) (node (lf 1663051) (lf 1117004865827602476) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 860280998322323492) (lf 16040943819) (lf 16040943819))) (node (node (lf 112710479126669) (lf 783715955024183312) (lf 7305658340891777351716) (lf 112710479126669)) (node (lf 1482805) (lf 819740897712603164) (lf 1482805) (lf 1482805)) (node (lf 7583965263) (lf 1117015864970772532) (lf 7583965263) (lf 7583965263)) (node (lf 1117027414004498612) (lf 1004411580500721714) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1237129) (lf 15033983020) (lf 1044926379995037734) (lf 1237129)) (node (lf 16711622837) (lf 85770229153820) (lf 16711622837) (lf 16711622837)) (node (lf 136354476007638) (lf 8043744298613848326220) (lf 136354476007638) (lf 136354476007638)) (node (lf 14020102025498824769596) (lf 1099000917779185732) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1564833) (lf 981890282822516800) (lf 7969885255928744820796) (lf 1564833)) (node (lf 11806492703664705601592) (lf 112158508154920) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990885) (lf 105015977697340) (lf 1990885) (lf 1990885)) (node (lf 3473695) (lf 6124949611188743929864) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221601413) (lf 3539291) (lf 8560036924712169029644) (lf 13221601413)) (node (lf 837765199679471754) (lf 963849490866208784) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8043708269824413548682) (lf 1117012562409111596) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449927759) (lf 1004421475165995044) (lf 7449927759) (lf 7449927759))) (node (node (lf 13892706443) (lf 783715955829489692) (lf 9002812838871671652388) (lf 13892706443)) (node (lf 12148170917) (lf 85767544471580) (lf 12148170917) (lf 12148170917)) (node (lf 102158438020456222141603906) (lf 1008926175512969270) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577781943) (lf 101161445752888) (lf 16577781943) (lf 16577781943))) (node (node (lf 3959660571) (lf 981880387217866798) (lf 972870983906623530) (lf 3959660571)) (node (lf 7010609527555859234970) (lf 5637505064) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9224371956933029675210) (lf 8855401038958056620110) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105535) (lf 1004421477716131914) (lf 2105535) (lf 2105535))) (node (node (lf 10805813393) (lf 123158994116684) (lf 8560181070686570725444) (lf 10805813393)) (node (lf 1728707) (lf 1117012562409111592) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 882810539452432392) (lf 7852564549) (lf 7852564549)) (node (lf 3391789) (lf 7969732104954111623176) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1122313) (lf 3506545) (lf 9002839847275296391180) (lf 1122313)) (node (lf 16040452267) (lf 1008911879311458320) (lf 16040452267) (lf 16040452267)) (node (lf 12249052440094493458444) (lf 981880382318870574) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 13577380161132323209296) (lf 1004411579695415334) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10805715085) (lf 1116999920441557020) (lf 7969876235535350530084) (lf 10805715085)) (node (lf 93696104730989123407855638) (lf 7527091322972686172188) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327135158341) (lf 963872583160873018) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775456441) (lf 103360469008444) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10478164998020239958042) (lf 837769597188259894) (lf 846777890384609336) (lf 10478164998020239958042)) (node (lf 35738221977629) (lf 837768490630152232) (lf 35738221977629) (lf 35738221977629)) (node (lf 12839492372788973043788) (lf 117656066375764) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 8657969217) (lf 127558314950736) (lf 8657969217) (lf 8657969217))) (node (node (lf 1466531) (lf 15033983060) (lf 8117540277710028996676) (lf 1466531)) (node (lf 47834057990151) (lf 837768490630152236) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040927463) (lf 1098983321566609416) (lf 16040927463) (lf 16040927463)) (node (lf 3359035) (lf 6936804508817045258248) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162443) (lf 891787498379329544) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 15033983100) (lf 8560280150977884684358) (lf 88859811084653856798556166)) (node (lf 5973352517) (lf 927847081589604396) (lf 5973352517) (lf 5973352517)) (node (lf 131957033582820) (lf 945860934504169484) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1155085) (lf 3539325) (lf 990868890010124300) (lf 1155085)) (node (lf 92487031319406406334308386) (lf 9150548910053085855760) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 131405532717255) (lf 918833288352202804) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727597867123) (lf 1004411579963850794) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 98966516678788) (lf 95668450738220) (lf 7305739406784581795878) (lf 98966516678788)) (node (lf 66524279119913) (lf 1008918477186629660) (lf 66524279119913) (lf 66524279119913)) (node (lf 9076798002144061472918) (lf 1117015865776078912) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846315707) (lf 945863686705791044) (lf 16846315707) (lf 16846315707))) (node (node (lf 270351) (lf 963877535123947578) (lf 8117540271112959230008) (lf 270351)) (node (lf 105565801316508) (lf 1080966172666970152) (lf 105565801316508) (lf 105565801316508)) (node (lf 1013431976714764448) (lf 1080987070501879898) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3408145) (lf 1044957723592818776) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1089541) (lf 3342675) (lf 6789140486433576091660) (lf 1089541)) (node (lf 57727112224777) (lf 123154966315024) (lf 1098999263142838352) (lf 57727112224777)) (node (lf 99739700883462732043010058) (lf 117653516222508) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15772246187) (lf 860290893927120932) (lf 15772246187) (lf 15772246187))) (node (node (lf 918820095555379338) (lf 878307490117713936) (lf 9002758795676143108132) (lf 918820095555379338)) (node (lf 33538661834789) (lf 85767544438812) (lf 33538661834789) (lf 33538661834789)) (node (lf 5436448785) (lf 864791189650931766) (lf 5436448785) (lf 5436448785)) (node (lf 136355885383860) (lf 1004421476105519154) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 14563860617) (lf 810743601377476654) (lf 7969822195638356869162) (lf 14563860617)) (node (lf 33539064487979) (lf 963856090486456348) (lf 33539064487979) (lf 33539064487979)) (node (lf 104576584825608357357961242) (lf 1008926176989364300) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056863) (lf 1004418178912763974) (lf 1056863) (lf 1056863))) (node (node (lf 1564827) (lf 1080969474624847936) (lf 972880879511273532) (lf 1564827)) (node (lf 12953559225) (lf 119852807913512) (lf 12953559225) (lf 12953559225)) (node (lf 1990887) (lf 120959097626716) (lf 1990887) (lf 1990887)) (node (lf 3227941) (lf 7305541231908302716936) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1105927) (lf 3514795) (lf 7231889365801174908940) (lf 1105927)) (node (lf 8633913991695749628042) (lf 79173159059472) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1679437) (lf 1117024657037197356) (lf 1679437) (lf 1679437)) (node (lf 16175194319) (lf 1044957720103157796) (lf 16175194319) (lf 16175194319))) (node (node (lf 7600842263877932630150) (lf 878301993364799516) (lf 828752496758816804) (lf 7600842263877932630150)) (node (lf 12685090997) (lf 1080949679992438812) (lf 12685090997) (lf 12685090997)) (node (lf 133605361377491) (lf 1008911882130030650) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528306077785) (lf 1004421476508172344) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10537361547) (lf 1116988376039227438) (lf 6936804531906789441586) (lf 10537361547)) (node (lf 9224227823600260169882) (lf 131948911886376) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956382669815962) (lf 8855419053356566134862) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056383) (lf 1098989372571549770) (lf 2056383) (lf 2056383))) (node (node (lf 1581217) (lf 113262784577614) (lf 7969903274725300846660) (lf 1581217)) (node (lf 125358017388738) (lf 1117024657037197352) (lf 125358017388738) (lf 125358017388738)) (node (lf 16443580645) (lf 891787499385962504) (lf 16443580645) (lf 16443580645)) (node (lf 3457327) (lf 6789149491433807593480) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9731907717) (lf 3252619) (lf 8560136003903971360780) (lf 9731907717)) (node (lf 8781505959233624260750) (lf 8043699229632225706000) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13758980293) (lf 95665833803822) (lf 13758980293) (lf 13758980293)) (node (lf 2105585) (lf 122606687223846) (lf 2105585) (lf 2105585))) (node (node (lf 3422773267) (lf 95668450738216) (lf 8560181053094384680996) (lf 3422773267)) (node (lf 101717107859607) (lf 7084387479601361141788) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327672045637) (lf 918839885421969472) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905641238713) (lf 1004421476776607804) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10537361549) (lf 107214598209590) (lf 7305793459875714990136) (lf 10537361549)) (node (lf 68723839311901) (lf 981883680853491752) (lf 68723839311901) (lf 68723839311901)) (node (lf 121510733389981) (lf 119855089664084) (lf 121510733389981) (lf 121510733389981)) (node (lf 17248952545) (lf 972892981051457618) (lf 17248952545) (lf 17248952545))) (node (node (lf 88253503491431971867082756) (lf 981902379597906006) (lf 9003002007648207601732) (lf 88253503491431971867082756)) (node (lf 127007486173319) (lf 963869282075574316) (lf 127007486173319) (lf 127007486173319)) (node (lf 16040911047) (lf 1004392886252634124) (lf 16040911047) (lf 16040911047)) (node (lf 3277117) (lf 7748461248061741924360) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1335429) (lf 3342667) (lf 8560181037701221892104) (lf 1335429)) (node (lf 1035927981531652258) (lf 702640709660016656) (lf 1098989367538090058) (lf 1035927981531652258)) (node (lf 5973254153) (lf 1080969471201902636) (lf 5973254153) (lf 5973254153)) (node (lf 1925227) (lf 1004423672578670604) (lf 1925227) (lf 1925227))) (node (node (lf 42334217805837) (lf 3441023) (lf 8560262104693537964044) (lf 42334217805837)) (node (lf 133602945179827) (lf 981863891926204432) (lf 133602945179827) (lf 133602945179827)) (node (lf 1071978770998051014) (lf 123157382594612) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 66528305913909) (lf 1044928579018416170) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1237127) (lf 102265520603180) (lf 9002839861568947552294) (lf 1237127)) (node (lf 106115288719541) (lf 927827290783072284) (lf 106115288719541) (lf 106115288719541)) (node (lf 66526426882133) (lf 7896134317226884448332) (lf 66526426882133) (lf 66526426882133)) (node (lf 1130536563082215610) (lf 1004421477313478724) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 778267) (lf 123158390063162) (lf 9003002001051137835064) (lf 778267)) (node (lf 516151) (lf 123158187737128) (lf 516151) (lf 516151)) (node (lf 876645) (lf 1080983765658763354) (lf 876645) (lf 876645)) (node (lf 3522833) (lf 1044956066809110620) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630618117) (lf 3473751) (lf 7969732107153134878732) (lf 4630618117)) (node (lf 32438747504683) (lf 783705503087034384) (lf 9002984000946279481426) (lf 32438747504683)) (node (lf 120410416455883) (lf 136347495596076) (lf 120410416455883) (lf 120410416455883)) (node (lf 16108044516) (lf 1004411579561197604) (lf 16108044516) (lf 16108044516))) (node (node (lf 3154255887) (lf 963877532305375248) (lf 765702101975515172) (lf 3154255887)) (node (lf 64325524332597) (lf 85770228793372) (lf 64325524332597) (lf 64325524332597)) (node (lf 50033618231379) (lf 7896134305132256542774) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986667575) (lf 1099000916571226162) (lf 7986667575) (lf 7986667575))) (node (node (lf 1515657) (lf 878307492130979886) (lf 846770193803214890) (lf 1515657)) (node (lf 103916399648923) (lf 123155772309532) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510733439131) (lf 963883575726997582) (lf 121510733439131) (lf 121510733439131)) (node (lf 974959) (lf 1044943978019749958) (lf 974959) (lf 974959))) (node (node (lf 1826967) (lf 105564056027200) (lf 8560262131081817030716) (lf 1826967)) (node (lf 1597507) (lf 8322187304) (lf 1597507) (lf 1597507)) (node (lf 1925315) (lf 1004392885984198664) (lf 1925315) (lf 1925315)) (node (lf 3162407) (lf 9002641686692668473352) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208302727) (lf 3211625) (lf 8560054939110678544396) (lf 11208302727)) (node (lf 33538124849165) (lf 1008905282241593360) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132458688581) (lf 810743596075876398) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040911055) (lf 860285396503117862) (lf 16040911055) (lf 16040911055))) (node (node (lf 82209907356971112272592904) (lf 927831143905607708) (lf 9002839860469435924516) (lf 82209907356971112272592904)) (node (lf 12685058213) (lf 783712102706954268) (lf 12685058213) (lf 12685058213)) (node (lf 1089988771729391762) (lf 918836586887086138) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 113643749955258445950943320) (lf 1044936275599810616) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14698111123) (lf 837768497676632116) (lf 9002857882564526833714) (lf 14698111123)) (node (lf 35738222026781) (lf 819750793317302312) (lf 35738222026781) (lf 35738222026781)) (node (lf 51133398294557) (lf 1117015866715603022) (lf 51133398294557) (lf 51133398294557)) (node (lf 1958079) (lf 122609640030288) (lf 1958079) (lf 1958079))) (node (node (lf 15101075617) (lf 123159128334414) (lf 972885277557784644) (lf 15101075617)) (node (lf 1026932878448541828) (lf 819750793317302316) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876165) (lf 945860934235734024) (lf 1876165) (lf 1876165)) (node (lf 3277107) (lf 8560036922513145774088) (lf 3277107) (lf 3277107)))) (node (node (node (lf 5033271307) (lf 3449251) (lf 882782498147827724) (lf 5033271307)) (node (lf 16174817425) (lf 7896134284241535614992) (lf 16174817425) (lf 16174817425)) (node (lf 13758980237) (lf 6863008549512073887796) (lf 13758980237) (lf 13758980237)) (node (lf 7718199347) (lf 990883183862710310) (lf 7718199347) (lf 7718199347))) (node (node (lf 1466515) (lf 105564055535656) (lf 1044925280483409956) (lf 1466515)) (node (lf 9076653869361651925142) (lf 1008908581581832220) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151174) (lf 9150512907644345892928) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136904835801273) (lf 1098983325056270396) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 121506572230797) (lf 123158390030390) (lf 7969876246530466807864) (lf 121506572230797)) (node (lf 68723570745373) (lf 98964368425000) (lf 68723570745373) (lf 68723570745373)) (node (lf 121510666272924) (lf 1117024657037197396) (lf 121510666272924) (lf 121510666272924)) (node (lf 3162371) (lf 990907373118521426) (lf 3162371) (lf 3162371))) (node (node (lf 88255274414894044026257412) (lf 1117010368419266646) (lf 7969903275824812474438) (lf 88255274414894044026257412)) (node (lf 1035945575395639430) (lf 98964368425004) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15503777959) (lf 860288693293219852) (lf 15503777959) (lf 15503777959)) (node (lf 3440961) (lf 7231970428395444469768) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335431) (lf 3440975) (lf 990866690986868744) (lf 1335431)) (node (lf 31338833174565) (lf 1008892088101863440) (lf 9003002010946742485066) (lf 31338833174565)) (node (lf 7047094281) (lf 112155823800364) (lf 7047094281) (lf 7047094281)) (node (lf 1958123) (lf 1098983321835044876) (lf 1958123) (lf 1958123))) (node (node (lf 86321394720907) (lf 13086916643) (lf 6272640672762163413028) (lf 86321394720907)) (node (lf 8929061901273753084066) (lf 9150666003643397701648) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8781650092016033906830) (lf 9150548929844295155764) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 112434676543674628493180980) (lf 1004406082942500914) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14429642899) (lf 10939433004) (lf 7969876236634862157862) (lf 14429642899)) (node (lf 136902151184567) (lf 963856087936303132) (lf 136902151184567) (lf 136902151184567)) (node (lf 136904298930391) (lf 123158993207372) (lf 136904298930391) (lf 136904298930391)) (node (lf 14020102025499227619388) (lf 1044942872669577284) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 86441664369572614215221262) (lf 927847087293972544) (lf 7969876248729490063420) (lf 86441664369572614215221262)) (node (lf 1564855) (lf 112155823800360) (lf 1564855) (lf 1564855)) (node (lf 942187) (lf 105012756471820) (lf 942187) (lf 942187)) (node (lf 3490077) (lf 1099005865245966440) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074084997) (lf 3391835) (lf 6789149493632830849036) (lf 11074084997)) (node (lf 90067113590792198824411146) (lf 864770297587662864) (lf 8560280160873489334360) (lf 90067113590792198824411146)) (node (lf 120410282221707) (lf 1117010363385823276) (lf 120410282221707) (lf 120410282221707)) (node (lf 16107995340) (lf 122606553006116) (lf 16107995340) (lf 16107995340))) (node (node (lf 9731956871) (lf 89619862355984) (lf 6789203550022498926628) (lf 9731956871)) (node (lf 101716973740197) (lf 837755296490553372) (lf 101716973740197) (lf 101716973740197)) (node (lf 50033483997203) (lf 100063880314934) (lf 50033483997203) (lf 50033483997203)) (node (lf 16712130743) (lf 1004410481391730744) (lf 16712130743) (lf 16712130743))) (node (node (lf 14563942537) (lf 927848737299611694) (lf 7305793452179133595690) (lf 14563942537)) (node (lf 138001394393243) (lf 102258474057768) (lf 138001394393243) (lf 138001394393243)) (node (lf 138003407855819) (lf 1117005965339295822) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105595) (lf 111057050402890) (lf 2105595) (lf 2105595))) (node (node (lf 2214830097) (lf 112163272949836) (lf 891820483728162884) (lf 2214830097)) (node (lf 680003) (lf 1117010363385823272) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 1004403881100640264) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522857) (lf 6936714436824497684488) (lf 3522857) (lf 3522857)))) (node (node (node (lf 11208417415) (lf 3408241) (lf 7453313345080875483148) (lf 11208417415)) (node (lf 11142328850567594852366) (lf 819734302656217104) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 44535388872717) (lf 864786791604420654) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577380161132323209296) (lf 860290894061338662) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10035389081661512712200) (lf 981891931620196380) (lf 8560136017098110894116) (lf 10035389081661512712200)) (node (lf 31339772796967) (lf 8855247889082935050268) (lf 31339772796967) (lf 31339772796967)) (node (lf 48933972369477) (lf 1116994970223018042) (lf 48933972369477) (lf 48933972369477)) (node (lf 113643749955257345633878072) (lf 882810542942093372) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 8043618171440365453450) (lf 123157383241780) (lf 9002902918560800620594) (lf 8043618171440365453450)) (node (lf 33539064438813) (lf 123156979630120) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725718556749) (lf 1117005965608026190) (lf 68725718556749) (lf 68725718556749)) (node (lf 8658067569) (lf 120952655151184) (lf 8658067569) (lf 8658067569))) (node (node (lf 417827) (lf 117660831105108) (lf 7969939303522319876164) (lf 417827)) (node (lf 5302181895) (lf 95663149137964) (lf 5302181895) (lf 5302181895)) (node (lf 15369543845) (lf 1004423672310235144) (lf 15369543845) (lf 15369543845)) (node (lf 3424567) (lf 765686708812726280) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11476770955) (lf 3187075) (lf 9002893890470824935436) (lf 11476770955)) (node (lf 131954281660560) (lf 963849490866536464) (lf 131954281660560) (lf 131954281660560)) (node (lf 14832738445) (lf 9150422829054728552500) (lf 14832738445) (lf 14832738445)) (node (lf 16443662515) (lf 1044957720237375526) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013756563) (lf 117660831105064) (lf 9002983975657512042532) (lf 12013756563)) (node (lf 35737953558581) (lf 864776895999770652) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804250415303) (lf 1080969471202066496) (lf 135804250415303) (lf 135804250415303)) (node (lf 9187586568371679461560) (lf 1004411581708681284) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 103914654638221) (lf 864793393975787578) (lf 7748524324844804292664) (lf 103914654638221)) (node (lf 106115557187741) (lf 123157516566568) (lf 106115557187741) (lf 106115557187741)) (node (lf 778327) (lf 8855419057754612645974) (lf 778327) (lf 778327)) (node (lf 3293443) (lf 1044957723190165586) (lf 3293443) (lf 3293443))) (node (node (lf 1026919682161262724) (lf 1080983770423492698) (lf 990900775847329862) (lf 1026919682161262724)) (node (lf 7047012421) (lf 123157516566572) (lf 7047012421) (lf 7047012421)) (node (lf 66528037642281) (lf 1004406080392364044) (lf 66528037642281) (lf 66528037642281)) (node (lf 3547567) (lf 8560136001704948105224) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155653) (lf 3342661) (lf 8117450172732132589576) (lf 155653)) (node (lf 56628540153895) (lf 136354475565176) (lf 8117540278809540624454) (lf 56628540153895)) (node (lf 7047159879) (lf 1080966172666970156) (lf 7047159879) (lf 7047159879)) (node (lf 136905372803301) (lf 1004413776973873164) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13624369291) (lf 3441021) (lf 7969903243938975268876) (lf 13624369291)) (node (lf 32439284424723) (lf 79173159387152) (lf 32439284424723) (lf 32439284424723)) (node (lf 61028197556239) (lf 864790092823658548) (lf 61028197556239) (lf 61028197556239)) (node (lf 16309182643) (lf 882810541734133802) (lf 16309182643) (lf 16309182643))) (node (node (lf 1286277) (lf 131954482479144) (lf 8560054953404329705510) (lf 1286277)) (node (lf 66524279136297) (lf 7600977378459460927516) (lf 66524279136297) (lf 66524279136297)) (node (lf 9076798002144061571270) (lf 963875881695756352) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389615675) (lf 107764957970500) (lf 8389615675) (lf 8389615675))) (node (node (lf 8117414157133615939724) (lf 927848738104918074) (lf 972878680488017976) (lf 8117414157133615939724)) (node (lf 864795044787683484) (lf 918836583665713192) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1827023) (lf 123159664623702) (lf 1827023) (lf 1827023)) (node (lf 3244301) (lf 1004423677678944344) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335443) (lf 3195219) (lf 9003056017858387312648) (lf 1335443)) (node (lf 57727112241161) (lf 837748699420753936) (lf 1044953867785797712) (lf 57727112241161)) (node (lf 50033081294923) (lf 113255335444524) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943787) (lf 1004400584444756004) (lf 16040943787) (lf 16040943787))) (node (node (lf 702640716170477700) (lf 819744752043212816) (lf 747687703466000420) (lf 702640716170477700)) (node (lf 33538930286643) (lf 837755296490520604) (lf 33538930286643) (lf 33538930286643)) (node (lf 5436465169) (lf 123157382922292) (lf 5436465169) (lf 5436465169)) (node (lf 136355885498548) (lf 97862910869554) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 1515671) (lf 136350381572140) (lf 8560262118987189125158) (lf 1515671)) (node (lf 16711688377) (lf 8043744272225569259548) (lf 16711688377) (lf 16711688377)) (node (lf 1794139) (lf 1008923977966075980) (lf 1794139) (lf 1794139)) (node (lf 1056891) (lf 1004413780866187334) (lf 1056891) (lf 1056891))) (node (node (lf 1826977) (lf 981891934036115520) (lf 8560181066288524214332) (lf 1826977)) (node (lf 96718788228421268288241696) (lf 113255335444520) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1876163) (lf 107764958093380) (lf 1876163) (lf 1876163)) (node (lf 3490079) (lf 6272523563778688778248) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1351813) (lf 3244381) (lf 6567806579146423091212) (lf 1351813)) (node (lf 1053944579064422562) (lf 123154966347792) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8634004080183119200394) (lf 131956428636204) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449731119) (lf 990896932388569124) (lf 7449731119) (lf 7449731119))) (node (node (lf 11745222791) (lf 810737553593761820) (lf 6936804524210208047140) (lf 11745222791)) (node (lf 134702322573477) (lf 963856087935975452) (lf 134702322573477) (lf 134702322573477)) (node (lf 102157552558725185994768402) (lf 1117015865104990262) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577650871) (lf 945860937456959544) (lf 16577650871) (lf 16577650871))) (node (node (lf 6107144219) (lf 123156980588590) (lf 990885382684540970) (lf 6107144219)) (node (lf 9224227824150620029098) (lf 117653515894824) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8191345281055680184474) (lf 9150548944137946316878) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056439) (lf 1004423676739420234) (lf 2056439) (lf 2056439))) (node (node (lf 12953329821) (lf 1080976071694614604) (lf 9002902928456405270596) (lf 12953329821)) (node (lf 1613893) (lf 131956428636200) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 882780300131205128) (lf 7852564517) (lf 7852564517)) (node (lf 3359023) (lf 8560027915313891016712) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2751602697) (lf 3539313) (lf 846753701128798220) (lf 2751602697)) (node (lf 11745419407) (lf 864770301614358544) (lf 11745419407) (lf 11745419407)) (node (lf 12249052438445024641036) (lf 123156979941422) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1657395039200673872) (lf 909832139229970470) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 10805715081) (lf 89620667662364) (lf 8560172045895129923620) (lf 10805715081)) (node (lf 93696104730989123407757334) (lf 819740899725983772) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133264076869) (lf 1008926175781404730) (lf 51133264076869) (lf 51133264076869)) (node (lf 141303956283625) (lf 122608163618876) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 85837127663781805736280076) (lf 864791194952532022) (lf 7969840217733447778360) (lf 85837127663781805736280076)) (node (lf 68723839311925) (lf 864790088797028392) (lf 68723839311925) (lf 68723839311925)) (node (lf 12839352759550854397980) (lf 123159932780628) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 17249018097) (lf 134148203872319) (lf 17249018097) (lf 17249018097))) (node (node (lf 29140078370853) (lf 131954482479188) (lf 8560262135479863541828) (lf 29140078370853)) (node (lf 98531217821735768159698950) (lf 864790088797028396) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577798375) (lf 1098953083654496264) (lf 16577798375) (lf 16577798375)) (node (lf 3391803) (lf 7231952413996934955016) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1106053) (lf 3244363) (lf 7748524298456525225992) (lf 1106053)) (node (lf 127005875364007) (lf 131954482577520) (lf 9003056051943247773766) (lf 127005875364007)) (node (lf 7047094341) (lf 105558753935404) (lf 7047094341) (lf 7047094341)) (node (lf 136355080093924) (lf 1004418175020449804) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 24740957921293) (lf 3359103) (lf 1044912086343876620) (lf 24740957921293)) (node (lf 92487031301390908245950482) (lf 963849493416689680) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 113813078204559) (lf 8855364995867386429492) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867109) (lf 93464864358442) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1237015) (lf 98966985670700) (lf 828753596270444582) (lf 1237015)) (node (lf 66524816023593) (lf 8855355975473992138780) (lf 66524816023593) (lf 66524816023593)) (node (lf 9076798001593970114710) (lf 123158188228672) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250203) (lf 945863680263340100) (lf 16846250203) (lf 16846250203))) (node (node (lf 778273) (lf 981886984287633466) (lf 8560262128882793775160) (lf 778273)) (node (lf 1564735) (lf 1116994970222805032) (lf 1564735) (lf 1564735)) (node (lf 9445746397716005191840) (lf 1117015867520909402) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3440913) (lf 1098997069152944216) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2483101701) (lf 3424597) (lf 6936714439023520940044) (lf 2483101701)) (node (lf 57728185999369) (lf 1080943082922639376) (lf 1099005860212703312) (lf 57728185999369)) (node (lf 99740291179273090748661770) (lf 119852807913516) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175161549) (lf 1004406082002976804) (lf 16175161549) (lf 16175161549))) (node (node (lf 918820095354028164) (lf 918823943845543952) (lf 6789167521225479897124) (lf 918820095354028164)) (node (lf 64325524299827) (lf 123155771621404) (lf 64325524299827) (lf 64325524299827)) (node (lf 62127843418129) (lf 1008911881861595190) (lf 62127843418129) (lf 62127843418129)) (node (lf 2023543) (lf 1004423675128807474) (lf 2023543) (lf 2023543))) (node (node (lf 1319049) (lf 819750800632234030) (lf 8560118005998136262698) (lf 1319049)) (node (lf 94905178124558541550665754) (lf 1008926173768138780) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825608357357895706) (lf 1080987069562355788) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007735) (lf 972886377539240006) (lf 1007735) (lf 1007735))) (node (node (lf 1826971) (lf 1080971125838446656) (lf 990895278289190972) (lf 1826971)) (node (lf 12953559201) (lf 15033073704) (lf 12953559201) (lf 12953559201)) (node (lf 1892547) (lf 127556167467103) (lf 1892547) (lf 1892547)) (node (lf 3260709) (lf 630578719991365640) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617319431) (lf 3162467) (lf 765688907835981836) (lf 2617319431)) (node (lf 33538124898341) (lf 783705505637187600) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535388921925) (lf 131949717749804) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194287) (lf 1098983323445657636) (lf 16175194287) (lf 16175194287))) (node (node (lf 1187857) (lf 837759151358033948) (lf 7969822192339821985828) (lf 1187857)) (node (lf 134702859493557) (lf 1116978477548273692) (lf 134702859493557) (lf 134702859493557)) (node (lf 133605092909203) (lf 9150449853951027707962) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528306077753) (lf 990893079467360312) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550643867) (lf 95668451377198) (lf 828760193340211250) (lf 12550643867)) (node (lf 1548349) (lf 136347495268392) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 9150566958536455831630) (lf 1810525) (lf 1810525)) (node (lf 2023663) (lf 1099000918181838922) (lf 2023663) (lf 2023663))) (node (node (lf 1843361) (lf 963883583041880142) (lf 8117477227315245695044) (lf 1843361)) (node (lf 112163408068740) (lf 131949717749800) (lf 112163408068740) (lf 112163408068740)) (node (lf 15638241477) (lf 1004411577682149384) (lf 15638241477) (lf 15638241477)) (node (lf 3522863) (lf 6936723444023752441864) (lf 3522863) (lf 3522863)))) (node (node (node (lf 79174032212100) (lf 3375481) (lf 9002857861673805905932) (lf 79174032212100)) (node (lf 12953444497) (lf 1008918476381323280) (lf 12953444497) (lf 12953444497)) (node (lf 112713566560397) (lf 1008923975952810030) (lf 112713566560397) (lf 112713566560397)) (node (lf 1990771) (lf 1004418176765280294) (lf 1990771) (lf 1990771))) (node (node (lf 5570453523) (lf 98966985670696) (lf 9002902910864219226148) (lf 5570453523)) (node (lf 135801968418983) (lf 7527109337371195686940) (lf 135801968418983) (lf 135801968418983)) (node (lf 12544200349672429731908) (lf 927847081992372288) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 136905641107641) (lf 990895278490615868) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12684861595) (lf 963877534855512118) (lf 7453367412465659838520) (lf 12684861595)) (node (lf 33538661785629) (lf 123157382332456) (lf 33538661785629) (lf 33538661785629)) (node (lf 123709890863261) (lf 131956428636244) (lf 123709890863261) (lf 123709890863261)) (node (lf 17248952513) (lf 972892974609006674) (lf 17248952513) (lf 17248952513))) (node (node (lf 88255274414894044227608610) (lf 123159664943190) (lf 9003056050843736145988) (lf 88255274414894044227608610)) (node (lf 1035945575865442498) (lf 123157382332460) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040911015) (lf 860278797688422412) (lf 16040911015) (lf 16040911015)) (node (lf 3350935) (lf 7969822176946659196936) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3391821) (lf 9002902895471056437256) (lf 1597573)) (node (lf 1035923583015338118) (lf 7084252365015470014480) (lf 8117513259410799607882) (lf 1035923583015338118)) (node (lf 7046995977) (lf 1116998268757737516) (lf 7046995977) (lf 7046995977)) (node (lf 7449960491) (lf 1044940126306500620) (lf 7449960491) (lf 7449960491))) (node (node (lf 80999653353768227677749252) (lf 3506559) (lf 9002983962463372509196) (lf 80999653353768227677749252)) (node (lf 133603213615283) (lf 1080987065535823888) (lf 133603213615283) (lf 133603213615283)) (node (lf 999912930287337614) (lf 1080962874132299828) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727329169461) (lf 860288695843356722) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1499287) (lf 105564055535660) (lf 8560136018197622521894) (lf 1499287)) (node (lf 12416639157) (lf 7896134290838605381660) (lf 12416639157) (lf 12416639157)) (node (lf 8120901719) (lf 1008919579919499340) (lf 8120901719) (lf 8120901719)) (node (lf 70926889558077) (lf 990899676537126980) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 188431) (lf 102265521143866) (lf 9003056044246666379320) (lf 188431)) (node (lf 516143) (lf 1080969471201902632) (lf 516143) (lf 516143)) (node (lf 942181) (lf 1117024664016584816) (lf 942181) (lf 942181)) (node (lf 3375389) (lf 1044957723861254236) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630814725) (lf 3490135) (lf 8117306059743079727116) (lf 4630814725)) (node (lf 32438613270539) (lf 810727101253910544) (lf 8560280157574954451026) (lf 32438613270539)) (node (lf 129206509478091) (lf 8322187308) (lf 129206509478091) (lf 129206509478091)) (node (lf 131957100675276) (lf 909832139095752740) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 5301739535) (lf 981891930814890000) (lf 7969759141945038684196) (lf 5301739535)) (node (lf 64325255864357) (lf 783712100156801052) (lf 64325255864357) (lf 64325255864357)) (node (lf 63227757764691) (lf 123157516812342) (lf 63227757764691) (lf 63227757764691)) (node (lf 16712130803) (lf 860290895269298232) (lf 16712130803) (lf 16712130803))) (node (node (lf 1777801) (lf 918829992434565166) (lf 7969840210036866383914) (lf 1777801)) (node (lf 138001394393267) (lf 95660598984744) (lf 138001394393267) (lf 138001394393267)) (node (lf 138003542139083) (lf 981897974504915022) (lf 138003542139083) (lf 138003542139083)) (node (lf 974943) (lf 1044943972181205062) (lf 974943) (lf 974943))) (node (node (lf 1564815) (lf 107215269625920) (lf 9002983988851651575868) (lf 1564815)) (node (lf 565315) (lf 981902372551442472) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 860278797419986952) (lf 1925283) (lf 1925283)) (node (lf 3408169) (lf 6125057697579801018376) (lf 3408169) (lf 3408169)))) (node (node (node (lf 13355786375) (lf 3342697) (lf 6789203536828359393292) (lf 13355786375)) (node (lf 1351112876580225036) (lf 8855247882485865283600) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 42336231399437) (lf 9150395804158429397038) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040714415) (lf 1004400584578973734) (lf 16040714415) (lf 16040714415))) (node (node (lf 10035389073414974177288) (lf 107212853379100) (lf 846766895268331556) (lf 10035389073414974177288)) (node (lf 16443220149) (lf 7084360458003596869660) (lf 16443220149) (lf 16443220149)) (node (lf 1089990970752647314) (lf 981886979388637242) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 113643749955258445950812216) (lf 1044957721445335096) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12550627467) (lf 918841538447507508) (lf 882803388868755506) (lf 12550627467)) (node (lf 68723839311931) (lf 837765192095219752) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718605901) (lf 123159127752782) (lf 68725718605901) (lf 68725718605901)) (node (lf 9445859000902036996286) (lf 118760074313808) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 303139) (lf 1117005968225271886) (lf 990899676335702084) (lf 303139)) (node (lf 1630279) (lf 837765192095219756) (lf 1630279) (lf 1630279)) (node (lf 1876133) (lf 945830694914506760) (lf 1876133) (lf 1876133)) (node (lf 3326259) (lf 6936741458422261956616) (lf 3326259) (lf 3326259)))) (node (node (node (lf 5033517067) (lf 3473785) (lf 7969876222341210996748) (lf 5033517067)) (node (lf 12886327440) (lf 8043708236831480463376) (lf 12886327440) (lf 12886327440)) (node (lf 14832738501) (lf 7084369478396991160372) (lf 14832738501) (lf 14832738501)) (node (lf 16577896691) (lf 1004423674323501094) (lf 16577896691) (lf 16577896691))) (node (node (lf 1728659) (lf 107215269134376) (lf 1098968476817162276) (lf 1728659)) (node (lf 9076653869361651826838) (lf 9150422815860589019164) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151126) (lf 927847084676726848) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445854497302812360920) (lf 1099000917242314812) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 121508719730843) (lf 1116992774085738550) (lf 8560172056890246201400) (lf 121508719730843)) (node (lf 95507501207548606221221916) (lf 837769590141796392) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 123160135041180) (lf 131949717749844) (lf 123160135041180) (lf 123160135041180)) (node (lf 3187075) (lf 1004423677276291154) (lf 3187075) (lf 3187075))) (node (node (lf 98967120789636) (lf 117660831416406) (lf 9002920943954426413126) (lf 98967120789636)) (node (lf 8486466157489704943750) (lf 837769590141796396) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266164902) (lf 1004403881369075724) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473729) (lf 7305757404690416893960) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1597575) (lf 3457359) (lf 1044909887320621064) (lf 1597575)) (node (lf 22542605918217) (lf 702640715028725776) (lf 972892974139195472) (lf 22542605918217)) (node (lf 7047159817) (lf 963882476215304236) (lf 7047159817) (lf 7047159817)) (node (lf 2056427) (lf 1099000914021089292) (lf 2056427) (lf 2056427))) (node (node (lf 112709673787531) (lf 734172510832263184) (lf 6789149506826970382372) (lf 112709673787531)) (node (lf 8929043885775664726162) (lf 85764860084252) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436465229) (lf 1008926175378751540) (lf 5436465229) (lf 5436465229)) (node (lf 136905641320629) (lf 882810542271004722) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12282159239) (lf 13086916652) (lf 8560172046994641551398) (lf 12282159239)) (node (lf 16711622839) (lf 123155771981852) (lf 16711622839) (lf 16711622839)) (node (lf 15101272279) (lf 1080976068271833164) (lf 15101272279) (lf 15101272279)) (node (lf 114852675792889672658288700) (lf 1044957722250641476) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1319067) (lf 927848738507571264) (lf 8560172059089269456956) (lf 1319067)) (node (lf 1564847) (lf 123158993141800) (lf 1564847) (lf 1564847)) (node (lf 106994141370981130044981282) (lf 105014769737770) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522845) (lf 1099005860212703327) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221568645) (lf 3440987) (lf 6936723446222775697420) (lf 13221568645)) (node (lf 90068884532266470469812234) (lf 918813493921415184) (lf 9003002018643323879512) (lf 90068884532266470469812234)) (node (lf 129207314800843) (lf 117656066375724) (lf 129207314800843) (lf 129207314800843)) (node (lf 1957999) (lf 945860936114782244) (lf 1957999) (lf 1957999))) (node (node (lf 11745239183) (lf 107212048400400) (lf 6936777502612443775012) (lf 11745239183)) (node (lf 12416622771) (lf 864776894657429532) (lf 12416622771) (lf 12416622771)) (node (lf 63227623530515) (lf 8043744286519220420662) (lf 63227623530515) (lf 63227623530515)) (node (lf 16577880279) (lf 1004411580903374904) (lf 16577880279) (lf 16577880279))) (node (node (lf 14564139145) (lf 95668451049518) (lf 882798990822244394) (lf 14564139145)) (node (lf 102816351084699) (lf 105557411594280) (lf 102816351084699) (lf 102816351084699)) (node (lf 120410684874907) (lf 113258019848270) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105591) (lf 122609103142986) (lf 2105591) (lf 2105591))) (node (node (lf 4362346525) (lf 963882483530252364) (lf 7748524331441874059332) (lf 4362346525)) (node (lf 1614019) (lf 117656066375720) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 860290892048072712) (lf 7852597349) (lf 7852597349)) (node (lf 3162411) (lf 7231862342004387381256) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355901063) (lf 3441009) (lf 828739302619283468) (lf 13355901063)) (node (lf 11142328850567594819598) (lf 7527109330774125920272) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51132727140365) (lf 918829987132964910) (lf 51132727140365) (lf 51132727140365)) (node (lf 1657395039200723048) (lf 1004406082137194534) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9731956877) (lf 123156242333724) (lf 9002857874867945439268) (lf 9731956877)) (node (lf 65424767508519) (lf 9150395794262824747036) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327403610195) (lf 102262903570490) (lf 64327403610195) (lf 64327403610195)) (node (lf 136905775554793) (lf 1004410481660166204) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1286173) (lf 123158390014004) (lf 1098976173398556722) (lf 1286173)) (node (lf 68723570860077) (lf 1116988373152940072) (lf 68723570860077) (lf 68723570860077)) (node (lf 51132995575837) (lf 981902372551442516) (lf 51132995575837) (lf 51132995575837)) (node (lf 8658067521) (lf 122610311200848) (lf 8658067521) (lf 8658067521))) (node (node (lf 1351843) (lf 119857706909780) (lf 8117513256112264724548) (lf 1351843)) (node (lf 6912925767) (lf 123156979630124) (lf 6912925767) (lf 6912925767)) (node (lf 1892455) (lf 1044940126038065160) (lf 1892455) (lf 1892455)) (node (lf 3506487) (lf 7969759126551875895304) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13624254603) (lf 3219847) (lf 891789697402585100) (lf 13624254603)) (node (lf 131954281660560) (lf 981863889644453904) (lf 131954281660560) (lf 131954281660560)) (node (lf 990904631520952460) (lf 837768495059386420) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577880275) (lf 1098983323579875366) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161240211) (lf 119857706909736) (lf 9003001990056021557284) (lf 14161240211)) (node (lf 31339772813353) (lf 7896071240443822080028) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311441649815) (lf 1116998268757901376) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445854497302006923448) (lf 909834889686761540) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 12684861581) (lf 878307492936286266) (lf 7969885253729721565240) (lf 12684861581)) (node (lf 103916399665309) (lf 1080963973643681832) (lf 103916399665309) (lf 103916399665309)) (node (lf 778319) (lf 9150566962934502342742) (lf 778319) (lf 778319)) (node (lf 3318163) (lf 1098993770618060882) (lf 3318163) (lf 3318163))) (node (node (lf 1026919682161262724) (lf 1117012567442522202) (lf 1044943972181082182) (lf 1026919682161262724)) (node (lf 4765294601) (lf 1080963973643681836) (lf 4765294601) (lf 4765294601)) (node (lf 7584161833) (lf 882810539720867852) (lf 7584161833) (lf 7584161833)) (node (lf 3178821) (lf 9002857859474782650376) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 155655) (lf 3162439) (lf 8560172030501967134728) (lf 155655)) (node (lf 30239724199943) (lf 136354475827320) (lf 8560262136579375169606) (lf 30239724199943)) (node (lf 5973270537) (lf 1116994970222805036) (lf 5973270537) (lf 5973270537)) (node (lf 1117024664621465828) (lf 76972189941772) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 13624500363) (lf 3473789) (lf 8117477196528920117260) (lf 13624500363)) (node (lf 63225878470707) (lf 8043744265628499492880) (lf 63225878470707) (lf 63225878470707)) (node (lf 100949364644900102929465358) (lf 918833285667848244) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9224480056519836713138) (lf 882798991828877354) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1482909) (lf 136350381572136) (lf 6936804525309719674918) (lf 1482909)) (node (lf 35737953542185) (lf 918820091528314908) (lf 35737953542185) (lf 35737953542185)) (node (lf 8191327264458147414166) (lf 1008926176184057920) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8255135803) (lf 107758515519556) (lf 8255135803) (lf 8255135803))) (node (node (lf 270363) (lf 102265520816186) (lf 1044936275599687736) (lf 270363)) (node (lf 105565801365660) (lf 102260219002920) (lf 105565801365660) (lf 105565801365660)) (node (lf 141302345474209) (lf 9150666042126304673878) (lf 141302345474209) (lf 141302345474209)) (node (lf 3293453) (lf 1044953873624399960) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597587) (lf 3227987) (lf 6125057699778824273932) (lf 1597587)) (node (lf 31338833158153) (lf 918813493921382416) (lf 1098997064119550032) (lf 31338833158153)) (node (lf 58829979623499) (lf 123159127375916) (lf 58829979623499) (lf 58829979623499)) (node (lf 16846250187) (lf 860288694903832612) (lf 16846250187) (lf 16846250187))) (node (node (lf 7526974222789667537028) (lf 837759150552727568) (lf 7969741127546529169444) (lf 7526974222789667537028)) (node (lf 31339638579237) (lf 864776894657396764) (lf 31339638579237) (lf 31339638579237)) (node (lf 62127843434513) (lf 9150666023434607001652) (lf 62127843434513) (lf 62127843434513)) (node (lf 1117027414004498612) (lf 1004418177570586674) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1777815) (lf 10939760684) (lf 9003056034351061729318) (lf 1777815)) (node (lf 1116998273120780468) (lf 1008923974744850460) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 51133398278219) (lf 9150548943038434689100) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056887) (lf 108858027147334) (lf 1056887) (lf 1056887))) (node (node (lf 1269911) (lf 123158188548160) (lf 9002902924058358759484) (lf 1269911)) (node (lf 11806492703664705601568) (lf 123159127375912) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1876131) (lf 115461539487826) (lf 1876131) (lf 1876131)) (node (lf 3178789) (lf 6936606350433440595976) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1613957) (lf 3277149) (lf 6789167508031340363788) (lf 1613957)) (node (lf 1053937981793255562) (lf 1080943082922672144) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8634058123378647646346) (lf 136354475212844) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175194347) (lf 1004423674189283364) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892706439) (lf 878300893853155356) (lf 7231952429390097743908) (lf 13892706439)) (node (lf 16443154611) (lf 981870486713892892) (lf 16443154611) (lf 16443154611)) (node (lf 102158438020455122562727954) (lf 7527136375461634375738) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9150697582724241866934) (lf 1004418177973239864) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 6107389979) (lf 123158389964846) (lf 1044928579018293290) (lf 6107389979)) (node (lf 9224227824150620029082) (lf 119852807585832) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675162) (lf 963883578277150798) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056431) (lf 1044946171204460618) (lf 2056431) (lf 2056431))) (node (node (lf 15100813469) (lf 1117004870861127756) (lf 909834882237677636) (lf 15100813469)) (node (lf 5704884293) (lf 136354475212840) (lf 5704884293) (lf 5704884293)) (node (lf 6778560549) (lf 1004410478170505224) (lf 6778560549) (lf 6778560549)) (node (lf 3408175) (lf 9002749773083725561864) (lf 3408175) (lf 3408175)))) (node (node (node (lf 9740061023700435124228) (lf 3277173) (lf 7969840193544191967244) (lf 9740061023700435124228)) (node (lf 16040452263) (lf 918813494458548240) (lf 16040452263) (lf 16040452263)) (node (lf 12249052440094493409292) (lf 1080959575597416494) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1974511) (lf 105014501179430) (lf 1974511) (lf 1974511))) (node (node (lf 720655664502898824) (lf 107212853706780) (lf 891802891542118436) (lf 720655664502898824)) (node (lf 101717107957927) (lf 7896026204447548293148) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327672078421) (lf 123157785575482) (lf 64327672078421) (lf 64327672078421)) (node (lf 141303956283609) (lf 1004418178241675324) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10478164998020038606860) (lf 878307492667850806) (lf 8560136028093227171896) (lf 10478164998020038606860)) (node (lf 35738221912093) (lf 918833285130780712) (lf 35738221912093) (lf 35738221912093)) (node (lf 123709890977997) (lf 1080983764853276756) (lf 123709890977997) (lf 123709890977997)) (node (lf 17249018081) (lf 134153237332048) (lf 17249018081) (lf 17249018081))) (node (node (lf 24741763391493) (lf 136352529055828) (lf 9002983993249698086980) (lf 24741763391493)) (node (lf 127008023109831) (lf 927840484519739436) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257863) (lf 1099000913752653832) (lf 15638257863) (lf 15638257863)) (node (lf 3473723) (lf 7305739390291907379208) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1138821) (lf 3260747) (lf 7969885227341442498568) (lf 1138821)) (node (lf 127005338427527) (lf 136352529088632) (lf 990902974870585418) (lf 127005338427527)) (node (lf 5436383241) (lf 963875879145439276) (lf 5436383241) (lf 5436383241)) (node (lf 136355549880550) (lf 972882532268441612) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 42333143965709) (lf 3383707) (lf 1098955282677628940) (lf 42333143965709)) (node (lf 92487031319405306755432466) (lf 1008926172962832400) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 131405532717199) (lf 9150512901047276126260) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727597867093) (lf 972882534281707562) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5838921751) (lf 98960543219756) (lf 7969822193439333613606) (lf 5838921751)) (node (lf 94300641436780481776877608) (lf 9150503880653881835548) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1777753) (lf 9150666030031676768320) (lf 1777753) (lf 1777753)) (node (lf 16846250171) (lf 1004418178778546244) (lf 16846250171) (lf 16846250171))) (node (node (lf 221207) (lf 981891933633462330) (lf 9002983986652628320312) (lf 221207)) (node (lf 532543) (lf 102262903357480) (lf 532543) (lf 532543)) (node (lf 1153045214564941984) (lf 123159933059162) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3457297) (lf 1098997064119607384) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630585349) (lf 3408215) (lf 7231862344203410636812) (lf 4630585349)) (node (lf 10920940896786378424328) (lf 1116971880478474256) (lf 8117540285406610391122) (lf 10920940896786378424328)) (node (lf 99740291233316286277107722) (lf 15033073708) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175112397) (lf 882810541331480612) (lf 16175112397) (lf 16175112397))) (node (node (lf 918820095555379332) (lf 89619862028304) (lf 6936741473815424745508) (lf 918820095555379332)) (node (lf 64324987412517) (lf 1080949679992406044) (lf 64324987412517) (lf 64324987412517)) (node (lf 7583965201) (lf 9150449851752004452406) (lf 7583965201) (lf 7583965201)) (node (lf 8121147479) (lf 1044932977064927282) (lf 8121147479) (lf 8121147479))) (node (node (lf 1515681) (lf 837765199141748782) (lf 9002839863767970807850) (lf 1515681)) (node (lf 94905178124558541550600218) (lf 1080987066341130268) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733439179) (lf 123158993535052) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007727) (lf 1004421477447696454) (lf 1007727) (lf 1007727))) (node (node (lf 1237135) (lf 1116998271643877440) (lf 1044938474622943292) (lf 1237135)) (node (lf 17248559293) (lf 131948912214056) (lf 17248559293) (lf 17248559293)) (node (lf 1892515) (lf 1004379691844468744) (lf 1892515) (lf 1892515)) (node (lf 3309861) (lf 7969624018563054534664) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9597689991) (lf 3309923) (lf 7969759128750899150860) (lf 9597689991)) (node (lf 24741897609229) (lf 7600869285471334072336) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132727140427) (lf 136347764326444) (lf 51132727140427) (lf 51132727140427)) (node (lf 16040943823) (lf 1099000915631702052) (lf 16040943823) (lf 16040943823))) (node (node (lf 44531361882121) (lf 864780749122306076) (lf 8117396144929766834212) (lf 44531361882121)) (node (lf 12416622757) (lf 85770228826140) (lf 12416622757) (lf 12416622757)) (node (lf 1089990970954113218) (lf 864793391358541882) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66528305946681) (lf 1004423675531460664) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14698127515) (lf 107214061666350) (lf 8117396152626348228658) (lf 14698127515)) (node (lf 35738222026805) (lf 8321859624) (lf 35738222026805) (lf 35738222026805)) (node (lf 51133398294605) (lf 981897976786665550) (lf 51133398294605) (lf 51133398294605)) (node (lf 2023647) (lf 115461539381328) (lf 2023647) (lf 2023647))) (node (node (lf 12953329809) (lf 981897981551394894) (lf 9002920942854914785348) (lf 12953329809)) (node (lf 1026932878448541828) (lf 136347764326440) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638241445) (lf 74773166686216) (lf 15638241445) (lf 15638241445)) (node (lf 3162419) (lf 747672310303211528) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1138699) (lf 3408249) (lf 7305793435686459179020) (lf 1138699)) (node (lf 16174817455) (lf 918813497142902800) (lf 16174817455) (lf 16174817455)) (node (lf 14832738507) (lf 1008926174976098350) (lf 14832738507) (lf 14832738507)) (node (lf 7852679251) (lf 972882534013272102) (lf 7852679251) (lf 7852679251))) (node (node (lf 1237139) (lf 100066497314856) (lf 972867685371740196) (lf 1237139)) (node (lf 7010591510958326464662) (lf 837755298235498524) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12544308438262711230532) (lf 7896134310629814681664) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 141303956185305) (lf 1044940129527726140) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14832345243) (lf 981884785264377910) (lf 882806687403638840) (lf 14832345243)) (node (lf 68723570810925) (lf 1080962874132037672) (lf 68723570810925) (lf 68723570810925)) (node (lf 123160135155916) (lf 136354475212884) (lf 123160135155916) (lf 123160135155916)) (node (lf 17248821441) (lf 1004421478253002834) (lf 17248821441) (lf 17248821441))) (node (node (lf 88255274378863047984037892) (lf 123159665205334) (lf 909835981749305414) (lf 88255274378863047984037892)) (node (lf 963883583311200390) (lf 1080962874132037676) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16577781959) (lf 1004393985764278284) (lf 16577781959) (lf 16577781959)) (node (lf 3375425) (lf 8560117987306438590472) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138823) (lf 3490125) (lf 945830694042075144) (lf 1138823)) (node (lf 1035927981061849222) (lf 7526974222785304559632) (lf 9002956974950468698186) (lf 1035927981061849222)) (node (lf 7047159889) (lf 105561438289964) (lf 7047159889) (lf 7047159889)) (node (lf 8255266859) (lf 1044912086343999500) (lf 8255266859) (lf 8255266859))) (node (node (lf 81000834017446539126980612) (lf 3539327) (lf 9003001976861882023948) (lf 81000834017446539126980612)) (node (lf 102816619585683) (lf 1117015862554853392) (lf 102816619585683) (lf 102816619585683)) (node (lf 1071978770998050958) (lf 1116991671688134708) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 112434676557187077582389300) (lf 1004403883919212594) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1761431) (lf 107215269134380) (lf 7305793449980110340134) (lf 1761431)) (node (lf 136901614297269) (lf 1008919576698273820) (lf 136901614297269) (lf 136901614297269)) (node (lf 8120901717) (lf 963882476215369804) (lf 8120901717) (lf 8120901717)) (node (lf 68727329235005) (lf 1004423676336767044) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 778263) (lf 107214866972730) (lf 7305793462074738245692) (lf 778263)) (node (lf 1581247) (lf 1116998268757737512) (lf 1581247) (lf 1581247)) (node (lf 876647) (lf 131956428734576) (lf 876647) (lf 876647)) (node (lf 3391773) (lf 1098999268176199772) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9463472261) (lf 3211609) (lf 8560027917512914272268) (lf 9463472261)) (node (lf 58827831877675) (lf 819734300642869264) (lf 9003002015344788996178) (lf 58827831877675)) (node (lf 113813212455051) (lf 123159664312364) (lf 113813212455051) (lf 113813212455051)) (node (lf 16108044492) (lf 1004413778584485924) (lf 16108044492) (lf 16108044492))) (node (node (lf 5301985295) (lf 123156242235408) (lf 8117333094534983532580) (lf 5301985295)) (node (lf 64325524299813) (lf 810733698323677212) (lf 64325524299813) (lf 64325524299813)) (node (lf 47834460741651) (lf 1080963973643927606) (lf 47834460741651) (lf 47834460741651)) (node (lf 16712130791) (lf 1004406083345154104) (lf 16712130791) (lf 16712130791))) (node (node (lf 1777849) (lf 918841538044854318) (lf 8117414162626811232298) (lf 1777849)) (node (lf 103916399583387) (lf 98959536521256) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733373595) (lf 123159127425102) (lf 121510733373595) (lf 121510733373595)) (node (lf 909407) (lf 1044957722384859206) (lf 909407) (lf 909407))) (node (node (lf 1826959) (lf 112155823800355) (lf 9003002003250161090620) (lf 1826959)) (node (lf 581699) (lf 123159664312360) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 1004393985495842824) (lf 1990851) (lf 1990851)) (node (lf 3457321) (lf 6272631650169745866760) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11208351879) (lf 3285391) (lf 8117369110137863028748) (lf 11208351879)) (node (lf 1433647) (lf 9150395787665754980368) (lf 1433647) (lf 1433647)) (node (lf 51132458688525) (lf 1008906383766503470) (lf 51132458688525) (lf 51132458688525)) (node (lf 8855513644349823500462) (lf 860288695038050342) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10035389081661512728588) (lf 963877533110681628) (lf 7969840206738331500580) (lf 10035389081661512728588)) (node (lf 16443154597) (lf 7527082315773431414812) (lf 16443154597) (lf 16443154597)) (node (lf 8929206034056095482002) (lf 123157785247802) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643491687329514818043960) (lf 1098983324787834936) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14698111115) (lf 107214463991860) (lf 7969876243231931924530) (lf 14698111115)) (node (lf 33539064504365) (lf 864786790262095912) (lf 33539064504365) (lf 33539064504365)) (node (lf 51133398229021) (lf 9150666037728258162766) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105473) (lf 118753631862864) (lf 2105473) (lf 2105473))) (node (node (lf 319523) (lf 1117005970372755534) (lf 1044942872669454404) (lf 319523)) (node (lf 5839118407) (lf 864786790262095916) (lf 5839118407) (lf 5839118407)) (node (lf 16443547845) (lf 972852292678778888) (lf 16443547845) (lf 16443547845)) (node (lf 3424565) (lf 7231889363602151653384) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9597722763) (lf 3506553) (lf 8117450174931155845132) (lf 9597722763)) (node (lf 16107700398) (lf 1008919575892967440) (lf 16107700398) (lf 16107700398)) (node (lf 121509793800333) (lf 9150404814656219037748) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846332147) (lf 1044940128051331110) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013723795) (lf 113262784528424) (lf 8117540260117842952228) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 837755300919853084) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215052822) (lf 981890277923520576) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9445854497302812360888) (lf 891820491177246788) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10805813389) (lf 100066497888310) (lf 9002893914660080746552) (lf 10805813389)) (node (lf 95509714816837451367415836) (lf 864791188308672552) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1826911) (lf 136347764326484) (lf 1826911) (lf 1826911)) (node (lf 3219847) (lf 1044950575089516626) (lf 3219847) (lf 3219847))) (node (node (lf 125356406513826) (lf 123159933378650) (lf 945864778902536262) (lf 125356406513826)) (node (lf 5436399685) (lf 864791188308672556) (lf 5436399685) (lf 5436399685)) (node (lf 1908841) (lf 860290892316508172) (lf 1908841) (lf 1908841)) (node (lf 3506497) (lf 846751502105542664) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204363) (lf 3490127) (lf 1098953083654373384) (lf 1204363)) (node (lf 57727112241189) (lf 79167790317584) (lf 1044950569250865232) (lf 57727112241189)) (node (lf 12101532535098593296392) (lf 981896874993221676) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 1925323) (lf 860278799299035172) (lf 1925323) (lf 1925323))) (node (node (lf 86321394720901) (lf 89619861667856) (lf 6936723459416915230756) (lf 86321394720901)) (node (lf 8929061900174174208146) (lf 783712100156768284) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 62127843434573) (lf 9150566944242804670516) (lf 62127843434573) (lf 62127843434573)) (node (lf 136905641205941) (lf 882803389875388466) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14429642887) (lf 119857706909740) (lf 8560181054193896308774) (lf 14429642887)) (node (lf 12953526453) (lf 1080949679992766492) (lf 12953526453) (lf 12953526453)) (node (lf 16711885015) (lf 1117004865827668044) (lf 16711885015) (lf 16711885015)) (node (lf 14020102025499227422780) (lf 1098986074036666436) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1319063) (lf 107215269298240) (lf 9002893916859104002108) (lf 1319063)) (node (lf 1581121) (lf 1080976068271767592) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 105015306608690) (lf 1892581) (lf 1892581)) (node (lf 3359007) (lf 1099005867393450088) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1155205) (lf 3473755) (lf 747674509326467084) (lf 1155205)) (node (lf 102816082649227) (lf 927820693310373904) (lf 9003056064037875679324) (lf 102816082649227)) (node (lf 120410416439435) (lf 123159932780588) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584211023) (lf 1004418176631062564) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892722831) (lf 89620666974236) (lf 801730898994544676) (lf 13892722831)) (node (lf 12685058227) (lf 918820090991181852) (lf 12685058227) (lf 12685058227)) (node (lf 63228026216531) (lf 1008923976489680950) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880247) (lf 1004413779926663224) (lf 16577880247) (lf 16577880247))) (node (node (lf 972878685320429704) (lf 107214061338670) (lf 8560172049193664806954) (lf 972878685320429704)) (node (lf 138001260109995) (lf 112155286667304) (lf 138001260109995) (lf 138001260109995)) (node (lf 138003407855771) (lf 8043744299713359953998) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105583) (lf 1004418179181199434) (lf 2105583) (lf 2105583))) (node (node (lf 4362346513) (lf 981896882039767116) (lf 7969885260326791331908) (lf 4362346513)) (node (lf 1630403) (lf 123159932780584) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 846751503112175624) (lf 7047258181) (lf 7047258181)) (node (lf 3244331) (lf 7305649318299359805448) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13356032135) (lf 3457393) (lf 7969822179145682452492) (lf 13356032135)) (node (lf 11745452199) (lf 837748701165731856) (lf 11745452199) (lf 11745452199)) (node (lf 51132458639373) (lf 927837186387722286) (lf 51132458639373) (lf 51132458639373)) (node (lf 1657386792662138960) (lf 882810541465698342) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 9731956873) (lf 123158389817372) (lf 7305793448880598712356) (lf 9731956873)) (node (lf 30239992635415) (lf 810733703155580956) (lf 30239992635415) (lf 30239992635415)) (node (lf 51132995625029) (lf 8043744288718243676218) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905775554777) (lf 1004411581171810364) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 51131384569869) (lf 98966986260532) (lf 9003056040948131495986) (lf 51131384569869)) (node (lf 68723570860061) (lf 95665833492520) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718556701) (lf 123159664312404) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658034801) (lf 127556167467088) (lf 8658034801) (lf 8658034801))) (node (node (lf 1368227) (lf 119859854393428) (lf 8560235113882099269700) (lf 1368227)) (node (lf 5839052807) (lf 1116988373152940076) (lf 5839052807) (lf 5839052807)) (node (lf 7047274567) (lf 1044909887320743944) (lf 7047274567) (lf 7047274567)) (node (lf 3277113) (lf 8560054936911655288840) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11476787339) (lf 3375485) (lf 8560181039900245147660) (lf 11476787339)) (node (lf 16107700368) (lf 123154966675472) (lf 16107700368) (lf 16107700368)) (node (lf 44535523139655) (lf 7527136372163099492404) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880243) (lf 1099000915765919782) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161436819) (lf 15033720872) (lf 9003056033251550101540) (lf 14161436819)) (node (lf 66524279136309) (lf 1008911880116764700) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804116164807) (lf 105561438453824) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445854496202495295672) (lf 909834883244310596) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14832345229) (lf 918836589504331834) (lf 8560181064089500958776) (lf 14832345229)) (node (lf 106115557138589) (lf 1116992771199516712) (lf 106115557138589) (lf 106115557138589)) (node (lf 1843423) (lf 981902374833176662) (lf 1843423) (lf 1843423)) (node (lf 3326211) (lf 1099000918718709842) (lf 3326211) (lf 3326211))) (node (node (lf 1368103) (lf 119859854671962) (lf 1098987168514834502) (lf 1368103)) (node (lf 5973352519) (lf 1116992771199516716) (lf 5973352519) (lf 5973352519)) (node (lf 8121032745) (lf 882782499154460684) (lf 8121032745) (lf 8121032745)) (node (lf 3227973) (lf 7305793433487435923464) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 155659) (lf 3424585) (lf 9002893888271801679880) (lf 155659)) (node (lf 56628540203047) (lf 15033720956) (lf 9002983994349209714758) (lf 56628540203047)) (node (lf 7047012361) (lf 102262903357484) (lf 7047012361) (lf 7047012361)) (node (lf 1117024664621465828) (lf 122604942393356) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 7453250302387237781643) (lf 3506557) (lf 972854491232206860) (lf 7453250302387237781643)) (node (lf 92484965266054652776169490) (lf 1008923973939544080) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 100949364644900102929432590) (lf 9150503893848021368884) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2007157) (lf 1004410480452206634) (lf 2007157) (lf 2007157))) (node (node (lf 1482885) (lf 10939760680) (lf 7231952430489609371686) (lf 1482885)) (node (lf 66524816023605) (lf 7896125283639350624284) (lf 66524816023605) (lf 66524816023605)) (node (lf 9076798002144061571222) (lf 1080987068757049408) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846315739) (lf 122608700489796) (lf 16846315739) (lf 16846315739))) (node (node (lf 270359) (lf 107214866645050) (lf 1098979471933440056) (lf 270359)) (node (lf 103916332548252) (lf 123157785034792) (lf 103916332548252) (lf 103916332548252)) (node (lf 1153045214564942040) (lf 1080981566635507798) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3375377) (lf 1044953867785855064) (lf 3375377) (lf 3375377)))) (node (node (node (lf 7158066364012550996100) (lf 3277139) (lf 6272631652368769122316) (lf 7158066364012550996100)) (node (lf 57728185999397) (lf 79170474672144) (lf 1044956066809086032) (lf 57728185999397)) (node (lf 58829979639883) (lf 1080977167783411756) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846250155) (lf 1004403882979688484) (lf 16846250155) (lf 16846250155))) (node (node (lf 918813498284261508) (lf 864780748316999696) (lf 8560036937906308562980) (lf 918813498284261508)) (node (lf 64325255864371) (lf 918820090991149084) (lf 64325255864371) (lf 64325255864371)) (node (lf 7583965261) (lf 1116991671956865076) (lf 7583965261) (lf 7583965261)) (node (lf 134706416615604) (lf 972882534818578482) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 12416376969) (lf 13087244332) (lf 6789203553321033809962) (lf 12416376969)) (node (lf 1531963) (lf 8855401011470265925660) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357961290) (lf 963882478765523020) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1056879) (lf 122608834707526) (lf 1056879) (lf 1056879))) (node (node (lf 1269903) (lf 123158390112320) (lf 8117477222917199183932) (lf 1269903)) (node (lf 11806492703664705568800) (lf 113258019799080) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925351) (lf 118760074371160) (lf 1925351) (lf 1925351)) (node (lf 3195173) (lf 7231754255613330292744) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221798021) (lf 3318163) (lf 6936741460621285212172) (lf 13221798021)) (node (lf 1053944578863022218) (lf 1116971880478507024) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8634058124478159274122) (lf 15033401388) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194343) (lf 1044940127917113380) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892968591) (lf 819744752848519196) (lf 7305739405685070168100) (lf 13892968591)) (node (lf 103916265447589) (lf 123155771654172) (lf 103916265447589) (lf 103916265447589)) (node (lf 102158438020456222074355730) (lf 864793388674187322) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2039929) (lf 972882535221231672) (lf 2039929) (lf 2039929))) (node (node (lf 10537361555) (lf 1080959579020197934) (lf 8560262121186212380714) (lf 10537361555)) (node (lf 9224227824150619963546) (lf 15032746024) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029609626) (lf 1008926177123582030) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056415) (lf 1044957722653294666) (lf 2056415) (lf 2056415))) (node (node (lf 1319057) (lf 112163273277516) (lf 7748542345840383574084) (lf 1319057)) (node (lf 97926681115943859833552900) (lf 15033401384) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1908965) (lf 891817738707189768) (lf 1908965) (lf 1908965)) (node (lf 3440943) (lf 6272640657369000624136) (lf 3440943) (lf 3440943)))) (node (node (node (lf 9731907719) (lf 3342709) (lf 8117414146134136815628) (lf 9731907719)) (node (lf 96218744414351) (lf 7896125277042280857616) (lf 96218744414351) (lf 96218744414351)) (node (lf 121509793849541) (lf 1116988373153251374) (lf 121509793849541) (lf 121509793849541)) (node (lf 1974505) (lf 91265841102886) (lf 1974505) (lf 1974505))) (node (node (lf 1204243) (lf 10939105320) (lf 7969885242734605287460) (lf 1204243)) (node (lf 135802102669491) (lf 9150404801462079504412) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327403610181) (lf 918839882737614912) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905641238745) (lf 972882535489667132) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10478164998020239958028) (lf 918841538581725238) (lf 9002857885863061717048) (lf 10478164998020239958028)) (node (lf 68723839311917) (lf 963869282075574312) (lf 68723839311917) (lf 68723839311917)) (node (lf 123709890977949) (lf 1117012562409111636) (lf 123709890977949) (lf 123709890977949)) (node (lf 17249018049) (lf 134148203995216) (lf 17249018049) (lf 17249018049))) (node (node (lf 55528357437477) (lf 13087244372) (lf 8560280149878373056580) (lf 55528357437477)) (node (lf 118211393151111) (lf 98961684070444) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638257831) (lf 860277698176778252) (lf 15638257831) (lf 15638257831)) (node (lf 3506491) (lf 828737103596027912) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204357) (lf 3293515) (lf 8117459179931387346952) (lf 1204357)) (node (lf 819750800901554310) (lf 702640709391581200) (lf 1044946171204337738) (lf 819750800901554310)) (node (lf 7047159877) (lf 123158187737132) (lf 7047159877) (lf 7047159877)) (node (lf 136355549880548) (lf 1004421473555382284) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 42334217707533) (lf 3408255) (lf 8117540246923703418892) (lf 42334217707533)) (node (lf 102816619602099) (lf 9150566924451595370512) (lf 102816619602099) (lf 102816619602099)) (node (lf 131405532684431) (lf 981883680853753908) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727597867061) (lf 1004423674591936554) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1237139) (lf 100066497314860) (lf 8560118003799113007142) (lf 1237139)) (node (lf 11511308765289750364200) (lf 918820094212669468) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 5973401685) (lf 927853679062138956) (lf 5973401685) (lf 5973401685)) (node (lf 16846119099) (lf 972885278027612228) (lf 16846119099) (lf 16846119099))) (node (node (lf 221199) (lf 123157785894970) (lf 8560280143281303289912) (lf 221199)) (node (lf 516155) (lf 105558753935400) (lf 516155) (lf 516155)) (node (lf 1153045214564909216) (lf 9150666044325327929434) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3490065) (lf 1099000919121363032) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2483134469) (lf 3424599) (lf 738667310071709708) (lf 2483134469)) (node (lf 1400875) (lf 79173159026704) (lf 8560262143176444936274) (lf 1400875)) (node (lf 99740291233317385788735498) (lf 131948912214060) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131957100675276) (lf 1004410480049553444) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 1171471) (lf 107212048072720) (lf 7231889378995314442276) (lf 1171471)) (node (lf 33538930286629) (lf 1116978477548240924) (lf 33538930286629) (lf 33538930286629)) (node (lf 1728595) (lf 864791192335286326) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 1044957721042681906) (lf 8121147447) (lf 8121147447))) (node (node (lf 1777825) (lf 864786796906020910) (lf 7231970447087142141994) (lf 1777825)) (node (lf 103916399648939) (lf 1117015863360159772) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003542139091) (lf 1117004866096398412) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007711) (lf 1004423676470984774) (lf 1007711) (lf 1007711))) (node (node (lf 1564823) (lf 1116999922857476160) (lf 1098981670956695612) (lf 1564823)) (node (lf 9445602264933595545760) (lf 136347495596072) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1990891) (lf 860277697908342792) (lf 1990891) (lf 1990891)) (node (lf 3326245) (lf 8559919828922833928200) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10134560903) (lf 3342691) (lf 8117333081340843999244) (lf 10134560903)) (node (lf 33538124898317) (lf 810727103401459728) (lf 33538124898317) (lf 33538124898317)) (node (lf 44535388921869) (lf 6715425586424339398702) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943791) (lf 860280998456541222) (lf 16040943791) (lf 16040943791))) (node (node (lf 10035172900632860393480) (lf 878307490923020316) (lf 8560118002699601379364) (lf 10035172900632860393480)) (node (lf 16443187381) (lf 7527055294175667142684) (lf 16443187381) (lf 16443187381)) (node (lf 981902380672499858) (lf 1008918479199895610) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66527500640313) (lf 1044940129259290680) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12550627475) (lf 878301994975412276) (lf 9002839868166017318962) (lf 12550627475)) (node (lf 35738222026797) (lf 810743593928343592) (lf 35738222026797) (lf 35738222026797)) (node (lf 68725718605909) (lf 1080987069696573518) (lf 68725718605909) (lf 68725718605909)) (node (lf 2023615) (lf 115455096930384) (lf 2023615) (lf 2023615))) (node (node (lf 15100813457) (lf 123159128072270) (lf 945863679390908484) (lf 15100813457)) (node (lf 125357547602052) (lf 810743593928343596) (lf 125357547602052) (lf 125357547602052)) (node (lf 2007269) (lf 122604673957896) (lf 2007269) (lf 2007269)) (node (lf 3227955) (lf 7969741112153366380552) (lf 3227955) (lf 3227955)))) (node (node (node (lf 2885787659) (lf 3424633) (lf 7453367388276404027404) (lf 2885787659)) (node (lf 16174669969) (lf 927820693713305616) (lf 16174669969) (lf 16174669969)) (node (lf 121509793849485) (lf 1117015864568119342) (lf 121509793849485) (lf 121509793849485)) (node (lf 7852679219) (lf 1004421475300212774) (lf 7852679219) (lf 7852679219))) (node (node (lf 1269907) (lf 102265520603176) (lf 990882084149657636) (lf 1269907)) (node (lf 9076653869361651925158) (lf 7896044218846057807900) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106587207) (lf 1008919579114192960) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303956185273) (lf 1044957721713770556) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 103914386186381) (lf 123157517459510) (lf 7748515317645549535288) (lf 103914386186381)) (node (lf 68723570810909) (lf 1116991671687872552) (lf 68723570810909) (lf 68723570810909)) (node (lf 123160135155868) (lf 15033401428) (lf 123160135155868) (lf 123160135155868)) (node (lf 1157561459784024256) (lf 990907379560972370) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 88255274414891845003001860) (lf 1080981571400237142) (lf 7748542346939895201862) (lf 88255274414891845003001860)) (node (lf 1035941177349128326) (lf 1116991671687872556) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577781927) (lf 1004400582834143244) (lf 16577781927) (lf 16577781927)) (node (lf 3408193) (lf 9002839845076273135624) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204359) (lf 3539277) (lf 972852292208951304) (lf 1204359)) (node (lf 8486322024707295297670) (lf 702640712344371216) (lf 8117540281008563880010) (lf 8486322024707295297670)) (node (lf 5973352457) (lf 927853678659469356) (lf 5973352457) (lf 5973352457)) (node (lf 7181262891) (lf 1044957718492545036) (lf 7181262891) (lf 7181262891))) (node (node (lf 81000834017453136196747268) (lf 95668450910254) (lf 9003056020057410568204) (lf 81000834017453136196747268)) (node (lf 6863008549520194945170) (lf 123154967003152) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1071978770998018190) (lf 1008923976355463220) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 112434528969722038816768052) (lf 846774592856358962) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12282159251) (lf 112163272884268) (lf 882796791798988838) (lf 12282159251)) (node (lf 12953526455) (lf 9150512887853136592924) (lf 12953526455) (lf 12953526455)) (node (lf 1549304248486510676) (lf 981896874993287244) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 14020102025499227619420) (lf 1044942878508122180) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 778255) (lf 918841539252813888) (lf 882808886426894396) (lf 778255)) (node (lf 1564859) (lf 105561438289960) (lf 1564859) (lf 1564859)) (node (lf 942183) (lf 136354475245688) (lf 942183) (lf 942183)) (node (lf 3473693) (lf 1099000919389798492) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1122437) (lf 3359067) (lf 6272640659568023879692) (lf 1122437)) (node (lf 58827831894059) (lf 837748699420786704) (lf 9003056058540317540434) (lf 58827831894059)) (node (lf 129207314784459) (lf 1080981565829988396) (lf 129207314784459) (lf 129207314784459)) (node (lf 15705342156) (lf 90166329475108) (lf 15705342156) (lf 15705342156))) (node (node (lf 9731956875) (lf 123158389719056) (lf 8560054952304818077732) (lf 9731956875)) (node (lf 11363716799950966136882) (lf 819740897712635932) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 63228026200147) (lf 1116992771199762486) (lf 63228026200147) (lf 63228026200147)) (node (lf 16712130775) (lf 882810542673657912) (lf 16712130775) (lf 16712130775))) (node (node (lf 12416458889) (lf 927837191689322542) (lf 8560136020396645777450) (lf 12416458889)) (node (lf 138001394393259) (lf 100059182366760) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003542139035) (lf 1080977167783460942) (lf 138003542139035) (lf 138003542139035)) (node (lf 115457138689183988937637950) (lf 1099000917913403462) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8191210140627507527822) (lf 112161125466188) (lf 9003056046445689634876) (lf 8191210140627507527822)) (node (lf 614467) (lf 1080981565829988392) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 860288693024784392) (lf 1990819) (lf 1990819)) (node (lf 3506473) (lf 6789140484234552836104) (lf 3506473) (lf 3506473)))) (node (node (node (lf 13355835527) (lf 3375473) (lf 7231952416195958210572) (lf 13355835527)) (node (lf 25841409253391) (lf 7527091316375616405520) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132727140421) (lf 837765193840148526) (lf 51132727140421) (lf 51132727140421)) (node (lf 1974385) (lf 1004403883113906214) (lf 1974385) (lf 1974385))) (node (node (lf 10035389081661512728584) (lf 981874339434151964) (lf 8117414159328276348964) (lf 10035389081661512728584)) (node (lf 9002857885867424759972) (lf 1008905283046899740) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 51133264076883) (lf 1080966172667183162) (lf 51133264076883) (lf 51133264076883)) (node (lf 113643749955258445145505848) (lf 1099000916973879352) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14698373275) (lf 963877534721294388) (lf 9002893911361545863218) (lf 14698373275)) (node (lf 68723570860085) (lf 95663149137960) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725718605853) (lf 1080977168588996686) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067577) (lf 122610042732624) (lf 8658067577) (lf 8658067577))) (node (node (lf 352291) (lf 113262784905294) (lf 1098986069003206724) (lf 352291)) (node (lf 6912860231) (lf 918829986595848236) (lf 6912860231) (lf 6912860231)) (node (lf 16443547813) (lf 1004421473286946824) (lf 16443547813) (lf 16443547813)) (node (lf 3359031) (lf 7305676339897124077576) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10403029131) (lf 3539321) (lf 8560172032700990390284) (lf 10403029131)) (node (lf 16107552912) (lf 9150512881256066826256) (lf 16107552912) (lf 16107552912)) (node (lf 13758931085) (lf 7527109350565335220276) (lf 13758931085) (lf 13758931085)) (node (lf 16443662547) (lf 1044926379995160614) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161207443) (lf 13086916648) (lf 8560262117887677497380) (lf 14161207443)) (node (lf 1515577) (lf 7527136358968959959068) (lf 1515577) (lf 1515577)) (node (lf 119311441748167) (lf 123158187900992) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854497302812229816) (lf 891820484734795844) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14832378013) (lf 107214598537270) (lf 891813886658396216) (lf 14832378013)) (node (lf 106115557187765) (lf 918834384642424872) (lf 106115557187765) (lf 106115557187765)) (node (lf 778331) (lf 1008926177660452950) (lf 778331) (lf 778331)) (node (lf 3285391) (lf 1044950569250971730) (lf 3285391) (lf 3285391))) (node (node (lf 125355399856260) (lf 123159933640794) (lf 972886377069412422) (lf 125355399856260)) (node (lf 5973270597) (lf 100061195714604) (lf 5973270597) (lf 5973270597)) (node (lf 8121098345) (lf 846753702135431180) (lf 8121098345) (lf 8121098345)) (node (lf 3522881) (lf 7969840191345168711688) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335435) (lf 3539279) (lf 8560262102494514708488) (lf 1335435)) (node (lf 31338833174537) (lf 783705503087001616) (lf 1098993765584617552) (lf 31338833174537)) (node (lf 12101532535098593280008) (lf 1080976068271767596) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 1925291) (lf 1004393987374891044) (lf 1925291) (lf 1925291))) (node (node (lf 112709673787525) (lf 89619861700624) (lf 7231871364596804927524) (lf 112709673787525)) (node (lf 8929061901273685835922) (lf 810733698323644444) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 44535523155985) (lf 1080987067951743028) (lf 44535523155985) (lf 44535523155985)) (node (lf 136355885498596) (lf 1004410480989077554) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 14429905047) (lf 15033720876) (lf 972868784883367974) (lf 14429905047)) (node (lf 136902151184565) (lf 1116978477548601372) (lf 136902151184565) (lf 136902151184565)) (node (lf 16711950553) (lf 112158508220492) (lf 16711950553) (lf 16711950553)) (node (lf 14020088513050675216444) (lf 1098986069003329604) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1319055) (lf 963877535526600768) (lf 891816085681651772) (lf 1319055)) (node (lf 11806208975238779568160) (lf 1117004865827602472) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925349) (lf 105015709261880) (lf 1925349) (lf 1925349)) (node (lf 3408159) (lf 6051162634893771505672) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074117765) (lf 3490139) (lf 8117315066942334484492) (lf 11074117765)) (node (lf 129205167055019) (lf 79170474704912) (lf 129205167055019) (lf 129205167055019)) (node (lf 8634058124478226456770) (lf 1080983764853276716) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7584210991) (lf 972882533879054372) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745222795) (lf 89620667007004) (lf 8117369123332002562084) (lf 11745222795)) (node (lf 134702859460787) (lf 927827290380140572) (lf 134702859460787) (lf 134702859460787)) (node (lf 50033618214931) (lf 963870384137617462) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577781975) (lf 105015709139000) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269787) (lf 963877534318641198) (lf 8560181056392919564330) (lf 1269787)) (node (lf 138001260044443) (lf 113254932512808) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003407790235) (lf 1008923978100293710) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105567) (lf 972888583004946506) (lf 2105567) (lf 2105567))) (node (node (lf 1319069) (lf 123158993854540) (lf 8117459212916736180292) (lf 1319069)) (node (lf 1663171) (lf 1080983764853276712) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 1004406080123928584) (lf 7047258149) (lf 7047258149)) (node (lf 3309867) (lf 738665111048454152) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 8560117989505461846028) (lf 7305658333200028598407)) (node (lf 11745452175) (lf 864770298930003984) (lf 11745452175) (lf 11745452175)) (node (lf 12249052440094493458500) (lf 963865983540953134) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1657395039200723024) (lf 1004410480183771174) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 9731940489) (lf 1080953531236483100) (lf 882795692287361060) (lf 9731940489)) (node (lf 65424633258023) (lf 7084369465202851627036) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327672045651) (lf 1008923976758116410) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905775456473) (lf 1004413780195098684) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10478020867438799962124) (lf 107214464319540) (lf 7231970454783723536440) (lf 10478020867438799962124)) (node (lf 35738221977645) (lf 819754091852234792) (lf 35738221977645) (lf 35738221977645)) (node (lf 68725718491165) (lf 1080981565829988436) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658034753) (lf 127550328922192) (lf 8658034753) (lf 8658034753))) (node (node (lf 1400995) (lf 15033720916) (lf 9002956971651933814852) (lf 1400995)) (node (lf 6912794631) (lf 819754091852234796) (lf 6912794631) (lf 6912794631)) (node (lf 7047274535) (lf 1044957718224109576) (lf 7047274535) (lf 7047274535)) (node (lf 3326265) (lf 9002812823478508863496) (lf 3326265) (lf 3326265)))) (node (node (node (lf 13624270987) (lf 3391869) (lf 9002902897670079692812) (lf 13624270987)) (node (lf 1466419) (lf 1080943082922999824) (lf 1466419) (lf 1466419)) (node (lf 61028331806795) (lf 1008911881727377460) (lf 61028331806795) (lf 61028331806795)) (node (lf 16846315731) (lf 860288695306485802) (lf 16846315731) (lf 16846315731))) (node (node (lf 1286291) (lf 15033983016) (lf 6789167522324991524902) (lf 1286291)) (node (lf 35737953558569) (lf 9150449837458353291292) (lf 35737953558569) (lf 35737953558569)) (node (lf 118211661586583) (lf 8043744292016778559552) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056315) (lf 1004413780731969604) (lf 2056315) (lf 2056315))) (node (node (lf 14832607389) (lf 918841538850160698) (lf 9002902921859335503928) (lf 14832607389)) (node (lf 864795044787683484) (lf 100063880069160) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1827035) (lf 1080987070233444438) (lf 1827035) (lf 1827035)) (node (lf 3350935) (lf 990910678095855704) (lf 3350935) (lf 3350935))) (node (node (lf 30239724216359) (lf 131956429054064) (lf 7969939304621831503942) (lf 30239724216359)) (node (lf 7047094343) (lf 864793387331960876) (lf 7047094343) (lf 7047094343)) (node (lf 108807751488355205487820840) (lf 1004410478438940684) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3260741) (lf 882780299124572168) (lf 3260741) (lf 3260741)))))))
set_option maxRecDepth 524288 in
private def p29702 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xeec1e44447877e111a220c3bf088110fe1df843e96fb07845be44938b06124a248c5830921125e2c1849685df0e6417742f387320bca17ac39905e913361e084cc86930e5c1a44343872e0d0a1a0c397068108560ee821484230774108421783ba085a123c1df048d0a5e0f082968537078414d44cf8782133a107c1dd041d0fc61de83f08a17160428545098b021422283c5810a0d0bb61cc82ec85e30e64178429f83c20a7a14cc1e105310a760f0829c8493077c12443f3877a0fca1f7c3bd07dd0fae1de83ea87db0ef41f64443877e110a222c3bf0889134e1e084d28a07160428145058b0214121d7c395075d162e2be858aa4ab192492a45498afe15222a2c57f0a89150e2bf85428a8f15fc2a3524b877e492a2c4c57d0b11161e2be85868b1b15f42c65317877a4c5a97cc31b261d4a8e2e992a2a5cf0f0497c52bf83be4b9a2ebc5d7257d07ce0ed81f2a4f3160493c528387324a0a407c045101d4c9602a82128f3f1e7c0cc46a18b92181c2d486a0a647153c64a47db8fb620ce42488328fb321c43ec53218e1e327298fc36717dd4c761388a54a637097c03e8244a63317bc2f386f490a31744428531780ba17c41f95315818602fc01353138026168c0fb53118b56006c109530f87321ae408982f089a30f04268530d83760d44985c14102c14c260aa80b7036d4c1e2e3860a8f371fe43cd5305828a1c142588528879f00ec1e753038b0215f429053018c8e19142dc52d18732044c176486f90e221ba665c25d048530162ec92d089a31a0c2684af3980a2bfc579834f1595134607e84d0980b332c6098351180949c601e927087a301041e84345872e0d1297fc0f309a54bf67228e3d09ae390297dc05104294be62bf858109994bde2f785eb0ea50a2e0ec828a99970d641b28cca99b32c7c66c835119f54bd61e080f309a14bce2e981f68f03211c3c051518e9e1d348a852f1838e04f2977c11305e54bb68e191cd08fa475a92fc1dd0bce08423e1d25f0f854bae058825a868f0e5c1a352e98296060a973c629010a091a972c7570d1e1c6a11cc1d700de08e2971c1d700de08ea2c7c7690b1d4b8697091e3080e46f2970c41307f6481296fc45b08b2113c8e552dd8e861ce437d52db8eb21c6a96cc1150a0d4b5e1cb86750cf20d223dfc3b70c2e1efc96ac1d700e608ea400c847100107e60cd81a5027907ce2ec804703f100fe01f81f2a5a7173c35052d1808e07da967c5a70b521c4292bc5f124ad08363a48745041a09a224ac57d017a1252966c3950eda07441d752cb8eda1632964c63f072602c412c52c790fe220442c52c58c7e197a961c75b07454afe0ed82d5257d4af61de85830b020fca377c76d25791b8637086ef0ea51f3643c87cca583076c16692bf808607e295ec57d03a2163a95dc1c7218b02f4072509fa18a089410f909ea18b441c10d90c489ab03f426a42e187220b8295cc3bd00ae031c1f952b780f6110295ac88d0f854ace0d081b301c91e564408794a5630724056c115027902a6054800d0159084e0ee8212a55f01ec221525783ba495a956c18f01a94aae0a1852aa4d3160c0639268a55301ec22252a78c3a18ca952c5cd254700fc0fb52a1807a03b4013529f8226072418b813ca53b0e5c38686450ea54a6e2bf83970e1e1d4a94cc6730b721ad435252978b7e07ba94ac0f10dfb00f40bd81088df31bf439d86f8a52708a40f652818ba24a048b85291806a037c053528f83a60ad412581f0a51b028c0b48175036d4a2e32b8276a51306fc0e4837ea5071b0c08f82f0a5034a0494152878816462a942d17b07ea460a941c5c723154a0620591829013202443c87faa4ff0054006806aa4fb008400683cea4f704ac09081b687a311d41e852798d86047c28352778db61b8c3a943cd80820f3293ac6d70fae223443552738b9a07d2938c079014549be2be858ea4db1b7c3768752a4d70efc3148085088503be03c825d048903b607780ed036d49a63298494a4cf160c329849887970eec1e5526580b6009a928c1e1058a4942931c5830929498639b86611116497e4468856904f21e4404480587760f423b9c7731009203e1dd880e8f7721e43dd47df822a06da3bfc77f0fbd1dde3bb882690a311cc1e847758eea21423e8c7770fa1497640588691049496e2e681f6a4b30eec1e747bf88561dec3df480f8baa0f423e7c1db03e51ef607881088ef71dec40741f783b607da3d8c8790f611e363e788690f7907ee0ed81fa8c73217c3c641198232047401346358c72167c31a41178236045c013410f8222043c0134461811e118292bc05d042949562bf84310929494e38e8cad8fc2223443e43a5871a0e925bec2bb01e20a6a354c08b019d1a8e35485a10d452dd65ba830705f20c145be4b7596ea32b417d8b9496eb0bf41848b74a4a303c433c829aa49f06fc089813ca49705240a68444a493052c0a49248a2a305b40bb81b6a29f067c0d38182a2930fe4209840f2019436e20a919a83db074c0f650c1a182452492590db054a4542860d14f05620a8c15790c0a49b1d0439c814b0689492e15382b3217545268a79148a49303c401385b50539453e8a782ab056a42e28a7d0d10552453a8a4d0c322920ab48b352478942344a922c4a9093629d2921c05500b206da920cd8b0a2235da91fc03d0211) (ReplayFast.packedGroup 6 0x108c295537b822e0bca9bcc0b5090d4dde3878548a6eb044c178537381624dc61d2934501a94dbe41b8792a6db1c749b4c79b11114d8e0a2870506594d3696380d4a66303fc01352ad884210c42158c9c82e705cc65048638bce204e02882128cc74ab40b141738cc61da41a58ca7102632043ad8863038a16342a58567193a1c040b98a55037a49261d292490fdd05ce4098863038a198c3b4858d02e60e041cb933090c70e24409c8630cc61da40e8858d102615ac0c08c8717de32541e2827114aa023c83892cb8ba20f22409c6630ed207442c6854b10c62dbc1a58adb1026321c2b28c9d04e2050c52a81b900c62fbc04592ca90272b6c331876903a216342a5886316de4d8c52a81b9011a018c06c878910264d329b1c2710cc54cd69a283a4a5571d6c1d248638cc61da44318c8726a64aac1c4531d8a96159464e814302c14aae4318c870cc61da45b7834b03a216342a5856b0aca2b6c64e814304e229540dc806304da2fbc629808b0162058c067d2c7019d31d628681870a360c5c64c8c7509624cb435892ab1075218e65386630ed215f41a5886319021d6c98e81c50b1a49bc0b984a9093629546468649092a02f4210849707020e5c9ad81b709f6326298ec38910c7198c254931c8eab05342a346638cc64cd43b783ad2669198e31a93350e7a1cec3aa8ca516de0d2c3b68c8126c64da42fd886314aa06f433183a490c715ac0e285890bf6028432e886110c620743fb93490742062417b82ff18ea146c08982f319324cec64680bd092e4314029936b8be20fc29b4c63526c615ac0e28ca50b1212842568c8d14aa4d9e050813321894d960d380e4a6c74cd43b68388a6c34d842568a54a6c32b6c640934b0fea1fac2508c8d092a10842188c9d26bf050c2ab935d8e0214aa9adc54b0ace327464a870109621c7429387eb110d4d662188546a6af072c2c653358c6a4cd49a98ca0a6ab10c49345353838a15ac2c6533599424d4c5b78ca50c6a329c3ac834b071207442fd865d10b221942c6854b0aca4cd29a9cadb16de329431a8ca7069612842fd84ad191a328452a81cf0b1a152c2b28c9d0286221638087590e3a221c44287eb10ba14ac32d84210c7612529a8c431269f055c38785468cc71fcc42e865d8cc61c9c32e534d88ca0f1464a534b83764d263b083a4a68f159c2c653458f1e1fd29a1c03903f54d0605e9254a67f1724305533d80f602aa99dc63d07aa121a99cc7f710c54cde0e7858ca66b3274999c7010e394cc62be81bf26664cc406e926f025206da999c1810b194cc60df858d037e159c2b58c9d190e49bc07292bb0a3602e405b8c8d08820fb464c849b08460f548f6532f8ba607d2996c1430e0212c4294532b9f4e102c7d7532987520e2298dc55d19294c26321825aa60b179c97d52ef8bca182a975d2c702c5035e06b888f0cc14b2e0b180d9258f18e43cb52c58e0214a2961d2c70e394aae41784f2a52f06b409e528f839649ba946c1c524dd4926432871c999701f40429262912b013402781b691271de43d041998332213a448c0d50cbe223e3c88862911b192424b442b8e0210aa440c0b301ad1f3e01c87ce90ff002c00b810890f700f4946487987324bba438c759258921a60f092488d5306e4354485f8afe4c22424c57726091efe03987be908f0774665483f87264baa3fcc57d259510be1c692c2885715dc95543e38b864a3a1d3c1d3252d03be0ef80ee850f076414341e983a607a212cc38d074d08ee1c9825883af075c11d4391876e10ba171c39105c508260ea820884b70e4c12d43c7876e10aa0f7c1d303dd07ae0e981ea83e3074c0f8428d83b20a32144c1d905110e8e1c683a287430e341d0439f871a0e7a1d9c3b3078d0ed61da83e289830ee426044c78772131a261c3b9098514ae2bb852a890b15ec24245278aee149a3fbc7f90fed1f2e3fc87ca8f731fe43dc47918ff21e420ccc84903311e664248798902b212440a481d909220723f5c849107d1e3e424878e80131fac00447af8fd61eba3e9c7eb0fa51de642387788f0b211c3c2485d90be217240dc85f10351f2642f87c88f6b217c3da482b90e220aa3eac8710fa920be438882e900f21c44034865910221fa41cc8811071204e44088128fc722043f147c191021f02425c88d10951df6446877c906f223441b47e1911a1f823ebc88d0fad215642a8864908b215442247e990aa1fa23eec8550fb9210e4348842901721a4405478390d21e0a41ac87b1069166e43c859a8ee321e43b8482190f2208239bc8950e6d222e4478736909f224c39b484d91221cda425c88b0e6d166e425859a8f47213c2cd47a1909a166a0ccc7a303311e763d081988efb1e740cc40098efa00223bcc77900111dc63b8800886570e3c195432d871e0cb2294c5770a5113c62bc84f089e715e427944f58af213d2243c57b090d491e253924688530edc214442d876e10b2262c3b909894bfe0ef931a90a30eec42843cf87760f3a2c7c57d0b1d4bee0ee92fa87a30eec1e852d98b024b6296ac3c125fd00fe0ed803e841b185c96a40c38186083295bc3bf256d135634184d4a5530efc954527383b649ca957c3bf255d0f361dd83cca64f172c92c4269873609a20fac1db03e912662c184988483077c120424583be0912121c1df048515062bf85408793)) (q (ReplayFast.packedGroup 6 0x6f49b853dba6fe07b29ecca87094634fa9d3c681274d4f5e381871ca7ab02340dc8162a7a71da499b53d18d5a144c36853cf839e163a9e6c1a50a914f2e05081c1030549960db80f724c94f260ab870f0a894f1e05b80b9004d051e0a48147278701a40338026a68b4d1412c53bf82821c0c19553b583a21fe29d9c1cf24dd4eae2e8863085c71ac408682e2a72f0dc41189396a73b157c56d47a38f5e1e8a56dc35d15b51966437885d0dae1cc432c52a180f2077c9505387823e142a07bc0fb01ee06da9c2c2bd26e9154e3ad87010aa649229b9c397029606da54cc14b068d29de53b84a3095a355253bca99094229da8d3c2450c9a469a9b6c653018e125a9b1c34f04624d8a9b3c2c103e94d8615092c921814d6e19683a50fc61fba990c079263f187c12246a58cf21a9298ec1430aa20582307c84b27551836306859d0c1d198e0dc878f0f32198a3cec79d01a94c6e01a80a2a5d731d40b052c981e20a5a961c11f0a114ab608a8508994f0f041df8542994b10e40aa8546994310c46434c9da70e206264cc151036d321e39c873d0a8e32060d3926298f34da40b14c758f321f9a56dc1410e064db40b14a55807a028a442c32d0a561fac3f34461834e151a0b9c46102e622146508871838a4e4a230cca510e229542308adb191a05cc0e08885194216242539367190d2b6e2508460910b31d452a8c7915b622146534adb994e328463a8a5502e62b6c64381c118f209c4640875b193a323405e864924c610843b4935b24de146c64c4c9d8936118263ccadb0c6931d656d8c87095211825f7c04110a12b6e0b9856b19412216138931f19011efe01b8895004d05ce23087bf02e632840e7858d0ed2329444284a7190d221656d88851902328423081730f7e073c2c68ca706d21da4652873d26c12dbe01d83ca82e7152c3df8adb110a32040dd8ca706d21d6c95587f50f322dbc6438c75194a05cc04493b9273a04fc0a18c7917de32728d3c62924c52fbe2bf839708c2126c6508c8d039e1da405e864924de06dc24b929b00b613ec231c5ed07e105ce56d8885190206ec95587f5102a0da43df846102e6126c6508c8d0c9212542108bef0122118c205866720d131d65b78c87094e11825b7cadb110a32040dd8ca706d24b0c65047bf94aa22146408adb02e6329c1b48b6f0f7e321c046855f0152419a3dfca5516de32843df8ca518a71da49ab47bf96de2b6c4428c8103764aac3fa87990fd611842528c8d0f7e022498d836903764ab40b1939d02864e149908c788f7f2b6c98d8461094a32342248b6f15b6221464081bb25561fb495a87f50fd61d6c1b48173255a419c93491a70116314c96492490e061efa5b7cca115b6221464081bb25561fd43cc836908c24c742548c86910b31d456d8ca104e218d45f78271194a329c1b88b6f0eda11840e6858d0a96159464e8143094217ec4428c8c98eb072456d8a55194e31d40448871194a1dac0dc826d17de02a46298b6f06e202c4650858d0aca018c2a58c9d0d52050c97551ab8f2a058a64ac479015131d60e48871194a05cc3b58bef06e2022c5b783af19421bbc031813b1f4921c6256846188c221c464a80a101be4ecc6408bef02e6329c1b38c74992b4ecc6408bef08c221c40e08173194e1d6c1b38ca126e6327438091ab194a1da42c6926f0a96492438e8c95030a221c3f5851b0a5212c464c51ab994e32849d98c8110e2195c8d58634a76711841388871038232843b6858d0ad618d29b9c14d0ace060a438cadb194e21c46438ca708c205cc5f7809106e2418c06f8c758c6a199c7fa91ad16de00fc11490d290e321c456d817317de0dc49d9487195b621c42a58173037632846408565259a1bbc64e8c75192921c62a58adb08c232842b28c9d0e022fbc1b892c3190209ac1388c5310e23292961d2ab0fea1e6498e48718eb24b0c4384461a76a2fbc52a8ca7277e32040de875b06ce4f0c044937326e2314c0598c8d24d232840e284610b1a1da49e2c4710c69118665393bf190229540de8bef06ce1d6c9e1808926e202cc646937318a649a46508421074a1fd440a93b50a9615ac2308c86a7872fbc65393bf19020d9c52a93b502e6418c650808f2356321a232c3c508c94f0680d8fbf043a3f329dfc17319424b3409a86eea76b4ed465353bd88da49a29dacbef14aa2b6c0458173276a0dc46408b6f19424b34377806302763fd2991c1c50ad64e4a974c4b10a4d46ae0e281730ad6060c974814d18f232741a9932323554eee18b92cca7730e940b193b78f321fd29daca5503724aac3fa87990f1e0da49cc80d50cc6314c059855f0aae3234643935519394ece98d91aaa7630454285539582824e529d7c1470292009a9cac35d27294e1609f81432709205e06a8791102d4eb633b92f4911f17ec031865d111e03623cec6390f394eae42b865e81af17ec03180d6a7531aec3a944858846190c24253a78cfa1d4a9d2c64304754e8e0e192e8a7431dd43d3539f8ee21e940f8539d82820d440b152ab86d24aaa9cdc80708394e6605880d4a72f05049cac70306594e4e3b4858ca723187c121538f878a47129c6c5d524b11f7e2c087dea7171d6c924538990ca1fba998c10326614e1e41784f4a70b151c64e53838a3602b29acc14d26b14e0602083caa6ff1ebc401537d8e0a) (ReplayFast.packedGroup 6 0x19b427085af049238846f5844908f211c47218e3300e6185c29284c524ba10b2001d40d1c76138433682a100060af47148cd90ffe215434c87151c8611e46f54cd99c76138474942b985724faa5c7c39707320b0496442c380ca0b0c2dd85c11e2e38b49528dfa858701941cb8399058616f45c78679058a0a625c7ce4b1c324a947cc42c384fe38b473a82c31e39019613f80650b8a170c73a82c51e391e06007801d014d0e9e00a80a6846f2d9c10d839b072a037c13a86671bb501961d38b67072e0e64a1492c90b5e0a8415d82bd171e3c5c6fd8eb71db2092410c8e83049607ac3d687811c9e3704015806507360e54333827880cb2d9c02580cb00c9081e10382370b352e3e1cc839725920aec1508b6707360e540198b8f10ce1ebc0f782191cca39ec6f84b8f87320e5c96482a12852168433585a924a250345c78e131c12386427086970d8e182a5c7c399072e4b2415e82bb285216842d785a924a250345c78dd119b21b1c1248de11d6639fc36681331d193ace7618eb30d9a04cc7734ec380660f8c3d688011d270ecc2248deb8b4216bc31b4de18c163e62124c3970736092266cd40d073249446e88033072e4b2415e82bb054250a42d7866b16ce1d240d48deb043207bc3d6880107661a5c2248ef119b215147ca92a908a23d2266cc17d072e1d043a78395280633626e8cdd11ef613640998f8a9ba3139c27081331ed12e3e1cc839725920aec15094290b4216bc3359251281a39945c78de11ba213842748f6f08f218da6e8cde11d2637426f0c6971bc23a4e2068f649bd70e641cb92c905760a84a14866b04fe3a4c6f586969ccb2d9c10c821b1b6d2e3e3638399072e4b2415e94290b4219ac2d49251281a182c15083971eea3e6477684e10d322e3c1a98b84971f0e545c74dd19ba213846f04deb87320e5c96482bb281a09fc74984e11d850e9ea068b67072e0e6410e8deb00664944a1492c90cd60a8415d83a70f5621542058f4d1eca3afc27086cb0d2d36ce2388db29bd737ec6f58dc11c9f0e6c1ca8e7a9bd710647814b67a85e2d9c23b94249b8f37ec1268e8296cf37ac5b38e4f1b8e018476a8ef49b8f37ac5b38e4f1b8e39945b34deb96ce4f846f58ddb1bd62d9c7278f3108023d72a12cb6727c24acca124ef59b82101c77a54398016496276acdeb16ce393c20983fb1e613a4e1cc8ed524a23a4aa1bc6e70c093bee03780711d06398c77d5435856607baa19c00b03ed50c60bf8384a85f2d9c1cc839b042250b62ce85a70c6d50ae2e7869f0b5e18baa14c397073203c414f54278e2a1a6265bc2ff196d4abe30e92aea82719dc9ffc5cf0d3d4e8637586a298ff0e641ca8c7e9f0b4e842ff4e75872e0e6478e93ff1d35371e1fc84131b8d092603c82489cdb01bc04a4e65a7c237026e3d3e11b8d398e1cb839b0c5202141244e5d80560ab41d34deb9bd62d9a72ac00b10091de63bc87ac9c9f0e641cd85f100ba085a70ece1d1c9e3e2c3658f849c9f1b3c3668f989c3b3b1c76786c91da937ae1cc839b24bd36ce30e92a896cf39b472e8b67008a201473685d11cb92d9e7368e5d1caa38745b3802f28252d9e2248e6d1cba174423b84691bd6398c6d98deb1c9e39b472e85d11caa38745b382a107360e540f885bf1cea199c13d83cf256536ce72780711cca39b472e87ad0f0a025406683cf1b65393e72a8e1d280a0934727542587360e541394e6d9cca10242068e6d026636ca9dbd3b702c1508e29692a8a84313dca0fc05307e1507603986170859336e1a8836919b5506e333860ca83306041cb839507090f462ea83d0a82f0d745ff541588ee2012a09c4771bd5504633b869ea81f172c1e4540d872e0e64a05c0fd0d060a7aa04c03b1009501e0f4878301290006000800303ae1e3414647cb8f961cda73dc0df04e539661cb839b27f139565b382d116ce0b5472c8e7b280e39545b387410e9e010c92d8e750dea1b2c1cb8395020a2bcaa03c2cd16cd50161cb839b2721500e09986f6a80305ec1bf53ff8cf20a623d4c06f012d1e0e3c187a8a7fb05f491f47db8fb60b8a9fdc397072a0e029fcc07904814fbe2e8847307914fb627b92f49ca317941f84c4f8baa0f3a5b3cb6727c639425b3d3ed1c3a0e5c1cd839516ce0a941548e551cb204c41bf817b256609ca5b3c39907362d9c627839718e22f7c11893911c9d4fae1cb839905320a5c2d0800f03f531fe9f5832496cf31fc0988b66a7cf19dc3534b6796ce39b46d984171cc92d9e63f82f727da38749f793e70a1a1bc409d851d1cea36cc114840716ce1ac408682e30fb613d29fbc5cb27eb011492c4c7fa7ce39549f787410e9e31fc37b851f27da38740998db3044a2daa9f8c5cb079d31fe72a93ed1c3a4fbc9f3874103420e549f882ff044e39d4373926f18fd4fc69f3874103424fc49378b6aa7e719dc96a53f1a7ce4fbc28f8b6aa7db175c9f393eca7df4f9c1cc839502e60c9472a830106062d8a9f6ce7b07320e5402181fb0b9a39d49f58173064a1b2c72a53eb8e821d3c9f4d3e50de94f9e3a083990e9e0e549f18e5127ce38742eb8e7b054e395496083250b9a4f929f3d3e31ca20e641ca82a5055a395473d83250dd604c43748e6d1b66106c73a53e5826a1bca9f1c39707324b229f0c39907364f7e028820ea7bb0e3c381884aa6e3))) (q (q (ReplayFast.packedGroup 6 0x6ac17292c9068e05fc9944eab8afa2d1a1dbc5830b024c5c30f825d108e4c7c1978015041e0b9414784bf044e0edc59f8edf1dc611f476e44bf9d720fe475d43b7844e0abc59a41d98b02160c72a83ec80530edc0148eab097e0764262c73f0e9a511a0ecd3e30e7e1d342bf86f303b2131429284d71acd13162be8f7d09ca35b20ecc57f1f1e3db426f81d8897f00a41db8eab27c63b542be857f098a3e3c7be84d7097d13160fa86c9098a3db276ac6c726053aae0fa8f4b1daa3aac36586c91d7a04d47a04ed58e7e1d349f44eab9e964f8c79e84df0afa35b273ec5810b06177c2ee8e6f9cbe4c5c77c4c1d8b02160c73793171e5912fe2928d62897b16042c18e7d262e3cda0ecc5251acd0126078829c80530edc0248029006200bc78a8e450bb24962024cf9727c63dcc33681f50b763d0c03884bd03b24b2c78a84e108a616042bf85831a2a345c68783b3097e109c02487fa897b12f4a218f14936b174492c44bd81120f0c23d41d983a607647228eab07c3174c9b343c78b02160c2ef85dd1ce64c5c79743b7811207d426a8f791de23c5423d83e08093209c1db8049078d0f86229803103ea16f49f08f7300e20edc2c0857f0b06307468a8d171a1e26d41d984bd097e109c3fd80498ee2166c02483e11e69307622993e11ee63b542c0857f183a12c460d4ed58bae39141268e8f0b9e3b52778cf7927c21d1c7c98f9d1de2102c7a84ef189ba3bc27cec45527c215f42bf8f0d0a4a34a27c9c08908f53e2630f86309ef34f840448f3d1e863bfc22e84dd08f615f468c4f618afa15fc61e4f478b7e00bc0f84f358bb64af47974f1b86520832777c67901e20b1414e42038b8a080a769c6d110de213270bc0410ba250526efc053257932362c085831f2907d6a1181f51c2e15f42bf8c8d1bbe3e4a646cc8d1f3a4fac7a384c58a4a137c2624c8d83ea385c7248c8d1f2539262be857f1bbf11e42b64c8d83ea385c9f58f470a4a131426e8f1b03f711dc40741f5a7d63d1c2bf808903ea07ec7c9845509aa3c6c9f08f790a4a137423d8d1689ab173c9fa41fb89aa15f42bf93ef1e364f8c2b78f79020a3d8470985a9274a04cc2068dde83eb4fac7a3807109aa1cfc2c0874d0b063e74a228f9327c63de4a2493ef1e3613840fa80310b82512c1508c8d0ff63b4c09a8f890de613bc0fd8f3500160fb20fad3e31ef24fbc78d84e127d63d1c0fa8e490b8600bc777944b88a60eca777c02f0b8615f42bf88030f5e07c412893871ddd07d62be857f0ba607d42b75449a7c63de426a84b5097e1312a23c135285f1bd49814c8d85660ac4a1744c58afa15fc6b141fb8b06160426a84ef1e6a4c5c73c81d5104219b49f58f47076e13143b8804900964af46ef859d0bb604c42cd81fb1da6109c72486cd05663232a22d44328464fac7a38f9d1e3613a42a580890e8e11ec77854438ba24fd2a20c255019609caa1fc3b326fe080a9d2c5810b063e241f593a4a87b15f46b7543b8afe160c0428629088d50be77793651c914fae99b84691ec23c6c1fa93eb1e69509600a80a2a8474f8c7bc44418afe160c220843f001a167c40253a18b0215fc9d053eb8b0215fc2c183eb07da169c00a8446a7b74f6c1d953d988ba0eca9d2c4ef1e693abe05a93a489ab15f42c0857f27d613547c98d770a9a348c9f18f790a4a13747a384691e3513569f5924908e63c6c9ec8f6108da13547a341f5820a07d226aced3036215f42c0874d0afe160c4f68d3f08fa3cd498b8e7905e632f416c8eaf09aa3de427092511f39500e2369336a7d716042be8d5ca7b34fac7b0857d0b0616049ec53eba7d606d42c081a30b063d84a0180e50276019c7c483ed07fa3cd2a01c0df08ee377c2068f1aa7d715f42c08d230afa16042c18d3f266e3d1c2be85810afe108c6bb4f999f32385a9f3c6570c614f8e2c0857f27714f8633b92e6a77303cc26753a1878213529c3c17f0add4dae01c92f29bdb380498b8deca6cb174c16881f4a66f15fc2c192a98c3a10fa924c57d0afe15b27ccc5810b06104c1fc8dad1c023e5602983ec9ef71c3c0ab83469eeb1d6c38092489edf01749b54f658ec61bea7a6c19b26c93d263b293369e6317941f74f0388fa29ba778c4af0a963bc277ac2b504a207c2778c5410a4a115468b4ed58c3e18da761c61d08853ace31484449d2705342a44e7f82b615c273dc2e5042939d6172829a8fa3045428245938d864e1a101c03303e1001e07582a9051a080c0f840018002164c0f587a50f761f340034001851200043e887ab03d139962c981f08d4b0b143524ddb96ce0e641ca821d04360c9409886e91bb50e0e1698397072a05fc1c142878a5a4b52003c289050e166400381d6846f171401982369c9f1d7c725c3a31bce1b4a449c397072a0b2c1c042038f9a1e92100c1d50402080c4494e4385964e8271dc1bb277138ce1cb839517c22f8c1a88ab4861f0b6418740658b9e0192710c61d0c6d08de5b3839b072a07bc10e823704e538663d688010765384e2e786a69c130d4c5f14df18b9e4f9a6f3c7f710ed378623794229ba31d7c36988770fee096266ccbf317a72f4c0ff8b38998f0da4603442d85a60e0a161c5af0d3d01966f5869e800701945c793e300060b14725424986ba331a001c065171e38b41618de727c650a4001940d1c76) (ReplayFast.packedGroup 6 0x1e3388006a52701bc94952c186264e12922c5e12489404696090109b5b17146d653e58b7e4f92a25c5cf0c614f66018944a9bb70b3c6ed53bf80624f62242c0b509094df60a2937ca677128499d532d8aa24cb263fc2cd18fd4e0e1ae93bea68f07149a352ab83764aaa9acc1cb27051fe62b49358839b07343fc4e798072496a446c0bd111911062208e78a8c7518ca32899306a2238aa32c35306d2232aa31c97913620d74466546187fe102c86e545f882a0ffc873545d83c2077ca2dc381071251660a5834888d70104235933ca8af14b4222545581da0422a17c5bd006650ba961c6c32585178e2f085e30ea50c3e10c82a5061d0b8635782e0a8a7159c4385451829a1512a27c1c50b11513654684a31a8d51262d585a30c09511e02d83eca87f50fc2068401237950fe80683f52001508ea1184a3095a353aa11ca7509422a4a922c6190b8e16e2689c057036d29ae9228a6b0946344a9c3d3871526129c5355387895a12a469552e7838202e40db52b7a5ce4e1c9608407256d4e1e97390111ffe0ffc80252e7a70e4b0497392b6a70f40447fe52e7a58210648dc52b7a56e4752960c40d258143961fc840b21c9482e90583f907ea48aa905d20b081647f2960c41307f647ea95bc41908024702808d01120360fe4804501188160fd4808511d88260fec88e529596ce087410c8ece98ff175c96085cd18fd3c8e97b924304293a269d3829c9cdf160c05e81b69cd315e46c04e618c9a16e2650c5650862328472ec58d0336067c2a38e1f8e8a498a6f6c0b3094a18f42434dad806650fa64cc079048d217e0e3885f278615fc64c43c78382028486242e583860eba036c5f505ca01b41e380291c1d01b670b82e5265201b2172c06d05ca36b420381331b8936d60bd92709b5b01b42038c4f0bea00a40fd8dac8bbb173c7c444bd8b9e4b4c2d78630888301b41ff8e6887c316042bf92e7099e16840079258878f100c03642e587f201b2077c469088101b607781d900da36d49798047082639ba0ecc5810b060f82077ce1f0bea00a46f6806d1b6a00ac2df81d3078e0ee474484bd0cda076473080ef0b361e949f28e5d056a0b942ee40ef8c224e1c0778f2283b317d40148ded00da36d42098e6f0ba211dc0ec4e898bea00a46f68e8903f639ba744c06d082636d2737c5810b0639ba6efd43907d907de2d4859d0d4d01b66468ddf0b3a3a246f6806d03ee38c2744cc8d1cc201447504e6b8b3a395e2d386309ca705ec52a40ef8c2e03bc74441f7807207da6efcddf1ca61e0c7184e53a88e17747298e571bbe17d473582a1055e00a476e92951bd939aea2385dd1ca6395c11385bf03a64e8473583b91bbe0f1c39f874d0bea51247448eab1df201b46f692b71e46185ca1184bd0dea1b2c33681730b360af43d28edd049607aaa11c73f0e9a508c2ea86fb0d4901b62fa806ca893511c2ee8ddf1cc201440ee85f5005237b401b80f100f2009c1dd8eab1df1511e6ef8e6100a206c43a6827f02620bc410a4ea1806a39f606f806a9ca7377c7504c1d802e0a6a2eec5810b06394a1e3c5dd0bbe0f1c73e813518394f9611481ee9d4339840288e7a9cfb39f42ef85dd083636d273ec131078d387e9f18e6a878f17742ef85f527ca30740148ded27c639ac70f84d709b2136c1e38e7d07a212f270fc5df0bba395c2fa87831c3e089c9f28c1d0d9e1d3439f86fb175d394e75093171ca539ae2c085831cd64c5c794544589c23ca2a17c22703dd508e39f874d189e50ba9f2c5df0bba176c0998db51cb610647934e5b8b02160c1f54db58b02160c6e593171b690b960788687005237b439f874d05420acc72b8e5b1cc23b7417283a927c9396e2c08583262e1bf472d4e578b02160c75d93171cad39761148e5c9bdb16042c18deca7cb4f941924e1f8b02160c70f541580f209129f5c1311b614fa630f80eea57b00a495e8e10a74b05ec7a34f999f320a941578e989f333ad41548e949bff3e646ff53878afe160c03d8446a6cf010492c52b78afe160c23592b6a653100c1fc8f10a57b3e649f78dfe9dab0a6c1a44029805201b499b84691da94a4e127815d012d3cd62ab8d629d0f1a446b943b78cda1a5a036c1f5005250ec99b846900da09347558e8680db00a499b846903ea3aac783857f0052160c30e844700da4cdc234802f03ea16fc79a87850f5a07b41db82271b8a04c475c4f35889200bc04a857d0b06128c61245d98bb20f3a104c7cd0511012e2ef804b044608221dbc5bf252500a60148f35076d3e7609a8e269e6b3cd47bcceab03e93d1e1d482c907113d0609a8ee89e7b15f42bf93869e6b4fbc2be857f0f0638bc12893871db50ede1db80289de3187c12343b7876e4fbc76ac1f51d5638bc3c1c04325e50ede1db93ef03ea15f42bf802f0ada15bc224815b02fe3aac77f8e9f1db601c415480970f063d1a755c41307f2102c7938c8d1b9d387e2ef85dd07c3387c98b8e30876f12fc9d093ef076e0f842be8e2f1c9a38f42708c2c897f19e41628e12876f07d49f783b7097e3aac10e8229026236d275ec6791c2512fe01781f50b7e4e840d8873f0e9a0bcc92886f5097e3ae47628ebd1cae3b5c229821d09c24f6a25fc73f0346089c59b8b4b05fa0c0459a8b3b057a0eba1dbd3ef0b02160c98b83b71d56089c25f82bb0e8e)) (q (ReplayFast.packedGroup 6 0x92c1289048aa8f437c88b821d23a9551603d847101554ce60e790c4995732ac661c2ff0616330a597cb1b0a2a2cba2f5c5eb04213ebe99c95268b9b17343044fa19f5e08847d0554396762d2c1808b36aa43407c7e7821d1f812bf68c18feb0832462a578caf115f94ce699c9520995734241818caaa2672e445bc830117893ea67d483f91f5d42be2fe85fb1ae140b6857824f20594356128824b206d419683290d5049a44ca7d1c24b1f453f1e81a821b20813ed67e38f9f049e3ed27e3d541049a3f1aaa0cfa1043a3ebaa9fd03504464092a9dc30b06062fd27d9d53f1fa23f0c7d982211f6d3f46a9d822704323f42a9dd53b1fd954fea9f822b043e0894853553fa21e426c11190cea21f08a410d910eaa7b17ac109553b843a3f22a9cc4ff0a913f1e7ee821d1f8d1a6633686989f9754e47fc8fb9043a3f2aa9cd53921b2088c84e5539843608a48894de78bf2379aa9bc5c70c1154d69d88520a7034e0495b4b7b96f62f22a58c9bf094e27fa5dacbc50a262ed27e6d4b12a6a3f347df5535843e089485154b1a216432410d8fe6a78352c49e04fcd84323f32a99d16d1fce104c8c25531a21a462c1118feaaa47548c11182292131548e85b821b220552c6a5882230452428aa58d0f1043644827ecd4b11faa3f742058fd8a96352c420c95229fe354c47fc8ff108163fd2a98d5310832104c8cb5531a33610348d64683821e04f207ec68301f9501e037824d280d54be1a88990aa5b45dc20583ff22d154ae3f287c91d5d379e3af8de704b154a6008801f0155526e2fb86609a0f526c68355278ec20962a92c3fb20f9548e206913caa431d8432d551f8ec2196c99c9348aa3b026c04f81169f5b10647d6551b833a06b407244f18d5a13c2578d51b06a60da4578551b99ca0d4459853698e0605049b455198e02050c2ab8528a6d34da438e551783961cf4a8ac51b24dd46062299180865706940d68087021d0b86170818d065533161ab8cc49bcf379c36a54f5a9ea4e523aac5670ea953161408cdea9075314a415513a30a1b248c352c7a30648943659222a2eb219438b40d1a58e034207ec0fd09a53fbe7f783fb22e954468eb91fd07f64072a7dc28f29f60d12a5fc68f0d222a0a8fbc7450e9652fa685c1bb23ed33268bd918b07f245c21d1c75f07452bf657e8cc906ba342aa87c5e907e5522e05e8492a3ef1d7ca4550178172017a806d01723ee10641ff900ca3ef407c2009204a02f405c8fb840724455436a86840f08363fc2a86d19b08223fe2a1fd43f202e47441fd91f6aa17405c8e88413244553662e494d8aa1317a41f555079336126c4cb546f9412256c1b1946ea41348241fd91e6aa0b01dc03a81b6aa07015c1f741938d5a0f540c984f48c47188c1225501810206daa7fc101004d53f60b480aaa9f7069417854f98016005405554f78d9648eaa7accad27ad53ce1e093c913f952d63118242a8e30244a5a429386f60a4ca38531d86c24c72a78c51f279d53be0ff82e2a9db178430454eb80320fbaa52c1bb06c20e8a905d20b29490a461898290885f06ec1b4842f1bce534aa70c7570d1a5382a74c49b271d19562d485af0ca94df62bd937d0e0a536aa73c19d0a0d52f62ae94bca9cb186431854e383ba078417754e1a7ba1c0c1ae94df90fa1c6aa6ec579265a1c04a6dc83911154bae2ae938306ba050497554d98bc21812a6bc6190c6539863288e60a9ab2b241b48c4aa9a71d5c34686d2823b141c281811d07dd53461e083bd0a05248648f89210b7151d6180947485230a449ba54cf988a144c61a4c9da1d20fec87146d9894602cc64e46d58db21c9436a54cd829a134aa65c3530e065326346871aa98f03240db54c58e564b92a61c07d048934be69786911911530691191d107f247daa5fc549034a142a64ec10d193952f638d9369a6d20582a5dc69302e51c862ac86930e4132761ea86b11939446e88e911aa2ef46148bb83f922d952e61b48ac6a417482c8f583ff238552de258921ea96b0dac3ab868f0abe05949b48720a9670a3c94154b1a28a104c89d54af821a13caa56c3190de93eae7d5908b082641c2a55c053092552a61fa90e2993b327424354a7a1ca43c2a52d20b23ad439687290dea947069417a52e1a5aa4b620c9c193090d45269709148a1bb104c20390dca9433efc86f841321e1527e08e8216a93b00cc1d9549b894233baa4cc11f05e5525e01981ee9917294c2518c8aa4eb49d41715495895a128451e433181f20cc2a49c8390fdd059e0a18c79266505960b2818502cd2dee5c9830116f511d602c8214879711d41e5545fa1da517c87b548180ee5202a48c1570691523e02e821285d30164174548d9f82106487b548b874652266f386d69d0f1a3c7435149a03e4524800548782ae05341c3548580b613ec1f8433186620a72a41c7570d1e1b4aa12c00b284942f687982a7217951eea3d8bfd05f2304aa40c16f01450ba61748214a8ff01dc0b780aa857f0afc178547d8a364ab29cdd39b103151ee17e830717e951e61ea84f4a8ef03c414d4181830202a25f3cbe718661a3c61854758d5e1b5aa39c0531e6151c60a58344a8df1a3c1839166980f51bc1b1834d180d51be5ff8357182951b603c80a6a8d71a4c3488c4ca8d303d414d546780a60fbaa32cb9706e22a929c2c0150489) (ReplayFast.packedGroup 6 0xf940d387070a9147de8fb8490ab8b29ec2568d648e0f1c1c38585b8ab6b568432494d6ab67192493146998b86137c38a82b50d3110de21b95b29ee3072caaf858d0ed2129c6c249d39a4e129c6c345e38af215ec69f84a7095235049e98a70886f15ec2bc84372b8a10c42f18d431bc635143468d308bc715e42bd955f1a7d10deae284310af65724ae595cd0a3234e46ac84370aba2c5ca29860c886f57242bd95c50862573428c89d31a72572c21b95b52b42378c2ba8da92b9e3dc42f187690c195736ae595c92b8a10c421b95b52b42378c2bd8575139e35443768d352b9a36a42f195d19ee2573e27093f71e25178e1df85e2ab9b15ecae284312b92354469a95cb0dda273c21b83bf2b42378c2ba84e909be4fdc6d18f0b0bc714e426485e2ab975724ae284312b6a567cad08de32b9615ec28c95c31a71572e2bd95c31a695726ae2857b0862146c6f18d53086215ec3468d34ab8b56d4542851b2b893cce79983f51e3157162bb8d630aee378cae28d8b2b8f1a346c655c5ab6a147454255c39f2213a4629d3f51e312a162bb85791aee2a146298d78950b15e42bb8de3150a35ec6ad85770af23d263468d7c950b15dc2bc8d771e9212b454255c1aabe35eaadfcd430d1a3512adec57b0af2348c69f84a7095235fc4468a8695172a2c3468a88ab7712a453c55b98e96122428555b7881a3772adac46d2b65178e2f185b8ab671874ad086369a9b199c78c4d4b9a961a346a6545789ee14b4a2b85af099956b61ff8ef6ab3f102cad6959eab6310646e155af89ca3c4aad6d5a127e956ae30e85b8ab5319943a940738af615dc0398617072156862e895a09ba70faca338dd509ee374aa1ac2272869565e01e959680f711c403d80a6ab4f09c41c444298af615dc21455a584aa09daad1c5770af219b426055a18b8e5684206840b081237740998f86ab43171c78c959f883210546e181331e1d567622483c8814b037c052559b80ea01ec931442980e210a278fc0cb00d5378e6f18f1f0ba2378c9fa8f1e81e703cc01355998a3634f27cdc6b725b13e3602285d108d220126f1cf8d1f36378aacbc17b2a893e3620481331f193e6e20c840d1f364fdc78f559589ba36b2665c06725e108263248ccb263d000610c82d903d200043d285990411564e1cc86b90ea53ace0428eb2a4870174ac9460383961622300c6030c0216e289cc6b70de943763b486490b1a067c24b4fd5a486085a7ded139227a101c7ea4c9d9f7a437464e55938be20fba7decfc31f760fe47de53d58d7e14229cad3a7053131d6257852892bf05049ca8c7527a925564aa89e7141a1a444af4955a97627943478954a9771a34a5d467b8cfe19ec3a94d1f8d761d4c33f850a995b347c642868f1a390cb6656832cab231d5c3819395195a1c6aac7c6750ce61d4aac6c6e90d45562e0dc83710116058aac4c7010a9e1c5a984c36707493b2605a93089d8f3b2476381b6ab0f1ad435985b8ab0b187c64c51758ece0c7c36a486d863621e2398c1ad092d1b561be82e48cb71d743b686d50cb61cc439686d10b1a21b42a591748dab216c42c886f10ca1b5436882f70e564b341a58718ab0739e407255819c3a05caabfc01f088955f61bd8a98aaf71874223557987d65424ab6c5ed0ea545fe4da847a9fdf3fbc8bf55618a2655aa2c5c7650a3e162a91bc4dd09d248da645c10301fe0e6c98a81b702924cc20e2d5610ad60714ab68c8b017603940998588aaef07741344c8b8ad64ed46455575802200640354c8ba64609f2526cc8b095a128452655738b3a4962ab8c05707d955b62b593232ada073413a556f837a0e923e1c63f04b61f0ca4d556da64609daa4dc75d29351f2e2bd83930c861f2c12d556b8c7a1d742fb866110b62184417956aa68b4d1406a556b903a064a161c5cf058618c2ab4c5b10b4618c2ab3c5f70dad53ae2d694eaaacb1ab42899478a66b4cd406c556380d601340298496aac34c8c050856b276a09f236cc63d0db138261f583f100ae498a5f0cbe11c122fc2a44c05300d54d6e5d785f71759379e1858de6a693522412c47c583720dc40458166887f189421f47618c3618c211dc37d063a0b920c7c34f04621d8431f87c5047606240c7935a8f8b1f1495a87e30fda0cb40c2934880db01b40fa555f8396147caaec76524dd395e2e386671cae1822a1bc5e50c111de63bc81e88bc31784a1b555b86a62a8a99ec3bd26792e065528b9706ba2e02aacc5fb0cb9555e087885eaa5b45b42079184a2ef45dca96917307ea45f29bcc64326f14f9601593e485231af414842938e120a4aa4cc6c32931523e2f8948ea4cb0ef493240d7895a035a886d18b219608748865555aaaa089c11090a4aaab43dc10c9122aaa7446410c90e0a67b17a42dc5217a30a442c10e90c8a11f47848478453242d4446890821921e14346888821d21a127e6237933c93df27bc4fc84b113c5554610e908aa3f747ec8dc840323a947ee20783f723f5488e8d8840b2331447e876911f043a488aaa7c3f7081e10248fd5247a1b241a412691369a57139427191d69087491c4218d2aaa9b4124858824f205d214601d8850aa970fd420591a29087491c24d8d4e8ffb17441e745618ac2210c3fe508188a24202aa4c24d22614146812824f21314126128824b21aa0874828502da05a)))) (q (q (q (ReplayFast.packedGroup 6 0x10346ea4d47882e10246e14c538af2276c265959f2b42378c6a38549034e498c3248d5d29da314a6a3c4cb0af2276c4f589ed2b3e56846f187450e0e12442f28c531ab934ce0d281ad1c3e15224edc4cb086e140c4ed874b1a2f1d142448a85a79a141a4edc115086e140c1f283bd0996568428387430d761cc4931843b086216e400888050b0a10dc28183e52b42141c35b860a8e63069c24585488a07141428181ad0e96125a265c5770e62132c21b8de31b1a15dc2bc8d771ac61a347cd8d8a8e6315dc2bc87312b8215e42bb87311afa2a146f14731899610dcacf95a11bc6276c3988a911a960f9462986051903072c2c74a91aaba1adca7349db886e132c4ed8507033a49bc3b48a910aee35942538d16952310dc2658507033a49bc3b4873d2aba16240d685032b42378c54883e524c61814233858493b710dc2bd85770e761d2c937819f13b6498c69949db886e132c39d926f033a14141de8587251a1afc35b86bb2b42276c6f14c6daafe16e24edc577152215c44ed84fa950b1a346ad473183965574937873b0e7a14243988a908b0b10dc27fd59f18d9132e2bb85851bc610dc2658c8109fe2a1494744ff8aea4ecc0e7873d0e821d942c480f7152215c426784d3092a125c2d784ff249606da2c2c4cb190210dcacf95a11bc615d42c293b3279e073c39e87410eca162407b8a9109a612542d484670c0a31b67c384091e31161626584371bc615dc2c28587150b1d943b48c6c8b0b132c21b928f0996320421b959f2b42378c2bb85750e7a1d043b285850ed22a4454280f7092e498c25684cf07ca35943028e70990310dc6f18577033e55749378769152202f4636ca85095a35946c7868d1b212a462bd85771a9634ca542ca7b151e1a3454844cbab42378c2bd85770af235dc6a38a8507ce0f946408c6d036602f40608a8d095212b46948d890996003c26985770aea3b2c33d87631b15132e2bb89f50af235dc1e08027099618ac2dc4c6d990215dc2bc8d77150a13f4ad08de318da34a42538d8925aa15dc69485750cfe3b2c6b183c91b160f143b195cc98db15ec2bb8d471902498c2bc8d77150a13f41f289f5078210dcacf95a11bc615d421985b90cfe358c73886091d96362c3b187532b262ef41cd8b67198207fc6364ecb8aee571c6b14e71ab863e1c23384e71e3132062bb85791aee2a1427e857b1a8e10dcacf95a10e7a19246b194ed0aee1bcc7c385151b152a162bb857b1a8e15e46bb83c1086e2a1424b874b25592a162bb89f50af6351c2bc8d77086e56840d680bd27aa1424546874b0d7612a424885b9086634a2342c61d088913ee21985b8886f15ec2bb8579086e2a143428d771a8e49a427d84f70922522c324827689f710dc542857b0aee1a146a3926924a6567cad08de309f6498c05e8c810aee363434686931b16326c8ba827298a73ddc2708c5289f71a145428577086e15e46bb857b1a8e280c1f384fb13ea27dc3a886491b12129c2568d29151a071c7378e7116564ebc01b83c69ce32a1434292532b3e56846f1815b190315dc5958d8d0ade1574ae895c294071244249874b035a142a342d5d5150a10dcad085790d0a280c1e08c811b06281cae74c818af2124427b8d8294071a14aea8a85086e568450191f7077a320450395c8990310dc3a285491d2657545428685140647dc247875107ce13ec2a18c81095a39c454b8a0724c939c65428572990357543248a850d0a3652501c5791b051a16aea9253150a10dcad08de3031615e43498e7126ee280c4f689eb0a42325c66f832119021d2c3a28e611d261a14592827f25d532069318491034e03142a483f10e861ce42f286f4940710dc7388de32b422a1492995d50d1a47dc1de8c8114065722640d5a1150a494caea8de30d1a567c21b8c811ce247dc3a28e931da215cc2a4848f0ea20f9c27d84ad1d964994501c51d140549960a8815503360ef4013809f10be4312768c6491b2714746c94ecb8a3a2a52738cde32b42567c21b8a8524a657546408693078239c427b84c90922522c3248e61116a12b44ff4e718af2325c7388e778922522c3248a87095a35fa738c5790a42134497c8cbd06423dbc73885e51d5a3b4416c8e769ce315e44f585310aea0fc4082800b002a015c2b9926324aa1d446bf9265095a071c5434c818d26062c2bc934f2b86150c23084f71ede148464b8cdf0dbe0c844368105197a2c942ae92eb1d960b6473844618922124c3a284608a8715042a18745190157562bd8a850af234fc6f192531aa61a3428e8d50a6ef055c9bb55cd9b461d4a929d253150a35ba9c1c5771ac5494e54285771ac62a142bd8d352b4210dc54295cd24a612441de89df2b91494e3a2874b2b4210dc54295cd0e5e1ca44ef89e11cc213242a08e930a921a142a58b1b02ae09fc66a938306ba494aae9c87d0e39573e2648e60ab9b2a14ae5c5791ab92a16aaf8a849e933d142258f18990f29e42558d5e950b146c21b8de30af615e45428c870aca39747a48d312b7656d424a4f49ab96378c3468f48ab9715ec2bc8d432b6a12a424a8a889e93378c2bd85791a8a12a4ada8495151539766928d270d1a3452643c5770af235ec7a48d5a950b146c54284372b96321c72e55cb8a36378cadfc57b0af234c42bd85792b7d352e2bd85771a955726248926309ee) (ReplayFast.packedGroup 6 0x563c3a986bb0dce173c30d85b907ca202c23484908d771adc08e850709a6003c9c686492ac6352a326c489087a193408e85cf036615d408e8577017a2a342568d890c92563c363869e8c9b10f40cf9514891f22b4adb8f18891310f40cf9515091210f424784af0d6e06cc2ba811d0a73563c9ff45038e8613f439844af817a06cc0d685750ea6140c1de83e5023a12bc2e787068a07142c29c8490895f26fc25488b4891f10f40d98575023a1224ac780bd0862328424883bd07ca123c28e86b70ea61c2c35d85cf0b7222d46a584ad1b8627fa247d3ff0239122621e81ad0e96123c284851d0e9610f40d6848f0a16504c08e443d904a19342818651095e04742ba8489077a13dc27c83e71516498c218843d137e203c54886e7162e368cac784c8962f15d42058f771b5613743a985331f212a4694d8ccf023a26fc35193311a5a2c242b9855d06ba0b4c7754a8b823a19244e1c5cf29c922b620595b08913047424984970862203c24486e7101522ae2d285b70d3d20962248503023a161421d85cf0c6d193628d84ae8b0b56d49314503895e140c2c292630926146c32646bb8baa496400885b88c9b193408e857713ea173c99e4585877e140c32884af023a161435d84d309ee008c24b8e610b92202a35dc4af0a361aea328c65107ca125a244c11d0c921224a6c880b9e66102cad646bb823a140c2bb89f5022a56e424b83e50991140e2578503023a19dc33c85770aea146c08a95b92b1e0e645b38d9d19820b6409a8d9e8a0712bc93492630c9204742d085e10d760f2608e86770cf21684335850308920f247a446bb823a19dc33c85af0cd6102c4128efd1d3a1aec405844f1bf920962d093f4901715dc2bc8efd1e1637f407584c724ba10a235dc5770af2505470b8efd1e163a1407584c724ba01ca281c5770af23d147568f7701d6131c412880b00e610a474893211c2912be08e84af0a061d2c35d87518cee4b6235dc74b29a2047435d85cf1cc1140e257811d0aea498c24b84cb07ca140a35dc577251e27d22c2c3bf0baa49641e4801109f5140e1df811d0a06161c2e7861d08da31b2281c11d0aee27d4264c3bf0b9e56aa257c11d0aea13249318497077e10c421d83e52b420f2425784cb0b720f147878503296210546a645038b0e14b454893fe8997563c33b8502895f125c1f29263087610c41df811d0aea132c25785b9086e140e33981af0a0d12be2578c81137d132e1df86770a5a16e42c389be899304742e7811d099619dc3a594d10c9a194426485b889971d2c68b850289931924264844929ad13263a284c9034a067493789bf086254e424944c9802219243a8874b0a12141c2449259095e32844ff84ad1a9622d40e38e6f0a62037c23d44af937e270c9d984ad1155125645788ad095610dc3a58e610992141a21bc7070ea6498c35d843b0b71047608e8437251e047421b8603086e132c08e84950ed21bbcacf87350af6062c2b3858519d634ec69b84af162116162bd8de3023a1d9424a8769151610dc377959f0b0a33cc6ac8ba70e6a062c1858fae8b0b15ec6f1811d0eca125426587691516159c21b86ef2b3e1612545cd570d1a35522c2c7350af6062c3468cf1162e12be1b4951e895716a42d683e513b51256ad0811d0ed2132c65092a72b42132c24a873d023a1d943b48ca109220f941e486050b09125608e84cb2b4215ec2bc8495095e1cf43b287691a8636146508d25095634d454444af886e4a3c08e4495823a132c21b95a11bc615ec2bc8c871a8e1a3424a926f033e35142579262892b378c6a3868d190e047426584372b4215ec2bc87691a8a32846938a8b092a12be62984ae9a8f15ec2bc8d31099604746508c87086e56842bc8d15251e1da46af84ab14f234d69538494990f1b1c08e84cb086e378c2bc873d0b0e4ecc2b28e5d2b7e19246438a8b8d8e1a3454584ab1b0d314e21883c882a3054401344af895e139c27284db1e2614b478544af9e1e13842748f6b0a5a3e0208ec4372b4204741e6cddd079e0f341fe84171b910f3679584011ba9047608e84372b3e56842f28f870b0a105c629411d8af60f342bc8d3f086e56846f183ef001612bc08e86b71aa215ec69a92590a2a3dac2708f0e895f0fbc0059467086e568425792591a8e374c2068f0e93b739842488497087606b49ea85b8879b276c26583cd09920f0421b95a11b2237741e492590862004473084909bbb377478783f51e5537761fe84091ded36464ed84cb079a13241e084372b42378c1f28d91086210ec29683c90b7226fc4ef83c52b5e3c3a6c8c3cd07ca276c26584c9078256846c883c924b20044730870724c6069c23985469b230f341f289db09fa132c1e095a10b0a387c2048d471b22498c05e86091b4615d46ee4e1f8b0a0f341f289db09fa132c1e084372b4215d46d38f0f081a37546c89263017a18246eec60b1b871d8c3a995750e0d364632494ec879b132c21b83cd086237746c885850bca507c6a54d9189960f342188ddd086e567cad08d911f0e17946e14ddd8af239da6c8d5a107fa105c6c883cf1b913646acf95a11b22370ea1c83f09b231794629c3cf1bb90f362bc95a10799276e26595a10af2276c6298431079b56f469184a9150e36442f28585079a502495d4d91886e56841f8941f001620146a5cd471e1e)) (q (ReplayFast.packedGroup 6 0x1fe4931869f0d4e12540d380bd0ece13ec2658d95095a2a5a27dcd6b095a29f2265c437019612bc39c811d0d0e1cbc0c8818b0e520b1416994bd068a2bc2257cb2d095a2862145c3e501961cf439c811d095e10c49d6828a895f56842bc84370792032c08e8d23092a129c6bf44958ec61a7a244c11d01961b941e493fe886f0f9465080cb0ed21d9438543e5823a173c1f286c707921a7c08e43e58792032c21b80cb07ca0f2439e811d0aee27dc4fa8d8b0dca1d8c6c48489094e12b46948a8d017a194427d9262886f0f9439d851b25c10f962bb85791aee1d946bd43c981960474343867907920f943b2876d086e143428d873b0e6615dc0c587290af235f467f8d7b092a392c2bc8577095e33fa21bc0cb07ca1db43b283c9023a19e439d86870e5e15dc0c587290af210dc6be8cff1af6180c2a58495091a12be17b830126ea32ea24ac5770af20d2c1b483531646493466e448d8e364e241d144378196047433b873b25b10f961e4811d0cee032c39d85770af235dc96c83c90aee032c08e85a10e66062c37283e51b1210dc2568c4f151a496402092ba87cb1b943b583e51a0910de2d085a90c0a04cc24743e59b1a362c2868d630d460a44660858506022caca69829310ee338c3fb835307450f2606587390e7a047433b828b086216bc33483e48517124439892628197047414580cb086e12342d086750cee19cc24a926914064e0c69987310a0e498c3248d6b0bc20f242fd8baa892b032c14585771ac604742468677086e032c1458495022a56e224ac6730cf215d4ac784cb25360e645b38e631b36367466a8cb306520b646d08e431b3d123621b80cb05161234281849513be568473095c9087610c42dc86bf095e194224ac489086e123428180cb051615d44ef84948a070f041df83bd23ed125673084ab13b61c1c2dc843b24c606cc2818752891b032c1459382891304742ea85c909fd10f62d28636886f032c14595ca87cb173c31740cb87ca0a2c2bb85791ab6328468a80cb094e357a065c3e526ae0a2c08e8579019610f453c40cb8af20a2c1f285771ab6328468a80cb2b750f9628d926f033e19440d083e5051604742ba84a9095a1224650880f137226dc68d84ff0c92172421b448987ca49bc0ce80cb051604742bb85752b8a192426585cf0d761a7a1f2c28b0aee15d428d926f276606740cf81a114f6568424a428b891a122436383e5023a15dc2ba85790d46568434f86750ce60a2c6be9347165214e43a9929b072a0e646708d03197e0d4418088ac8a7315e414583e5091a15dc6be8ca10c92274a145c11d09121b1cad0869f0ce619d424683e50af2150c9a3828b0a72156432d8649094e2c9a32dd3470e6615d439485790ea64a6c1ca839903422bbc57d8ae524de532c180850d110621bca69428b823a122436395a10d3e19cc33b86750cd61a9435182a10aee15d42bc865b0ea62d9c6d28d9d01d6131c41487d305160a3416c835d115b367c1658da08cb712342a18ca12b691616180842e8a87047424486c72b421a7c352848d07ca1a1c399872f0aee15d439485790b0a11249a985390aba072c937850d115a563c3248d790a8633fc5d985f90cb522b639985770af20e541cc8b671b3a33fc65d82d9085d161608e880f0aee0f942bc8d21023a122436395a10d3e19cc33a85750e1619243a981b31b4616146d984591b311c2ea15811c8c9b0c44966454386d24b6c441886f0e1514e62bb857916463284583448d89121b1c1f2811d0aee15e46bb864d091a2c949ff86750cee5142246c5791b0615d42ae8da90a7215e42bb8d770e5e06440c58d7f2856360c343843126a2150c66f867706ba1a7c24685d51f2519361f285791b0615dc6bb84890d8e04740c587290a964ffc33b864d164a15cc218937719be0d749b4470b8bee1b42326c6750b5e173c2bb85791aee1fe431b448d98f24b6a244c3e5023a1a1c397819103161ca42bc84890c9a2c94246834b297a360a246c4890af20f943268b250e16325c73485771aee04742ba88ad1b424eb454492f9091a03c40e3812b247e2a1c6de80cd1bed2a262bb85791aee32f49288e970502337c4f5c1570e1e0d12246c6b925f2044c33c804902ae4ddc94d848d036d26fe19189be915b0dbc6c1470b891215e41f2864d164a39a41908d830aba1c2c45683691a0226fe0e483ae915b0f942448e690af21934592811d1b06157438589ed0d3627ac34e8e61064215dc6bb86870e5e1ca438d8eeb111215cc3fb843124c6067c05e83af150e55bc680470b8af204746c186870e5e0644394834b0e36221c43e88890f321f843fb92ab1a020ddc61a8cdf2b164e5c543826b18d5193624483e50af239a408e86870e5e062c3948d830e1645d4680864d0e32209644483a58fee0e92385c11d2b421a9c33a857909120f94734811d0aea15dc6bb89ed13d61c2cad086a70cf24be465e8c970ff23a4c691843b2532129c6bf86492b1e4a6ca628d9c8e1737c408e464d8af2360c1b38c3489130f9408e857909123284aaf8d251ee212a42538a891b0a10f605e843c89130f942bb85792b8110f632492630b9e11b471043e5823a15dc2ba843d033e06b40d980bd091219341f2926f0a322a3c2568d8f0a73192429c43e5823a15dc2ba89f713ea2a346c586b7095212b46948d890c92) (ReplayFast.packedGroup 6 0xe5c1ca940080070e5c1cc800305424b22001c39707324b24a068f690cb63e2c27083c300060af4773825108b336b422c8f528cb70e5c777442d872e0e54216465987322cda328c4e109d23da42968f7e8c0f16049d44605a74e0a7a301c2630425062628083f281e7170c77a40d9806e03ca069c0d3031203622f1c75d0fe219643f945e1834a0d122eac75b0286155c71d45cb8a964ed22c4c75927ad161e108820f0b4e4e12170c35705c115d6120807d2a010a2633783290511151618c86b90df5150e29784cc8a5332b4a5d8d2e8a331284ab545038b7e07aa27dd19b232e0ffc8ca443d8b6610f2227c44f20ae416c2259058889f13ec8b6844f22d513ee22c9180899755ec23d443b8d1a32ba1dcc5a70b3e181a1bac43b23790dce2d685a50c0d0b1e2d885a30c5d0ae62ce83f0840f077cabb4205a586523ca4c41e98d720bc2049c37501260dcc38981bd0331075615c8e2d058e00bc77d820703d2140c5b3839707324b2474d83b903aa2f7c15682a51e3a3adc6ed8b3683ab0754141828103fe0814486877887730e641cd8bcf05022f42163c20703d2140c1cb83951bf6000c72c8e9b1d060ca4a008ed8840f140c3a081a107320e6c27d85191db237ec72c85291d0608c4a0c858d18a907a61638399040e07a474d8503057238b45b383291db20b2475b8219166d081e0f48e9b16ce0b6475b820705923b62103c4cb0a0507a61508503057238b45b381d5072e0e641cd83952816000c784802f07720aec15e9429058a3adc76c866b0b5e3c7410c82430b8607a474187a50f5621542a18545040e2f522a2c35306021a522a1c399072a2fd41a88105156d140e2818b67072e0e6c5e9852996ce0e5c1ca84fb0a323b646fd800302f63a6c1bf82d905923ada281c39707322fcc28c80030a063a6a28cc2b91c5a0224a028dc68a070e641cb8bf309f63b6415c8e2d16ce140c1648eb704322dca281c399072e2fcc27d8ed9057238b463882a5055a3adc4498f1c89f70ae4716824b058d0ae65c78e9b16ce31fc75b82d905720e5c1cc84fb16e62cdc11882c689970ca4163d4051d050ae628182c705723a6a163c4cb16ce0e5c0d981a107360e54163852916a50b1e2a1850316ce06cc0d0839b072a0a0413985191e2e088c5aa8b4f16660b1c1a78ed88a872d9c0d981a107320e6c1ca8b510a53088c1398f170a334a94ac1450396ce0e641cd8eb7171e3a6c16c8b5109f72d9c10f82211b8239e478b44cba6d63702255c39707320aec14b44958dce4cfa247c03728aa05b493d44438086496a1f2d36b01c903be0778e45092a301478a41ed8b02160c1f240ef892a3c5470b84fb0b06132c6ec848f03da110ca398f2f01de3d6c7a1857d0b0611f461241ed9c2207b478a93f7005107b62658dd91c2200bc24785c503da1eb440084ab27b2140c7a144ab8afa1d342c184ab1f2e4f847b984d900523e0ca3986e72a6912ae27084aa8a0714a41d944cb8a063d0c26580ef1e29140e28c8f970b8638442818443043639cc2f3854309963c522a1c5cb0a73199c304450380e200bc24781ed09961eb478a87850052172c281959d012914a622493368a33132c26a8f148a0703347ad44ff8c3e122227dc4951e29132e2c0858308260fec0fa83e51e5d12562c18f5b1d560fd420681f51e5e51cc6ec448f892a3a3c1268e111eb6123c2c0858307ea10347978f951bb112ae9f18f72892b187c24a848903e912562fa80291c223aac247ce171e2912262e386670c61110e0fa822704523b340988dd88877481c27091fe879b0ea485d42e185fa0a0438187570d1e0b8443e871885c31f5c3f082e08793523c0639242857f153c424411d8e4a1c8c25884f30a52032e41c882c808f15ec08e80cb0aee0f2402385792b31047602383c90a36011c1e685650792032c08e955f276a15e42bd8ced1a6214343998d43039607142c686a31a8a2c4c39d8369085e16142ae82f719623bac08982be87cb17941f543cd879a011c1e4851b019615ec2bc85e31a210f361e480470196047440783cd0a321b9c4058f95091d0f3602383c90ace146c08e85790e52062c2bd872f0196011c5898d11094e12a4ad08d4114e21a7c244827119d90f26023811d07ca132c1e6856507910f362ea85890b0e066c3b2941107990f2602384cb092a04741f285d50dde032c397857b03161ca42bc83c919da2c4c244843a879304741f285d5008e132c402800d019612ac93783c90e761ce42d7867708862a12265c3e5023a17542bb857b0196011c2bc8d3d039649bcaae873b0ea21a7a255c1cb008d12562b3944e8913351469886870aba0da4aaf86a31a860a442468301196110ee0e583c8879b151439c85868793557434f415182aa0542023c3c9008e0f94ad0811d079a1b9c97743cd81960f24023848f28ce16a4ad0811d0d3e032c023857b07ca15e428e8d3e808f032c1e492430af6568408e9259079e002c02383ef1e6216a41e684378d3e0c8435343cd9f662e921e4d5a1079a032c2bd95a10af234fc08e83c90af615e469f86770ce64ec21f2c0cb1a9613fca398ddc8793147434f428b98f21c6a065c11d0b9e1224065873b0516534421b83e507921cf425584cb092a52c42dc843b24c602f49c3449581960f2424a811c8997032c21b83e507921cf439c811d0862))) (q (q (ReplayFast.packedGroup 6 0xeec1df83051b5a037c467499b877a0f048ff83f5243522b61de888d077646f44569553132f09bc98848f792ca0eec1de899711ee286c1ff94c091ef25941dd899b23c6089c47b499b932e0eec1de83f52981265e1dd83bd077e0f048f891bd23fe481422885c50066137411393da92f704c4454496587760ef4942917092630eec1de91e124060fd49104915a6ee15c2467d08f119e472422a907291f312641638ae504ed23d623e91d0919f114422e9082915b23e41ea88f491530eec1de943e8bc30a3c17782ed0e86178221bc025002610da41ec5b50b461a9a24fc7430e721bda24ec39d04f912164bb859313e510ae09d911e858f0ef41df948a82cf26cc4d38167119e159c4d181c5132e26741638ae51336108c54842c782ce233c0e282c682cf127406b89310726059c21589af12ca1d5c24289a7093e20f444587e3272e245241ec5770af6268c650899a893f269c24f899f0a0b0454282449f885626bc3ab848501ae24c41c9896507820efc4bd9377134653744ce449d877e0f0438188ac890b035c49883bd077e18ec3218491133510aeaaf89a682cf0b1c4d38167115210aca7889ae8857269c1638ae5133610ac4ce83c1077e4ddc4bd80d71262190c2bd89970abe2594a70416787820efc4d382c715ca266c215937712f6035c49880b5132e157c0dc808d093e059a215c9a3132e157c0ad80d71262108c215883d1036121424f849d115226ac2b893d295cb0ef41df880a81af55a413780d69523265c1dd83bf2a0e4e3a547c263036d2a2e1de83c10af215ec4e889cb0a361f42282c3bd0782146c2824a89863a4b32543d53f04523f1a542c9710b2627b2538c19b075d286e1dd83c1247248bc26e91e281af035c1369568919323242c988d493bf3e947d18f9e93b743ec85f82a72199274e46e855d13c1059e9a6808d02cd035e06b89b6937f1adca6849b78b4616c431b4965877a0f0435786ad12ca164c4cf40d781ae269c45488f3136615944d19323119e152c48a87c50eae557c4d748f3a64600841dd8013077e028c23d40d781ae23ca2b3c56710cd25a60e5858a81af12644cd89ab0c7a22a405989b30eb2269c16380d703720714467490d86ba4f5a24cc653093122b64bd870126ee268a24cc3bd077e031c24c4893a45a4784270923a911f0f0428a850f140a21b616f89ec90cf0534653454d8ab215344fe4839880e46fa405c6490921200699195688ff3031c93341e9851e07a23f4c9690b2627623e9c701265a1d5c346883729bd1f360df93728f532f1428a8baa8ef3461c87982af235d1d9623692628ea3521c19c92ce8e67507c398c51b0b1d1c9617985ed0d86507a391d39b26f11c4e18b92d08e17146c37746bb86a64f5a32dc0692aad19662f686b7283d186630c861b0ea519461b28a1a8c531d2c39e86fa8a8b1d9c2a24459837e322a05fc39b017e020c0db443782fe0422216c5ed0d6e0fca1f3c471255d0e2e23692a6870702f4ad942df822a1adc28e850685bb0c0c63942bb822611d2144c70d0691021604286290489095e0989305261e182a11bc6b910d907ee0de836501164cd20f5c6ad0a26559a0b3c14106ba058a074c55702cd039e32483e7092d024e3b389be800f12b444740038b3e16bc3534001872a00047738003072e0e02000c0030002075400381f31c7d001e00081d501ce152c00081d501260e5c001839925923a9c154834b034206a40fd8007030638ca049c39700060e649648ea705520e547c580931efe1c5463d8c83069e2fc2073d3ef1efd000e5b381af036606840d482a100063a9ca068f6901263dfc0738ee7171e0aec1628e3f1d8e3e2c10c86990b86219c3d7800703d5039e00182bd1d4d024e00093ef03a9000e0018e3f000230140ea400381d2000c773800716ce0e5c1cc839b06523362003c24b01d1000e1688e3f16ce06840d481af03660b24763821905b21964a028e8d000207541268e171c190006000932f00060004a028e8d26ca3b9c1278b8f1d4e0ca45b381af072e06cc0d081a907320b3476382d917e5000e00092a31c190006049800100063834169865a8007000400182a127f5000e00094051d1a38fc1268093006617140f887ad0f0a000c7bf845d0f52056c216400380020e0c0494001812638fc0018ea7006617147738001046e03a4154825103e21e943e687bb00de0ca40eb8007041a16647b48f3f051a19dc29680e709a5000671f80031d4e3b9c15480930b9e00cc2e28b67035e06cc0d081a9073638349908e8d0652092c00380011ed23b1c33b8436846f3dfc71f80031d4e0aa404980330b8a1d240d4825108ba07c4aca87ad1ed21e149f992930a8e398c74640939c7e3e2c11b86bb1dce09440018ea7055a116404980e9a80a3a32049c5c5006603cc3d688010d4a3dfc3d587e90f0a1e943e687bb04a2000c753866f055a369c5b3838b00de0ca414492e30472083414682dd05be184c30a82571e7e03a4049846d0ca239fa35dc0031d4e3e2c15680330b8a0e5c1ca94051d1a09340f887ad10021a94a188f7e8d4b13a49df42379c7e000c75382ad0066171470686a51dce5064acb8f7f1e7e08dc27484511c311a961cd93211d1a000c753866f055a00cc2e2824b07c60ca43d287ab000e1eec42a8f69041a3cfc30e8db31bc21944a138f7e8cb7) (ReplayFast.packedGroup 6 0x1e34275810b0eae1c0c2da85a30d3e0e3c1df868d13da1e844fb82bf09621fac90a9201109e120421b89d115ca2802085c02111ca042c0ca89c682170ef41e0810b0b2627cc2bc802111ca0474275848513ce0e3c1df819907b627f44248a090fd6126c505875d074a213c2c889d687b700844728567141106662a588670a99042e01088e51412159c4fe84eb071e279c08e89770216275c0cc89c708460eec1df94e8874b0e3c3ae894e833300844728195838a2822085c577090a0f641de83bf07821264572894d1416042c3ae884f106623cc50189f2823b0efc1e086ff0e0a3a4c4fe4021832a0084504410b8c8618fc4eb8ae5141500862758917032a279c0cc814102b60c9c01280210afa14641d2875d0ebe282c06b816715ca23840e8856502b227f4276839507b2006c010811d02160f6a28cc3bf07821bfc38289fd0aca15021d2c4eb071e245c0ca89e7033212141de83bf07820e944eb849915ca32844a68a0b14061e344fe863f12ae27ca1d2c4eb122e06544f38199090a05041d28a0b11c215944fe8519129a035c137835111760f5c49345198af60e3c321884f0fd614621d2c57b09d60e3c48b819513ce0664242863d109e1fac1d288bb0efe15944fe8519909213b628289f2874b15ec2758195090a0e3c31e884f103a02cc282933b13e506661df83c10a9615444fe8199141106560ad83bf078206542a589d30aae15744ee8199994e15040cd87390b19065627684eb07b206544e48199037606e44f08167115e141413889d90a32278a0ccc195151613b44e487e906ba13ac3ab8199127a035c1d284eb0eae222448641998e060e3c321888b10ca24320cac4ed0fd213ac3ab8703122e05041c78499058e2b9449e88af13c606e4058863f0332065439b879b0ee506661de83bf078227846508a0309221e3431d819889db16d42d1869f0282245c38184eb0eae0d7434695910e36221c3cc888310560f640ad802500260424a5e84ed02ca4c3415081b901ae059c18e931307b225940998005049a43e24b2c03108920ef44b294071f8a0fec8754965a62222b47d949359406275a48bc9170e061dec4e34917926a245a24dc50513e60eec1de8ae513ae126c1e283d5237124d649a855f0ab6279a49ac9c70aba26e248bc4eb0ef6271c4dc875706ba1a3438d887d11121f843fb92ab01ae24d49cb891692af536c42447e989d60ef41e087e8929f18f49be4931a1aa4142479c4b1295d1fa635686af0fd113ae50295690ef62714470856513f6141427589f091c34f4c47944ebaad21dec4e2932311c22794506855d09624cb441d882b2ad22b944ea876913ca0f641de83c109d6072c937813307aa47d4206900a9237023483848f783764e2a47ad003201e0fe48104485877a0f043568484919f0de405248c9849a417225ac3bf0782212c9ee870109690c3e1de83c10d5a1abc18748ad8b4616ac305488f8d5e25aa406c27102cd1f463d084b907b210dc2fb8ed28f47059c3b586d48f430ef41e086ad0d5e2a123c6c5790aee27a23bfd3d32ad11dee22489b68ee70d7498544858d5e12123b8c3bd07821ab435788c88db71d6c50445d586d2175230bd52f11b9074e33881d28b2318ec2484539a5ba0d2225dc415238112e61c6839301ae251225bc3d526f112d64fb84b3a6ee26421ecc3d9111e278221bc63d0c7e274424c894487b30f642878513086d0f6628683d913da276428a955f13e110deaaf89e4884b4edcab743df93124ddc4f443dd8eb60e820ebc7010eb61c6a038c071049a185c0eb43db84e2531a1ecc3bd07821f421ebc08b1c750ed646e81fb116d0e460d58752861f253c2c98956851b1714a4b425785a60e22101c6b905dd07c606b893c83a703ac194828d0f1a0832002d313000902960a58340800b00141dd83bd014a0346a6083f508164812052c5a30b5614e204ac2af040500260b281b901a1001645688a900360ec41dd8013077a0efc1e091bd23924764870891b086e001425884b709720024839802f00e2074c0f880a50f5a10943c28f1f0129074e45485b50b460eec2d585bf0b86478c8f284bf1c264ffc167915504ae26fc36d917122320bbc16c896a814b00bc0e988cf03e20f7c3d140099152006c0098e7c800b22b41dd90e1086e0f048ec83bf23920ef48de830f014a41cc01780090b2216542cc81f10f4a1dcc41084c7000a23d41da400987764384456891b014a41cc01783d9086e074c1e091d9077e47241de91bd0762002407584bb22aa12fc8f285c303e21e94413859b07ae0e42052c8a90042004c0be847901490c3e45683d90776438448d843703a60f048ec83bf23920ef48de88a90b6a00942d183b10b560f6c1ea83dd096a12cc3b88391001220443bd802f0efe1e8483985bf0b864ff48f191e5058a0b3c12b93ff22aa45c488c86c7061d0f661dd83bf23920084009807107b11dc61dd83bf239200841d880130b22233c1ecd07302fa11e4055400983a620341ec83d500121dc441487a5126120360e9839111ee204440683dd0f5e1ddc498ce65098d23de0048811072110de15088a9077610dc0989199055e45c2467c1d3005e01c49cf48ad8026006c454806b07760ef445690e121ce0fd487648ad9262168c2d5897b12ca23dc304860b279e09c44df8167115a266c26e88ff1152)) (q (ReplayFast.packedGroup 6 0x20f47f789e109c23ae454740d781ae4c42163c2c700120c6c1de800507b2168c1dd85ab0266182466442c780120f64454851f14010afe00283bb077a0f048bc916f07f63fa20b3c6b111e50016002956902ce00240cc88ff0db60c1417f895b12e208dc988849904de274445b810500c6128c1da419980120f6400d801329e20662002c00907b216d42d185b10b56001428f892082cf168c0b385b10c61059e1ec80130012059c138801b00d622a406b93110a3e4c4c47f82f703e3199c7d9419980d6147c454410b882644fa016c7670ec609e2010c37905c9002608583c1077e00844ca937713fa00240cc89f3096200b415f83bd07aa47d20ccc10b0a0a2822085c10b061e0024275868d057e16d42d1869f058e1414196410b89d600b42bd87570e0216d42d1869f057e0024346830f0a9e3d8cac4887d058e0664240884b0d5e1ab408581f10a0a25aa187c00909d61a343ab802d0af60afc2da85a30d3e00841de83bf0782264425c87a126ee27dcac491fd10fa12d42409210821716d42d1869f057e0024275868d02163d8c0cc802d058e12043ab857b0a0a0cb4380871b061e21f442586ad111d0cb6016802107aa0efc1e083de861f042c28285b50b461a7c15f800909d61a347b18199005a0b1c24087570af61dec38d887d11121fdc42586ad065a26ec17b8317062607140b3830f294a1dc2196c5050ef60084275802500261aac3569375131226ec14781c502110b1e1de91fc82170024275868d0eae00b42bd802107b20efc1e0899109721e849bb89f70e021c6c441887d10de12d4a698643128a042c06b41f186960024275868d005a0afc2da85a30d3e0ef41e0859303e20b1c326816706d247f41ea810511a90b1e1a582c72776059a163c77b06c60da44a98801118907c61de83c10b260024275868d057e16d42d1869f00420efc4c889ed26ee52dc4fb4193896213cc0c692c4805b00b400482bf0b6a168c34f83d907760f040c991d7243e489426e922913a216d42d1869f09d60ef41df83c1092612440d3873d0e8a152409a856f020a05fc172946f02cd064e016800909d61a34504402d857e0f641dd83bd005a2b94a2492b702665302016c009057e16d42d1869f004213ac1df83c113ae260c3469377074a487a004c2bf004213ac1df83c10fd2261c4f393770eae27742bb870103e200244e4849915ca24f44f1863f0bee4982004c375057e0efc2d185ab077a00248f683f90c16483a004c375057e13ac4f3875707820efc010898726ee277438089e103e215dc3f4877b137222642da85a30d3e0ec41de8427071a1a2c344832d23ea14948fc856b11a6064c31e86410c86120c4f1859b127a09bc3fd80d7115e0ecc9ec8369005a00220c9c1f107820efc010898726ee2774380857709d61d5c3f483d9109e20cc40e8193058d0e361ec83bd23fa12041fc8ed286eb0afc4f083bb077a46e4196c3d5058f14144ec41f1871a0e4c0f842bf857e278415f89e70ef626e41de83bf1002234c16389c915ca522c4f184ad115d0b1e02383c1077e00844c3937713ba1c0427587570fd2128425189e3115e09bc49e83930c86212c3f692ab10190afe2da85a30d3e0afc19683f507b20eec1de83c1058e0dd2196c2bf0b6a168c34f83d907760ef41e084e107ea10341ba813320150b1e206813320250afe15f82c70ef613ac196868d138e15ac50442bf858e0afc2da85a30d3e0eec1de83bf0782219c1ed91e925da477c29288f913990f6e0828954858f0afc2da85a30d3e13ac1dd83bd077e0f0416383db084610dc34688e529e615448ed91bf096211f449a89f2886f0eec1e091e923be149446c855d29e5108e2da85a30d3e008427583bb132a2634346854f23d10f6e2da85a30d3e008427583bb077a0efc1e0937708c226544c1868d25d90b1e3bd8021077e0f04163891512fd0b1e15f85b50b461a7c27583bb077a0f041ed91df23761a3423e89d7058e2b9445d84ad14150f6e01083bf07820f6c259856e87b70eec2da85a30d3e0f6c1df83bd25da15942828437096227341638ae5084622ca21bc3bb077e0ef497689cb058e2b944588423895a27ba1edc02109d60efc1e0868d132a4ddc4fe856f096213b215fc5b50b461a7c01084eb07760efc1e083db238e473434684df12aa265415f937713fa12c44f981050a0a15ba1edc3bd077e0f041ed84e107ea47ba1edc5b50b461a7c1de83bf07ea47ca1d2c9cd096214144e542bf87760efc1e091cb2426138490c4199877e484208ec6af06021b4a085c30b11fd00863bd84eb02161d5c38183bd078204740108567074a26e44de868d0a9e0f6c2c989bb057e20dc0cc43db874a26e4085811d004213ac1ec8567137a259c35781950a0a26ea1d2c11d100200821c7c3fb1ff5008608584eb0042234c346832d8b6a168c34f83bb077a22b4905411d823a008446e4185830a0cb208ec10b071e219c4f089f70a9e04721c7c9c113c2152c2b4811c833321f438b411d821613ac346811d0e0616d42d1869f077a1e844fb89710aee0514170895b03324d741d28a0115ca27441c7848108fe47f21c7c7570e060e3c1ec884d109621bc43e94d329960bdc3d143a58d1a1d5c3e841998d1a1d5c38185b50b4616c42d5883710fa1c6c1ad8920832b23cc06582be823b27841de83c10b26) (ReplayFast.packedGroup 6 0x66c1a1873908f216344d24373877e058411a80e903b616cc0ee848911e207fc1b9909c877f12cc0b0823503c2077c1b38371077e029446644b382c208d40f081df136212cc1a783651326029447144b382c203a40ed85b303be241c25981ff12ea11fc4c98231215a087424491368967241c25988b902c2076c2d981dd03be4274880824d2076037c2448fca896703a411a9440890b1d6cab792ab1135120e0238ee082c3126c24182350966056ca318925090a244c488891f255606ec0a093d30fea152c3cc8160896710f411a80e904aa09d445f9323123d126e11a849981d2095413943df83b607741ef442783c207741d082f7084e23f2242c0e904aa09d2241c92503c2077c1a0814b117e08d424183691225120e0f081df0682052c01282351226247445f84818aae08ee0dd8f74846b16942d98235047511fe0f081dd03be0d0c1a08743294506760ce83ae886f07840ee8712847708ec21b4461846223ba187c8cb0116229211dc0e904aa076c00f81df002208ec45c8277124a55d4187843d2646028c471808b13bd0d56991843c847708ec2d98489087a4ed4aba84731fe108ee07481db003e07740ef801108c208ec051835506e20db449888c303fe1934463435584764b3445f836f063a242a11dc76d03c2077c467823b06a911860f081df11ce0dc41ad88ef119e22f221bca07086e247c0f081df06e20d6c4c788cf11b510de48f88fd116a076c00f85b3002210dc4ff876b08c2028c46d808b09120dcc815446181d207840ed81dd03be233c4c78231220242b40ff81e312de0ecc4ac443781d20954945442785fe4b444b74357a5a223b21aac355121625441ad895c86ab0d541ab836d12210d5649283551325108e18981e103ba4b421efd03d2aa240ba1edc3d903b6077490b81db03ba44421ecc1db03ba17d490b8221044e428a1e6c5a50b6618c20f2c1e103be5162074c0e90b4a16cc0f28630878306f4a9343bf922626c41ad8978840f1bbc13e41e583ca16942d9801104de55d4a75925909124ada0f3c3532add07960638653040d0656358819481d310f41df80e903ca079c4a08025077b04141c041e79296079c2a7893a83cf252c0f2892f03ce0ef21dfc94b01d207944608385004a079449781e71282155c1decf7503ca24bc0dd8943038a2302074c01f00220ef407480a3077e54a2074c1e5125e0ef446081bb03ce24241e088a10116418c21e894b0eb603a44a089430946328449b43c1877a23040f3890903b616942d983bf126618cc048866720560dcc47443bf9286079449783bd118206ec0f385a50b660efc4a586311eea4f4c2b28940877b16942d98631087a4c8c4a1437383ba0a1481d821d20d10a160ee81df049a440410e91368403552483141e7921207944978367129507960f081dd03ca1c4c49541e58392108c1ec83c1125a07940f38929020a252c46089090e06050414188a104021e6444383bd0e3d0a0e2d285b3046b09c431842338eb21c62100d58b0a96162c4a141e783ca0c8c1e083df125907960e483cd11d225241ec85b3060607944a383730bf2512c8c941e5878224b444b81e103b6007c0ee81df00221dac13883af121222841ed892906fa2304051808b207241148299029046a08cc142828303ce079410043db85020f6a1e6c423078224b40f081db063a24a447482811212078c1e64423878224b421384231251109e18e834b078224b40f081db084e24a416b894b06ba23048ba88aa884f0f04496842386aa24221efc281121223a41edc1e103b60bec0f190b887b3252c1ec955f12850f664a4868d12750f060f081df07820ddc1a0819b06861ce418e83ae878307840ef88cf00460044084402582ae00921dfc94b077b157449d43bb8c9e09a21dac005038e040c99893c7013203921d9c3110da90ec63a1873b06ee29c41a24295852a0d221d2c3450682189ca0a4223844608a4852438d8dba1b943a943758d6a17ca171c03b00d50b1ea1f82e3058e10241fb9008865b0014384870d0c010c3e483806311710b8e1638ffd07fa3ffa163c405082e10448dc42c589ce136c8ed41ad89ca138c26b91de833315442ae8d8c81af06ec0dc8a60804b07840ef870f0691006e00281ad0182031406c813c8027171c31740058b4616c49f380048013101c8b44005858e0664162801b004a004c06b83bd111a09bc1878971128a07fc4a2800500120f044e88ec90f8e1f64171886c861f53c400442c78012557c50040d780d60f64454800500120eec1de92b70de2035a0ccc903033223fa162c00907b20184454851f11fe0b1400483d900c222a428f8063116d0b161ec80611152002428f83c105be0094162830f058e25c2187c3d900c204d445442c7803616ac10a826f077a223400282c7043607fc49f893907aa4c4c86342c580c2006c01285ab042a168c1dd83bd0c120b1410d931319390b1e00283bb077a44241fd9106858b446c88e84072229035e7f180d71fc90afe7f283f91fd907a61fd841322f9035e1fa8fe6804b00241ec801b002608dc16380251152265c0354025801208dc28f831b25f2044c06b83bd000a00941dd801302660c3c08481e9057a0b147f789e1057e00141dd84e10c2e457a187c009063604cc15f812f046e4c4428f92f902260ef41cc800500360eec009810510d2))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb240ee83032072442c06695751f910dce101830f02c203a412a8273075609dc1b9858f123d0dce28f891e86ab1adc28e82d30ded0c3e141830e839b15940e6430f84060d0c18780e904aa0d5413a430f82c20d2c1bd802506ee22fc492891d0902244a129c20303c207744878253061d0d560b0802304e20e12164c2c906a9094e101825286ab03a40ff820303c20774487830fa5a2080c4858161069603a412a82f707520c6c13a82731226248c011875f06fe22fc1d080250fea24743cc83dd12310b2610180e903fe094e211890e8407058410182c90685080e18780e904aa076c0ee85ad040607fc129909b06060bfc1b98fb3214e0f641418275135a0d541ff851d283e4282129c30f03b6077412980df06e63eca129c3730b25080e0f081dd25a20d0c0ed81df04a60f34855837304050f360b0834b01d208c44b0897506f600941bb88c712da12044b1425383c20774968834302c203a41e68231049a25844ba837b004a0ddc12943cd83ba077c1e690ff044e0dcc88143cd83be087410c837322550c3e1a180e904aa05840ed801f03be004413983770752041421b80a3061e07fc4518961118e08c4045902704324112187c01f00220d0c074825504e60414051816107520ddc0ed81dd03be0dcc2c99099204a08c4187434381d209540b08343075209d4139802307110d0e0748255068609dc3338011003207740ed806b1f650d0e0b083cd0046569a129c963118e17544b6420383b607740ef9099044242da0f2cb671c8e088471240238046037c2c894f104a607940f182030cce164a101c32112b107962c8802304a60d0c333827103c24be407481db03be11040f280dd219e42dc2d18231034a04a429c8202888309c40b0812706420e042b5874701ba1f320f2c1c103b616b406e81e50442166c1ff851d283e431a0f2c0e903b607740ef909b21321104118820303ca4dcc09492dc8407080c4bc45918046094c1a180e903c2076c2d281dd0b5a182c138859125a2037c06e83550252164c2d185fd135a25cc0ff82ff2135168e07481db03ba077c0fa90b7214e1f3411881ff12c1164e0ee81df0b26089c2d1435583b6077406f81df0b3655541fe8409082a0d542d1c21920820934881435583b616942d690e921c6519c1aa94088b37076c2c990cf082a432a2c9c1dd03be164c12690ff043a44aa2c9d039043a417a2c8c13100450efe3328669072306a41c8428583c2077419283bf0ad5008e138828503b60774a8d802306e63ecc2c88743020a15aa2c8c1e103ba0bd4082832480474aec0b085b70046076c0ee83731f660c841c0802509a616b400c82df07e61694008858ba4b24ada0f3c75b03cd0b1627282c4817b02f43b241eb8eba07aa2c4c5bf28690f7e1ef8fd08ad751740b04295829e0a520c4c5ed0311150e33f854281cf031407340f3805e03ca2b3c5c10d4915360888cca830311e40c044ab81e212aa2a0c0471e0914ae0238dcc8a33011c7af4505808e3d62279c0471ccd13b60238ec089d7011c71b44b9808e381225ac0471e7112ce0238f4e8937011c7b34485808e3c9223fc0471ea910ae002825501d24c52213c75b2995100ea3090e487bf089488743dd83764c721edc75f28e90efe3a182f486870d0c1b9c5b309110d0e12981610696076c0ee83db278209c417b80df07be10f49918a07134a0f743fa881d068607740ed93c107b603a42158403081e4de4aa389cf06ab11a41c1434383b6077c878824d22890a16050843c84a70d5448f423b817a498a101c1e103ba0bdc17f820312c108d60e587308337011c745418f808e3a8a0c2d5a501d105860748255046a09cc0c2854b02c24f4c1e641618336058411a80e9134a263c11883cd0966063c0c28343087a066c1df816101d21d6c21387ed256a1f84757934113024e5c468418f877e058407481db0b4a16cc0ef818f046242b421e86312646126c050904709120a1447e418f830a066c259818f12fa15644c2418f833616942d9823b0c6106160cd818f030a16942d98631087a08ee991898e831f0efc0b080e90b66077c1189135087a11cc89791310912102c89b418583360efc2598161046a03a40c788cd119608c4381875b0d7606149c5418f831e066c1df84b302c208d4074823b12f208c40a093970fce1f943f087990f9221f4ac58589114e26a412983728477058407484b325561fb495a87ef0f821f849cb823b0fea1e6423f83bf02c2076c86b824d02c911fe0c7819b087a15944c74253817a495421e423b831e066c1df816101d216942d98eaf1302094c318843d26820c3a0c7c23502c212cc1df819b047603a446688d711961c041189363028a063c3f387e50fc2237c3f587c90fda14ac757848508420e0c468423b83360efc2598161046a03a411d89a113161d6c11894f48477066c1df84b302c208d40748701028608ec4bc8231272e1f9c3f287e10f321fac3e4887d2b1614ac2c488a7084226a41c183739d5e266211dc3bf047612ca0cdc3bf096607840ef8025068211fc0a58373033625b424088c6868712d446d419b86e612cc3ad81e103be0d040cd83430e721bfc0a58025077e12e49c5871d0376222445e87f705fe0f7225cc75b0a96163421387ef10ca236c38e84b58aae27d21b9c23508fe258c1b981e103be0d040a59529046a) (ReplayFast.packedGroup 6 0xaae03682a91d2a0a8475e42a980da0a842db82ab05521ac41e883b28d631e0c72643d1ab1a066407781f50f0600a409a8de91c820f442078e2e8b6f09fc1d885b688cf36c46f4819901de06d40d18583281e119c0f68e3901ca38d471880cd1e051a96036856a8b6f1a942db87831c551a960368eb50d4a04d4774819901de07d40148df907a2103c76d46a580da3ad4153c2a12b1907666f28f2107f63cda036c7830542066407786e900da0a9c07886b11c9a0ac4715817f0d4a04cc084804503b11a96036819901de1ac472682b11c5605fc15380f105ee0a8435246b180da1b6a352c1b103461aea1d8c1991e7a03ba153c2a70d4a3ac2036c6e900da0ec417b874d03621ac4178867905421cfc3a686a30cfe1bea374c19901de0bdc3a681b103fa0bcc35886db1c9a0ac479e8e2a8db7066407782b3055e3cf477946d3806e042235dc109006e04f2358c2f7033203bc9288f3d1f32388c1518e2a8d4b0acc71142a7854e0a94726469d8d26375c2008f568b6f16dc77982a91d611a6e2f386088d2710141fe8dce83b307646d8866f87f638ba272c4e51e0e0fec6e744d788320ffc26b8dd68bab4ca42c085831e223be420d8f951b8916de15682b51d3113961fa84011b89135e6468f2c851b0a342e2937f29390ece2eb8e2683570c2c65b419983560ecc2be857f0332135c2a78b3089af15fc2be849983322caa234c54f0aa22cc21d9d43d035615f458d857d0afe3cd21d8c6e726050a4e2898d5c83571e0c0d5428181ca09f20d5c57d03560a040828c90850315f40d5829302f64f8c2bf8d6307660ec4244861d050216da1d8c0290baa0ec4014849908d2380a140c1e3175506ae08293e3052605ec2be81ab0cde328c705802905023b1426b8f7d09d24fdc78644d7a7c6175c33f8e3d0cf20a9475242818b0215f46c184e50d763db43788d96835704149f1829302f60ecc2be857f0a9e326c349869d06f2338c26b869b03560c649648cc1177a4cbc14081e31c45135e9f186a509ae3df426e93f71e41135e9f1854b0bae1a8c77786e725fa0a9475284d71d511a963c180291bd2386c1528eef1bdd1a762bf81050afa153c64d829302f63414358857f0afa153c64d869327c61a6c0d5869d09ae1a9234ec1351c1e1a747c741ab836a06c40d181ab1d8a37cc76b84d700521b9c76346bb8a2204d47b643b387663d842a7857d188d13962c0857d1b0614442728d970dd23df2358c30517791a967058f7d0d3b1ba4014469b8afa16042bf92410d463b5c09a8f8e876715f461642938d361a941d982931dc50ece2be85810afe30d461e84b118590a4e352866f0e8e15f41b6836706b60a4c292854f0d3a324466a943b2af90a4e3a3873f0afa06ac2bf8c9b1a0a338c1d986d505262df41a246a58d364f8c7a8469b8a9606ac9f183b127961cfc2be869b1dca1aec3528c2d1ade0db41b3871519221ac467b46bb8e7e15f42bf8c3d1b1a0db41b3871519363414358cf7d059e1b52352c57d0b06153c6a984a3152d1a6e0d5854b07624f2c33781a3030615f42bf85830d36358c29283e70d3b15f4616873f1dbe1c541ad836d06ce3d2c66a8c9119ee0b3c010469b8cde15f42bf85830a9e5132337c57d0b0215fc6c18d8d096235ba2eac5251c1516de71a85251c7915ae7ce8e40893300a46ff43b18afa0ec42bf84519a5234b42a78d1887634cdc1d8844d08a23c1c99b83b108aa113470b8e0687630ec477f84571e750ec679d845b1c2e380a1d3c00b074d0df6336866f1e1a4e8474f43118d26157438d41e5a52a07920c9c8870fd6220c4178192833b0c441d894fb05e21ce40ce43578cd256a20edc62b0c5a0c3a0c2c69d0d360c3a00cc253003223ac074825502c2076c00c88eb084623b448388e7113a058407481e1003e07740ef801102b6022c051818506ee0c744778231208640dc16c904483b722f41be8272830b056c0b088f1070a175401288fa803306140ed82530542126417b85b706ae0bf44828667003216942d6801122724964aba846187e24ada0edc1db04a606142db82a102c203a423084998ed615aa230c4990752008447384610d4915ae39c856a83b7007c00880a304a616dc074825502c207840ed889d11ce22f4139808b075240a483082ad20a50d5e0f081dd06ad1a960f081db03be449c85582ad225916de15085b71c251a2e118952b272d1a2612988e68d071db49a9467f8b921a9a32dce130de6166c327c5c70c61193602d8d128c83155c3e2461782ae1c3c9e484d10689099e0628026813b0d240db82672649026604c809d021d182ea4792692485180612988f08bd316b42f385e500be009a2dcc07729f916d63a5873d0de90ed607f83b48a4f026c07244f18bd255b2065c4f10196149a002c0050cb51166002845881b3001406c45b3800a1c1a0a8c00502a116c600293ae8b570014ac345a3800a4dea2cdc0050c01164e00286828b230014a8e432b800a0caa29cc00529fd12060028e608883001442f4437800a49121eec0052785051e002814687b300149e343cd800a4cc21bfc00525410dce00287be868700149804117800a045a087c005021d04660028118804f0014013430f800a16e2164c5f727a1094e101825306e6248a129c203061e227c1a1816101d20954139837d003e004405183a904a6)) (q (ReplayFast.packedGroup 6 0x1f7c36245b9807a16e245ec28f070921ee3a5873d0ded06de1cb81b5036e21ea3f3c7e70ae922ee98f87e9280a02dc0d848b9a2da1b2c8eb46f38b561bca225c44b210922de2e788b58b0218c210bd3190dea1ae410b48ad8c4e22b2459c0f50e1922c63879490915f160438844038806529ca5490e88157136c05543f38b6e0fca456c337048522ae1a48384891710d4931446388c6122c0d848a9a1221b2c84948a781162b622f3c7670bcd22962db83f09147193410748a1983a0fba17ac74306660bd22c2c6af0b09227e35e81b4913b1d0c19982f080530a3c014488391063ea42099524913716dc1f6489987e2452244bc64b04aa03a41cd87630b5606d244ac31326e9223e0fa8214910741b483b84071f4d21f630d887b8e120c3a436c6070d7e0c3a434c7570c81219e83f907907f63ec242fd05d0d92417a424c33502de0e1241ec4f107dd1af636086bd061d0a7e12385af053d189631281b49057187c187480da97e293a400c37f16f91fa619a80811de11f9e19a81b088c7016c23140c980fa03223e2c7c50fce46dc36691b08fcf1b2c36791b28fcb07546dd84131dd913ee27d954b235a0fe48cf47d98232511a085cfbd0fb2042c7eb47d987f20fec7ee47c98f923fe43ec8ff48f931f248d1840123591f263e487d987fe10647f947d18b561bd23e6c125025e06c23e4c407233d1f1e9319243256d1f168b391650d92458a1d2c079074a0902051c07701451e362e98f888ca319443c647c183fa2d9c1bf82eb0b020c3a08bc2150b62045c0d847bf8e861ce437a47a3a9421e8c7dd841921c51e8e205840d1f851e863d0836706ca2c82328c3670ca11e8667e837115f11e36509837114c51dfea32836506ce2ac23bdc1bf0fbd029e0208477014d1dc609b812709b504e686984191f7104a6094813903611d4e26d80a68e9b3d9437c85cf0b551d1e07880268e7f038406d81b08517050c380828a8e6f0134a554731a8f62f7c5f1830102e51c7e51c8a350602291a38cc08300fe0f82389c6af0d611c361bf829a8e0f128458a45478b66151a37fd03d0432416a378c153029e009a374c6f70d660a6a280ca2909462e92231c50108c51b8604184448db7171c1c546bba3f65302358c1ff060649d2352c10301fe1a761ec80e48d2f0e6408981b08d270404083842a819b3fec06691ae8cf7071c05d81b0833b0a3c1bb819c834715740d1467386ee2a22337c5c5293919b621582688c9b016402a81b08c330f94302c169036117d604081b08bcf1ae4a5645d58b9e384c00186730cea0d5c318423b8e9617b411d83ee813b2dd45af817306022d8a014c029013916de014864c89e300a4278435780520d5a1c6c0290719160e0149394817f00a405f4581805218622bfc0290f99116601484588afb00a49364575805215d22b5c0290c09123e014848e89df00a468f44e580523a2226dc0292a09135e014867a898b00a4ac7447d805255e2233c0291fa91016014959287cb00a4a2a43e1805249ea1e8c0291e450ec601492e686ff00a49d3437d80524dca1b9c02906fd03de01480f6855700a41b942a980522252153c02910f507d601492f683db00a437041d9805249da0dbc029253903b601480ec836b00a43a941b1805206da0d1c757299106660a08703051503be93491a680db00a432683ee805306c42c1806d033200a4a3981a301de0fd42048f2c833307640d180ef00da06642c192bd28e60fd470041a3834606c6099806c83473d5c0d183d103ea103c07741a387ee03be036819901de214403681b11e22323477c819901de06d42be81a30b063c1c0f68eff08fa0a9c154847907fe508c0fa83e50276171c7178eb90c12179c72f821917490aa60cc924901dd0a9e0368c8d1df23c1c33383ff03e907b60cc940301dd06c628681b11e0e160c036947307fa3be20ecc1991c9203ba0d8c2a903e901b6036857d0b0206c426b852109aa1b9c7bc8dc483630ec417b81b1034604f41d882f70e7e15f43a681d905560f84a9a93f70de9076603684c503da13946e5406d89ae0a9c1d884db044a00ac17b806d0e7e15f42c0874d0a421b1c37a81ed27c64fdc0ec85c303de1eac42a837d0d2e13bc1fd944486fb0df433683fb1e510a9e2028467033203bc2be857f054e1b9c2b544db8f0636c426d81f503da4fdc3378e308ad71a8c082856e89b71e0c6d885f5033203bc0148de917de136a277c4e51df10ec626b81350761136e2098e2e89af1014233c46703ea135c7ab446783da1a747964405880a119c0fa84151b9d119e0f686931b95101620d8405082e07d41e8c1ed1e4d0ec66dc83b103da4fdc75d83fb1d710ec60cc80ef03ea00a46f98bef08263ae2155c5810b06396c2ce8dde8553103c2ea406d876201b4153c19901de392495e406d80da0a9c155406d85560664077806d05523e3c0988de508224fbc79042a9826a0aaa036c2ab00da3d04155813107a2136c03682a9033203bc0da8581034636fc2338edb03da2fbc76e8df91dc6039427780cd14f1119e03684111b7d0aa61548e9901e20a840cc80ef00524ff46fc406d87a21e0c15a806d1c5e1a94155841127d501b615a82ab00da06640778bef1bd204c42b5802909b6119a1e8c78327c638f47be82b51dc90aae03682ab1dae0ec475a82b50f06389a1d9c01d048d) (ReplayFast.packedGroup 6 0x160088667000a13ea04fc6f102510016137805301c6007c008814f27a611ec042809f06fa1264008801f08f6037405a8161087200121bec161030600dc2d8414f8022007c31580e301ba199405e8053016a19a441e946702c20df4034814e86fb1f7c7ca4087a8ce16a40b085690e22052c1be8087006e1f621a7cfa5049a3f4a0aac34f0f423dec23481552066093c85a415584a2092c827414f8b52055429b8027029e4b3a1e3c8cf15a60d9c56e40b5a80a02d21dfd503256d01b67e58fb52a46093c543401fa59609bc00f8667002201b499083bd9fe20ef43d1406d838e50b400f866700d90ef61258fd885971e8c12888d4824f0ef43e6409fa26a419c12690d6803f50b404f838328ce09bc409801104e2037c00f812716de037433382cb0c3e2374068409f802209c406f801f024e01a403380dd02c2187404f83e082ab05540a9871086ab41941aa904d049640c21aac24f04a242ca165c40309f641243bf41478b9e1a7a093c397280a0d3c05ace291bea0934740409f82a21b8200fc01f01ba038c33486650cce00440b08deb020a4b4c0a38697026204cc1f0958126c243041cb88b306f900963ab86ad004702d43e5401f81ba037c07186690cce00440b08147030604c4099812122a21bea008c271013e199c1df94f1024e0774165832100223ecc47e4011a9e20b2c190876306aa007c2d68011283e22340118385004a55ec2b780df22fd0b2e0118388824f0efc316862b013e1d8c333812708ae1f441e3825701423d3408282ca878f027c33383bf0c56049c099874c8597116c1c041278c5a18ac2d581c70ec609bc190831b07120e0405083970296228c09383c72a36199416583b1036e1bcc2f984bb8a3a0fb2093c3210b56071c09d81270cb61bcc45d92d68847243421183f520fa093489f445ba5ae384a22bc26f0c5a18ac0ef9405115a16ac1ab443d8baa1f42165c2cb0ba90efe04f81c708ae50b43b1866704de4c8406f843d08b6385c1df8435256d116e0fc92dd115510f604f843d08ae0c849fd838902de026439f43bf8b9e1b7446683bf115510d637a91390e9e10d41f84457a596071ca16866700da199c04f8deb285a10f403488e50266113603481c70ec6037422686f90e9a1bec264861f0e9e0cac0d8444d8642049c9fd81b088474514126908a87cf116c226845720dd0ce6838824d2275027e13883e70c5a18ac04f84bb01420e2414284230d790a161c4838504070a3c44a409f87ce18b43158285097611c4050809b013e11e41c1838527a60e5c2dc8733034e0ce41df814f04de1994334820310da009c23e805f0bde0842399c0a1070a0e5c39f45b9821e080e10188fc8977510c25d44998b7211a623484988b7335bc3998d628977199c14281c701ca02e405b85b90b5a241425d45b9838e01b68628f4d256601b495b43e784e210f414287490b720a1421e83e70e92044c1cc873e8e93071c07280b701720ed425dc53907110f9e47683e72b2e0e0a1f3c8ed07ce1d24488816f09752446a1681c700da0a1433388bf9c2e4ada1f3c8ed07ce385c1428667122205bc1df94f9117d24464768911280a22aa488c8ed1bd650b439f81150d8a0d5a476d42d038e0a149598f4d218a01b496588ec920b071c35248ed850a199c95b48eba28609348774435801610d42db48bf84764ada2aacbbd0aaa2aaa45ec50d015a2ed2399c55708d22c6a2c8c5912a35046e1cc800b023610d417683b111791aee1c48385113a23aa34fc4c50d3d18062af8aaa87e7073c7a6933907e512ee19c8384886b51fc7a643bd8b723d32142c27101c6037403483bd02261a5c47281dd03c2108c14292d0877b01a407182710cce0ef431684350b5a180410188ed120a0c0447e93cf0e6604ec92c9176886b01a44da82711222244c1de827100d2239403380dd01c6199c0d88129021e0ff41f680d087fb10d41c140d18d760ff406891bd07fe478a1fed54f07fa12ea1dec43d0cd2199413888bf0c3a50b431b85a11226507c362888d25524a6c1de8384922709c403488e501ba038c3ef8911872e4fec483c105070922fe137806700d2037406f80e30cd2199413888bf0656239448381b1004e04049fd490f8812103c7ae48bfa80a187c45681b5285a18dc2d088be921b44f41269076919344a446490ca92171024943490984324492483c0870b62054c1c2490386920e1a47fc8e50d2d23ee47281288047008c47e409d96ea027247cc03d07c9038607080db0e7e1f7ca2348f3955e2a841808aa4915705ec455838891e354cc477c8ef083210348b948ef9fc6102c7f648eb851e0d22474cf4d01ca01b42d392fe8797091404087de808301041e593d291cf313c37a48ab857a22aa472c067028e238e378838491c355cc40948df8b3e496246ec245010204a246dc03d0b2511be1f883eb29f211bc1c148d981da009a1a7c8d1069e2ba41ad8b0091af189c0da48d5950e550229ec3eb07da1674a19450ba1ee08ac7e042dd8422083c2ce8e54834b0694285853d09a5027604e817306160b7245fc8bf048615d42d788d3822a1b121a7c34f06ce2bd2468c36506e20d6466648cf86be0dac1b68b00919b186c31b48cb89b6394a463c6bd26e923160bf847a89fb13f40da48c38102091a45ec8bd071123063ae86d68a73041c29c48bf866a))) (q (q (ReplayFast.packedGroup 6 0xe641d8813302e23d3200fc1a9279e146c28694f1038e0004002827104de04e410d932303fe0c9400f927324be503c099806501c23f341fa840d03ca3f9200fc00504de06a4a7893cf0a1a146c13881390ed24d1c0b385fd064a4c8c00f9185023a23bc99782dd1f6507fe0d4800504de00049e794f10a1a146c1388139020a086a0b3cbdd186230e45fe8c4103fe1f6c0b3421b81c60e840aa86ad0bfa1b5c43588770fae1fdc10d81bb04b10ec60e381130d2e0ec406e83b4835309c400281a9181d0fce55d836f18290b2e6168515188906a6000800503520004002810505950f2e182830b02e50e86565836918990e0e1a88cc6869f0da455a42cb97d60d8c623422387a6223208ecf9516de45da00fc769268e4c8c446801f0239086e5618ab329de2ada0eac1fd291e3b244468c08835352e4623415595860da461d411d8706192499c959b0d09038e3af875b1899021ea9082232246086c87b405983520e440a588ae80830d8c1b08acc8003199c0438005038e01640008ff10f92075405a8b470a3601049598f4d218a226a05acff7236210648d440598cce001404380b504e22cec000826f00b22d2c0ea811d06022cdc08980e309f62d1c42893d2823b04cc8b14059800a021c02c40b5800a021c09d8154810f199c08e866700d20b2c0438001000a09c4137834f0272044c07184fb180a238405a434f810e0004137916122ca102c8af8c05016a204c2ce83ce8597199c165811d8002021c08e823a85971d8c043800104de4dac05a948f10261ad447384fa847708ec16590d9044a3fe2165c22704563ee211dd165218608a47f040b5816a430c84e822121b102d605a82270432444a043c667010d07969e985e507e622940b8846e810f04c4000826f010e04c40008fcb023b30147f8409f8ebe0e8204dc0f709a5021ea4787c88077143405694ce800300ec0028087169607541388001166a1a2408e8b370226026c04f411d800a09c459d83070ebe0e843f8886f023a1a445a041d5800a14340aad3cf168d021e002803b00b353c45a3403b8cce000404380050d1209c401d932f03ca3ecc02c8113013f0e241c083b5017215fa01dc1550002021c04d826f27be09c400287310f9e0794034806701ba071c34483810076027c3ef93cf299e443202cc27104de083c02c83890702052c1d840e196ce038410f82191b5d055633387630002021c137932f03ca071c0aa8fb303aa1ae497c86f50cf20cc4326823a82ab0014344815500d2037406f80050d1209c46f588e5285a04a422641d5a65e0014344826f03a908ee0fb821283ab3ecc0f28211285a05563b1862b0c5a10f209cd53b18260bfc5fe409f872e027a08dc30b1a150006333800081c32d9c6db821b1c49019684f8fe28003021c002827104de000408d80e10d1201942c892b7291e0af4176411b800a0004043827104de4b2c03292b7291e526408d83f1020a17b414240658d120192071d48f0e49038608389b4817b432c8c582291fd5026e002868904e2019607180dd00d223fa000c139000a1a2413880010a1a01943fe81c7020a041c08083d901ca01040aa40658272021c002827104de019404d82d11f66523c95b409b96762d2c59b830111e101960008139010e09c400282cb03aa4dac0f295431d9e102c75f403b8b62238a000c139010e00143448065017a026c60293cf000a1a24138826f01c603749ef803b0a9a239407094cf000223641fe8f9504765554aa1423ba2f6460c1ff918a817b019460293cf010e09bc0028b6f05ba3ecc5a340658272021c002868900ca026c06e80e3279e001434482710a9a01a447280e1299e000446c83fd017903863ef82d326d608ea032c08700ca192407081c70a9a02b4a8780d081c31924323946701a1019604380050d1201942a692f103f206bca8d853901a2566c0704065869e04e4032434f81ba04e404380050d1209c49b5823b00d223941f0423b83ca38745a541398cce04e204dc54d25e2546c04d85388273021c00286890ec604e4315862d05a61f4209cc2d3010e1d8ca16823b069e071c21a8138869f1d8c37a874f05970014344827101ba01a447d423b8ec6001434486f90df61d3435a86b70c561874407838307d603420c2c6450c8e06142da41f5a792134445841cf83fa08440e0cb6703e905566238c0f17f22b1c62285851859021e0438f4682734b2c95b4087800a1a2409881c7274a1a92036c4f11149007e029942d07e100163c180048023474c96f9074800b00441378667003e001423b932101be0ef2002c01f0c5a199c137801104e200140438f4d00da4adc23993d327960d3c95b847302a901b60438f4d000a007c316866704de0044138948f027211cc9e5877f069e01b209cc26f291e021c95980050cce004413883bd041223a40e082cb0efd021e00f862d079e007c07180dd0c56199c13780870412501446e83cb017b3e540684087800a199c816808708060944211824b0816412a043c0dd01c6001400f862b0cd21994333826f002209c4029948f02721dfc1be846d017a08ec04381b5121e04cc0004139aa9a412420590b7049e40d2002c01f0c5a199c1378011000a073c09c834fa4fa4c7a09cd24702720d3c20c8200839f007c002862d079d00160088667000a3fc20a7c1cf01c902d6882821d22c9) (ReplayFast.packedGroup 6 0x41c08082bd04fa09cc0738bb505a2044c96882930d750b460438e57007644cc57e40e7834207e407387430e1e1c2497040e78cd2199400c83570692181c35f823d0312009c0738a6b0f524b1a15dc0871cae068405e803b03f20aec927877b0206041404e8bb525e61a8c2118b6a85771dfc5e287c50b9e0aec16141198a9e452a043c03b168e395c0d08087020a04642ea86f882330b44000801902310b46043803b25622ed408181c9027a044472b8e6b136a226208cc08700764ac45da811906f205ec08181c9027a395c136939106563e34285408782324a7c72b81f9010e000416886f925ba494416985dd12050b4600082d0810f046472b81a1010e1be416985d4810f021c168ce6b039204f408892b11cae00ec45e83f12019021e0e480bd03424ac472b803b010e0b421a3cb79178a0bf45b542d187ca2ed4022850a810f4a7c0e4813d022209b4107811926ca4ac472b803b176a021c05484770a15046605e81a1039203b494f8e57007607e404981af075e1ce412481190206041416192f3053643041a28173166a2dc45b0835b0f89046601d8b47039204f4088929f035e39ac1248093017a068407692b11cae00ec45e83f105a24cbc25e829b21822dc454f837102310b4601d8e57117a041c4da9148854f0b4c351423b817a08ec03c81c711b506be0e4876b075d02660bd8161013106860d081af027908ee0ef803d00f2396408782a6843f2d2c59b82fd166906ae1d688ad036902f60cf9296807700ec0fc80bd04e6395c37c92dd0bae3ecc12e821f04ae0d1c0d5421fa49e06fc082813d03ee11d20d5caf1047502f601d827503f2072494f87671cae1be496e85d707a23eca01dc7832886506c05e803b04e606ac12e81f9043e044c92786bb077a0b2a10fd41b007606ac92b80d08357506c10f8fb307be4cbc16092d10a7606ac28a8cc31a1100eea0d81c9253e04f40888625007639ac23a403b8392506c0fc821f1f6600ec602932f0582041416883af2a1a2cbc39c835906e20d146724059879601645f143d987b2236a320c30905f62ff2312c76b04da0ebc10793651f650bcea4c83eb288e17b417945018122023c507421faa62087c2808fce8ad3194c312450baa16142c80f840b2001142e20c840d23c5087e110821f203d1406115821f224502f605e80b58a16089c2b440878cce021c13680b506ee4e4428090ed210e09348a045018a0252341268fdb0832451a280cfad212102d60008355016a082428090ed04a2421a312c0c704d1161e7d0822b043e41020edc23103b50a4e12e858704e6067412182930481161e12e858682b300540ac864c8c471af4177462186ee09ac9fc45fb84e609f405d82688b7305642db45b18eb219022d1c26d291d164642f90608b0b46147f3822921910ad615a91608ad3089480f43b98772004a2aac2610c45153e8c382ad219115260b5864c84eb0e5413a453b8a76106c20890cf180a45ca29dcfb71fda30142078fe28a6f10e432740f981f20d1a298c76b05c9108e8659163056a46321cdc48109210d8e6628ce8869b0d341b18cd084eb0e6c139c27504e5100e26985310a7611ea124c5af0805088e1118423049233f227dc4fb07e11156911840921b50aee33286690d3d088e66d84228023004415d822308a90eee2d392fb077514b6000863484eb000413a45278f4230cc6058369158113ee96784f0899f3acc934422388ba42020bcd58b26de4d720b7c17902de06c207ac0f50445112e3a787410de90ffe1ff844a891b1954262446f8c421892234c52d099d115683884552389116e202888e88af0dc41b28c82889b0e6435c858087ff17f41ff8d0c88970ffc5c9443d8732227a16ec4490ae64d3c16e44398b4e167c304443589ba48c2212c7071659108e5768b2106a62be2201c5a10c610ffe2fd85f717290ff658585f916190fce96781c087cf34745cc85f91a350c461b783108327153c0c9401b833e006a020c8cf00810f6605b852685070a0c00c42c98eba0b22192c4a12ac1076e2af832483130f640ed405b80b606221ecc001003107060fe81c087af17bc0da43b5800209ca1d8c1b908490e861b283d686a315443e9434f86ba5642192c35d12bd0c4e934948e85c30d0c2f942dd8aaa0aea0d5c1ab19520c0c67d42bb80224834844845323a500461f380108527169c00a821284e31d5c246426fa5ea152212cd4e30b45088e07c81b084370a4c6b641ff82c20f620a9c01d02a63b520f2c7630de9075657f830315bd06a65b28ba116ee2e0c1708b9e82e305c45c0836906a22e320b8cab12ab62a9208cd1b11fee101c8d0405f823213dc02f401180224b7c2254167a032474c209922682ab0d8c5a6411d90da06d2071cbf1069e2f8a070cc0717c1010602083f280cb0aec0e3864d0cf6084a02cc3090796304a00fc64d042500160a6805880030014138801f167600045a6836306d22cd40828a9a803f0014138801f182a001400f82710d1200041a581a927a64f3ca78850d04de2f54605851b181a304c2fe80e100ca2aec356836f0eae1a341ae8be30da22ffc189886b0bc24ad40ea40e198261ab45fa86b10eae305200fc0050d1200040d493d3279e007c032851b0a1a53c407183a102aa0c2c35685fd0dae21d443b88330fee09640c381bb28f213d41118abe80cb)) (q (ReplayFast.packedGroup 6 0x125664f84ad14a1124e1cb8296891715bc23d444b804e0304245443f829e084a1c7d19d071e4692204c409082f105c205840d20450ece26b83b2887b07f45b385a9293e13ba062c49309220314a9e443583fa083c5b3854910fd106e03f8ec287b3142c1ec8435081e106c7ff443587b24754208901a882f401c20c91ea84cf171c34d40c18182099a204d22b23ae104c80e43f38a2a143c6c043e98b8e50da1ecc41708121054802417782ee05b40d843b3a5aa14bc27e82d886f7297c5418369142d0dd68ea921d09c248aa1a3c68115310cde58e84ad142d0b761f9821285b3135c97a42c5a46e0b1210fc21f0aba156c5d0421f95621564553415582aa087a162d1dd09be47aa0d6d23d23ce13849194155835a0b142748154858b06b421a91e4823b0454283873b0239087e44982c523d2136491a411d8e861d2c08e41d3a276454c8e281d3239d0756018902e836f18743704185a6da495c2b4415589be476202cc059092901b60ba8752809316742d385a90092231a02bc66500ae199c01d851d03aa06143b1815508961efc10f8381036e05ac0e4806d256d087e02b86670ec608dc0c281d50076055422585830a3e4cbc10f41559c26175c2628fb3072a05541c087e4843f3ecc8608b6a83ab0e5c0db81bf0296015c333803b0a3a06143b192b70baa1efc03641b780ae199c01d851d030a1d8c2ea86f50d6a4adc43f83f0830b06140db8907036e015c333803b0a3e087c0ea8763046e00041ca81c922ea2d1c09282d3057a232c37a86b30d6a06242b98b9b06560b620dbc05701260614333821f020a05c47f84185836e0dec02b833d0cce00ec28f851d043e000400c81850ec60cdc37a86b30d6a0624054857325ea4f2416e4337800200640c2833d072e00ec1c6833707b20ed20dbc66700ae1d8c0db86f50d661ad40c4803b0a3a147c08285730c2e00040978125072e0db419e821f0032061416ecb9b04e60b741ec823d0d0906de00080570cce00ec0978125020a0e5c1b6833d0a3e00640c287630b9e1b742c0929b036e18dc2b7866700ae000400c818506ea11ec1da80bf088e0fa429c433d86ee024a168cb1b011629f2140c627067a0ecc2b5421f8cce1e0c7d941d58cce23c202bc057037e199c08280ff02064cbc7d988f103aa05ac10f809d03661a5a10fc0570cce04149978fb303aa05fc47880ff072a1dac010866509ca21c4968834683ab14c40aa8ff0836710ac13941a183aa23ca02dc1a7036601b202bc667256e016c334866503420004a168281043e4d64947935707e20fac2b880572b6614d429d421f84e60b447d9821e85a3174c99786370c3e0f62140c05b285a199c95b8669034200041ca81c90f063ecc10f935926ae0fc41f588a50ae2015c29a95b2843f2d1c1958fab05a22e6a02dc05b043e0e241c283970cca00ec13983d90fd2097c3e6421f80b6199c4788001003218b4315843d1fe210fc1408139043e022c0eac1d506160bfc57342818002016c33388f1003218b4315843d1fe206842c3821f8efe04e202dc667256e23c400080190c5a18ac21e866903420e540e481af04da016c7ec82810f063ecc3d1824d043e0ddc5a3935926ae159427d42819fb207241ca92b711e2161c7d5828126b24d5c2b284fb0ce64cbc10f87a326561064206890c89f713ec00a80170b710a065a3834705020ddc5c344238d9a1b3c84b42bb8f42108a0d0c001015218b4280866926ae199433382bb003215340cf81c9076a09a40d0913311e1153613a803b00020f2a29dc2750f9914060008c94892b2cec5a58307166911d625483c5123510fe328871e887b1af443c443b8bca1252111c17104462bcc18583030875108e5fb8c310602302a1efc07d0be90f663498268843f087c320817306062f7a1e8d4c30fcd0f2e092836d89b6295215fc0f109c907a650b8a7b0aae2a0a004c00903d20afa0caca6d14ca296c52b8a67032a29a21adcb37169a2ce45a08b45032a2d0a057c421015e498a11dc3950ba9055611d8b3502aa2cea16ccbc70c02415481f82d916f10d66931839b018a0fc21a4c9eb0ad90cae2808aa701162892179c3f52025068699081a12b090bbe72c88d7193100268b980091fc50b462548a2885774a8c7d9420980fe06c202dc3ab04da199410492ff0356016c3f3428184622d6211dc23b172e0d7c5b84257953a08c4551423f95323dec21f423b86da0d9c5b141a1847e10f435e833d05dd056602e8258829f005c0ac41398272550a073c0e70122023c50b40e7960a022c532403b8076039c05e86ef1902053c13e41478382007a073c0e700761bbc139825501d207e411d928f0e7222aa073c03b039602f496680e70502320401d40e782c200ec96680e70002095c31a40e7990209f2043d24305e5019613a8146807700ec0008e5701ce1be42e78629010e06840fc8e6b1f1201942fd403b8032395c073803b020a1be470980030e9a092201dce5701ce021c01d801904fa1d34315861d01524b2c2b980111735039e01d80e7168d095e0e383d881cf021c72b81a10076039c000854d25e20924735876f022604543628bb5116a0fc42e8914881cf021c0d080bd007607e400c82bb26ca039c92781bf0ef6040c082817b013a164c5da838104e608f446440e78576021c72b803b03f20e245e28257070a) (ReplayFast.packedGroup 6 0xa640e340e195822b1c08e93b50e161244566854b01c1071e403886f083a1b441e986ab28f9069602f8a11037a2b04563955f15962b3428a868d034906b61b183c082bf017c0af8a10834b379c54d41a18dea1acc35a8188830f1fdc0f3411d82e22b2c08e8513158e545c561411d823a2b243258ab30c922afc0008a11034205c45658ac72a2e2b0c35683d5096e206440f882f0f2213d40c3815f110104760d08171159618ec3a5949b10c2207402f8a11023a0c946f68ac307a651f456341a1817e2afc3248ac901cb12b407240bf8946128405f4171aabe2b1a0afc0631535047655f8653156602c4563865315660e4c3248ac90eba18ec3a595171586144ca4d85f70f8615e4356885b24c207f443781eb05ee21e455b83db05fa2aec55a867315721c0c566410f8bf22a6a070c0e11585039602f8a1081c310842188ac50e024ba206ec093159502fe5648001142102ee9a7838681730af43de40b787e6086a050c1df021e027e1238245085615fa007c00f002e01aa04dcff1077a038204cc2b91009020ea6a8c1080d3505c60a405f84ea020c02f40678d4219fc371848c80bf026406f809900d2019c02f81c7024203fc04d837d02d603741f0409980be041402f81c7013e040c07f8099218a53ac34e409f80be027c0509380813f017c0e380e5016e02e41e681030b4a162a04dc17f03fe05da04cc0990a921bf40ff405f84ea017c041c0010a6d017e0af8069136a071c0af8067010602ec034805f04aa03a446c8121017e49a404d80d0810704740af805f04e61bbc06e83e101be040409080690002027c1ee8441010615bc8bf8634823b057c03481c701ba0f9204dd4670b3a3e54a3394eb0b4e16a404d811c82bf510c02f83d8827f13c41f841398836113a093c09d010e4ada06dc083060a0e42055d0af26b5027e12988fc80bf04cc02f409b838e110404d4081a97651ac5f8405f878e017c72c80db038e04941b988f901020a4c80b4081878e017c040826b264102060e383c700be396406d87cd01da01e401e81dd026a027ca4c80810a3a0e149ac88f9066a02ac23188f08157301426a82d6813f0f1c06d81c700be39640768079007a077447c87cd026a02ac11b8081013e1884049409f80f2155404f833525460b5a04fce590dba1b9404f838c81570f1c06d81c700be39640768079007a077447c87cd026a04941c285210156188496640ab81b601e42aa80ab11e200f400088491fe2049c2eb82c108120bb411182bb02ae4ee429e81a1027203bc1b283ff13f206b2093cff111e23ecc0b8877f0bc204e2055c46b26ce498c2ce83ea813f0cfc177405f8002017c28f860d00be146c1e380db038e00f40928275015623e445f8275038e1804139876d0ce6073427d405f878e036c0e3800100be171c01e812504ea03b426d85e90c11017e1e392a300be0f1c01e9545026a385c06d81c7024e0ebc39e809f0f8e3eca093c273013e057c7d9409f877a2d1a02fc275078e036c0e3812509b600f4aa28425026a385c16982bd00be14742da87bf25f2498c04f826b088a1d9c23e81cf202d027e00087c70bf5017e21282bd05a609d41e380db0f9a04fc0938479038e049426d803d2a8a03b409a8e170112143400085212506027c135844505060eb40d28fb300be2eac5e182fb0359027e15e928304e6061404f815f84ca1f1a04fc34b00023ecc0af809e884b09d41e380db038e23e20eec1dd00ba009a0d2d48f0bd6073c21e81a4869f08c41a7415f9a0e10940dd815f0f2a1fbc955934b1b290f1e1e392b30002181e306853f8b8e1b7c37688b4888b0a0c29c43c7a886071c07290c500024adc7359502870b00043064335866a0e1219dc2750dca1b7445a43058a7e111217dc5f71789027e1a58463013d0a7e18282fb17e9038e62185f71889020604080f506760a7a020c04101c50b1e1ec8e51058d038e1e380e282173274085824d110518067b782690ad254222fac7430e7222da2f1c6cf29ed02ae13a80aa813f2f145c88bc3013e0d8e2fb85e285cf4a6c17389ea869b0d341b14457958e311c1ae8c00878f115c1e3449389261c32036c0a9007a01b22dcc275116908ee2e783210d4e000c33a8249112e0ed4190823a86730ce486f45b3944e2aa45d78bb110d22ea2012c703004916163ab871687af08442f592cf07ad0b1628582b102e506b616281ac8457088487842258b0a089480d82271f7d0896115822521e1161e333874c8b0734e454084a51ae108fe935823e8ae70004319456b86f24e8a2adc75b261107860f087468a9f077c4154399803200044804029873200a208bc1dd022d09be2d9826e80bf002c02f41278266049a0d2c74303490a2e2ab828a8a9b07843e04549807a1862231ccab22650d1e3a7846283074e8c0c181491de10a663468acc81f30a6c07c8298852f03c4a3b8347052d133e0468a3e8503023459e424f850206d2104c4cf0ad108061278549040106de0db82090d091526128824b2095093e81790b1049e434a15acc8918fa0d4c63b42b1856a1de415882b321a5142e963850b2a250ad63bc82b52191142e36686cf2455140645c91d489fb46448c486c9231d067e95c931704d1016e0cf805a819b033483542e380a20b8a062d269291e0312277ca7f094229ba26bce750b5239ea24bc0c1092d)))) (q (q (q (ReplayFast.packedGroup 6 0x17c19b8247059212b46b942e182860e8461942c985920b849558cf885c3091c16492ab05c216c460542e185c2091a164c24703d20b24170c4ad048e359465084a31a6d0b263f788650fea1facaaf805f0286155c9ae842124d2160c3ab82c919f20da499942c98aae06e425282c919d5091e13a805f05c229ec541955f15021d5c53f81c5142e07a40e584ef0bee4db4934842126be20ec420886f0fee091c3b6870b09f629e4339880d27a1091e02f8a83048e285a170c05f194213ba123c05f05c907a602f824714fe12840f44247838a017c25684a3066e319469b8d73072632846b281430aae091c17788410f360b82177c2752abe35c43858d5f0d5a1db46b98d650aae1c040a187570396011c9ae842105de221c427863b092213ec3398c9306de4b92177cd731aca155c0a1879905c3562c61742478aae06e412382c986d23dd20f4c1c500be285c5378a83194207a453d81430e020b2453c851b0e16045494782e10e761fd428387eb18e90b2602f8a7f149618fc1c98a832abe2a043ab81c5142e011c356884d1116212c43787e30fda0b22172d2ab14bd0b2602f8a4b14fe2a0caaf8a8105922034170867314ba4e5c51f42e1a556091a057c05f05ba02bc52542dd84da320428d850d2abe071402f82dd162234c45d18d3919d629bc0dc86ad03d717f40f542dd83964ef49c940af83964e4c2b2854b038a2b446348c5d18c22d5c0a1864900c62f64ac587930f2e20dc31c935d015e1aa216bcaad01162d22073c4370b69039607380e5017d0b3633b93ec841f173c2c38343071905c60b8820e857713dc15d42c1944600045c442bb88d20074a2b4185a4ae09cc03f81852a050ae63b89290856b52240684137827604dc93742998be24ada0d5d4b503550a5e13a8548852712ac400407d8e0a01f20e3c275038d047613a811c80ab015430142838c3e4bfa140c17504ea18120e1c48106b1060e0e1818283570e540d5427984ea232a024c5ad009109ae1a682b484d30cac05f82811439099630f940507a1094e475908881370e0404d424799f212b452f423f847e43c42de90de847f16fc2e291d4847b00d406f807a846f014403541ed8afa07b401d41f58c3a12220e6c2a5039906ce941854d2931054e7b785692ae218020a2c62d05c20622087c76b04da0b7201fc275021e071c01f40a38826405201fc10f14aa01d401f803d01460b3413a81f4821f041401f40cb82fa3252064c07f05ca14c439e810e80ff09f4139864b04d101f60a2888480db2f945198bdf17da1b645f4406781fe040c0338323024606cc2bf4067820603fc036814b072e06fc02f80190192005411f80cb00ce08dc35c8863005a1bea033c397029608fc1f0807f037e01b407f8103019201d48a7856b00be00640608015019601f4082823d02a6127c196806682a7054ca2d86790cfa00b437b423f80da00ea11ec6f925ba4b5c0a9407d837e0e5c0a5806d01fe040c064807d03eb0f8401d40c980be0064155859280ff041407f806d0296017c00c817f0126032403f81f503ee040c08280ff072e06fc02f8019085608f4247859283ef017c13c41f582960a5c1a040c9820603fc036814b072e06fc02f8019046e493c34b864d08560304064886325ba2a6203fc76300fe0d1492886e880ff0cb496e406d82960e5c02f80190a3e147403f80ff02061f34060806d02fe0d2411f84d103e901b603f805f01fe052c1cb87cd020610ac9658105026a049409981bf00da453c2b581f70d7222741ab827883ef09e43b1805703ee119a0fad3770ad901fe0a5839701fe040c3e6842b03ea1474081814b072e1f3407f842b00be0064060807f020a04d40df8a99014a1ce414b823703ee007a0fac125037e0f7c98f407f82f605fc8bf807f010a07d422384cb0b3e4fd20fbc1f7263109161d4803a844745848d686cb235d086e0a884d283ff06bc13b41eb8ebe0c2c9a441e781a2519c1ec41dd803a003411e866c839b456c0e6915d03ba10647ef41dd839a45748ad840b0ffa455a0e6c1cd0cce0fa20e6d159039a455c8ac93f11fbe10048ad41cd87ea456a0e3c12f00be0f2a0d2c05f04ed05c618c827280d7017c035415f830211e4296412d80ae3e2208ec17b025a048c1b6410f8cda09da072c4cf1831038614691e08197048422c40398072522205fcac7021e2b0456380cb15921da428a80bf157a32049ab8acd0a36152c2b2868d15862b1435687010326161205fcac1158e032c56483c50892038455f80bf02be320428d8ac307aa4b2c7ff8f952371038602f8a1101ca2af425480e501c22af2072cac1158e032c56481cb0b1e146c56186ad0ed24d5c2a5851519422b14566870103261a342c240e195822b1c0658ac90396163c0af8449078a4b2c0998ffe8197032c32b80dd80be09f2065c0cb157a2b0407087270e5a2b342ac80e510b2219438e871706961a3406e40e581ca556454d40e1958e0384087d55f15950386087875d1582032c55e80e502be198442d8807078a145420f40cb819605c4565875d0bee0382065c1a515762b04563872d0c7a18fc55f8ab319424db4934955f0dde4ed43858ac507a61084565850d0a962b0c25880ca81c32b0456381a5157603940af805f1422198442d8861100e1fac40e81711596145420e83d301c22afc059933b1586) (ReplayFast.packedGroup 6 0xfe42ef848509e620fc02e821718dd04de33385190112011c0cb872904da04dc9b8835f0496089c5a341378af62e44677822924d208f429540a78112126c02381970e52017c9908079014e04dc0a486570a82199c9f4826d0b82146427992a30bbe13ac019821d024e28a41af8b908293126c044805f026e052403c80a70c3e150497f80ef047a11c429580130297104c28c4149808e1cd42bd818b032e1ca453a88911a9d04de990805f0112011c39a857b0aee062c0cb8729026e18d42389269029229cc4488d48826f1da432b805f00f2029c2a0866727d2170428c84f32546177c2758033043a049c2768137082614aa0a4d5850e1e017c9a78755192904e612181ab05ba169c2d7811311a5049e3658f850b110336103851b0a3e14340e281bf00be04140928133026a040c96586a3024e05b40b4814b029205ac0a692cd02723dbc2c681b70e7614a41358259019a065209cc207026a049c0b592cd029a052c0b4816d038a4b2c0998125020a147c0df81b70d4614a4135838e824f081c09a827b02fa03fc081805f003214ec06081c52596147c082813302fe4b341b9813906da049a1b9c6a30a5210241b6c667077106de0db801084f7017c10380ff020614ec21593b510e209ea1afc1bd2689081e02f8c81040d0d66088817685eb0bd41f6432186b2017c525836d05ee0c8c1908c5918a206f41b9839f06be2f621b9c37300be292c5ab837b18ca3204631437b8fe62174256955886e70dcc1ac436d86b20db41b9c51f18c50db61ac82730ece017c01d82770cce1be437d8c4f0cb203421b1c03511b507ae0de81ea86b30d642868c631902017c13d83590a1a1bbc631435998c60d64632836306da0dec62c837317b10dee633805f14961bbc5ab813b17b2018c2fe837b18b64c8c568837118d10dee254866720350db61b1835918ca0db462c86ef0276319c5ab85fd00be292c03183a90cce3fe21b6c36305ee0d646328c6700be292c0de875f07461fc443782f71902146c62f86ad06da1b5a1b9c36718d10d8e633835918ca0d8c139436d8bfa2d5a1b1c05f14964ed49668b570a960d2c5ec80630bfa0d8c628830903c608b43d987b510ca21cca418c6886c72f649da854b259a1da402f8a4b0daa0ddc5688c6918ae06e4045875715b50d6602f928a84eb1d649ce422b99263a1c6b84219a42e08ac10c8227224108ae11590a280ef4a4403a80770251083e13a820e86af09d429f434d84ea181a1a4c2750e310d1613a83de827f09d409f401f84ea007a0dbc275036d093e13a824e868709d41eb434184ea10fa16cc27505b10cfe13a83b282ef09d40bb42bf84ea0afa19bc27509f5051e13a8146829f09d40a740f584ea03d219ac2750be905be13a816e865b09d4237432b84ea116a192c275116d0c6e13a88d8825309d4094430584ea228a17ec2750ef5045e13a811685f709d42ea42f584ea16da155c27505550bbe13a835685cb09d41c642e184ea160216ec2750ae90b2613a84e4857309d426242a984ea0f82142c27506fd03de13a80f6848f09d415441d984ea0762076c27501d906d613a81b4836309d40d842318ed207b62b2935683d3014c75041e596862d2459f8325169505e60bc92f903ca3af20bcc1e9012605e20f4c1e50d7207a413a8767089a079424485d50bcd07a614280670701079635c81e52582024a0f2c2750d720c6c06e876325f2080c148805f00323bbc37a85810b3505e635c831b00be09f433381e480d30e0c034411b84ea07b2067c843000229aa057c0bf148e0234610406180c200ea03ec2750571016e02f81cb2abe05e49c9854b0aca016c03e80af19fa35d45418d690ebe0b82057c07d00b605e4640851b0a1a557c0e2805f019e0b7425180ae819f01f402d81cb02f24e4c2b2854b1902146c286805f2abe033c53d8c611ab633d46b380b10d5a1d6c95587f10fea20bc3c78c2b07421aa40c6840109e9033e03e805b039605e49c985650a96557c0e2805f0a4e033c08d8c59181602c40f4411b83723dd2067c70111ee297a057ca8114f2289c52f837b0d5a17f408d407d80b605e402f81c5142e128c16e827280b7072c0bc93930aca320428d850d0ed2557c0e2805f04da01f458f8a1715a22c8458c8aa90eae128c2fe8b110e262b8c08993bb08da016a03ec17904da072c9c985650a96320428d850d0ed2557c0e2805f015e2a045418a4b14f229ec5138a3f0eae1ab42fe83710e26296408993bb019e21ac368880d0ce62974345823114de01f4210805a819f2a0c53d87010726011c41b884b26be190c210805b14dd02be0bc81cb272615942a58c810a36071402381b9094602bc1c980b1019e35846b48bb11866050c031808b0d521e1c3c4877d0f2a04340b18cb906964eea067c0b11902146c286955f019e356c6b38ba918561ab43ab80630bfa1aa43c5878710de1f8436893970d1e334c3398c8e819f02c425181b903964e4c2a58143048e308c5d1958b0116018c06742478e0202c40e593930a96320428d850d0ed2557c02f81e9185230c45a087570bfa1c4c5fb811327760d2c02d842126be20dcae9405b84ea56cc40580c500b60bd427d41e98286562c3cb86390d52018c2d94179838a017c0f4824705924ed42a58565066e12b42518d731aca34dc0a19269084205e461742c9838a)) (q (ReplayFast.packedGroup 6 0x2a9a011c14715ee0bdc09d8023035e4b445538309057a2b52011c1451ede07f40a38af70ed604ec58386ad03922a9c1368b0906122b3c56a819d161e2bac3ab870300462c0c86e80c50ae1051e0a3813a82bb4b2c02b4145828a08d45844145827604fc0a28af682b3017c50a413b82762c320a5c27f13d50526aaf8b0d0cae04fe09f8149161104fe58585f70d8e052c58585f700be285418b831d15c22b5455386af00c604fc43b87b9045a078c05f413f8bee04fc460414b80be285458584ad0c1a46120a4cb0b0bee017c50a84ad05ee4b341a58aa706060c245708ad5033a2bac58787030cba216443282330d1a2c120a2cb090a3632040a2814786162a9a0a2cb0b00be285425681ad027f1454582413baabe2c2206fd0d1232501d601b80df1ca6520403a82a8826f088485440d9953e2cd45108b6d16e216c45b440a182820282062c0c50a6614d40a34049820a15ac02440ad89be0eda029c05f003202b496c805324fe036207ac01502b103568eb91c30802401a061c1cb0d2d007606182c9003a035407a412580f24c6a091c05701d7070410940d584be0902061c261296902960918121024a00ea018c0310c1d0286018879c813f00c43cf409b837e0d14050407d948612b4621405980b201f40bc829f16760be459b407d966a2f8c02c82ff02f22f7a03bd191219a0ab48a640679a3212a453e404f8cce019c00285cf000200640278f650b0e1acc35a86b70c3a385c0e181e6809f1d8c00286dd05c201dc2e78637009e09b403e8035013605e49ef409b80020064a448144809f019c00080190ec6001436e82e100ee083c2e7863703120ed403e80351d4249fc007804f0186027ca12407d800a173c3b186dd05c218dc03b80670312385c14c805680ef001436e867505dd019e11d80059c2e199c3b180010032019c238862b034218b42d586f305de01dc002887d2b0a03ac0008763034204ec139807f24d20efa002c07700020064033862b0c5a16ac33287630cce1bcc23885f300fa09cc9348005284a12ea002c5f30b5200140df851d05e901f63b1866700ce03ac0d0407780021d8c3338067034218ac00c862d0de604ec238860b256d019ea16866700ee00041d3806702e209b413193e900fa02a406a92a3042a0ba418a816f014a026a033c66700ee00043c0866500ce0c7c139803d28da19b2033c66700ee01f400081370152019c9519585013504de333807701d70ea4049407780020e9c332876300ed035633286670ec6000406a83a701d601de3df86f9065601dc02b40eb800203543c083a70cca1d8c142866700fa03ac26b8493053a101418c833305ce09cc104942d07de4ada075c6650ec6000418a831f285a03ac35b846081d7093c0c292b681ab199c3b18665034205e41494089a416519c20440738b920ae4187403181aa11fc0448073087600c2044c17d02960224295407b8c3a01ec238857281ab0224295841102f9022603981e9011101ce242817d07ee01cc23f4095819a21fa044c031011205f425c85770af212fc0c78149090604dc25980eb02ba130c41487af012a15e409b84b30aee05740188089097e063c07584c3104620d441487af0292120c0be86c701aa145c23f4137811205240b080310b9e19dc9f9813f282214bc09b851882bb02240a48483006212fc0c7817d097215dc2bc80eb0ce21364263847f10521ebc06a80958d460b3c16a84ed09d6094404a40d580621b9c375851909da0a8ca1780d4829300c4343872f0322062c394857906960604153817f05be557c6c18b25297a3572044c17d078600c42bb8579011205240ae848305a64d940c084eb096619bc3fd8821098219ac709415d829214140be83c3011212e4018857702ba158c42287ff0cde03520c0c67705a6384a0a4c50502fa137425984e308fe00c433b93ed029104fe0be80310b9e504420783f9082611fc242852b0dca014c27b8543027d05f601884d50a8105b621c944a826f10dc0ec411da9ca0b9416140d58bae13aa053c04f009a0a02023c17b038d00c6a2185410062126c2e08047014e13a42828031008e126c2e080a709c20354259811d026e05260398484826f09249f6407387f601ca08ec6690cca199c19f851907f21212023c047097103560189443008e126c25c854108fe170427380a6806312d4023849b097200c47c68540806307d428c861d01aa141423686371bd6174c275803109c20a1c259403180620fe4242811d0f56162420984ed081e14ac09d847e823b1ddcad184b30576103c23f40d5806215dc2b3845d09d2035440187ff0e2a1ebc42284830ac6056c9b284eb0b123d1c27640d58aee159c22e84e90ac1029e229842910124f62044c4b90a0a11742a04073826614aa023c05f008e029c24d808901aa18d422484790336141425a84e900e6209c3fd866f007e13aa06ac63508ee1502044d3c5008f385c02392a309d5011e2a086670a32029c0cd8001093600cc0238089096a01cc40887af07c61624241811d09d902260008db308e2514c05440478a82029c0cd80010936011c521824b0906060428284e914f9011e2a086670a3219a4053819b0cae0224023818b032e03543c392b5026e09cc0b6824b09060ea42768227029105b639a8197168e2f6c10e825a829300cc24d85190b761cd417b86cb024e) (ReplayFast.packedGroup 6 0x147c0e8826d000200d402483770272013416981c7057a225496886c10b460d0411882692596016402e8a1d168211d459e405d8cce042a02ccaa915621a34433404d83a209b496682450a3e01241bb8139006a146c28680010cae0d2c026805d04d202a402c8023141e095c254904a80b30164513832117622e140ed8b9880b309a410f80590d1a28bc5ae8b7f17762e340dc8393016204340a0809e80bb4b34024837704da1db411893b506864fbc02b405984d2087c02c8a1f145e0d3c1604059837201645d08b5d16fe2eec5c684a9072602c408680a080b306e43ab819916a62e0c05884a9102e1192026c001017e28745a08b4d16720d6c0dc855d0eae1a3411882690331012600f8021a886015a00fd2cd03a209b43b680d5022621fca9e80ed01d500460fc80bd01850026955949326bd000e0988003009a002407f8103014a06fc0b581b10856017c0bd817f020a4cbc13b827309120bec1bc8021003e510c008401f82d605ec0bf8105037e10d4024801e802303fc08281bf00be0064968805702660aac1a486f908f6004429480910351000e026800901fe040c05281bf02d606c4215805f003205ec0bf8105265e03342d3859f0b5e000c30e801f0a8e134c098827704e618ac01092cb00ae0044099845102aa0202026c0a501fe040c30f809a801304c406480a501fe040c08281bf00be00644da804d00b209cc13e842b08b2199c0ac801500ba014400440c9819e04c4026c093014a03fc08180cd037e017c00c800d009a14c41d7852108561164124873b01920bf400a80fb00ba54d2067c2730262040c4da80a5020a4cbc07f80cd037e017c00c842b08b206c414b8177002a0534064820100ba4db426580ce82b3192c3364145a88605520a1c6cb21e50446333816c80d3234403440db865a036a07ac5ad0221002e00580f4827b017c00c4137851e0bb206fc49305d60562010c3ad0daa0084164829d0cca1684a72409181be02441138136824b507c7b78056814f0ea482f4091921243f201acbcd027a2abc02f8a2d037200d45cf8b4b014e2f242538091024a2f141b8855f0eb209d43318b8b175e221c339872102e5029e01a8b9f169604f45578091024a00041368a2d16b606e425493990f121e545e683710abe059201acbc5024a1db401a9353155d00d65e2815b006a029c5e44035978a04945e68b4b276a15945e085b10069049609280dc827b03345e24125978a04945578bcd26462e7c5ca8001145a06f45a583670aa6514c5e0412596962e545e68001145a04f40928b9e827b06f42ad87f501160d942af84a90cc504965e29323014f2abc5d78001145a029c1188c8117822f3428d814317724cb4420879b2b162d2a053c551178a08c45e0403580be28b2013c035024a36d40538026822316742d3820b0c4503b63a1889d05e20af415f4099828a0462019c099006600bc838409983aa437a040c077190901e6aaf804280ef057403b406d8ebe1d74608406b8eb620940eb405381022f9a026c05f03fd010e02f9422804f0584938807902d205d40f08027074a097c076403f88660e6a006c1c9075e1cf439d81af259a024c02f816100860034026806b007e014a026c04d0392010c0c2806b02d2091a035c04d1d42010a026c1c9075e1cec0b08043001a05f439e81af259a017c9588593007e01e4acd9423009a01840c290ed235245041578105049601b2026d2cd25620602006c00d06c5010e03592cd0126010c95880b70392010c09e811125620b1c05e80ed075e1cf40b093270131010e0d7809300be183415a8093035e183426a8043009a06bc966809300be01f416582c5020a0612021c1af0126017c021818b0c1a060a0c5c1c9027a4ac40888c05058d013602f804d008600ec92d81838bb20ad2026c04d00d7002c01b804525620b1a026d2cd035e07241d7873d0e76024c0b0806b002a014c2c9818506aa01341ac818280a7017c00a85930c1a01440298bb52ac6508c10c406b80d6237c0d793aa80d706bc049860d00d60f620c2c093035e00ec03081c9075e1cec966805f00a649fc98d8185031300dca44418584ee1834068936d05c63014a11955528be46a4843825103c90266163900d0132112ca234181812602da029c11500a614220bed29f046e21e209ac11328d104c60be808f826a199c098808e82fb04d40988e6b2a6e023ea2183d8811b023404780be82e3199ca9b416f80c254b4485841522e5057617b814513b50186030815d22e101869408061079e3faa0aed183121601847f5815d27e245c2007c00f0da505768c192810cce50dc1fa917a818b0314a8840fb81f653320acc1b506660b220a4c2bd28ed051615981cc827f52542518c268277199c1a6411785420bea06ac211060a1d440e740c581aa1034179405d8be2017408b409fa356027a011cb09027e008c0008a15154e04ec0a28b070d5a17f403181eb15ee09b456780c51606051e1ea84a30e4503160118c81027604fc5538145160e1ab40008a1503d62bdc9da826d159e17f40e58769161e15c43ab80c50e262b8418b813302b904fe0a28b070a2604ea011c145160e04ec0a3813b0d8e2a9c1fe8b0b0046051458386ad118221dc3fb8149027e2bda0a4c023078205620a3c5111609008e0b78ae100462c2c0a38af702922c220b7c13b0606))) (q (q (ReplayFast.packedGroup 6 0xf4125801320e2001433386351cd611e48e9930723ae1c54333835723a234ac6194005802641c401e91d702621e0c86f824b0a0200bc22486350002001462687150196474a017c78321be04c48b682af23aa089c12585030f5621543d288270f7600f4280801320e2475c017847108f247148e98f1b283a1a648a98523011900be31a80051841004e3c190df007a475c2e1813122da0abc1258f01005e01bc07987a50f5a1eac3d387bb0f0a21543ee877500d24b8c10682390b2a166430986150026475428082270d2a17fc3ac87150062197c4308857102a4ad422f80971cda0da441f82db0619004e3c190df049600f48eb80f30f4a1eec034820d238a4b8c30880570f5a1e1401780130db601ea034c32700ae1e0c86f803d23ae03cc3d6878500de00bc125834b026218d4224809702b601a4966845680af1e0c86f803d23ae03cc3d387750f5621543d287bb0b8604c48b682af0496195c333866923aa140411380810bfe16542ed85970bbe4b8c0928695222e44e41a985a3182500f6098916d0f06437c157824b0222475411f82270a061e943d387bb0eea00f4838805725c6165403886570cca19a42ff82b90d8e4ffa038c78321be092c01e907100ae04c48b682af0222475411385030f4a1eec971861100e2471401987ad0f0a173c317838b00f7112494991d280af0c9c1948eef22a500f608891d50b9e0d2c0b08131011e3ffc01e87610c3619d402b830f080e17c48dc403d8f06437c125813122da0abc088808f07b20d2c8ea8fff0b9e08bc20391b9007a0b3403d81c703a62a64777408f8f06437c098916d055e04448ea82270496140c3d287bb047a471478d820d22a60c9c777408d81fa473a041c3350b9e047203fc6f90a1601240b940638c3e161c7c44007aabe000c58d955f1756002c53e8c2d0372022c003400b9ad6557c005822b0d46183405580832455002e02f80991ad6026c6b8800b00fe0c0c0488b1d00be29fc18e8a89009a022c30680ab00c63fb403a80a680ff32d402f8a7f01222c740478c2f011635ac2e58091163a067466b81411ae60d74046807e8137557c6b540918122023a04cc49d19f102466b586830c69023e67c805f093902366b5808380be29fc02d84a9003d01fe02f8a7f0372058c3cb863901a6018c0054067826200ea004c0092a3214947ba404b800602e2011d1d5222e012c7ff401f8c6a008c17b801e8047008c6738c191732017c532806300ce01fc047831d064632141f381e3045a34643db80cd0f1e0394069407f8c6a007e0118ce7003e3462033c05f14ca008c6738067095a346c047801e804701fc5cc805f14ca018c60c80831a3a1d7c0fd80231a31020eaaf8d1880ff0e74139805f14ca128c687926926da031c13e80670ed2192c03f92571ede047c36180db039606c203fc39d04e6017c53284a31a1e49a49b680c704fa019c3b4864b00fe082495f81572536072c1a3407380e61b8c99f406b82a60202014c6670101008e06680228017002c55680cd1785002e5e1806b011a00d45c9800b1712017c5158bad1796157421381871111002e0058bb700d600d43568bad0a22017c51581b900522db43488bc3011a2e4c1b083071c9d00a65e18bcb00162edc03580350d5a2eb428881cb011a2e4c217836905ee2dec1a88113040604dc5df87430bde055c014406baabe2f0a005cbc32abe2f0c0468b930a36072c08a8399006a024417b830716f62db404182910d86081493c800b020e1a4c035409180be28ac0dc8bc3011a2e4c5e58bad0aba1a341b482710e561454727408d809a02341a5836b15122db2046cbad2abe00d40ad805f14560b5c02681d103722f2c3ab855d0d1a0a2c0cc8bbf171219cc5b686a328e22e742b280a5236a09e484a40838a364b0a040c0d102664ada007c00300be003a036c767227101ae0d880f704350176113803480b303c40018108809b013461b805f148a30bc02c8c43019a557c05f8c490d5a1444625875700ba04fc6508c3f0e020d440c98311069601ac041405d80b2017c52284a9183d016602c80bf019a310a02cc6351896310c617804d186e016402e8c1125561fc43fa882f0fd64cb461f8565194225a4613956518910176aaf8c4900ba0d2c1b7806b95122fb202ecc2f009a30dc287805900be29143568351187e3284613947901660f54416883110ca206c0d1872d090d0166617805f148a013461b818d021a2fec0bc8c4900b230443b693bb06960d440f68c3e80b31d5c2ae8369076101366178c430e160134aaf8c48809b304402f8a45019a02fc0dc8c4b01061574955868d0fe21fd403587d50f3230fc026805917da0e24183814b056d016660880cd017e312c95587f50f32013402e82f70602016202ecc1100da033405f8c4b25561fbc432805f148a06e42ae80830d1a1c6c39585151ba10166a598bfa809b02fc625855d182206ec3b98c028093046404c90bc804b49a40d2401fa59a4d9400f81330ddd007e0668049004a08c40f892cd03a2007c1bb814f021d00969658057003e074413692cd048a147c1bb8139000202a402480570b46017428f851b000200640838101004a192424b402580ae07f400080a90a1a013405785fd00b202345188a41146e29240128a3c80b32f5c51d8c171836018c0a3404d8cce220a024d2cd048a) (ReplayFast.packedGroup 6 0x20201ac0310ba2171c09880aa80634fd4000824900221d847c480f90262003c0438027869a020200ec0410712088a008c011001e033428d9443003a21fc1f680010c1a0202011c0010c1a04c409988f0803b004428f800e80230bec9978011001a04c40248fcd16d5004600092432886099c040400f801e00043068207001e003417d8131004d003e0238131288605bc17d81310df2019c00686ef001e01ec04e81cb01ea4b4402a8051006e01ca007c00f01e20a6c0008248801f006c098800f0021006e098801380760036001801b006a00340098387008a00749a88498803b00dc0068013000204cc735824902e20e241c38031097a4dac09880430045006e01a800d002600040998e6b049205c41c48387006212f41d683ab26d604c400d80a702e601dc00e813506620ccc0a481b1052a01d401b808d0086094a01ac0011cd605c4022846d004a025a00dc00d002600040998e6b049205c41c48387006212f49b58045026201f400d847308da025c03f9269026a05244098725010100c600081310df215142ee944b02920a240d383bb0349006e0008131097a029c6224013806a00c400080130086510c0998045003605540908037000604ac080846d0ade02340d8873700dd00d60008e6b02e204c409980310df2004c03e800d00ea000c6b6809b0151006e00080130086510c124800d02660114098801b00ea040420182a88063000400980431cd6092400680450b9e512c034803f24d202b2009c0011cd605c4099813100261b1c161850a802700047358249001a011401a85cf0bba512c03494e5002600c42b4803f015b07dc1d683250cb20b0a009c0350266004c0008e6b02e2079a01ac0011cd605c4099936b02621be401a40ab810e0202006c00101ba04c4099800c812f04cc022847303cd00b647887a30812059c159802d051900d601a8225043201ec02880968153164421188a8814f13f42f1923d0d9a48e2041c001010502968788143219102863fc81a480bf017c526401980be0062003c05f000d00fe09e803e813f017c06c409b80be0b4203ec05f00f9026609e80e6812f04f429c409180be1252047c05f095d023609e80c0810b04f4137407b80be49fa039c13d063501c602f80d6803704f400d406f827a0542034c13d0991019602f8a7680c7017c528406180be2a5202ec05f1525016e02f8a7c80b3017c50c405780be2982027c05f152d013602f8a8c803f016c00584a7003d012e02f800104f9011e00081a4807346b401c87fd0266115201cd4431fe100761979289065e0072015c001034a011c843802b00720fdc83d4039808e04c401d8047210e00ac01c840f211500e6098905b008e421c12a80e9007240bc01585e528e618d49348653089210cc039908d09ce0acc14686ff0c1a05e49824047826600ac1e1813b1f5500e602f844300560f0c7d58039010101160008634807b3dbc1f885ed10f100ce47a9209082620e2014d01100550006a218001005100861508049056203c406f4001826200cc9218001004100ce01981330c9200cc0988669007a17c47b783c924ae182ca4284f9036618b406d812f036100f60988020806704c401d80018002062200cca53114e0132009c0130cd2199415c8001003204c4407862b0b0e4ffa009c5d102620f3c19a94e500260b0a018c313092100be05b852100c100b600284dd09d2487c9f680c48057510c002402790f6127c08d4023809601fa00ac04500b1004e172803a800b00bc8ea813122da00ac36791d1026600bc098802b0a02173c002913b0c3e004c423812c8027004c098916d005e001489d802d004e1e943d8801504aa0974011401580be04c498f827304ee00543b58122805700ac01791d50f06437c098805d22d9009e01791d50f06437c098916d044e001489d805f047e07bc9f28033004e3ffa016c00522761e0c86f82af054a465c1979152802700ac01791d50f06437c098916d044e004c3a2873900ca00ae01791d50f06437c098916d044e001489d823f0d8e00b401587bf066a19d42e78657009e153c01985db0bfe214c3d7811703dd00b60988665138616d2015c02f000a44ec141805f005600b498f8085036a0054931842d010100ae002913b0262077c01591d70b9e0b94031402b800a44ec12e8255026245b4141861f005e47543c190df0d0e1be40159585118600cc2c487a50f6204a4011402b826200bc34386f922da1e0c86f82b323aa001489d825d222e177c12a86c7044e08fc0ee803123a600ac0198589024e1e943d580810cae1ec442a8e6b004602b4a1091ce805704c48b6878321be001489d825d04aa00bc8ea8283009e39ac31a847101de00ac2c487a501021ec4a33802280571e0c01790df00563ffca3380808063017c3c18031019600ca018c13122da1e0c86f802f23aa001489d825d222e177c12a8227050608fc2c481270f4a020432b87b11cd618d4011846d01de519a017c00509fe44ea002ce57005e00c401e91d50f06437c098916d0062475c01786f9008e16243d5885505661b1c113823f000a465c11791cf015a474c0af83392abe2d1a023c005232e1e0c0238032807b04c437c803d0ec609249f68080807b16d489c82d8806300148cb82d305f500be0029197054e04c48b6878321be475411380138a0200d2002c78321be)) (q (ReplayFast.packedGroup 5 0x159409d800f0102146c00a40038dde0006000813b00350006a21801b010600340018007256e13dc00080051636003400d8083000e4adc27b8001000a002402d4005800a10241ba84e101450026000801b0022000c04581c70055000600d8007001a020c2048001001212b40058d950d1a364a004c1310002001c00d8011010600342048003011e010c02d805d009e1a341b8806100da0022008c01b000e1474000807d0036020c0008c2d01c63114623868d2455001e007800700021e342e994e51cd618c430e8013002100561bb83ad07560cda009c1a524d2067a008c0010022010c0038e6b0b9a4dac0144011800e00042e986310c3a0282003c001049200442668131001a0054006804b0022000400385210ece45d419e81c90ade12641ab8337288600ca003d443000e02dc006941b026200bc05a82a10022011422480030ade12640094007809600440009175000e15bc0a2401382aa0062008c001034a0114008800101ba005c1bb8e6b034a004c0228131001a54dc01d80830a421efca218ca51de201aa00bc00101ba04c400680170075006607090f4802f024c2904011a6aa004200ac0830075004e09880130a4204cc0228083000239ac124847308da04c41ab80991c124ada007c00f0002005c00780150a3e04c4000800f069a00542da80450892092400f8011001a4cbc02380c70eca00642b48fb31f1217440168004803300040988015001e0d34008804726da3dbc03680dc802b000c000800f069a007c0988019003a00542e9934303e6102200ac049002a04cc204401d801e04c49978049002a04cc01182b30f4500660228001001e0d34735801f002204c40b9801d00424b349da81d108e611e42368081005649a4a42801904ca17dc8a2922b00a6093499780a480430004007834d003e2fac0008c9f0bee011456b80631946022c2d88371005600e464d815f08e202ea00fc0110002012c00f93b5008a11b4012401fa8860004048800d05f6003c098834d11e2105c159932f0f45005e2e7833b0d4500260228001095a015c02c804f00e24d2c3fa87eb001201349aa81f680230004008801700ca017c021800f003e1a4435194431cd60d3404440178022000403c4011802e17442e385a10b3a00440988081010e228200bc011002e3af4997800f000204c431894e5008a39ac124861d0662012c1d6803500420054a3b80312932071c042848b012a00f401340358002005c008932f0492012c1d685b9066218c430e8e6b008a5394007813101e251dc01880df0d8602140998fcd013d00c600a817b1189005e01885d10b8e00041248e6b002200d414d801707de) (ReplayFast.packedGroup 0 0x262000400192cd0095000e000804b00064ed49f780450d06))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29702 : (runProg 6 (evenMask 217) (s29702,get4 s29702 0) p29702).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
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
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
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
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h36 h48 h74 h76 h84 h86 h88 h104 h106 h118 h126
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29702 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3639,Z6843,(R u1 Z4 1)⟩,⟨Z925,(R Z4712 u48 48),Z7786,Z925⟩,⟨(R u36 Z1825 36),(R (R Z5359 u48 48) u86 86),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2678,Z6068,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z237 65),Z3875,(R Z7009 u104 104),(R u65 Z237 65)⟩,⟨Z1236,(R Z4887 u106 106),Z1236,Z1236⟩,⟨Z1989,Z5540,Z1989,Z1989⟩,⟨(R u113 Z2956 113),Z6306,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u76 (R u74 Z488 74) 76),(R Z4242 u84 84),Z7296,(R u76 (R u74 Z488 74) 76)⟩,⟨Z1401,(R Z5147 u126 126),Z1401,Z1401⟩,⟨Z2235,(R Z5739 u48 48),Z2235,Z2235⟩,⟨(R u63 Z3127 63),(R Z6541 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z717,Z4482,(R Z7660 u104 104),Z717⟩,⟨(R (R Z1548 u86 86) u126 126),(R Z5247 u84 84),(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5858 u48 48),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3357,Z6675,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3697,Z6878,(R u65 Z30 65)⟩,⟨Z979,(R Z4770 u84 84),(R Z7823 u104 104),Z979⟩,⟨Z1871,(R Z5388 u86 86),Z1871,Z1871⟩,⟨(R u113 Z2738 113),Z6174,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z288,Z3990,Z7179,Z288⟩,⟨Z1288,(R Z5060 u84 84),Z1288,Z1288⟩,⟨(R u36 Z2036 36),(R Z5582 u48 48),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R Z3013 u126 126),Z6416,(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨(R u76 (R u74 Z593 74) 76),(R (R Z4300 u48 48) u86 86),(R Z7380 u104 104),(R u76 (R u74 Z593 74) 76)⟩,⟨(R u76 Z1436 76),(R (R Z5177 u106 106) u126 126),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R (R Z2289 u100 100) u106 106),Z5802,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R Z3203 u54 54),Z6568,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u79 Z745 79),Z4534,Z7700,(R u79 Z745 79)⟩,⟨(R Z1628 u24 24),(R (R Z5284 u84 84) u126 126),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2527 113),Z5911,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3464,Z6715,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3741,Z6929,(R u65 Z68 65)⟩,⟨(R Z1070 u86 86),(R Z4793 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1919,(R Z5410 u86 86),Z1919,Z1919⟩,⟨(R u63 Z2823 63),Z6216,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4130,Z7226,(R u79 Z341 79)⟩,⟨(R u74 Z1322 74),(R (R Z5081 u86 86) u106 106),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2104,(R Z5643 u48 48),Z2104,Z2104⟩,⟨(R u127 Z3062 127),(R Z6467 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4350,(R Z7469 u104 104),(R u15 Z621 15)⟩,⟨Z1494,(R (R (R Z5201 u84 84) u86 86) u106 106),Z1494,Z1494⟩,⟨Z2342,Z5825,Z2342,Z2342⟩,⟨(R u127 Z3252 127),Z6612,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4608 u48 48),Z7738,(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5305 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2549 49),Z5990,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3528,Z6759,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z141,Z3831,Z6981,Z141⟩,⟨(R u88 Z1159 88),(R Z4855 u48 48),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z1948 u54 54),(R Z5489 u106 106),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R Z2884 u24 24),Z6260,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u88 Z393 88),Z4184,Z7252,(R u88 Z393 88)⟩,⟨Z1364,Z5118,Z1364,Z1364⟩,⟨Z2144,(R Z5697 u126 126),Z2144,Z2144⟩,⟨Z3106,(R Z6507 u104 104),Z3106,Z3106⟩⟩,⟨⟨(R Z694 u10 10),Z4422,(R Z7636 u104 104),(R Z694 u10 10)⟩,⟨Z1512,(R Z5223 u84 84),Z1512,Z1512⟩,⟨(R Z2369 u48 48),(R (R Z5842 u106 106) u126 126),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u63 Z3273 63),(R Z6644 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4660 u48 48) u106 106),Z7759,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1783,(R Z5328 u86 86),Z1783,Z1783⟩,⟨(R u113 Z2621 113),Z6026,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3589,Z6818,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3661,(R Z6849 u104 104),(R u1 Z18 1)⟩,⟨Z940,(R (R Z4720 u48 48) u126 126),Z7791,Z940⟩,⟨(R u36 Z1829 36),(R Z5365 u86 86),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6078,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨Z247,Z3879,(R Z7018 u104 104),Z247⟩,⟨Z1257,Z4892,Z1257,Z1257⟩,⟨Z2015,(R Z5558 u126 126),Z2015,Z2015⟩,⟨Z2966,Z6316,Z2966,Z2966⟩⟩,⟨⟨(R (R u74 Z510 74) u106 106),(R Z4254 u86 86),Z7334,(R (R u74 Z510 74) u106 106)⟩,⟨Z1409,(R Z5161 u48 48),Z1409,Z1409⟩,⟨Z2240,(R Z5748 u48 48),Z2240,Z2240⟩,⟨(R u127 Z3163 127),Z6546,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4492,Z7678,(R u15 Z728 15)⟩,⟨(R (R Z1552 u86 86) u126 126),(R Z5255 u84 84),(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R Z2502 u104 104),(R Z5863 u48 48),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3393,Z6680,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z35,Z3706,Z6905,Z35⟩,⟨Z986,(R (R Z4780 u48 48) u84 84),(R Z7829 u104 104),Z986⟩,⟨Z1893,(R (R Z5397 u86 86) u106 106),Z1893,Z1893⟩,⟨(R u113 Z2745 113),Z6190,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z297 u86 86),Z4008,Z7187,(R Z297 u86 86)⟩,⟨Z1293,(R (R Z5066 u84 84) u106 106),Z1293,Z1293⟩,⟨(R u36 Z2043 36),(R Z5601 u106 106),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R (R Z3017 u106 106) u126 126),Z6432,(R (R Z3017 u106 106) u126 126),(R (R Z3017 u106 106) u126 126)⟩⟩,⟨⟨(R u76 Z600 76),Z4314,Z7429,(R u76 Z600 76)⟩,⟨Z1452,(R Z5182 u126 126),Z1452,Z1452⟩,⟨Z2318,(R Z5807 u48 48),Z2318,Z2318⟩,⟨(R u63 Z3235 63),Z6580,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4542,(R Z7713 u104 104),(R u79 Z749 79)⟩,⟨(R u88 Z1643 88),(R (R Z5293 u84 84) u106 106),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2531 113),Z5939,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3491,Z6722,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z88,Z3763,Z6936,Z88⟩,⟨Z1075,(R (R Z4798 u86 86) u126 126),Z1075,Z1075⟩,⟨Z1924,(R Z5415 u86 86),Z1924,Z1924⟩,⟨(R u127 Z2840 127),Z6224,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z349,Z4140,(R Z7231 u104 104),Z349⟩,⟨(R u74 Z1326 74),(R Z5085 u86 86),(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨Z2121,(R Z5659 u48 48),Z2121,Z2121⟩,⟨Z3085,Z6476,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z646 79),Z4362,Z7567,(R u79 Z646 79)⟩,⟨Z1499,(R (R Z5205 u84 84) u86 86),Z1499,Z1499⟩,⟨Z2347,Z5829,Z2347,Z2347⟩,⟨(R u127 Z3256 127),Z6626,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4624 u106 106),Z7743,(R u79 (R u76 Z790 76) 79)⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z5310 u84 84),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u113 Z2569 113),Z5995,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3540,Z6767,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3854,Z6989,(R u76 Z178 76)⟩,⟨Z1181,Z4871,Z1181,Z1181⟩,⟨(R u118 Z1956 118),(R (R Z5493 u106 106) u126 126),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u118 (R u88 Z2900 88) 118),(R Z6268 u104 104),(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4194 u84 84),Z7262,(R u1 Z423 1)⟩,⟨Z1375,Z5127,Z1375,Z1375⟩,⟨Z2153,(R Z5724 u126 126),Z2153,Z2153⟩,⟨Z3112,Z6516,Z3112,Z3112⟩⟩,⟨⟨(R u74 Z702 74),(R Z4444 u106 106),Z7643,(R u74 Z702 74)⟩,⟨Z1516,(R Z5230 u84 84),Z1516,Z1516⟩,⟨Z2383,(R (R Z5846 u106 106) u126 126),Z2383,Z2383⟩,⟨(R u127 Z3298 127),Z6654,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z885,Z4676,Z7765,Z885⟩,⟨Z1810,(R Z5334 u86 86),Z1810,Z1810⟩,⟨(R u113 Z2632 113),Z6036,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3602,Z6823,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3670,Z6853,(R u65 Z22 65)⟩,⟨(R Z965 u84 84),(R Z4752 u86 86),(R Z7802 u104 104),(R Z965 u84 84)⟩,⟨(R u36 Z1833 36),(R Z5370 u86 86),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2700,Z6088,Z2700,Z2700⟩⟩,⟨⟨Z267,Z3883,Z7028,Z267⟩,⟨Z1265,(R Z4897 u126 126),Z1265,Z1265⟩,⟨(R Z2024 u104 104),(R (R Z5568 u48 48) u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2981,Z6339,Z2981,Z2981⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4266 u86 86),Z7342,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1421,(R Z5165 u106 106),Z1421,Z1421⟩,⟨Z2245,Z5790,Z2245,Z2245⟩,⟨(R Z3175 u126 126),Z6552,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4500 u48 48),Z7684,(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5264 u48 48) u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2510 49),(R Z5867 u126 126),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3399,Z6691,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3721,Z6912,(R u1 Z42 1)⟩,⟨Z1025,(R Z4784 u86 86),Z7836,Z1025⟩,⟨Z1899,(R (R Z5401 u86 86) u106 106),Z1899,Z1899⟩,⟨(R (R u118 (R Z2801 u86 86) 118) u126 126),Z6200,(R (R u118 (R Z2801 u86 86) 118) u126 126),(R (R u118 (R Z2801 u86 86) 118) u126 126)⟩⟩,⟨⟨(R u15 Z308 15),Z4028,(R Z7195 u104 104),(R u15 Z308 15)⟩,⟨Z1301,(R (R Z5072 u84 84) u126 126),Z1301,Z1301⟩,⟨Z2084,Z5626,Z2084,Z2084⟩,⟨(R u63 Z3037 63),Z6448,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 (R u74 Z605 74) 76),Z4328,(R Z7437 u104 104),(R u76 (R u74 Z605 74) 76)⟩,⟨Z1479,(R (R Z5189 u48 48) u126 126),Z1479,Z1479⟩,⟨Z2328,(R Z5817 u106 106),Z2328,Z2328⟩,⟨(R u63 Z3241 63),Z6590,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4550 u126 126),Z7724,(R u79 Z753 79)⟩,⟨Z1659,(R (R (R Z5297 u84 84) u106 106) u126 126),Z1659,Z1659⟩,⟨(R u113 Z2535 113),Z5964,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3498,Z6730,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3794,Z6943,(R u65 Z117 65)⟩,⟨Z1093,(R Z4822 u48 48),Z1093,Z1093⟩,⟨Z1929,(R Z5424 u106 106),Z1929,Z1929⟩,⟨(R u127 Z2849 127),Z6242,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z375,Z4158,Z7237,Z375⟩,⟨(R u74 Z1331 74),(R Z5095 u106 106),(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨(R Z2133 u106 106),(R Z5679 u126 126),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3092,Z6483,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z657 79),Z4374,Z7587,(R u79 Z657 79)⟩,⟨Z1503,(R Z5209 u84 84),Z1503,Z1503⟩,⟨Z2355,(R Z5833 u48 48),Z2355,Z2355⟩,⟨(R u127 Z3261 127),(R Z6632 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z794 79),(R Z4636 u48 48),(R Z7749 u104 104),(R u79 Z794 79)⟩,⟨(R Z1763 u106 106),(R Z5314 u86 86),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6006,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3559,Z6776,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3861,(R Z6994 u104 104),(R u1 Z201 1)⟩,⟨(R u88 Z1228 88),Z4877,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u118 Z1960 118),Z5509,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u49 Z2932 49),Z6279,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R Z4210 u84 84),(R Z7275 u104 104),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1390,(R Z5134 u48 48),Z1390,Z1390⟩,⟨Z2210,Z5730,Z2210,Z2210⟩,⟨Z3117,Z6530,Z3117,Z3117⟩⟩,⟨⟨Z706,(R Z4456 u48 48),Z7647,Z706⟩,⟨Z1520,(R (R Z5234 u84 84) u126 126),Z1520,Z1520⟩,⟨(R (R Z2399 u106 106) u126 126),(R Z5850 u106 106),(R (R Z2399 u106 106) u126 126),(R (R Z2399 u106 106) u126 126)⟩,⟨Z3317,Z6659,Z3317,Z3317⟩⟩,⟨⟨Z889,Z4688,Z7771,Z889⟩,⟨(R Z1815 u100 100),(R (R Z5339 u86 86) u126 126),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2636 113),Z6054,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3616,Z6829,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3683,(R Z6865 u104 104),(R u65 Z26 65)⟩,⟨Z972,(R Z4764 u48 48),Z7814,Z972⟩,⟨(R u36 Z1837 36),(R (R Z5383 u86 86) u106 106),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6098,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨Z275,(R Z3946 u106 106),Z7173,Z275⟩,⟨Z1283,Z4901,Z1283,Z1283⟩,⟨Z2029,Z5575,Z2029,Z2029⟩,⟨Z2990,Z6408,Z2990,Z2990⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4286 u86 86) u106 106),Z7357,(R u79 Z551 79)⟩,⟨Z1427,(R Z5172 u106 106),Z1427,Z1427⟩,⟨Z2274,(R (R Z5798 u48 48) u106 106),Z2274,Z2274⟩,⟨(R Z3199 u54 54),Z6559,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u15 Z741 15),Z4522,Z7692,(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5278 u84 84) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2518 49),Z5879,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3456,Z6706,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3735,Z6920,(R u65 Z64 65)⟩,⟨Z1044,(R Z4788 u86 86),Z7843,Z1044⟩,⟨Z1906,(R Z5406 u86 86),Z1906,Z1906⟩,⟨(R (R u118 (R Z2805 u86 86) 118) u126 126),(R Z6208 u104 104),(R (R u118 (R Z2805 u86 86) 118) u126 126),(R (R u118 (R Z2805 u86 86) 118) u126 126)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4046 u126 126),Z7215,(R u79 Z331 79)⟩,⟨Z1316,(R Z5076 u86 86),Z1316,Z1316⟩,⟨Z2090,(R (R Z5637 u106 106) u126 126),Z2090,Z2090⟩,⟨(R u127 Z3051 127),Z6456,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 Z609 76),Z4340,Z7444,(R u76 Z609 76)⟩,⟨Z1483,(R (R Z5196 u84 84) u86 86),Z1483,Z1483⟩,⟨Z2338,(R Z5821 u106 106),Z2338,Z2338⟩,⟨(R u127 Z3248 127),(R Z6603 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4596 u106 106),(R Z7734 u104 104),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5301 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2540 113),Z5984,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3515,Z6753,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3827,Z6974,(R u65 Z128 65)⟩,⟨(R Z1153 u24 24),(R Z4831 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1937,(R Z5457 u106 106),Z1937,Z1937⟩,⟨(R Z2880 u54 54),Z6250,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R Z379 u24 24),Z4172,Z7245,(R Z379 u24 24)⟩,⟨Z1343,Z5112,Z1343,Z1343⟩,⟨Z2138,(R Z5691 u106 106),Z2138,Z2138⟩,⟨Z3097,Z6494,Z3097,Z3097⟩⟩,⟨⟨Z669,(R Z4406 u48 48),Z7604,Z669⟩,⟨Z1508,(R (R Z5218 u48 48) u84 84),Z1508,Z1508⟩,⟨Z2365,(R Z5837 u126 126),Z2365,Z2365⟩,⟨(R u63 Z3266 63),(R Z6639 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4652 u106 106),Z7754,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1772 36),(R (R Z5320 u86 86) u106 106),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2577 113),Z6016,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3575,(R Z6786 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3866,Z7000,(R u65 Z226 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z4883 u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u118 Z1970 118),Z5530,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u113 Z2947 113),Z6284,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4232 u84 84),Z7286,(R u65 Z449 65)⟩,⟨Z1395,(R Z5141 u106 106),Z1395,Z1395⟩,⟨Z2223,(R Z5735 u106 106),Z2223,Z2223⟩,⟨Z3121,Z6536,Z3121,Z3121⟩⟩,⟨⟨Z711,Z4470,Z7654,Z711⟩,⟨Z1529,(R (R Z5243 u48 48) u84 84),Z1529,Z1529⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5854,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3325,Z6664,Z3325,Z3325⟩⟩,⟨⟨(R Z914 u84 84),Z4700,(R Z7778 u104 104),(R Z914 u84 84)⟩,⟨(R u36 Z1821 36),(R (R Z5348 u48 48) u86 86),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2665,Z6060,Z2665,Z2665⟩,⟨Z3620,Z6836,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,Z6844,(R u1 Z5 1)⟩,⟨Z926,(R Z4714 u48 48),Z7787,Z926⟩,⟨(R u36 Z1826 36),(R Z5360 u86 86),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2684,Z6072,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z238 65),Z3876,Z7011,(R u65 Z238 65)⟩,⟨Z1247,(R (R Z4888 u106 106) u126 126),Z1247,Z1247⟩,⟨Z1993,(R Z5541 u126 126),Z1993,Z1993⟩,⟨(R u113 Z2958 113),Z6310,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u76 (R u74 Z496 74) 76),(R Z4244 u84 84),Z7304,(R u76 (R u74 Z496 74) 76)⟩,⟨Z1403,Z5157,Z1403,Z1403⟩,⟨Z2236,(R Z5742 u126 126),Z2236,Z2236⟩,⟨(R u63 Z3128 63),(R Z6542 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z721,Z4484,(R Z7668 u104 104),Z721⟩,⟨(R Z1549 u126 126),(R Z5249 u84 84),(R Z1549 u126 126),(R Z1549 u126 126)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5859 u48 48) u126 126),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3375,Z6676,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3699,Z6882,(R u65 Z31 65)⟩,⟨Z980,(R Z4772 u84 84),(R Z7824 u104 104),Z980⟩,⟨Z1873,(R (R Z5390 u86 86) u106 106),Z1873,Z1873⟩,⟨(R u113 Z2739 113),Z6184,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3998,(R Z7181 u104 104),(R Z294 u86 86)⟩,⟨Z1289,(R Z5061 u84 84),Z1289,Z1289⟩,⟨(R u36 Z2037 36),(R (R Z5583 u48 48) u126 126),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R (R Z3014 u106 106) u126 126),(R Z6423 u104 104),(R (R Z3014 u106 106) u126 126),(R (R Z3014 u106 106) u126 126)⟩⟩,⟨⟨(R u76 (R u74 Z594 74) 76),(R Z4306 u86 86),Z7389,(R u76 (R u74 Z594 74) 76)⟩,⟨(R u76 Z1439 76),Z5178,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2295,(R Z5803 u48 48),Z2295,Z2295⟩,⟨(R u63 Z3232 63),Z6572,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4536,Z7702,(R u79 Z746 79)⟩,⟨Z1629,(R (R Z5285 u84 84) u106 106),Z1629,Z1629⟩,⟨(R u113 Z2528 113),Z5915,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3465,Z6716,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3745,Z6933,(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z1071 u86 86),(R (R Z4795 u48 48) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1920,(R (R Z5412 u48 48) u86 86),Z1920,Z1920⟩,⟨(R u63 Z2826 63),Z6218,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4134,Z7227,(R u79 Z343 79)⟩,⟨Z1323,(R Z5082 u86 86),Z1323,Z1323⟩,⟨Z2105,(R Z5648 u48 48),Z2105,Z2105⟩,⟨(R u127 Z3063 127),Z6470,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4354 u48 48),(R Z7470 u104 104),(R u15 Z622 15)⟩,⟨Z1495,(R (R Z5202 u84 84) u86 86),Z1495,Z1495⟩,⟨Z2343,Z5826,Z2343,Z2343⟩,⟨(R u127 Z3253 127),Z6616,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4610,Z7740,(R u79 Z787 79)⟩,⟨Z1712,(R (R Z5307 u48 48) u84 84),Z1712,Z1712⟩,⟨(R u49 Z2550 49),Z5991,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3536,Z6761,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3832,(R Z6985 u104 104),(R u36 Z160 36)⟩,⟨(R u88 Z1161 88),(R Z4858 u126 126),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z1949 u54 54),(R (R Z5490 u48 48) u106 106),(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R (R Z2885 u24 24) u54 54),Z6262,(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4186 u126 126),Z7254,(R u88 Z396 88)⟩,⟨Z1366,(R Z5120 u106 106),Z1366,Z1366⟩,⟨Z2147,(R Z5698 u48 48),Z2147,Z2147⟩,⟨Z3108,(R Z6508 u104 104),Z3108,Z3108⟩⟩,⟨⟨Z695,Z4426,Z7638,Z695⟩,⟨Z1513,(R Z5224 u84 84),Z1513,Z1513⟩,⟨(R Z2370 u48 48),(R (R Z5843 u48 48) u106 106),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u127 Z3295 127),(R Z6649 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z875,(R Z4664 u106 106),Z7760,Z875⟩,⟨Z1791,(R Z5329 u86 86),Z1791,Z1791⟩,⟨(R u113 Z2622 113),Z6027,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3591,Z6819,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3665,Z6850,(R u65 Z19 65)⟩,⟨Z961,(R Z4728 u126 126),Z7795,Z961⟩,⟨(R u36 Z1830 36),(R (R Z5366 u86 86) u106 106),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6080,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨Z261,Z3880,(R Z7019 u104 104),Z261⟩,⟨Z1259,(R Z4893 u126 126),Z1259,Z1259⟩,⟨Z2016,Z5563,Z2016,Z2016⟩,⟨Z2976,(R Z6323 u104 104),Z2976,Z2976⟩⟩,⟨⟨Z512,(R Z4258 u86 86),(R Z7336 u104 104),Z512⟩,⟨Z1412,Z5162,Z1412,Z1412⟩,⟨Z2241,(R (R Z5749 u48 48) u126 126),Z2241,Z2241⟩,⟨(R u127 Z3164 127),Z6547,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4494,Z7679,(R u15 Z730 15)⟩,⟨Z1553,(R Z5256 u84 84),Z1553,Z1553⟩,⟨Z2503,(R Z5864 u48 48),Z2503,Z2503⟩,⟨Z3394,Z6686,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3710,Z6906,(R u1 Z38 1)⟩,⟨Z990,(R Z4781 u84 84),(R Z7831 u104 104),Z990⟩,⟨Z1894,(R (R Z5398 u86 86) u106 106),Z1894,Z1894⟩,⟨(R u118 Z2782 118),Z6192,(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨(R Z298 u86 86),Z4014,Z7190,(R Z298 u86 86)⟩,⟨Z1295,(R (R Z5069 u48 48) u84 84),Z1295,Z1295⟩,⟨Z2046,(R Z5604 u48 48),Z2046,Z2046⟩,⟨Z3018,Z6436,Z3018,Z3018⟩⟩,⟨⟨(R u76 (R u74 Z602 74) 76),Z4318,Z7431,(R u76 (R u74 Z602 74) 76)⟩,⟨Z1470,(R Z5183 u48 48),Z1470,Z1470⟩,⟨Z2319,(R Z5811 u48 48),Z2319,Z2319⟩,⟨(R u63 Z3237 63),Z6583,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4544,(R Z7714 u104 104),(R u79 Z750 79)⟩,⟨(R u88 Z1646 88),(R (R (R Z5294 u48 48) u84 84) u106 106),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2532 113),Z5943,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3493,(R Z6724 u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3765,(R Z6939 u104 104),(R u1 Z91 1)⟩,⟨Z1081,(R Z4806 u106 106),Z1081,Z1081⟩,⟨Z1925,(R (R Z5416 u86 86) u126 126),Z1925,Z1925⟩,⟨(R u127 Z2841 127),Z6230,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z353,Z4142,Z7233,Z353⟩,⟨Z1327,(R Z5086 u86 86),Z1327,Z1327⟩,⟨Z2125,Z5661,Z2125,Z2125⟩,⟨Z3086,Z6479,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z647 79),(R Z4366 u126 126),(R Z7571 u104 104),(R u79 Z647 79)⟩,⟨Z1500,(R (R Z5206 u84 84) u86 86),Z1500,Z1500⟩,⟨Z2348,Z5830,Z2348,Z2348⟩,⟨(R u127 Z3257 127),Z6628,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4628,Z7744,(R u79 (R u76 Z791 76) 79)⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R Z5311 u84 84) u126 126),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u113 Z2570 113),Z5996,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3543,Z6768,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3858,Z6991,(R (R Z190 u84 84) u100 100)⟩,⟨(R u88 Z1216 88),(R Z4872 u48 48),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z1957,(R Z5495 u48 48),Z1957,Z1957⟩,⟨Z2912,Z6272,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z426 1),(R Z4198 u84 84),Z7264,(R u1 Z426 1)⟩,⟨Z1382,Z5129,Z1382,Z1382⟩,⟨(R Z2158 u10 10),(R Z5725 u106 106),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3113,Z6519,Z3113,Z3113⟩⟩,⟨⟨(R u74 Z703 74),Z4448,Z7644,(R u74 Z703 74)⟩,⟨Z1517,(R (R Z5231 u48 48) u84 84),Z1517,Z1517⟩,⟨Z2389,(R (R Z5847 u48 48) u106 106),Z2389,Z2389⟩,⟨(R u127 Z3299 127),Z6655,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z886,(R Z4678 u48 48),Z7767,Z886⟩,⟨(R Z1812 u100 100),(R (R Z5336 u48 48) u86 86),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2633 113),Z6038,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3613,Z6824,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3672,Z6855,(R u65 Z23 65)⟩,⟨(R Z966 u84 84),Z4757,Z7804,(R Z966 u84 84)⟩,⟨(R u36 Z1834 36),(R Z5371 u86 86),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u49 Z2713 49),Z6090,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z268,Z3885,Z7030,Z268⟩,⟨Z1268,(R Z4898 u48 48),Z1268,Z1268⟩,⟨(R Z2025 u104 104),(R Z5569 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2984,Z6402,Z2984,Z2984⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4270 u86 86),Z7350,(R u79 (R u76 Z544 76) 79)⟩,⟨(R u76 Z1423 76),Z5166,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u36 Z2250 36),(R Z5792 u48 48),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3190,Z6555,Z3190,Z3190⟩⟩,⟨⟨(R u15 Z735 15),(R Z4510 u126 126),Z7686,(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5265 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2511 49),(R Z5869 u48 48),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3451,Z6692,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3722,Z6913,(R u1 Z45 1)⟩,⟨Z1031,(R Z4785 u86 86),Z7837,Z1031⟩,⟨Z1900,(R (R (R Z5402 u86 86) u106 106) u126 126),Z1900,Z1900⟩,⟨(R u118 (R Z2802 u86 86) 118),Z6202,(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩⟩,⟨⟨(R u15 Z309 15),Z4032,Z7197,(R u15 Z309 15)⟩,⟨Z1303,(R Z5073 u86 86),Z1303,Z1303⟩,⟨Z2086,(R (R Z5634 u48 48) u106 106),Z2086,Z2086⟩,⟨(R u127 Z3045 127),Z6450,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u76 (R u74 Z606 74) 76),Z4334,Z7439,(R u76 (R u74 Z606 74) 76)⟩,⟨Z1480,(R (R Z5193 u84 84) u86 86),Z1480,Z1480⟩,⟨Z2329,(R Z5818 u106 106),Z2329,Z2329⟩,⟨(R u63 Z3242 63),Z6591,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4552 u126 126),Z7726,(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5298 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2536 113),Z5966,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3509,Z6748,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3800,Z6959,(R u65 Z118 65)⟩,⟨(R (R Z1100 u24 24) u54 54),Z4823,(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z1931,Z5429,Z1931,Z1931⟩,⟨(R u127 Z2852 127),Z6244,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4164 u106 106),(R Z7241 u104 104),(R Z376 u24 24)⟩,⟨(R u74 Z1333 74),Z5104,(R u74 Z1333 74),(R u74 Z1333 74)⟩,⟨(R Z2134 u106 106),(R Z5688 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3094,Z6484,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z658 79),Z4388,(R Z7590 u104 104),(R u79 Z658 79)⟩,⟨Z1504,(R Z5210 u84 84),Z1504,Z1504⟩,⟨Z2356,(R (R Z5834 u48 48) u126 126),Z2356,Z2356⟩,⟨(R u127 Z3263 127),(R Z6634 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4642,(R Z7750 u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1765,(R Z5315 u86 86),Z1765,Z1765⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6007,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3561,Z6782,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3862,Z6996,(R u1 Z213 1)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z4878,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u118 Z1967 118),Z5510,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u113 Z2940 113),Z6280,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4212 u84 84),(R Z7277 u104 104),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1392,Z5136,Z1392,Z1392⟩,⟨Z2212,(R Z5731 u126 126),Z2212,Z2212⟩,⟨Z3118,Z6532,Z3118,Z3118⟩⟩,⟨⟨Z707,Z4462,Z7649,Z707⟩,⟨Z1521,(R Z5235 u84 84),Z1521,Z1521⟩,⟨(R (R Z2400 u106 106) u126 126),(R (R Z5851 u106 106) u126 126),(R (R Z2400 u106 106) u126 126),(R (R Z2400 u106 106) u126 126)⟩,⟨Z3318,Z6660,Z3318,Z3318⟩⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R Z4692 u126 126),Z7775,(R (R Z911 u84 84) u86 86)⟩,⟨Z1817,(R Z5340 u86 86),Z1817,Z1817⟩,⟨Z2645,Z6056,Z2645,Z2645⟩,⟨Z3617,Z6830,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3684,(R Z6866 u104 104),(R u65 Z27 65)⟩,⟨Z973,(R Z4767 u126 126),(R Z7818 u104 104),Z973⟩,⟨(R u36 Z1838 36),(R Z5384 u86 86),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6100,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨Z277,Z3978,Z7176,Z277⟩,⟨Z1285,(R (R Z5057 u84 84) u86 86),Z1285,Z1285⟩,⟨(R u36 Z2031 36),(R Z5577 u48 48),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z2995,Z6410,Z2995,Z2995⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4288 u86 86) u106 106),Z7359,(R u79 Z555 79)⟩,⟨(R u76 Z1430 76),(R (R Z5174 u48 48) u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u76 Z2275 76),(R Z5799 u106 106),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3200,Z6560,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z742 79),Z4524,Z7694,(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5281 u48 48) u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2524 49),Z5895,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3458,Z6707,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3737,Z6921,(R u65 Z65 65)⟩,⟨Z1048,(R Z4790 u86 86),Z7845,Z1048⟩,⟨Z1911,(R (R Z5407 u86 86) u126 126),Z1911,Z1911⟩,⟨Z2806,Z6210,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z334 79),(R Z4048 u126 126),Z7216,(R u79 Z334 79)⟩,⟨(R u74 Z1317 74),(R Z5077 u86 86),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2093,Z5638,Z2093,Z2093⟩,⟨(R u127 Z3056 127),Z6460,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 Z611 76),(R Z4342 u106 106),(R Z7446 u104 104),(R u76 Z611 76)⟩,⟨Z1490,(R (R Z5197 u84 84) u86 86),Z1490,Z1490⟩,⟨Z2339,(R (R Z5822 u106 106) u126 126),Z2339,Z2339⟩,⟨(R u127 Z3249 127),(R Z6604 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4600,Z7735,(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5302 u84 84) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2543 49),Z5986,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3517,Z6754,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3828,(R Z6975 u104 104),(R u65 Z129 65)⟩,⟨(R Z1154 u24 24),Z4840,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1939,(R Z5474 u106 106),Z1939,Z1939⟩,⟨(R (R Z2881 u24 24) u54 54),Z6252,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4174 u48 48),Z7247,(R u88 Z382 88)⟩,⟨Z1350,Z5113,Z1350,Z1350⟩,⟨Z2139,(R (R Z5692 u106 106) u126 126),Z2139,Z2139⟩,⟨Z3099,Z6496,Z3099,Z3099⟩⟩,⟨⟨Z671,(R Z4408 u48 48),(R Z7617 u104 104),Z671⟩,⟨Z1509,(R Z5220 u84 84),Z1509,Z1509⟩,⟨Z2366,(R Z5838 u106 106),Z2366,Z2366⟩,⟨(R u63 Z3268 63),(R Z6640 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4654 u106 106),Z7755,(R u113 (R u65 Z847 65) 113)⟩,⟨(R u36 Z1773 36),(R (R Z5323 u48 48) u86 86),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2594,Z6018,Z2594,Z2594⟩,⟨Z3578,Z6788,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3868,(R Z7002 u104 104),(R u65 Z227 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4884 u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z1972 u104 104),(R Z5531 u126 126),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2952 113),Z6290,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4234 u84 84),Z7289,(R u65 Z450 65)⟩,⟨Z1396,Z5142,Z1396,Z1396⟩,⟨Z2224,(R Z5736 u106 106),Z2224,Z2224⟩,⟨Z3122,Z6538,Z3122,Z3122⟩⟩,⟨⟨(R u74 Z714 74),Z4472,Z7655,(R u74 Z714 74)⟩,⟨Z1532,(R Z5244 u84 84),Z1532,Z1532⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5855,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3326,Z6670,Z3326,Z3326⟩⟩,⟨⟨(R Z915 u86 86),Z4704,(R Z7779 u104 104),(R Z915 u86 86)⟩,⟨(R u36 Z1822 36),(R Z5349 u86 86),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u36 Z2666 36),Z6062,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3632,Z6838,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3642,Z6845,(R u1 Z9 1)⟩,⟨Z934,(R Z4716 u48 48),Z7788,Z934⟩,⟨(R u36 Z1827 36),(R Z5361 u86 86),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R Z2694 u100 100),(R Z6075 u104 104),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u65 Z239 65),Z3877,Z7012,(R u65 Z239 65)⟩,⟨Z1248,Z4889,Z1248,Z1248⟩,⟨Z2001,(R Z5552 u106 106),Z2001,Z2001⟩,⟨Z2961,Z6311,Z2961,Z2961⟩⟩,⟨⟨(R u76 (R u74 Z497 74) 76),(R Z4246 u84 84),Z7332,(R u76 (R u74 Z497 74) 76)⟩,⟨Z1405,(R Z5158 u106 106),Z1405,Z1405⟩,⟨Z2237,(R Z5743 u48 48),Z2237,Z2237⟩,⟨(R u63 Z3140 63),(R Z6543 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4486 u106 106),(R Z7670 u104 104),(R u15 Z726 15)⟩,⟨(R (R Z1550 u86 86) u126 126),(R (R Z5251 u84 84) u106 106),(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨Z2496,Z5860,Z2496,Z2496⟩,⟨Z3378,Z6678,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3701,Z6901,(R u65 Z32 65)⟩,⟨Z984,(R Z4775 u84 84),(R Z7826 u104 104),Z984⟩,⟨Z1879,(R (R Z5393 u48 48) u86 86),Z1879,Z1879⟩,⟨(R u113 Z2743 113),Z6186,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z295,Z4002,Z7183,Z295⟩,⟨Z1290,(R Z5062 u84 84),Z1290,Z1290⟩,⟨Z2040,Z5584,Z2040,Z2040⟩,⟨(R Z3015 u106 106),Z6428,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u76 (R u74 Z595 74) 76),(R (R Z4310 u86 86) u126 126),Z7396,(R u76 (R u74 Z595 74) 76)⟩,⟨(R Z1442 u84 84),(R Z5179 u48 48),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2300,Z5805,Z2300,Z2300⟩,⟨(R u63 Z3233 63),(R Z6575 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4538 u48 48),Z7704,(R u79 Z747 79)⟩,⟨(R Z1630 u24 24),(R (R Z5288 u48 48) u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2529 113),Z5931,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3488,Z6720,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3746,Z6934,(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1072 u86 86),(R Z4796 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1922,(R (R Z5413 u48 48) u86 86),Z1922,Z1922⟩,⟨(R u127 Z2834 127),Z6220,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4136,Z7228,(R u79 Z344 79)⟩,⟨(R u74 Z1324 74),(R Z5083 u86 86),(R u74 Z1324 74),(R u74 Z1324 74)⟩,⟨Z2108,Z5654,Z2108,Z2108⟩,⟨Z3068,Z6472,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z634 15),(R Z4356 u48 48),(R Z7471 u104 104),(R u15 Z634 15)⟩,⟨Z1496,(R (R Z5203 u84 84) u86 86),Z1496,Z1496⟩,⟨Z2344,(R Z5827 u126 126),Z2344,Z2344⟩,⟨(R u127 Z3254 127),Z6619,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4616,(R Z7741 u104 104),(R u79 Z788 79)⟩,⟨(R u36 Z1723 36),(R (R Z5308 u48 48) u84 84),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u49 Z2551 49),Z5992,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3538,Z6763,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3847,Z6987,(R Z162 u12 12)⟩,⟨(R u88 Z1162 88),(R Z4869 u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z1950 u54 54),(R Z5491 u106 106),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 (R u88 Z2889 88) 118),(R Z6266 u104 104),(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4188 u126 126),(R Z7258 u104 104),(R Z401 u104 104)⟩,⟨Z1369,Z5121,Z1369,Z1369⟩,⟨Z2148,(R (R Z5704 u48 48) u126 126),Z2148,Z2148⟩,⟨Z3109,Z6512,Z3109,Z3109⟩⟩,⟨⟨(R Z696 u10 10),Z4428,Z7640,(R Z696 u10 10)⟩,⟨Z1514,(R Z5226 u84 84),Z1514,Z1514⟩,⟨Z2376,(R Z5844 u106 106),Z2376,Z2376⟩,⟨(R u127 Z3296 127),(R Z6650 u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z876,(R Z4668 u106 106),Z7762,Z876⟩,⟨Z1808,(R Z5332 u86 86),Z1808,Z1808⟩,⟨(R u113 Z2623 113),Z6028,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3594,Z6820,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3666,Z6851,(R u65 Z20 65)⟩,⟨Z962,(R Z4732 u126 126),(R Z7799 u104 104),Z962⟩,⟨(R u36 Z1831 36),(R Z5367 u86 86),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6082,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨Z262,Z3881,(R Z7021 u104 104),Z262⟩,⟨Z1260,(R Z4894 u48 48),Z1260,Z1260⟩,⟨Z2019,Z5564,Z2019,Z2019⟩,⟨Z2977,Z6330,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z531 15),(R Z4259 u86 86),Z7338,(R u15 Z531 15)⟩,⟨Z1416,Z5163,Z1416,Z1416⟩,⟨Z2242,Z5750,Z2242,Z2242⟩,⟨(R u127 Z3165 127),Z6548,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4496,Z7681,(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5257 u84 84) u126 126),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2504 u104 104),(R (R Z5865 u48 48) u126 126),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3395,Z6687,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3718,Z6907,(R u1 Z39 1)⟩,⟨(R Z996 u24 24),(R Z4782 u84 84),Z7833,(R Z996 u24 24)⟩,⟨Z1896,(R (R (R Z5399 u48 48) u86 86) u106 106),Z1896,Z1896⟩,⟨(R u118 Z2791 118),Z6194,(R u118 Z2791 118),(R u118 Z2791 118)⟩⟩,⟨⟨(R Z299 u86 86),(R Z4022 u106 106),Z7191,(R Z299 u86 86)⟩,⟨Z1297,(R Z5070 u84 84),Z1297,Z1297⟩,⟨(R u36 Z2049 36),Z5606,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u63 Z3024 63),Z6439,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 (R u74 Z603 74) 76),Z4322,Z7433,(R u76 (R u74 Z603 74) 76)⟩,⟨Z1471,(R Z5187 u48 48),Z1471,Z1471⟩,⟨Z2326,(R (R Z5813 u48 48) u126 126),Z2326,Z2326⟩,⟨(R u63 Z3238 63),Z6584,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4546,(R Z7715 u104 104),(R u79 Z751 79)⟩,⟨(R u88 Z1647 88),(R (R Z5295 u84 84) u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2533 113),Z5956,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3495,Z6726,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3773,Z6941,(R u65 Z115 65)⟩,⟨Z1082,Z4818,Z1082,Z1082⟩,⟨Z1926,(R (R Z5417 u86 86) u126 126),Z1926,Z1926⟩,⟨(R u127 Z2846 127),Z6232,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z366,Z4146,Z7234,Z366⟩,⟨(R u74 Z1328 74),(R (R Z5087 u86 86) u126 126),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R Z2130 u106 106),(R Z5662 u126 126),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3087,Z6480,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z648 79),(R Z4368 u126 126),Z7574,(R u79 Z648 79)⟩,⟨Z1501,(R (R (R Z5207 u84 84) u86 86) u126 126),Z1501,Z1501⟩,⟨Z2353,(R Z5831 u126 126),Z2353,Z2353⟩,⟨(R u127 Z3258 127),(R Z6630 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4632,Z7747,(R u79 Z792 79)⟩,⟨(R Z1761 u100 100),(R (R Z5312 u84 84) u126 126),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2571 113),(R Z6003 u104 104),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3553,(R Z6772 u104 104),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z194,Z3859,Z6992,Z194⟩,⟨(R u88 Z1217 88),(R Z4875 u126 126),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u118 Z1958 118),(R Z5499 u48 48),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u49 Z2920 49),Z6274,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4202 u84 84),(R Z7273 u104 104),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1388,(R Z5131 u106 106),Z1388,Z1388⟩,⟨(R Z2162 u10 10),Z5726,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3114,Z6522,Z3114,Z3114⟩⟩,⟨⟨(R u74 Z704 74),Z4450,(R Z7645 u104 104),(R u74 Z704 74)⟩,⟨Z1518,(R Z5232 u84 84),Z1518,Z1518⟩,⟨(R (R Z2395 u106 106) u126 126),(R (R Z5848 u48 48) u106 106),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨(R u127 Z3300 127),Z6656,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z887,(R Z4680 u48 48),(R Z7769 u104 104),Z887⟩,⟨(R Z1813 u100 100),(R Z5337 u86 86),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2634 113),Z6040,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3614,Z6826,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3677,(R Z6863 u104 104),(R u65 Z24 65)⟩,⟨(R Z967 u84 84),Z4759,Z7807,(R Z967 u84 84)⟩,⟨(R u36 Z1835 36),(R (R Z5372 u86 86) u126 126),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u49 Z2718 49),Z6091,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z270,Z3886,Z7033,Z270⟩,⟨Z1273,(R Z4899 u48 48),Z1273,Z1273⟩,⟨(R Z2027 u104 104),(R Z5570 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2987,Z6404,Z2987,Z2987⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4272 u86 86),Z7353,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1424,(R Z5168 u48 48),Z1424,Z1424⟩,⟨(R u36 Z2256 36),(R Z5796 u106 106),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3196,Z6556,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z737 15),(R Z4512 u126 126),Z7688,(R u15 Z737 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5266 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2514 49),(R (R Z5870 u48 48) u126 126),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3452,Z6698,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3726,Z6914,(R u65 Z62 65)⟩,⟨Z1032,(R Z4786 u86 86),Z7839,Z1032⟩,⟨Z1901,(R (R Z5404 u48 48) u86 86),Z1901,Z1901⟩,⟨(R (R u118 (R Z2803 u86 86) 118) u126 126),Z6204,(R (R u118 (R Z2803 u86 86) 118) u126 126),(R (R u118 (R Z2803 u86 86) 118) u126 126)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4034 u48 48),Z7198,(R u15 Z320 15)⟩,⟨Z1306,(R Z5074 u86 86),Z1306,Z1306⟩,⟨Z2087,(R Z5635 u106 106),Z2087,Z2087⟩,⟨(R u127 Z3049 127),Z6452,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 (R u74 Z607 74) 76),Z4336,Z7440,(R u76 (R u74 Z607 74) 76)⟩,⟨Z1481,(R (R Z5194 u84 84) u86 86),Z1481,Z1481⟩,⟨Z2330,(R (R Z5819 u48 48) u106 106),Z2330,Z2330⟩,⟨(R u63 Z3244 63),Z6592,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4593 u106 106),Z7729,(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5299 u48 48) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2537 113),Z5968,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3512,Z6749,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,Z6967,(R u65 Z126 65)⟩,⟨Z1129,Z4824,Z1129,Z1129⟩,⟨Z1933,(R Z5439 u48 48),Z1933,Z1933⟩,⟨Z2855,Z6246,Z2855,Z2855⟩⟩,⟨⟨(R Z377 u24 24),Z4168,Z7243,(R Z377 u24 24)⟩,⟨(R u74 Z1334 74),Z5106,(R u74 Z1334 74),(R u74 Z1334 74)⟩,⟨Z2135,(R (R Z5689 u48 48) u106 106),Z2135,Z2135⟩,⟨Z3095,Z6490,Z3095,Z3095⟩⟩,⟨⟨(R u79 Z659 79),(R Z4396 u106 106),Z7592,(R u79 Z659 79)⟩,⟨Z1505,(R Z5211 u84 84),Z1505,Z1505⟩,⟨Z2357,Z5835,Z2357,Z2357⟩,⟨Z3264,(R Z6635 u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4644,(R Z7751 u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1770 36),(R Z5316 u86 86),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2575 113),Z6011,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3566,Z6783,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3863,Z6997,(R u65 Z221 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z4879 u48 48),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z1968,Z5519,Z1968,Z1968⟩,⟨(R u113 Z2943 113),Z6282,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4224 u84 84),Z7283,(R u65 Z446 65)⟩,⟨Z1393,(R Z5137 u126 126),Z1393,Z1393⟩,⟨Z2214,(R Z5733 u106 106),Z2214,Z2214⟩,⟨Z3119,Z6534,Z3119,Z3119⟩⟩,⟨⟨(R u74 Z708 74),(R Z4466 u126 126),Z7651,(R u74 Z708 74)⟩,⟨Z1525,(R Z5236 u84 84),Z1525,Z1525⟩,⟨Z2401,(R (R Z5852 u106 106) u126 126),Z2401,Z2401⟩,⟨Z3320,Z6662,Z3320,Z3320⟩⟩,⟨⟨(R (R Z912 u84 84) u86 86),(R Z4694 u48 48),(R Z7776 u104 104),(R (R Z912 u84 84) u86 86)⟩,⟨(R u36 Z1819 36),(R Z5341 u86 86),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2647,Z6058,Z2647,Z2647⟩,⟨Z3618,(R Z6832 u104 104),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3686,(R Z6868 u104 104),(R u65 Z28 65)⟩,⟨Z974,(R (R Z4768 u84 84) u86 86),(R Z7820 u104 104),Z974⟩,⟨(R u36 Z1843 36),(R Z5385 u86 86),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6170,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨Z284,(R Z3982 u84 84),Z7177,Z284⟩,⟨Z1286,(R Z5058 u84 84),Z1286,Z1286⟩,⟨Z2033,Z5579,Z2033,Z2033⟩,⟨Z3006,Z6411,Z3006,Z3006⟩⟩,⟨⟨(R u79 Z556 79),(R Z4294 u86 86),Z7367,(R u79 Z556 79)⟩,⟨(R u76 Z1432 76),(R Z5175 u106 106),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u76 Z2278 76),(R Z5800 u106 106),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R Z3201 u54 54),Z6566,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4528 u106 106),Z7696,(R u79 Z743 79)⟩,⟨Z1606,(R Z5282 u84 84),Z1606,Z1606⟩,⟨(R u113 Z2525 113),Z5903,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3460,Z6708,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3738,(R Z6925 u104 104),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1063,(R Z4791 u86 86),Z7850,Z1063⟩,⟨Z1912,(R (R Z5408 u48 48) u86 86),Z1912,Z1912⟩,⟨(R u63 Z2814 63),Z6212,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4122 u84 84),(R Z7220 u104 104),(R u79 Z335 79)⟩,⟨(R u74 Z1320 74),(R Z5079 u86 86),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨Z2095,(R Z5639 u48 48),Z2095,Z2095⟩,⟨(R u127 Z3057 127),Z6464,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z616 76),(R Z4344 u106 106),Z7450,(R u76 Z616 76)⟩,⟨Z1491,(R (R Z5199 u84 84) u86 86),Z1491,Z1491⟩,⟨Z2340,Z5823,Z2340,Z2340⟩,⟨(R u127 Z3250 127),Z6608,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4604,Z7736,(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5303 u48 48) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2544 49),Z5987,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3521,Z6755,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3829,Z6977,(R u65 Z130 65)⟩,⟨(R u88 Z1156 88),(R Z4842 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1942,(R Z5481 u106 106),Z1942,Z1942⟩,⟨(R (R Z2882 u24 24) u54 54),Z6254,(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4176 u48 48),Z7248,(R u88 Z385 88)⟩,⟨Z1355,(R Z5114 u126 126),Z1355,Z1355⟩,⟨Z2141,Z5693,Z2141,Z2141⟩,⟨Z3100,Z6500,Z3100,Z3100⟩⟩,⟨⟨Z691,(R Z4418 u126 126),Z7631,Z691⟩,⟨Z1510,(R (R Z5221 u84 84) u126 126),Z1510,Z1510⟩,⟨Z2367,(R (R Z5839 u48 48) u106 106),Z2367,Z2367⟩,⟨(R u63 Z3269 63),(R Z6642 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4656 u106 106),Z7756,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1774 36),(R Z5325 u86 86),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u49 Z2597 49),Z6019,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3585,Z6790,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3873,Z7006,(R u65 Z232 65)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z4885 u48 48) u106 106),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z1978,Z5533,Z1978,Z1978⟩,⟨(R u113 Z2953 113),Z6292,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4238 u48 48) u84 84),Z7291,(R u65 Z452 65)⟩,⟨Z1398,(R Z5144 u48 48),Z1398,Z1398⟩,⟨Z2229,(R (R Z5737 u106 106) u126 126),Z2229,Z2229⟩,⟨Z3123,Z6539,Z3123,Z3123⟩⟩,⟨⟨(R u74 Z715 74),Z4478,Z7657,(R u74 Z715 74)⟩,⟨Z1538,(R Z5245 u84 84),Z1538,Z1538⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5856 u126 126),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3327,Z6672,Z3327,Z3327⟩⟩,⟨⟨Z917,(R Z4708 u126 126),(R Z7781 u104 104),Z917⟩,⟨(R u36 Z1823 36),(R Z5350 u86 86),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u36 Z2667 36),Z6063,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3635,Z6839,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3654,Z6847,(R u1 Z12 1)⟩,⟨Z935,(R (R Z4718 u48 48) u126 126),Z7790,Z935⟩,⟨(R u36 Z1828 36),(R (R Z5362 u86 86) u126 126),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2695 u84 84),(R Z6076 u104 104),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨Z244,Z3878,(R Z7017 u104 104),Z244⟩,⟨Z1256,(R Z4890 u48 48),Z1256,Z1256⟩,⟨Z2002,Z5557,Z2002,Z2002⟩,⟨Z2965,Z6312,Z2965,Z2965⟩⟩,⟨⟨(R u76 (R u74 Z499 74) 76),(R (R Z4250 u84 84) u126 126),Z7333,(R u76 (R u74 Z499 74) 76)⟩,⟨Z1407,Z5159,Z1407,Z1407⟩,⟨Z2238,(R Z5747 u48 48),Z2238,Z2238⟩,⟨(R u127 Z3162 127),(R Z6544 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4488 u106 106),(R Z7672 u104 104),(R u15 Z727 15)⟩,⟨(R (R Z1551 u86 86) u126 126),(R (R Z5254 u48 48) u84 84),(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨(R Z2501 u104 104),(R Z5861 u126 126),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3392,Z6679,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3703,Z6902,(R u65 Z34 65)⟩,⟨Z985,(R (R Z4777 u84 84) u106 106),(R Z7827 u104 104),Z985⟩,⟨Z1885,(R Z5394 u86 86),Z1885,Z1885⟩,⟨(R u113 Z2744 113),Z6188,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z296 u86 86),Z4006,Z7185,(R Z296 u86 86)⟩,⟨Z1292,(R Z5064 u84 84),Z1292,Z1292⟩,⟨(R u36 Z2042 36),(R Z5586 u126 126),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R (R Z3016 u106 106) u126 126),Z6430,(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4312 u86 86) u126 126),Z7411,(R u76 Z599 76)⟩,⟨Z1447,Z5180,Z1447,Z1447⟩,⟨Z2316,(R Z5806 u126 126),Z2316,Z2316⟩,⟨(R u63 Z3234 63),(R Z6576 u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4540 u48 48),Z7708,(R u79 Z748 79)⟩,⟨(R Z1631 u24 24),(R (R Z5291 u84 84) u126 126),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2530 113),Z5935,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3489,Z6721,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,Z6935,(R u65 Z71 65)⟩,⟨(R Z1074 u86 86),(R Z4797 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1923,(R (R (R Z5414 u48 48) u86 86) u126 126),Z1923,Z1923⟩,⟨(R u127 Z2837 127),Z6222,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4138,Z7229,(R u79 Z346 79)⟩,⟨Z1325,(R (R Z5084 u48 48) u86 86),Z1325,Z1325⟩,⟨Z2109,(R Z5656 u106 106),Z2109,Z2109⟩,⟨Z3071,Z6474,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z645 79),Z4358,Z7480,(R u79 Z645 79)⟩,⟨Z1497,(R (R (R Z5204 u48 48) u84 84) u86 86),Z1497,Z1497⟩,⟨Z2345,(R Z5828 u48 48),Z2345,Z2345⟩,⟨(R u127 Z3255 127),Z6620,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4620 u126 126),Z7742,(R u79 (R u76 Z789 76) 79)⟩,⟨Z1737,(R (R (R Z5309 u48 48) u84 84) u126 126),Z1737,Z1737⟩,⟨(R u118 (R u113 Z2568 113) 118),Z5994,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3539,Z6764,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3849,Z6988,(R u76 Z172 76)⟩,⟨Z1167,Z4870,Z1167,Z1167⟩,⟨Z1955,(R Z5492 u106 106),Z1955,Z1955⟩,⟨(R u118 (R u88 Z2898 88) 118),(R Z6267 u104 104),(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩⟩,⟨⟨Z406,(R (R Z4190 u84 84) u86 86),Z7260,Z406⟩,⟨Z1371,Z5125,Z1371,Z1371⟩,⟨Z2150,(R Z5718 u106 106),Z2150,Z2150⟩,⟨Z3111,Z6514,Z3111,Z3111⟩⟩,⟨⟨(R Z697 u10 10),Z4436,Z7642,(R Z697 u10 10)⟩,⟨Z1515,(R Z5229 u84 84),Z1515,Z1515⟩,⟨Z2378,(R Z5845 u106 106),Z2378,Z2378⟩,⟨(R u127 Z3297 127),(R Z6651 u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z877,(R (R Z4672 u106 106) u126 126),Z7763,Z877⟩,⟨Z1809,(R (R Z5333 u86 86) u106 106),Z1809,Z1809⟩,⟨(R u113 Z2624 113),Z6034,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3595,(R Z6822 u104 104),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3668,Z6852,(R u65 Z21 65)⟩,⟨(R Z964 u84 84),(R Z4751 u84 84),(R Z7800 u104 104),(R Z964 u84 84)⟩,⟨(R u36 Z1832 36),(R (R Z5369 u48 48) u86 86),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6084,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨Z263,Z3882,Z7027,Z263⟩,⟨Z1262,Z4896,Z1262,Z1262⟩,⟨Z2022,(R Z5567 u106 106),Z2022,Z2022⟩,⟨Z2978,Z6336,Z2978,Z2978⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4262 u86 86),Z7340,(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1418 u12 12),(R Z5164 u126 126),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u36 Z2244 36),(R Z5789 u106 106),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u127 Z3166 127),Z6551,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4498 u48 48),Z7682,(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5261 u84 84) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2505 u104 104),Z5866,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3397,Z6688,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3719,(R Z6910 u104 104),(R u1 Z41 1)⟩,⟨Z1023,(R (R Z4783 u84 84) u126 126),Z7834,Z1023⟩,⟨Z1897,(R (R Z5400 u86 86) u106 106),Z1897,Z1897⟩,⟨(R (R u118 Z2800 118) u126 126),Z6196,(R (R u118 Z2800 118) u126 126),(R (R u118 Z2800 118) u126 126)⟩⟩,⟨⟨Z300,(R Z4024 u106 106),Z7192,Z300⟩,⟨Z1299,(R Z5071 u84 84),Z1299,Z1299⟩,⟨Z2083,(R Z5607 u126 126),Z2083,Z2083⟩,⟨(R u63 Z3025 63),Z6440,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 (R u74 Z604 74) 76),Z4326,Z7434,(R u76 (R u74 Z604 74) 76)⟩,⟨Z1478,(R Z5188 u48 48),Z1478,Z1478⟩,⟨Z2327,(R Z5816 u126 126),Z2327,Z2327⟩,⟨(R u63 Z3239 63),Z6588,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4548,(R Z7717 u104 104),(R u79 Z752 79)⟩,⟨Z1655,(R (R Z5296 u84 84) u106 106),Z1655,Z1655⟩,⟨(R u113 Z2534 113),Z5962,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3496,Z6728,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3774,Z6942,(R u65 Z116 65)⟩,⟨Z1084,(R Z4819 u106 106),Z1084,Z1084⟩,⟨Z1928,Z5418,Z1928,Z1928⟩,⟨(R u127 Z2847 127),Z6234,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4148,Z7235,(R Z374 u24 24)⟩,⟨(R u74 Z1330 74),Z5093,(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨(R Z2131 u106 106),(R Z5676 u48 48),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3091,Z6482,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z656 79),Z4372,Z7577,(R u79 Z656 79)⟩,⟨Z1502,(R Z5208 u84 84),Z1502,Z1502⟩,⟨Z2354,(R Z5832 u48 48),Z2354,Z2354⟩,⟨(R u127 Z3259 127),(R Z6631 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4634 u48 48),(R Z7748 u104 104),(R u79 Z793 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5313 u86 86),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6004 u104 104),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3557,Z6774,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3860,Z6993,(R u1 Z200 1)⟩,⟨(R u88 Z1218 88),(R Z4876 u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z1959,(R Z5504 u48 48),Z1959,Z1959⟩,⟨(R u49 Z2921 49),Z6276,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4206 u84 84),(R Z7274 u104 104),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1389,Z5132,Z1389,Z1389⟩,⟨Z2191,(R Z5728 u48 48),Z2191,Z2191⟩,⟨Z3115,Z6524,Z3115,Z3115⟩⟩,⟨⟨Z705,(R Z4454 u48 48),Z7646,Z705⟩,⟨Z1519,(R Z5233 u84 84),Z1519,Z1519⟩,⟨(R (R Z2397 u106 106) u126 126),(R (R (R Z5849 u48 48) u106 106) u126 126),(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,⟨(R Z3316 u126 126),Z6658,(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩,⟨⟨Z888,Z4684,Z7770,Z888⟩,⟨(R Z1814 u100 100),(R Z5338 u86 86),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2635 113),Z6052,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3615,Z6828,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3679,(R Z6864 u104 104),(R u65 Z25 65)⟩,⟨Z969,(R Z4761 u106 106),Z7808,Z969⟩,⟨(R u36 Z1836 36),(R Z5382 u86 86),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u49 Z2719 49),Z6092,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z272,Z3915,Z7035,Z272⟩,⟨Z1282,(R (R Z4900 u48 48) u126 126),Z1282,Z1282⟩,⟨(R Z2028 u104 104),(R Z5573 u48 48),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2989,Z6407,Z2989,Z2989⟩⟩,⟨⟨(R u79 Z550 79),(R Z4280 u86 86),(R Z7355 u104 104),(R u79 Z550 79)⟩,⟨(R u76 Z1426 76),Z5170,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2265 u12 12) u48 48),(R Z5797 u106 106),(R (R Z2265 u12 12) u48 48),(R (R Z2265 u12 12) u48 48)⟩,⟨(R Z3198 u54 54),Z6558,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u15 Z739 15),Z4520,(R Z7690 u104 104),(R u15 Z739 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5267 u84 84) u126 126),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2515 49),(R (R Z5871 u48 48) u126 126),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3455,Z6700,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3733,Z6917,(R u74 (R u65 Z63 65) 74)⟩,⟨Z1038,(R Z4787 u86 86),Z7841,Z1038⟩,⟨Z1905,(R Z5405 u86 86),Z1905,Z1905⟩,⟨(R (R u118 (R Z2804 u86 86) 118) u126 126),(R Z6207 u104 104),(R (R u118 (R Z2804 u86 86) 118) u126 126),(R (R u118 (R Z2804 u86 86) 118) u126 126)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4036 u48 48),Z7199,(R u79 Z328 79)⟩,⟨(R Z1311 u10 10),(R Z5075 u86 86),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2089,(R Z5636 u106 106),Z2089,Z2089⟩,⟨(R u127 Z3050 127),Z6454,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 Z608 76),Z4338,Z7441,(R u76 Z608 76)⟩,⟨Z1482,(R (R Z5195 u84 84) u86 86),Z1482,Z1482⟩,⟨Z2331,(R Z5820 u106 106),Z2331,Z2331⟩,⟨(R u63 Z3247 63),Z6600,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4594 u106 106),Z7731,(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5300 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2538 113),Z5982,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3514,Z6752,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3826,Z6972,(R u65 Z127 65)⟩,⟨Z1141,Z4829,Z1141,Z1141⟩,⟨Z1935,(R Z5447 u106 106),Z1935,Z1935⟩,⟨Z2859,Z6248,Z2859,Z2859⟩⟩,⟨⟨(R Z378 u24 24),Z4170,Z7244,(R Z378 u24 24)⟩,⟨Z1336,(R Z5111 u48 48),Z1336,Z1336⟩,⟨Z2137,(R Z5690 u106 106),Z2137,Z2137⟩,⟨Z3096,Z6492,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z660 79),Z4400,Z7596,(R u79 Z660 79)⟩,⟨Z1507,(R (R Z5215 u84 84) u106 106),Z1507,Z1507⟩,⟨Z2358,(R Z5836 u126 126),Z2358,Z2358⟩,⟨(R u63 Z3265 63),(R Z6636 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4648 u126 126),(R Z7753 u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1771 36),(R Z5318 u86 86),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2576 113),Z6012,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3572,Z6784,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3864,Z6998,(R u65 Z225 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4881,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u118 Z1969 118),Z5523,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u113 Z2946 113),Z6283,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4228 u84 84) u106 106),Z7284,(R u65 Z447 65)⟩,⟨Z1394,Z5139,Z1394,Z1394⟩,⟨Z2217,(R (R Z5734 u48 48) u106 106),Z2217,Z2217⟩,⟨Z3120,Z6535,Z3120,Z3120⟩⟩,⟨⟨(R u74 Z710 74),(R Z4468 u126 126),(R Z7653 u104 104),(R u74 Z710 74)⟩,⟨Z1527,(R Z5238 u84 84),Z1527,Z1527⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5853 u48 48),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3324,Z6663,Z3324,Z3324⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z4696 u48 48),(R Z7777 u104 104),(R (R Z913 u84 84) u86 86)⟩,⟨(R u36 Z1820 36),(R (R Z5345 u86 86) u106 106),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u36 Z2664 36),Z6059,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3619,Z6834,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3688,Z6875,(R u65 Z29 65)⟩,⟨Z978,(R Z4769 u84 84),(R Z7822 u104 104),Z978⟩,⟨(R u36 Z1844 36),(R Z5387 u86 86),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6172,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨Z286,(R Z3986 u86 86),Z7178,Z286⟩,⟨Z1287,(R Z5059 u84 84),Z1287,Z1287⟩,⟨Z2034,(R Z5581 u48 48),Z2034,Z2034⟩,⟨(R (R Z3012 u106 106) u126 126),Z6412,(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4298 u48 48) u86 86),(R Z7378 u104 104),(R u79 Z557 79)⟩,⟨Z1433,(R Z5176 u106 106),Z1433,Z1433⟩,⟨(R u76 Z2287 76),(R (R Z5801 u106 106) u126 126),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R Z3202 u54 54),Z6567,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u79 Z744 79),Z4532,(R Z7698 u104 104),(R u79 Z744 79)⟩,⟨(R Z1627 u24 24),(R Z5283 u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2526 113),Z5907,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3462,Z6714,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3739,Z6928,(R u65 Z67 65)⟩,⟨Z1064,(R (R Z4792 u86 86) u106 106),Z1064,Z1064⟩,⟨Z1918,(R Z5409 u86 86),Z1918,Z1918⟩,⟨(R u63 Z2815 63),Z6214,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4126 u86 86),Z7223,(R u79 Z340 79)⟩,⟨Z1321,(R Z5080 u86 86),Z1321,Z1321⟩,⟨Z2096,(R Z5642 u126 126),Z2096,Z2096⟩,⟨(R u127 Z3061 127),(R Z6466 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z618,Z4348,Z7458,Z618⟩,⟨Z1493,(R (R Z5200 u84 84) u86 86),Z1493,Z1493⟩,⟨Z2341,(R Z5824 u48 48),Z2341,Z2341⟩,⟨(R u127 Z3251 127),Z6610,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4606 u48 48),Z7737,(R u79 (R u76 Z785 76) 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5304 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2545 49),Z5988,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3524,(R Z6757 u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z139,Z3830,Z6979,Z139⟩,⟨(R u88 Z1158 88),(R Z4852 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z1945 u54 54),(R Z5488 u106 106),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R (R Z2883 u24 24) u54 54),Z6256,(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨(R u88 Z391 88),Z4178,(R Z7250 u104 104),(R u88 Z391 88)⟩,⟨Z1356,Z5116,Z1356,Z1356⟩,⟨Z2142,(R Z5694 u48 48),Z2142,Z2142⟩,⟨Z3105,Z6504,Z3105,Z3105⟩⟩,⟨⟨(R Z692 u10 10),(R Z4420 u126 126),Z7633,(R Z692 u10 10)⟩,⟨Z1511,(R Z5222 u84 84),Z1511,Z1511⟩,⟨Z2368,(R Z5840 u106 106),Z2368,Z2368⟩,⟨(R u63 Z3271 63),(R Z6643 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4658 u48 48) u106 106),Z7758,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1775 36),(R Z5327 u86 86),(R u36 Z1775 36),(R u36 Z1775 36)⟩,⟨(R u49 Z2598 49),Z6020,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3587,Z6817,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3874,Z7008,(R u65 Z233 65)⟩,⟨Z1235,(R Z4886 u106 106),Z1235,Z1235⟩,⟨Z1980,(R Z5538 u48 48),Z1980,Z1980⟩,⟨(R u113 Z2955 113),Z6302,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u76 (R u74 Z486 74) 76),(R (R Z4240 u48 48) u84 84),Z7295,(R u76 (R u74 Z486 74) 76)⟩,⟨Z1399,Z5146,Z1399,Z1399⟩,⟨Z2230,Z5738,Z2230,Z2230⟩,⟨Z3124,Z6540,Z3124,Z3124⟩⟩,⟨⟨(R u74 Z716 74),Z4480,Z7659,(R u74 Z716 74)⟩,⟨(R Z1547 u86 86),(R (R Z5246 u84 84) u126 126),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5857 u48 48),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3328,Z6674,Z3328,Z3328⟩⟩,⟨⟨Z922,(R Z4710 u48 48),Z7782,Z922⟩,⟨(R u36 Z1824 36),(R Z5352 u86 86),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2669,Z6064,Z2669,Z2669⟩,⟨Z3637,(R Z6841 u104 104),Z3637,Z3637⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29702 ok29702)
