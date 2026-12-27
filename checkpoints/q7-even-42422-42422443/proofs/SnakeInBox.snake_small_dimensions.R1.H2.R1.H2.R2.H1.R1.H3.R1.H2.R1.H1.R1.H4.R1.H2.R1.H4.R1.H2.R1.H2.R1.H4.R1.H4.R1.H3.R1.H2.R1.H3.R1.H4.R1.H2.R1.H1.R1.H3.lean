import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s36543 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3219847) (lf 7231925407792333471780) (lf 90117)) (node (lf 221199) (lf 819734302656217104) (lf 221199) (lf 221199)) (node (lf 17248559293) (lf 123151745450036) (lf 17248559293) (lf 17248559293)) (node (lf 16443547845) (lf 909834883244310596) (lf 16443547845) (lf 16443547845))) (node (node (lf 10268844169) (lf 3277113) (lf 7453376411968333201450) (lf 10268844169)) (node (lf 15503515783) (lf 7084387477402337886232) (lf 15503515783) (lf 15503515783)) (node (lf 59928551661581) (lf 981897974504915022) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194319) (lf 6789140484234552836104) (lf 16175194319) (lf 16175194319))) (node (node (lf 10805715085) (lf 3309923) (lf 9003056044246666379320) (lf 10805715085)) (node (lf 133603213631667) (lf 1116978477548535836) (lf 133603213631667) (lf 133603213631667)) (node (lf 1108007568553951430) (lf 882810539720867852) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136355885498596) (lf 7231790286609372577804) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 101715094462601) (lf 1335380) (lf 101715094462601) (lf 101715094462601)) (node (lf 16711622839) (lf 688204) (lf 16711622839) (lf 16711622839)) (node (lf 68725718491165) (lf 882810541465698342) (lf 68725718491165) (lf 68725718491165)) (node (lf 139105067180221) (lf 7231862348601457147924) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1335443) (lf 3522833) (lf 9002857874867945439268) (lf 1335443)) (node (lf 8191210140627507527822) (lf 981863889644453904) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15302435010) (lf 981884780365381686) (lf 15302435010) (lf 15302435010)) (node (lf 15503777959) (lf 1062958370959122502) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624500363) (lf 3227973) (lf 8560136024794692288562) (lf 13624500363)) (node (lf 1908921) (lf 963853888913047576) (lf 1908921) (lf 1908921)) (node (lf 16175079569) (lf 1117024657037197396) (lf 16175079569) (lf 16175079569)) (node (lf 1657395039200706664) (lf 6789203534629336137736) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 12013756563) (lf 3277173) (lf 8707908141265799938108) (lf 12013756563)) (node (lf 33538930286629) (lf 9298167905236374257692) (lf 33538930286629) (lf 33538930286629)) (node (lf 8120967253) (lf 860277698713649172) (lf 8120967253) (lf 8120967253)) (node (lf 9150697582724241866934) (lf 9002749775282748817420) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537361555) (lf 105564055699520) (lf 10537361555) (lf 10537361555)) (node (lf 138001394393243) (lf 16643981396) (lf 138001394393243) (lf 138001394393243)) (node (lf 778331) (lf 909832139498405930) (lf 778331) (lf 778331)) (node (lf 9335178535360133824700) (lf 9002812830075578630164) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13221568645) (lf 3490079) (lf 8560280132286187012132) (lf 13221568645)) (node (lf 12953329817) (lf 95667712540696) (lf 12953329817) (lf 12953329817)) (node (lf 7047012421) (lf 1135012667535753280) (lf 7047012421) (lf 7047012421)) (node (lf 16040960235) (lf 1062977068226936936) (lf 16040960235) (lf 16040960235))) (node (node (lf 85771571798154) (lf 3490125) (lf 8560280139982768406578) (lf 85771571798154)) (node (lf 1053944578863022218) (lf 102265050841116) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 133605092909203) (lf 801715506838388744) (lf 133605092909203) (lf 133605092909203)) (node (lf 7852679251) (lf 8560117987306438590472) (lf 7852679251) (lf 7852679251))) (node (node (lf 83418980840616371656237060) (lf 3359103) (lf 9002956971651933814852) (lf 83418980840616371656237060)) (node (lf 30239992635415) (lf 13825065012) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003542139091) (lf 945837291984273428) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153058410315284664) (lf 8707691942095406694412) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 85835946946058649289785356) (lf 1080983768276009050) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 35738221977629) (lf 819750793317351470) (lf 35738221977629) (lf 35738221977629)) (node (lf 942187) (lf 990889780932476978) (lf 942187) (lf 942187)) (node (lf 2056439) (lf 7305793440084505690132) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13355786375) (lf 3326251) (lf 9002893904764476096550) (lf 13355786375)) (node (lf 1315106070263537698) (lf 8264925054926368129048) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 99740291233317385788735498) (lf 123151745450060) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429788193594314358860) (lf 6051198663690790535176) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 7600842263877932630150) (lf 3490139) (lf 8560172056890246201400) (lf 7600842263877932630150)) (node (lf 1974447) (lf 85767544537116) (lf 1974447) (lf 1974447)) (node (lf 6241820741) (lf 1062954524547579912) (lf 6241820741) (lf 6241820741)) (node (lf 68727329415221) (lf 7453376393276635529224) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14429659287) (lf 1116982327987077144) (lf 9003056054142271029322) (lf 14429659287)) (node (lf 35737953558581) (lf 12482871354) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332555816989) (lf 891802892548751396) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846119099) (lf 8707754992490189996044) (lf 16846119099) (lf 16846119099))) (node (node (lf 121508719763613) (lf 100065222246416) (lf 121508719763613) (lf 121508719763613)) (node (lf 532543) (lf 1135009369000722484) (lf 532543) (lf 532543)) (node (lf 7852597349) (lf 882810542942093372) (lf 7852597349) (lf 7852597349)) (node (lf 8657969249) (lf 8707809040083765051412) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 155659) (lf 3326211) (lf 8707664933691781955620) (lf 155659)) (node (lf 778255) (lf 864770298930003984) (lf 778255) (lf 778255)) (node (lf 565315) (lf 1008926169741606964) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 990899676537126980) (lf 1892455) (lf 1892455))) (node (node (lf 2885787659) (lf 3506491) (lf 9002920928561263624234) (lf 2885787659)) (node (lf 15637733541) (lf 7896071238244798824472) (lf 15637733541) (lf 15637733541)) (node (lf 12322920488879339945998) (lf 9298122896727891165262) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040911055) (lf 7453223270889304653832) (lf 16040911055) (lf 16040911055))) (node (node (lf 1319057) (lf 3244397) (lf 7748515319844572790844) (lf 1319057)) (node (lf 1089973376418857106) (lf 8043708243428550230044) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9076798001593970114710) (lf 909832137485139980) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147479) (lf 8707529812508821061644) (lf 8121147479) (lf 8121147479))) (node (node (lf 101715631349897) (lf 14631067738) (lf 101715631349897) (lf 101715631349897)) (node (lf 136902151184537) (lf 16107044940) (lf 136902151184537) (lf 136902151184537)) (node (lf 105181121531399715726917660) (lf 945860936248999974) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 141304224719037) (lf 8707601874500905631764) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1409359877) (lf 3326229) (lf 8117450188125295378468) (lf 1409359877)) (node (lf 6509830173) (lf 8043744265628499492880) (lf 6509830173) (lf 6509830173)) (node (lf 125357547602052) (lf 102260219150394) (lf 125357547602052) (lf 125357547602052)) (node (lf 13282196226605860044900) (lf 990902975072010314) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 42333143965709) (lf 3162439) (lf 7748515314347014651954) (lf 42333143965709)) (node (lf 1400875) (lf 1116976278525345816) (lf 1400875) (lf 1400875)) (node (lf 131956429406352) (lf 9150593984532266614870) (lf 131956429406352) (lf 131956429406352)) (node (lf 16175194345) (lf 7453286321284087955464) (lf 16175194345) (lf 16175194345))) (node (node (lf 1220629) (lf 3375481) (lf 8117459212916736180292) (lf 1220629)) (node (lf 64325255864357) (lf 105564793733166) (lf 64325255864357) (lf 64325255864357)) (node (lf 8120868889) (lf 860280997248581652) (lf 8120868889) (lf 8120868889)) (node (lf 8121131065) (lf 7453250294686092181516) (lf 8121131065) (lf 8121131065))) (node (node (lf 12550627475) (lf 5637767203) (lf 12550627475) (lf 12550627475)) (node (lf 7010609527555859234970) (lf 136353804124246) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827035) (lf 1062954526829281322) (lf 1827035) (lf 1827035)) (node (lf 1056879) (lf 7453313349478921994260) (lf 1056879) (lf 1056879)))) (node (node (node (lf 11074183301) (lf 3260709) (lf 9003074047650059616292) (lf 11074183301)) (node (lf 15101075617) (lf 105563317338136) (lf 15101075617) (lf 15101075617)) (node (lf 7047012361) (lf 1008911876090396736) (lf 7047012361) (lf 7047012361)) (node (lf 16040943819) (lf 1099008059235991647) (lf 16040943819) (lf 16040943819))) (node (node (lf 3154255887) (lf 3539279) (lf 7231970454783723536440) (lf 3154255887)) (node (lf 61026049810471) (lf 10469670940) (lf 61026049810471) (lf 61026049810471)) (node (lf 1089990970752647314) (lf 882810539452432392) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7718199347) (lf 7305757404690416893960) (lf 7718199347) (lf 7718199347))) (node (node (lf 702645114753925252) (lf 3506559) (lf 8707908145663846449220) (lf 702645114753925252)) (node (lf 101717107957927) (lf 15033172020) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139035) (lf 1044916484390510612) (lf 138003542139035) (lf 138003542139035)) (node (lf 2056315) (lf 8117414146134136815628) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663781805736230924) (lf 6715299469142098378768) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11658900736126696767516) (lf 1008901980485681198) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1990885) (lf 1098983324385181746) (lf 1990885) (lf 1990885)) (node (lf 2023615) (lf 8560172037099036901396) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13355901063) (lf 3162419) (lf 6936777505910978658346) (lf 13355901063)) (node (lf 125355399856260) (lf 83567984410648) (lf 125355399856260) (lf 125355399856260)) (node (lf 1053962173398212802) (lf 981902372551442508) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1135039063399416036) (lf 6789068426640514777096) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10035172900632860393480) (lf 3293533) (lf 8707755016679445807160) (lf 10035172900632860393480)) (node (lf 16174817425) (lf 819740899725983772) (lf 16174817425) (lf 16174817425)) (node (lf 5704818709) (lf 860268902083624972) (lf 5704818709) (lf 5704818709)) (node (lf 68727329300533) (lf 9002902895471056437256) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 14429642887) (lf 1080953531236483100) (lf 9003074072938827055186) (lf 14429642887)) (node (lf 66524816023607) (lf 131953878499386) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605901) (lf 990896932388569124) (lf 68725718605901) (lf 68725718605901)) (node (lf 68727329366077) (lf 8707773006888699510796) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121508719730829) (lf 9664364560) (lf 121508719730829) (lf 121508719730829)) (node (lf 1581247) (lf 1008911876090232884) (lf 1581247) (lf 1581247)) (node (lf 7315693637) (lf 909830485197799484) (lf 7315693637) (lf 7315693637)) (node (lf 17249050865) (lf 8707908119275567382548) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1138821) (lf 3178765) (lf 7305739405685070168100) (lf 1138821)) (node (lf 1319055) (lf 79170474967056) (lf 1319055) (lf 1319055)) (node (lf 1614019) (lf 8043618185729653817398) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 1062957271447494724) (lf 16040927463) (lf 16040927463))) (node (node (lf 9597722763) (lf 3375425) (lf 7231952437086679138354) (lf 9597722763)) (node (lf 15637733513) (lf 9150449835259330035736) (lf 15637733513) (lf 15637733513)) (node (lf 13893197967) (lf 1117010363385823316) (lf 13893197967) (lf 13893197967)) (node (lf 1974385) (lf 6789149491433807593480) (lf 1974385) (lf 1974385))) (node (node (lf 5570207763) (lf 3375473) (lf 9002893916859104002108) (lf 5570207763)) (node (lf 31339638579221) (lf 1008892084881096732) (lf 31339638579221) (lf 31339638579221)) (node (lf 5839167513) (lf 990896930777956364) (lf 5839167513) (lf 5839167513)) (node (lf 16712130791) (lf 6567779557548658819084) (lf 16712130791) (lf 16712130791))) (node (node (lf 828746454143238280) (lf 16644595832) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 33539064487979) (lf 119860592590926) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103322218653) (lf 1098983323579875366) (lf 139103322218653) (lf 139103322218653)) (node (lf 139104664527069) (lf 9002758786880050085908) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 2483134469) (lf 3440925) (lf 7453376408669798318116) (lf 2483134469)) (node (lf 4362346513) (lf 7084252369413516525592) (lf 4362346513) (lf 4362346513)) (node (lf 127008023109831) (lf 8265069188806141919290) (lf 127008023109831) (lf 127008023109831)) (node (lf 16712016101) (lf 1062960569982378058) (lf 16712016101) (lf 16712016101))) (node (node (lf 9887797112474236461066) (lf 3424585) (lf 9002893911361545863218) (lf 9887797112474236461066)) (node (lf 10994736881380117200906) (lf 9150548914451132366872) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 50033618231379) (lf 630578720997998600) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175177961) (lf 8707664918298619166728) (lf 16175177961) (lf 16175177961))) (node (node (lf 46731190542357) (lf 3187075) (lf 7748542345840383574084) (lf 46731190542357)) (node (lf 64325524299797) (lf 117659421818926) (lf 64325524299797) (lf 64325524299797)) (node (lf 991257) (lf 860288693830090772) (lf 991257) (lf 991257)) (node (lf 136905775554745) (lf 8560090967907697573900) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14698373275) (lf 138549404860492) (lf 14698373275) (lf 14698373275)) (node (lf 9224227823600260169882) (lf 136354072559706) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12987084341976450695200) (lf 846774592856358962) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1007711) (lf 8707691946493453205524) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1105927) (lf 3211559) (lf 7231925408891845099558) (lf 1105927)) (node (lf 352291) (lf 117657945423896) (lf 352291) (lf 352291)) (node (lf 860169) (lf 9298167925027583557696) (lf 860169) (lf 860169)) (node (lf 15772246187) (lf 6936606350433440595976) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731956871) (lf 3277139) (lf 8117414170323392626744) (lf 9731956871)) (node (lf 11745452175) (lf 131951865233436) (lf 11745452175) (lf 11745452175)) (node (lf 7852433491) (lf 909832137216704520) (lf 7852433491) (lf 7852433491)) (node (lf 16443662515) (lf 9002857859474782650376) (lf 16443662515) (lf 16443662515))) (node (node (lf 85772108734596) (lf 89619861962768) (lf 8560280150977884684358) (lf 85772108734596)) (node (lf 100617327796375) (lf 102266795671606) (lf 100617327796375) (lf 100617327796375)) (node (lf 8191345281055680184474) (lf 860278799299035172) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599027) (lf 7453367388276404027404) (lf 16980599027) (lf 16980599027))) (node (node (lf 103914386186381) (lf 9150269686876188377104) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100906021021) (lf 864791188308672564) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990887) (lf 882806688410271800) (lf 1990887) (lf 1990887)) (node (lf 9445859000902036996286) (lf 9002902902068126203924) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1677795335) (lf 3375413) (lf 8560118005998136262698) (lf 1677795335)) (node (lf 10846928735012479320070) (lf 1080947480969248792) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 51132458688581) (lf 1008926169741606988) (lf 51132458688581) (lf 51132458688581)) (node (lf 138554573168868) (lf 7453151213295266594824) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 1224996691971768328) (lf 3408225) (lf 8707773031077955321912) (lf 1224996691971768328)) (node (lf 30240126951443) (lf 864776895999770652) (lf 30240126951443) (lf 30240126951443)) (node (lf 64327672045589) (lf 860278797688422412) (lf 64327672045589) (lf 64327672045589)) (node (lf 112434528969722038816768052) (lf 9002956938666584981512) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 31337759285257) (lf 548916) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279119897) (lf 12885590080) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725987057749) (lf 1062954526426628132) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672658288700) (lf 8560280119092047478796) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8117414157133615939724) (lf 136349106503696) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1581121) (lf 5637767220) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 1044938474622804028) (lf 6778560549) (lf 6778560549)) (node (lf 17249018081) (lf 6936723459416915230756) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 1204359) (lf 3375377) (lf 7231970443788607258660) (lf 1204359)) (node (lf 1564827) (lf 1134986279256686608) (lf 1564827) (lf 1564827)) (node (lf 1613893) (lf 8855301946572114755638) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 945864779774967878) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476787339) (lf 3506497) (lf 9002839868166017318962) (lf 11476787339)) (node (lf 12416491657) (lf 1008889885857775640) (lf 12416491657) (lf 12416491657)) (node (lf 131405532717255) (lf 1135026961187029076) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577380161132323242088) (lf 7305676339897124077576) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 12013707411) (lf 3482023) (lf 8560235109484052758588) (lf 12013707411)) (node (lf 64325524299827) (lf 8043744272225569259548) (lf 64325524299827) (lf 64325524299827)) (node (lf 991319) (lf 1062954524816015372) (lf 991319) (lf 991319)) (node (lf 16577880247) (lf 7305649320498383061004) (lf 16577880247) (lf 16577880247))) (node (node (lf 3959660571) (lf 100066497495094) (lf 3959660571) (lf 3959660571)) (node (lf 103916399648923) (lf 14362001492) (lf 103916399648923) (lf 103916399648923)) (node (lf 1135030266232520860) (lf 860290894329774122) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445872513900345131228) (lf 7305712375291212873748) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4630814725) (lf 3359007) (lf 8117477209723059650596) (lf 4630814725)) (node (lf 10805813393) (lf 8264843990133075312664) (lf 10805813393) (lf 10805813393)) (node (lf 1035941177349128326) (lf 963875879145537600) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449976939) (lf 1062964968028889170) (lf 7449976939) (lf 7449976939))) (node (node (lf 86321394720901) (lf 3260747) (lf 9002920932959310135346) (lf 86321394720901)) (node (lf 129205167022219) (lf 9150666008041444212760) (lf 129205167022219) (lf 129205167022219)) (node (lf 102158438020455122562727954) (lf 738665112055087112) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 17248952553) (lf 7305739390291907379208) (lf 17248952553) (lf 17248952553))) (node (node (lf 83418980732527781374738436) (lf 3416479) (lf 9002920942854914785348) (lf 83418980732527781374738436)) (node (lf 1499191) (lf 12214255668) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961290) (lf 891794096455729172) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 136905641238713) (lf 7305739392490930634764) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 33537050976269) (lf 136352529055828) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723839311931) (lf 138553498501216) (lf 68723839311931) (lf 68723839311931)) (node (lf 876645) (lf 891810589130145842) (lf 876645) (lf 876645)) (node (lf 2105595) (lf 7453331363877431509012) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4765048839) (lf 3162411) (lf 8707709970787567370278) (lf 4765048839)) (node (lf 1400995) (lf 136349643374616) (lf 1400995) (lf 1400995)) (node (lf 99740291233317385855918146) (lf 981897974504865868) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13429788193594314408036) (lf 8117197971152999383048) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13892706443) (lf 3342681) (lf 7305793459875714990136) (lf 13892706443)) (node (lf 96218744414351) (lf 8264925057125391384604) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995624981) (lf 990896930509520904) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315699) (lf 8117450172732132589576) (lf 16846315699) (lf 16846315699))) (node (node (lf 5838921751) (lf 89620398833688) (lf 9002956974950468698186) (lf 5838921751)) (node (lf 9076653869361651925142) (lf 123157516910646) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 860288694903832612) (lf 1810525) (lf 1810525)) (node (lf 16846315739) (lf 8707745985290935238668) (lf 16846315739) (lf 16846315739))) (node (node (lf 103914654638229) (lf 702640712344371216) (lf 103914654638229) (lf 103914654638229)) (node (lf 1135012671898730652) (lf 1080963973643681844) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990819) (lf 1044940129259290680) (lf 1990819) (lf 1990819)) (node (lf 8658067553) (lf 8707773011286746021908) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 9731907719) (lf 3408183) (lf 7453367404769078444074) (lf 9731907719)) (node (lf 11745419399) (lf 8264961083723387158552) (lf 11745419399) (lf 11745419399)) (node (lf 51132458688525) (lf 1117015860944044108) (lf 51132458688525) (lf 51132458688525)) (node (lf 7449927727) (lf 8707529810309797806088) (lf 7449927727) (lf 7449927727))) (node (node (lf 1187983) (lf 3539297) (lf 8560280143281303289912) (lf 1187983)) (node (lf 63225878470707) (lf 85767544733724) (lf 63225878470707) (lf 63225878470707)) (node (lf 135804116164807) (lf 860285394758287372) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104933028069) (lf 9003074032256896827400) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3825410057) (lf 12482797626) (lf 3825410057) (lf 3825410057)) (node (lf 12953526455) (lf 131954281152576) (lf 12953526455) (lf 12953526455)) (node (lf 68725987057693) (lf 860280998456541222) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067245805) (lf 9003074034455920082956) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 270359) (lf 79169937899536) (lf 270359) (lf 270359)) (node (lf 11806492703664705601568) (lf 131948912148532) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15638241445) (lf 1098983325056270396) (lf 15638241445) (lf 15638241445)) (node (lf 17248821441) (lf 7305676355290286866468) (lf 17248821441) (lf 17248821441)))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 7305712384087305895972) (lf 155653)) (node (lf 778267) (lf 9150404794865009737744) (lf 778267) (lf 778267)) (node (lf 12953526433) (lf 131948912214068) (lf 12953526433) (lf 12953526433)) (node (lf 16443547813) (lf 945863686705791044) (lf 16443547813) (lf 16443547813))) (node (node (lf 684626317392527492) (lf 3359035) (lf 8560181056392919564330) (lf 684626317392527492)) (node (lf 8486322024707295297670) (lf 837753099212242968) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59929625468941) (lf 1008919572671791182) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194287) (lf 6936714436824497684488) (lf 16175194287) (lf 16175194287))) (node (node (lf 10805715085) (lf 3342691) (lf 9003074058645175894072) (lf 10805715085)) (node (lf 837769598262853778) (lf 1134992876326453276) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 999917328870719638) (lf 882782499154460684) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 138554908754148) (lf 7453151215494289850380) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 88520954912905) (lf 1597524) (lf 88520954912905) (lf 88520954912905)) (node (lf 136901614297241) (lf 14362001484) (lf 136901614297241) (lf 136901614297241)) (node (lf 105181121531399715726983244) (lf 882796792805621798) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 139105067049149) (lf 7305649324896429572116) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 7158066364012550996100) (lf 3178773) (lf 7305793448880598712356) (lf 7158066364012550996100)) (node (lf 2214830105) (lf 1008885487811330064) (lf 2214830105) (lf 2214830105)) (node (lf 13222035588) (lf 1008906378532257846) (lf 13222035588) (lf 13222035588)) (node (lf 9076870068535266164902) (lf 1098987168514957382) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7453250302387237781643) (lf 3260741) (lf 9002857882564526833714) (lf 7453250302387237781643)) (node (lf 1908873) (lf 981868287690965016) (lf 1908873) (lf 1908873)) (node (lf 16107962574) (lf 1135039055815114836) (lf 16107962574) (lf 16107962574)) (node (lf 132507192107241) (lf 6936777487219280986120) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161240211) (lf 3309941) (lf 9003056046445689634876) (lf 14161240211)) (node (lf 33538930286613) (lf 11677368366) (lf 33538930286613) (lf 33538930286613)) (node (lf 6510256153) (lf 738671709124853780) (lf 6510256153) (lf 6510256153)) (node (lf 2039929) (lf 6936723446222775697420) (lf 2039929) (lf 2039929))) (node (node (lf 10537361547) (lf 963875884313002048) (lf 10537361547) (lf 10537361547)) (node (lf 102816351084699) (lf 16912449620) (lf 102816351084699) (lf 102816351084699)) (node (lf 778327) (lf 909820589593149482) (lf 778327) (lf 778327)) (node (lf 9445872510601273245884) (lf 6936804515414115024916) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 10000375941) (lf 3178789) (lf 8707854084876131860516) (lf 10000375941)) (node (lf 15100813465) (lf 10200973336) (lf 15100813465) (lf 15100813465)) (node (lf 4765294601) (lf 927847081992372288) (lf 4765294601) (lf 4765294601)) (node (lf 16846266603) (lf 1062977062656868447) (lf 16846266603) (lf 16846266603))) (node (node (lf 85771370446980) (lf 3359055) (lf 9003001997752602951730) (lf 85771370446980)) (node (lf 8633913991695749628042) (lf 105563585773596) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1089990970954113218) (lf 860288693024784392) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7852679219) (lf 8707691939896383438856) (lf 7852679219) (lf 7852679219))) (node (node (lf 86321931657363) (lf 3383707) (lf 8560280149878373056580) (lf 86321931657363)) (node (lf 65424633258023) (lf 688180) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510733439131) (lf 990896931314827284) (lf 121510733439131) (lf 121510733439131)) (node (lf 1121531563521933496) (lf 9002839847275296391180) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 85837127663781805736280084) (lf 5756068777307456864272) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723839311925) (lf 864786790262145070) (lf 68723839311925) (lf 68723839311925)) (node (lf 106994141370981130044981282) (lf 1044940128856637490) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056431) (lf 7453367392674450538516) (lf 2056431) (lf 2056431)))) (node (node (node (lf 11208351879) (lf 3359023) (lf 9002956955159259398182) (lf 11208351879)) (node (lf 1315106069256880132) (lf 9297942723055982067736) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 129207314800843) (lf 131948912214092) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104396091627) (lf 6124985639985762959368) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1187857) (lf 3178845) (lf 8707746009480191049784) (lf 1187857)) (node (lf 1581201) (lf 1008892084880834588) (lf 1581201) (lf 1581201)) (node (lf 7852499029) (lf 1062924286098661384) (lf 7852499029) (lf 7852499029)) (node (lf 68727597867093) (lf 7748524298456525225992) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282159251) (lf 1116999920173121560) (lf 9003074068540780544074) (lf 12282159251)) (node (lf 31339772813337) (lf 12482936890) (lf 31339772813337) (lf 31339772813337)) (node (lf 51133398294605) (lf 909832139095752740) (lf 51133398294605) (lf 51133398294605)) (node (lf 9298289549712696230074) (lf 7748542315054057996300) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 103914386137229) (lf 105562780467216) (lf 103914386137229) (lf 103914386137229)) (node (lf 516155) (lf 105558217064500) (lf 516155) (lf 516155)) (node (lf 7047258181) (lf 882808887433527356) (lf 7047258181) (lf 7047258181)) (node (lf 8657969217) (lf 9002956945263654748180) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 548883) (lf 3350935) (lf 9002812838871671652388) (lf 548883)) (node (lf 86441664369572614215221262) (lf 8265006115321614434320) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 581699) (lf 1080987063388209204) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 1044942878508122180) (lf 7047274567) (lf 7047274567))) (node (node (lf 5033271307) (lf 3522875) (lf 8117513241818613563434) (lf 5033271307)) (node (lf 1515687) (lf 8043645190834743672856) (lf 1515687) (lf 1515687)) (node (lf 12322920488879339913230) (lf 981902372551442516) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040911023) (lf 8560027915313891016712) (lf 16040911023) (lf 16040911023))) (node (node (lf 1204243) (lf 3260781) (lf 8117450201319434911804) (lf 1204243)) (node (lf 8929061901273685835922) (lf 8265069172313467502620) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510272597) (lf 909804096918732812) (lf 6510272597) (lf 6510272597)) (node (lf 8121147447) (lf 9002677717688710758412) (lf 8121147447) (lf 8121147447))) (node (node (lf 6789122479188201341064) (lf 15033720928) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16711622809) (lf 16643981388) (lf 16711622809) (lf 16711622809)) (node (lf 139103322218715) (lf 990896932522786854) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224653533) (lf 9002749779680795328532) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 2483101701) (lf 3424537) (lf 8560172045895129923620) (lf 2483101701)) (node (lf 2214797329) (lf 8265123208911926280208) (lf 2214797329) (lf 2214797329)) (node (lf 1630279) (lf 963872580610654266) (lf 1630279) (lf 1630279)) (node (lf 136905372803303) (lf 1044946177043005514) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 42333143932933) (lf 3211591) (lf 8117450195821876772914) (lf 42333143932933)) (node (lf 32438747488267) (lf 8043744270026546003992) (lf 32438747488267) (lf 32438747488267)) (node (lf 131956429406352) (lf 8855446081551400173658) (lf 131956429406352) (lf 131956429406352)) (node (lf 16175194345) (lf 7748434226463977652232) (lf 16175194345) (lf 16175194345))) (node (node (lf 15944596496403) (lf 3424633) (lf 8560181070686570725444) (lf 15944596496403)) (node (lf 64325255864341) (lf 11677564974) (lf 64325255864341) (lf 64325255864341)) (node (lf 991329) (lf 765693306889125908) (lf 991329) (lf 991329)) (node (lf 8121032761) (lf 6789203536828359393292) (lf 8121032761) (lf 8121032761))) (node (node (lf 14698111123) (lf 119857706909772) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150620029098) (lf 138552827412566) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827031) (lf 1098971775352168490) (lf 1827031) (lf 1827031)) (node (lf 1056863) (lf 7748461254658811691028) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13221666949) (lf 3309861) (lf 7453250308979743342630) (lf 13221666949)) (node (lf 1335331) (lf 10201169944) (lf 1335331) (lf 1335331)) (node (lf 860229) (lf 1116998268757901376) (lf 860229) (lf 860229)) (node (lf 16040943787) (lf 5460866824533992112136) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301739535) (lf 3162451) (lf 7305757431078695960632) (lf 5301739535)) (node (lf 11142328850567594852366) (lf 117658213859356) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8929206034056095482002) (lf 882780300131205128) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577896691) (lf 7453331357280361742344) (lf 16577896691) (lf 16577896691))) (node (node (lf 85772108734610) (lf 3539327) (lf 9003056050843736145988) (lf 85772108734610)) (node (lf 101717107957911) (lf 16107044916) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003407855819) (lf 1062954525352886292) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615707) (lf 8560136003903971360780) (lf 8389615707) (lf 8389615707))) (node (node (lf 86322065875085) (lf 7084234350616960499728) (lf 86322065875085) (lf 86322065875085)) (node (lf 11658900736126696718364) (lf 1116988373153185838) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1876163) (lf 860290895269298232) (lf 1876163) (lf 1876163)) (node (lf 1958111) (lf 8707745989688981749780) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13356032135) (lf 3227955) (lf 7231925411090868355114) (lf 13356032135)) (node (lf 1368103) (lf 83568521281560) (lf 1368103) (lf 1368103)) (node (lf 981897982089117834) (lf 1008923970718318668) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131957302051044) (lf 6936642379230459625480) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1224988445433233416) (lf 3342685) (lf 9002902921859335503928) (lf 1224988445433233416)) (node (lf 131954281660560) (lf 837755298235498524) (lf 131954281660560) (lf 131954281660560)) (node (lf 7852433429) (lf 666609717040283660) (lf 7852433429) (lf 7852433429)) (node (lf 68727329169461) (lf 8560199052099731406856) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14429905047) (lf 1116982328255512604) (lf 8707908158857985982556) (lf 14429905047)) (node (lf 66524279136281) (lf 138550948364346) (lf 66524279136281) (lf 66524279136281)) (node (lf 51133398229021) (lf 990882084351082532) (lf 51133398229021) (lf 51133398229021)) (node (lf 68726792364093) (lf 9002920912068589207564) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6936696433977169445004) (lf 117657408552976) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1564859) (lf 1080969471201902644) (lf 1564859) (lf 1564859)) (node (lf 7315693605) (lf 945860937725395004) (lf 7315693605) (lf 7315693605)) (node (lf 17249050849) (lf 9003056024455457079316) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1204357) (lf 3244301) (lf 8560118002699601379364) (lf 1204357)) (node (lf 1564833) (lf 963849490866470928) (lf 1564833) (lf 1564833)) (node (lf 1630403) (lf 864791189114060854) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 1098986074036666436) (lf 16577798375) (lf 16577798375))) (node (node (lf 10403029131) (lf 3408193) (lf 7305739413381651562546) (lf 10403029131)) (node (lf 1515685) (lf 9298023787849274884120) (lf 1515685) (lf 1515685)) (node (lf 16040714439) (lf 1008926169741606996) (lf 16040714439) (lf 16040714439)) (node (lf 62129856946281) (lf 6936723444023752441864) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5570453523) (lf 3408241) (lf 8560181066288524214332) (lf 5570453523)) (node (lf 64325255864371) (lf 1080949679992766492) (lf 64325255864371) (lf 64325255864371)) (node (lf 794711) (lf 990868890211549196) (lf 794711) (lf 794711)) (node (lf 16712130775) (lf 6789140486433576091660) (lf 16712130775) (lf 16712130775))) (node (node (lf 828750302635278472) (lf 16912769148) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 67623924949035) (lf 123159127523406) (lf 67623924949035) (lf 67623924949035)) (node (lf 138553499295962) (lf 1098969576328912934) (lf 138553499295962) (lf 138553499295962)) (node (lf 139104664527037) (lf 6789203541226405904404) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4630618117) (lf 3473693) (lf 8560181053094384680996) (lf 4630618117)) (node (lf 6509830161) (lf 702645109854011416) (lf 6509830161) (lf 6509830161)) (node (lf 118211393151111) (lf 981886979388637242) (lf 118211393151111) (lf 118211393151111)) (node (lf 16712081641) (lf 1098989367538212938) (lf 16712081641) (lf 16712081641))) (node (node (lf 9887797112474035109892) (lf 3162443) (lf 8560181060790966075442) (lf 9887797112474035109892)) (node (lf 102816082649227) (lf 8265123213309972791320) (lf 102816082649227) (lf 102816082649227)) (node (lf 63227757748243) (lf 860268901815189512) (lf 63227757748243) (lf 63227757748243)) (node (lf 17248952557) (lf 9002812823478508863496) (lf 17248952557) (lf 17248952557))) (node (node (lf 46732801155093) (lf 3219847) (lf 8117477227315245695044) (lf 46732801155093)) (node (lf 64324987297813) (lf 123156980039726) (lf 64324987297813) (lf 64324987297813)) (node (lf 12691900407449786155032) (lf 860290892853379092) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 136905775456441) (lf 9002812825677532119052) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8043618171440365453450) (lf 117658683621460) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1548349) (lf 138553095848026) (lf 1548349) (lf 1548349)) (node (lf 17248821469) (lf 882810542271004722) (lf 17248821469) (lf 17248821469)) (node (lf 974959) (lf 9002839851673342902292) (lf 974959) (lf 974959)))) (node (node (node (lf 1543577607) (lf 3260711) (lf 7231952430489609371686) (lf 1543577607)) (node (lf 417827) (lf 119856968712216) (lf 417827) (lf 417827)) (node (lf 1477237857080344584) (lf 9150666030031676768320) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 9224444023324234301610) (lf 7231754255613330292744) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11745239183) (lf 3293523) (lf 8560136028093227171896) (lf 11745239183)) (node (lf 16040452267) (lf 136349911810076) (lf 16040452267) (lf 16040452267)) (node (lf 5704933397) (lf 909801897895477256) (lf 5704933397) (lf 5704933397)) (node (lf 16577880275) (lf 7305793433487435923464) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237015) (lf 10939990040) (lf 8707908146763358076998) (lf 1237015)) (node (lf 135801968418983) (lf 105565330604086) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029675162) (lf 860280998322323492) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599019) (lf 7748515293456293724172) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506572230797) (lf 85771570872336) (lf 121506572230797) (lf 121506572230797)) (node (lf 139101174472861) (lf 100061195714612) (lf 139101174472861) (lf 139101174472861)) (node (lf 1892515) (lf 909828286174543928) (lf 1892515) (lf 1892515)) (node (lf 2105473) (lf 7748542319452104507412) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1677860873) (lf 3391797) (lf 9002839863767970807850) (lf 1677860873)) (node (lf 10847144907794593103878) (lf 1116976278525083672) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 59928551710789) (lf 1117012562409111628) (lf 59928551710789) (lf 59928551710789)) (node (lf 1957999) (lf 7748299118475156291592) (lf 1957999) (lf 1957999))) (node (node (lf 9731956877) (lf 3473761) (lf 9002920936257845018680) (lf 9731956877)) (node (lf 32439150206995) (lf 8043645193033766928412) (lf 32439150206995) (lf 32439150206995)) (node (lf 64327135043605) (lf 747674510333100044) (lf 64327135043605) (lf 64327135043605)) (node (lf 112434676543674628493180980) (lf 8707854069482969071624) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1677893641) (lf 12215148598) (lf 1677893641) (lf 1677893641)) (node (lf 66524816023577) (lf 117660629778496) (lf 66524816023577) (lf 66524816023577)) (node (lf 53332555767837) (lf 1062939679261450276) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672121417788) (lf 8707854071681992327180) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8117414155484147122316) (lf 138548129792016) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11806208975238779568160) (lf 117653516156980) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15906709733) (lf 1044940129527726140) (lf 15906709733) (lf 15906709733)) (node (lf 17249018049) (lf 7305658340891777351716) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 1335431) (lf 3408145) (lf 7305757420083579682852) (lf 1335431)) (node (lf 1826971) (lf 927820693713305616) (lf 1826971) (lf 1826971)) (node (lf 5704884293) (lf 9150449851752004452406) (lf 5704884293) (lf 5704884293)) (node (lf 16040911015) (lf 990900776048754758) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624270987) (lf 3522881) (lf 7231970451485188653106) (lf 13624270987)) (node (lf 15637880997) (lf 1116976278525280280) (lf 15637880997) (lf 15637880997)) (node (lf 8781650092016033906830) (lf 1080987063388209236) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657386792662171752) (lf 7453250292487068925960) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14161191059) (lf 3506545) (lf 9002956967253887303740) (lf 14161191059)) (node (lf 29140480991253) (lf 8265123215508996046876) (lf 29140480991253) (lf 29140480991253)) (node (lf 712729) (lf 1062926485121916940) (lf 712729) (lf 712729)) (node (lf 16577781975) (lf 7453223273088327909388) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107144219) (lf 1116992774085738550) (lf 6107144219) (lf 6107144219)) (node (lf 138001394393267) (lf 14630469716) (lf 138001394393267) (lf 138001394393267)) (node (lf 138553297944732) (lf 882810541734133802) (lf 138553297944732) (lf 138553297944732)) (node (lf 9445872513900345131196) (lf 7453286327881157722132) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 9463472261) (lf 3408159) (lf 8560199067492894195748) (lf 9463472261)) (node (lf 12953329821) (lf 8855139800492854706200) (lf 12953329821) (lf 12953329821)) (node (lf 1035945575395639430) (lf 981890277923455040) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315742795) (lf 1098993770618060882) (lf 7315742795) (lf 7315742795))) (node (node (lf 702640716170477700) (lf 3293515) (lf 8117513246216660074546) (lf 702640716170477700)) (node (lf 837765199679471754) (lf 95667980976156) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 102158438020456222074355730) (lf 860278797419986952) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1974505) (lf 7453313342881852227592) (lf 1974505) (lf 1974505))) (node (node (lf 83418980840616371656237074) (lf 3473789) (lf 8117513256112264724548) (lf 83418980840616371656237074)) (node (lf 31339772796967) (lf 12482723892) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357961242) (lf 909832138022010900) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956185273) (lf 7453313345080875483148) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 51129237020685) (lf 1008923975214694486) (lf 51129237020685) (lf 51129237020685)) (node (lf 33539064504349) (lf 136355548954736) (lf 33539064504349) (lf 33539064504349)) (node (lf 942181) (lf 909832140035276850) (lf 942181) (lf 942181)) (node (lf 2105591) (lf 8560136008302017871892) (lf 2105591) (lf 2105591)))) (node (node (node (lf 9597689991) (lf 3244331) (lf 7305793449980110340134) (lf 9597689991)) (node (lf 1466531) (lf 138548666662936) (lf 1466531) (lf 1466531)) (node (lf 99739700883462732043010058) (lf 1008919572671742028) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13429734148749317144652) (lf 8559919828922833928200) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 11745222791) (lf 3359067) (lf 7453367412465659838520) (lf 11745222791)) (node (lf 8781505959233624260750) (lf 819740897712701468) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135158341) (lf 990866691188293640) (lf 64327135158341) (lf 64327135158341)) (node (lf 16309182643) (lf 8560172030501967134728) (lf 16309182643) (lf 16309182643))) (node (node (lf 10268893331) (lf 107212584878104) (lf 8560280153176907939914) (lf 10268893331)) (node (lf 9076653869361651826838) (lf 131953610063926) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555817045) (lf 860290893927120932) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846315707) (lf 9002893890470824935436) (lf 16846315707) (lf 16846315707))) (node (node (lf 121506840682645) (lf 8264843985735028801552) (lf 121506840682645) (lf 121506840682645)) (node (lf 1135012671898730652) (lf 1116992771199516724) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 8929278100447367282850) (lf 1062954527768805432) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067521) (lf 9002920916466635718676) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 10268778631) (lf 3424567) (lf 8117450191423830261802) (lf 10268778631)) (node (lf 15503581351) (lf 8855256894083166552088) (lf 15503581351) (lf 15503581351)) (node (lf 59928551710733) (lf 1135030259721961548) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449731119) (lf 9002677715489687502856) (lf 7449731119) (lf 7449731119))) (node (node (lf 88520417976457) (lf 3162467) (lf 8707854095871248138296) (lf 88520417976457)) (node (lf 92487031301390908245950482) (lf 963856087936237596) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 118211661586583) (lf 860288693293219852) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135043461982863588) (lf 6051198665889813790732) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 84626873552489231146975240) (lf 12886237248) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 106115288719513) (lf 136352327729216) (lf 106115288719513) (lf 106115288719513)) (node (lf 68725718556749) (lf 860285396503117862) (lf 68725718556749) (lf 68725718556749)) (node (lf 139105067245789) (lf 6567779561946705330196) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 270351) (lf 79170474770448) (lf 270351) (lf 270351)) (node (lf 11806492703664705568800) (lf 138546787221556) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16443613413) (lf 891820491177246788) (lf 16443613413) (lf 16443613413)) (node (lf 3162371) (lf 7453250307880231714852) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 90119) (lf 3293443) (lf 7453286336677250744356) (lf 90119)) (node (lf 188431) (lf 837748701165731856) (lf 188431) (lf 188431)) (node (lf 17248559289) (lf 138546787287092) (lf 17248559289) (lf 17248559289)) (node (lf 15369543845) (lf 945863680263340100) (lf 15369543845) (lf 15369543845))) (node (node (lf 1138699) (lf 3391803) (lf 8560199070791429079082) (lf 1138699)) (node (lf 1368229) (lf 864774696439644184) (lf 1368229) (lf 1368229)) (node (lf 12249124504285601153092) (lf 1080977167783460942) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040943823) (lf 7231862342004387381256) (lf 16040943823) (lf 16040943823))) (node (node (lf 1187981) (lf 3211625) (lf 7305793462074738245692) (lf 1187981)) (node (lf 1089973376620322978) (lf 927827290783072284) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1108007568553951382) (lf 891817738975625228) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 138555110105316) (lf 7748299120674179547148) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 101715631349909) (lf 14362632278) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953526425) (lf 14630469708) (lf 12953526425) (lf 12953526425)) (node (lf 105180088500219139439820828) (lf 891817740720455718) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 141304224719085) (lf 7748371182666264117268) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1089541) (lf 3277077) (lf 7453367401470543560740) (lf 1089541)) (node (lf 2214830097) (lf 1080943082922999824) (lf 2214830097) (lf 2214830097)) (node (lf 125357547602052) (lf 9150548930943806783542) (lf 125357547602052) (lf 125357547602052)) (node (lf 1908841) (lf 945866978798223434) (lf 1908841) (lf 1908841))) (node (node (lf 1155085) (lf 3293509) (lf 7305793456577180106802) (lf 1155085)) (node (lf 15637880969) (lf 1008889885857841176) (lf 15637880969) (lf 15637880969)) (node (lf 15034073232) (lf 8265123247394833252438) (lf 15034073232) (lf 15034073232)) (node (lf 16175194349) (lf 7231925392399170682888) (lf 16175194349) (lf 16175194349))) (node (node (lf 14161436819) (lf 3342709) (lf 9003074060844199149628) (lf 14161436819)) (node (lf 64325524332597) (lf 100067235512366) (lf 64325524332597) (lf 64325524332597)) (node (lf 991317) (lf 860278798225293332) (lf 991317) (lf 991317)) (node (lf 8121131113) (lf 9002758782482003574796) (lf 8121131113) (lf 8121131113))) (node (node (lf 12550643867) (lf 981890282822516800) (lf 12550643867) (lf 12550643867)) (node (lf 138001260109995) (lf 123159664394326) (lf 138001260109995) (lf 138001260109995)) (node (lf 778319) (lf 990885382885965866) (lf 778319) (lf 778319)) (node (lf 1056891) (lf 7231952420594004721684) (lf 1056891) (lf 1056891)))) (node (node (node (lf 11074117765) (lf 3195173) (lf 8707908128071660404772) (lf 11074117765)) (node (lf 12953329809) (lf 100065759117336) (lf 12953329809) (lf 12953329809)) (node (lf 860231) (lf 963875879145603136) (lf 860231) (lf 860231)) (node (lf 15906726091) (lf 1099005865245966440) (lf 15906726091) (lf 15906726091))) (node (node (lf 85771571798148) (lf 3408207) (lf 9003056040948131495986) (lf 85771571798148)) (node (lf 1433647) (lf 10469605404) (lf 1433647) (lf 1433647)) (node (lf 981902380672499858) (lf 828737104602660872) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986896947) (lf 9002839845076273135624) (lf 7986896947) (lf 7986896947))) (node (node (lf 86321931657349) (lf 3408255) (lf 8707854102468317904964) (lf 86321931657349)) (node (lf 93696104730989123407855654) (lf 14362001460) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138003542139083) (lf 990873288258060308) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153058410315186360) (lf 7231970430594467725324) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 85837127663781805736280076) (lf 83572547584016) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723839311901) (lf 95663149187118) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892581) (lf 1044932977064927282) (lf 1892581) (lf 1892581)) (node (lf 2056383) (lf 7748515297854340235284) (lf 2056383) (lf 2056383)))) (node (node (node (lf 13355835527) (lf 3457327) (lf 9003074048749571244070) (lf 13355835527)) (node (lf 10773348927598900822020) (lf 819738698689445912) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 120410416439435) (lf 136347495596108) (lf 120410416439435) (lf 120410416439435)) (node (lf 139104396091621) (lf 6272559592575707807752) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9346855575561) (lf 3244381) (lf 9002893914660080746552) (lf 9346855575561)) (node (lf 1974465) (lf 1080949679992504348) (lf 1974465) (lf 1974465)) (node (lf 6241820693) (lf 1098983321566609416) (lf 6241820693) (lf 6241820693)) (node (lf 68727597867061) (lf 8560181037701221892104) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14429642899) (lf 10940022812) (lf 9003002015344788996178) (lf 14429642899)) (node (lf 66524279136309) (lf 119859250413626) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718605909) (lf 909817291058266148) (lf 68725718605909) (lf 68725718605909)) (node (lf 2072701) (lf 8117477196528920117260) (lf 2072701) (lf 2072701))) (node (node (lf 121506572181645) (lf 9664299024) (lf 121506572181645) (lf 121506572181645)) (node (lf 516151) (lf 105558753935412) (lf 516151) (lf 516151)) (node (lf 7047258149) (lf 891816086688284732) (lf 7047258149) (lf 7047258149)) (node (lf 8657838145) (lf 8707854076080038838292) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211529) (lf 6936804524210208047140) (lf 77978150488493595035746308)) (node (lf 1319067) (lf 8855301925681393827856) (lf 1319067) (lf 1319067)) (node (lf 614467) (lf 1135030259721961524) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 1044942872669577284) (lf 7047274535) (lf 7047274535))) (node (node (lf 2885902347) (lf 3277117) (lf 9003074050948594499626) (lf 2885902347)) (node (lf 1368201) (lf 8265006119719660945432) (lf 1368201) (lf 1368201)) (node (lf 13893198023) (lf 1008923970718318676) (lf 13893198023) (lf 13893198023)) (node (lf 16040714415) (lf 8707601867903835865096) (lf 16040714415) (lf 16040714415))) (node (node (lf 1543675923) (lf 3342701) (lf 8560172059089269456956) (lf 1543675923)) (node (lf 33538930286643) (lf 963856087936303132) (lf 33538930286643) (lf 33538930286643)) (node (lf 712789) (lf 945860934504169484) (lf 712789) (lf 712789)) (node (lf 7986667575) (lf 6125057699778824273932) (lf 7986667575) (lf 7986667575))) (node (node (lf 720660063086346376) (lf 16107462768) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1116998273120780440) (lf 16912449612) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 123709890977949) (lf 1044940128051331110) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304224653501) (lf 7231871355800711905300) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 4630585349) (lf 3375389) (lf 8707745998485074772004) (lf 4630585349)) (node (lf 4362346521) (lf 85772107743256) (lf 4362346521) (lf 4362346521)) (node (lf 5839052807) (lf 1116994970222952506) (lf 5839052807) (lf 5839052807)) (node (lf 16712016103) (lf 1044946171204460618) (lf 16712016103) (lf 16712016103))) (node (node (lf 81000833945388945089052676) (lf 3293511) (lf 8560172053591711318066) (lf 81000833945388945089052676)) (node (lf 58827831894059) (lf 8265105198911463276568) (lf 58827831894059) (lf 58827831894059)) (node (lf 16107962512) (lf 9150593986731289870426) (lf 16107962512) (lf 16107962512)) (node (lf 1974511) (lf 8117369107938839773192) (lf 1974511) (lf 1974511))) (node (node (lf 46731190509587) (lf 3449251) (lf 8707755023276515573828) (lf 46731190509587)) (node (lf 33538661720085) (lf 113261375242286) (lf 33538661720085) (lf 33538661720085)) (node (lf 794649) (lf 860285395295158292) (lf 794649) (lf 794649)) (node (lf 113643749955258445950943288) (lf 6936777489418304241676) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12550627467) (lf 123151745384483) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150620029082) (lf 123159932829786) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827023) (lf 860288695843356722) (lf 1827023) (lf 1827023)) (node (lf 1007735) (lf 8117396136133673811988) (lf 1007735) (lf 1007735)))) (node (node (node (lf 13221798021) (lf 3326245) (lf 6789203551122010554406) (lf 13221798021)) (node (lf 303139) (lf 113259898847256) (lf 303139) (lf 303139)) (node (lf 565257) (lf 8265105220901695832128) (lf 565257) (lf 565257)) (node (lf 16846250187) (lf 6051162634893771505672) (lf 16846250187) (lf 16846250187))) (node (node (lf 5301985295) (lf 3195219) (lf 7453331383668640809016) (lf 5301985295)) (node (lf 11142328850567594819598) (lf 119857237147676) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6241820755) (lf 891817738707189768) (lf 6241820755) (lf 6241820755)) (node (lf 16846332147) (lf 8560136001704948105224) (lf 16846332147) (lf 16846332147))) (node (node (lf 83572884127876) (lf 1335363) (lf 9003074065242245660740) (lf 83572884127876)) (node (lf 135802102669491) (lf 16643981364) (lf 135802102669491) (lf 135802102669491)) (node (lf 120410684874907) (lf 1062930883168428052) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615675) (lf 8707709956493916209164) (lf 8389615675) (lf 8389615675))) (node (node (lf 103914386186389) (lf 684626313297985552) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557187741) (lf 9150593962542034059310) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876131) (lf 882806686598291512) (lf 1876131) (lf 1876131)) (node (lf 1958079) (lf 9002893894868871446548) (lf 1958079) (lf 1958079)))) (node (node (node (lf 7305658333200028598407) (lf 3277107) (lf 7231952432688632627242) (lf 7305658333200028598407)) (node (lf 30239724199943) (lf 963853888912785432) (lf 30239724199943) (lf 30239724199943)) (node (lf 1053955576127045770) (lf 1080981565829988428) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 138554573168874) (lf 7231790284410349322248) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 1224996691971784716) (lf 3318163) (lf 8117477220718175928376) (lf 1224996691971784716)) (node (lf 1466419) (lf 8855274910680699322396) (lf 1466419) (lf 1466419)) (node (lf 64327672045637) (lf 860277698176778252) (lf 64327672045637) (lf 64327672045637)) (node (lf 112434676557187077582389332) (lf 8707773004689676255240) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 7896026202252887867526) (lf 11678277678) (lf 9003074085033454960744) (lf 7896026202252887867526)) (node (lf 35737953542169) (lf 12885524544) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725718605853) (lf 1044940127917113380) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658419804) (lf 8560235083095773691916) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8117288054694580748428) (lf 123154966773776) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564855) (lf 1116998268757737524) (lf 1564855) (lf 1564855)) (node (lf 7852564549) (lf 990896933999181884) (lf 7852564549) (lf 7852564549)) (node (lf 17249050817) (lf 9003074038853966594068) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1335429) (lf 3293453) (lf 8707691955289546227748) (lf 1335429)) (node (lf 1269911) (lf 1008885487811264528) (lf 1269911) (lf 1269911)) (node (lf 1663171) (lf 864791189650931766) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 1098986069003329604) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476770955) (lf 3440961) (lf 8560118010396182773810) (lf 11476770955)) (node (lf 1351817) (lf 83568521478168) (lf 1351817) (lf 1351817)) (node (lf 13893165199) (lf 1080983764853276756) (lf 13893165199) (lf 13893165199)) (node (lf 70926084186217) (lf 6789167505832317108232) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10134659219) (lf 3441009) (lf 8560199080687033729084) (lf 10134659219)) (node (lf 33538661834789) (lf 1116978477548601372) (lf 33538661834789) (lf 33538661834789)) (node (lf 8120967255) (lf 1044940126306500620) (lf 8120967255) (lf 8120967255)) (node (lf 16712130743) (lf 6936714439023520940044) (lf 16712130743) (lf 16712130743))) (node (node (lf 828750302635262088) (lf 5637570595) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 94905178124558541550665754) (lf 136353267253326) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123160135155868) (lf 860285396771553322) (lf 123160135155868) (lf 123160135155868)) (node (lf 139104664395965) (lf 6936777493816350752788) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 2483200005) (lf 3490077) (lf 8707755005684329529380) (lf 2483200005)) (node (lf 6510092321) (lf 702645110390882328) (lf 6510092321) (lf 6510092321)) (node (lf 1035945575865442498) (lf 1008908577555513402) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1117024664621465828) (lf 1044950575089516626) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 9887797112474236461060) (lf 3195211) (lf 9002902918560800620594) (lf 9887797112474236461060)) (node (lf 129205167055019) (lf 8855446045267516456984) (lf 129205167055019) (lf 129205167055019)) (node (lf 102158438020456222141603906) (lf 666607518017028104) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 17248952557) (lf 6936804508817045258248) (lf 17248952557) (lf 17248952557))) (node (node (lf 46732801187861) (lf 3375485) (lf 8560199085085080240196) (lf 46732801187861)) (node (lf 93091568025198314593337380) (lf 136351119769646) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1794139) (lf 882810540257738772) (lf 1794139) (lf 1794139)) (node (lf 141303956283625) (lf 6936804511016068513804) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1286173) (lf 123156241842260) (lf 1286173) (lf 1286173)) (node (lf 35738222026805) (lf 131956428636256) (lf 35738222026805) (lf 35738222026805)) (node (lf 15101304993) (lf 882803389875388466) (lf 15101304993) (lf 15101304993)) (node (lf 909407) (lf 7231970434992514236436) (lf 909407) (lf 909407)))) (node (node (node (lf 2617319431) (lf 3309863) (lf 7231970444888118886438) (lf 2617319431)) (node (lf 1351843) (lf 123155503644696) (lf 1351843) (lf 1351843)) (node (lf 1663051) (lf 113255335444556) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 7305541231908302716936) (lf 1941613) (lf 1941613))) (node (node (lf 13892722831) (lf 3342675) (lf 8707709980683172020280) (lf 13892722831)) (node (lf 11745419407) (lf 138548935098396) (lf 11745419407) (lf 11745419407)) (node (lf 51132995625029) (lf 945860934235734024) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880243) (lf 7453367386077380771848) (lf 16577880243) (lf 16577880243))) (node (node (lf 3691192343) (lf 13087473688) (lf 9003056051943247773766) (lf 3691192343)) (node (lf 7010591510958326464662) (lf 12214435894) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029609626) (lf 765702102982148132) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599003) (lf 8117450174931155845132) (lf 16980599003) (lf 16980599003))) (node (node (lf 121508719730843) (lf 702640710196887568) (lf 121508719730843) (lf 121508719730843)) (node (lf 105565801365660) (lf 963870381587218484) (lf 105565801365660) (lf 105565801365660)) (node (lf 1990891) (lf 945860937456959544) (lf 1990891) (lf 1990891)) (node (lf 8658067577) (lf 8117477200926966628372) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 9739988966106397196292) (lf 3424565) (lf 8560136020396645777450) (lf 9739988966106397196292)) (node (lf 10847144912192639614982) (lf 7084369463003828371480) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 42336231399437) (lf 1135026961187029068) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211023) (lf 8117233999950018412552) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731956877) (lf 3490145) (lf 8117513249515194957880) (lf 9731956877)) (node (lf 63225878454323) (lf 8265006121918684200988) (lf 63225878454323) (lf 63225878454323)) (node (lf 1761367) (lf 860280996711710732) (lf 1761367) (lf 1761367)) (node (lf 112434676557187076642734132) (lf 8707908112678497615880) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 3825410069) (lf 12214362166) (lf 3825410069) (lf 3825410069)) (node (lf 11511308765289750364184) (lf 119859653066816) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 68725987057741) (lf 1098983323445657636) (lf 68725987057741) (lf 68725987057741)) (node (lf 114852565098911132447113276) (lf 8707908114877520871436) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8117414157133615890572) (lf 819734300642934800) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11806492703664705601592) (lf 119852807847988) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16443580645) (lf 1062954528037240892) (lf 16443580645) (lf 16443580645)) (node (lf 17248952545) (lf 8707610890496253411364) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1204363) (lf 3457297) (lf 8117414159328276348964) (lf 1204363)) (node (lf 1237135) (lf 8043708236831480463376) (lf 1237135) (lf 1237135)) (node (lf 6778691653) (lf 100061195894838) (lf 6778691653) (lf 6778691653)) (node (lf 16577781959) (lf 1044943978019749958) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476885643) (lf 3547567) (lf 7305757427780161077298) (lf 11476885643)) (node (lf 15637717129) (lf 927825091759816728) (lf 15637717129) (lf 15637717129)) (node (lf 16175079631) (lf 1117015860944044116) (lf 16175079631) (lf 16175079631)) (node (lf 1657395039200723052) (lf 8560054936911655288840) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 12013723795) (lf 3539313) (lf 8560280145480326545468) (lf 12013723795)) (node (lf 64324987412517) (lf 9298140883638609985564) (lf 64324987412517) (lf 64324987412517)) (node (lf 8120885273) (lf 1098983321835044876) (lf 8120885273) (lf 8120885273)) (node (lf 16577781943) (lf 8560027917512914272268) (lf 16577781943) (lf 16577781943))) (node (node (lf 3959644179) (lf 105564055633984) (lf 3959644179) (lf 3959644179)) (node (lf 103916399583387) (lf 15033172052) (lf 103916399583387) (lf 103916399583387)) (node (lf 138553499295900) (lf 882798991828877354) (lf 138553499295900) (lf 138553499295900)) (node (lf 9445872513900345000124) (lf 7748434233061047418900) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 10000343173) (lf 3440927) (lf 8707773020082839044132) (lf 10000343173)) (node (lf 15100813469) (lf 9150287705672744402968) (lf 15100813469) (lf 15100813469)) (node (lf 8486466157489704943750) (lf 1008911876090331200) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742763) (lf 1044956066809110620) (lf 7315742763) (lf 7315742763))) (node (node (lf 702640716170477700) (lf 3342667) (lf 8560235103986494619698) (lf 702640716170477700)) (node (lf 1053944579064422562) (lf 10469408796) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 133605361377491) (lf 860280996443275272) (lf 133605361377491) (lf 133605361377491)) (node (lf 2105585) (lf 7748461248061741924360) (lf 2105585) (lf 2105585))) (node (node (lf 83418980840614172431630340) (lf 3506557) (lf 8560235113882099269700) (lf 83418980840614172431630340)) (node (lf 31339772698647) (lf 12885426228) (lf 31339772698647) (lf 31339772698647)) (node (lf 104576584825608357357895706) (lf 909808494965243924) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058410315284712) (lf 8117396131735627300876) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 51131384569877) (lf 1080981569252753494) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860085) (lf 138554572243056) (lf 68723570860085) (lf 68723570860085)) (node (lf 876647) (lf 909824987639660594) (lf 876647) (lf 876647)) (node (lf 2105583) (lf 8707709960891962720276) (lf 2105583) (lf 2105583)))) (node (node (node (lf 10134560903) (lf 3260715) (lf 7748515307749944885286) (lf 10134560903)) (node (lf 1351717) (lf 7084333434206809341976) (lf 1351717) (lf 1351717)) (node (lf 99740291179273090748661770) (lf 117653516222540) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13429788193594314408012) (lf 8707493781512778776584) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 13892706439) (lf 3391835) (lf 7748515317645549535288) (lf 13892706439)) (node (lf 1581231) (lf 837755296490618908) (lf 1581231) (lf 1581231)) (node (lf 46734814781461) (lf 1044940126038065160) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007157) (lf 8707745983091911983112) (lf 2007157) (lf 2007157))) (node (node (lf 10268893319) (lf 107212584943640) (lf 8707854105766852788298) (lf 10268893319)) (node (lf 9076653868811560468630) (lf 136351656640566) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555817037) (lf 882810541331480612) (lf 53332555817037) (lf 53332555817037)) (node (lf 16846250203) (lf 8117459182130410602508) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914654638221) (lf 95667175669776) (lf 103914654638221) (lf 103914654638221)) (node (lf 138551150198940) (lf 102260219002932) (lf 138551150198940) (lf 138551150198940)) (node (lf 1876069) (lf 1062950674377728056) (lf 1876069) (lf 1876069)) (node (lf 8658034801) (lf 8117513229723985657876) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 9731907717) (lf 3522871) (lf 8560172049193664806954) (lf 9731907717)) (node (lf 12282290311) (lf 9150404799263056248856) (lf 12282290311) (lf 12282290311)) (node (lf 59929625468997) (lf 1135043453861691468) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194347) (lf 6272631650169745866760) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731940489) (lf 3228003) (lf 9003002001051137835064) (lf 9731940489)) (node (lf 92487031319405306755432466) (lf 981870486714155036) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 135804116164759) (lf 828739303625916428) (lf 135804116164759) (lf 135804116164759)) (node (lf 1135043461982863588) (lf 6789068428839538032652) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 84122774184073) (lf 1335372) (lf 84122774184073) (lf 84122774184073)) (node (lf 136902151184567) (lf 138551351017536) (lf 136902151184567) (lf 136902151184567)) (node (lf 51132995575837) (lf 860288695038050342) (lf 51132995575837) (lf 51132995575837)) (node (lf 139105067245757) (lf 6789140490831622602772) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 778273) (lf 7084369458605781860368) (lf 778273) (lf 778273)) (node (lf 12953559225) (lf 117653516222516) (lf 12953559225) (lf 12953559225)) (node (lf 15906676933) (lf 891820484734795844) (lf 15906676933) (lf 15906676933)) (node (lf 3187075) (lf 6789203550022498926628) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 155655) (lf 3318163) (lf 8560090981101837107236) (lf 155655)) (node (lf 778263) (lf 864770298393133072) (lf 778263) (lf 778263)) (node (lf 9445602264933595545760) (lf 1008923970718318644) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9003074085041038983332) (lf 990899682979577924) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1006739467) (lf 3440955) (lf 8707773023381373927466) (lf 1006739467)) (node (lf 11208532105) (lf 864774696976515096) (lf 11208532105) (lf 11208532105)) (node (lf 1695823) (lf 1135020364117213262) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 7305649318299359805448) (lf 16040943791) (lf 16040943791))) (node (node (lf 1187977) (lf 3178861) (lf 7453367414664683094076) (lf 1187977)) (node (lf 1089971177395601554) (lf 7896134290838605381660) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1108007568553853078) (lf 891789698409218060) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023543) (lf 8559955859918876213260) (lf 2023543) (lf 2023543))) (node (node (lf 101715094446217) (lf 14362894422) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711688377) (lf 15033172044) (lf 16711688377) (lf 16711688377)) (node (lf 105181121531399715726983196) (lf 909832139229970470) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 141304224719069) (lf 8560027921910960783380) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 872488965) (lf 3293461) (lf 7748515306650433257508) (lf 872488965)) (node (lf 4362346525) (lf 1134986279256752144) (lf 4362346525) (lf 4362346525)) (node (lf 125357547602052) (lf 864793388674187322) (lf 125357547602052) (lf 125357547602052)) (node (lf 8121098345) (lf 990902981514461258) (lf 8121098345) (lf 8121098345))) (node (node (lf 42333143932939) (lf 3342661) (lf 7453367409167124955186) (lf 42333143932939)) (node (lf 1044936279761125512) (lf 1080947480969510936) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 16107815056) (lf 8855446079352376918102) (lf 16107815056) (lf 16107815056)) (node (lf 16175194349) (lf 7305712368694143107080) (lf 16175194349) (lf 16175194349))) (node (node (lf 7748434236364146507923) (lf 3252619) (lf 7453376426261984362564) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 102266258800686) (lf 31339638464533) (lf 31339638464533)) (node (lf 696345) (lf 747678908379611156) (lf 696345) (lf 696345)) (node (lf 66528306077753) (lf 7231889365801174908940) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14698127515) (lf 1116998271643877440) (lf 14698127515) (lf 14698127515)) (node (lf 138001260109979) (lf 131955757547606) (lf 138001260109979) (lf 138001260109979)) (node (lf 1843423) (lf 1044940128319766570) (lf 1843423) (lf 1843423)) (node (lf 1056887) (lf 7305739396888977145876) (lf 1056887) (lf 1056887)))) (node (node (node (lf 13221601413) (lf 3227941) (lf 9003056033251550101540) (lf 13221601413)) (node (lf 15100813457) (lf 102264782405656) (lf 15100813457) (lf 15100813457)) (node (lf 581641) (lf 981890277923520576) (lf 581641) (lf 581641)) (node (lf 15906726059) (lf 1099005860212703327) (lf 15906726059) (lf 15906726059))) (node (node (lf 1171471) (lf 3490127) (lf 9003074055346641010738) (lf 1171471)) (node (lf 25841409253391) (lf 113260167282716) (lf 25841409253391) (lf 25841409253391)) (node (lf 1089988771729391762) (lf 860290892048072712) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8255332403) (lf 7231970428395444469768) (lf 8255332403) (lf 8255332403))) (node (node (lf 702645114753925252) (lf 3473791) (lf 9003002007648207601732) (lf 702645114753925252)) (node (lf 93696104730989123407855638) (lf 14630469684) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733373595) (lf 1044940126843371540) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153058410180968632) (lf 7453331359479384997900) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 85837127663780156267462668) (lf 684626311687372816) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723570810909) (lf 1008901980485484590) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925349) (lf 1062954527366152242) (lf 1925349) (lf 1925349)) (node (lf 2023663) (lf 8117450179329202356244) (lf 2023663) (lf 2023663)))) (node (node (node (lf 11208417415) (lf 3506479) (lf 6789203553321033809962) (lf 11208417415)) (node (lf 10773348927598900822020) (lf 864774695634239512) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 129206509461643) (lf 138546787287116) (lf 129206509461643) (lf 129206509461643)) (node (lf 1135039063399416036) (lf 6567707497755597504520) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 18143082815497) (lf 3277149) (lf 8560181064089500958776) (lf 18143082815497)) (node (lf 1974417) (lf 1134992876326256668) (lf 1974417) (lf 1974417)) (node (lf 7852433477) (lf 1098953083654496264) (lf 7852433477) (lf 7852433477)) (node (lf 66528305913909) (lf 8707754990291166740488) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12282159239) (lf 864780749122306076) (lf 8707908153360427843666) (lf 12282159239)) (node (lf 35737953558553) (lf 123157785346106) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398294557) (lf 945860936114782244) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727329366109) (lf 8560199054298754662412) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121508719730837) (lf 113259361976336) (lf 121508719730837) (lf 121508719730837)) (node (lf 516143) (lf 963875879145439284) (lf 516143) (lf 516143)) (node (lf 7852630117) (lf 909832140706365500) (lf 7852630117) (lf 7852630117)) (node (lf 17249050873) (lf 9003001981259928535060) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1106053) (lf 3293449) (lf 7231952429390097743908) (lf 1106053)) (node (lf 1319063) (lf 9150449830861283524624) (lf 1319063) (lf 1319063)) (node (lf 680003) (lf 837769591886659638) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 1062957277017636932) (lf 6912794663) (lf 6912794663))) (node (node (lf 5033517067) (lf 3350935) (lf 6936804531906789441586) (lf 5033517067)) (node (lf 1908903) (lf 8855301930079440338968) (lf 1908903) (lf 1908903)) (node (lf 16040714443) (lf 1080981565829988436) (lf 16040714443) (lf 16040714443)) (node (lf 8855513644349823500462) (lf 9002749773083725561864) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3422724115) (lf 3285391) (lf 8707746011679214305340) (lf 3422724115)) (node (lf 31339638579237) (lf 981870486714220572) (lf 31339638579237) (lf 31339638579237)) (node (lf 8120885333) (lf 945832893937762316) (lf 8120885333) (lf 8120885333)) (node (lf 16712130803) (lf 6272631652368769122316) (lf 16712130803) (lf 16712130803))) (node (node (lf 828750302635278484) (lf 16644333688) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1531963) (lf 13825114190) (lf 1531963) (lf 1531963)) (node (lf 139103053766813) (lf 1062954526560845862) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224522429) (lf 7748380189865518874644) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1409392645) (lf 3391773) (lf 9002893903664964468772) (lf 1409392645)) (node (lf 6509830169) (lf 702645108243398680) (lf 6509830169) (lf 6509830169)) (node (lf 98531217821735768159698950) (lf 7896134307331279798330) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136905372803301) (lf 1062960575552520266) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9887797105876965343236) (lf 3342663) (lf 8707746006181656166450) (lf 9887797105876965343236)) (node (lf 10994736874783047434250) (lf 8855401009271242670104) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1728595) (lf 860264503768612872) (lf 1728595) (lf 1728595)) (node (lf 16175177961) (lf 8560090965708674318344) (lf 16175177961) (lf 16175177961))) (node (node (lf 29139004497941) (lf 3539321) (lf 9002902928456405270596) (lf 29139004497941)) (node (lf 64325524299813) (lf 11677630510) (lf 64325524299813) (lf 64325524299813)) (node (lf 8120967193) (lf 801722103908155412) (lf 8120967193) (lf 8120967193)) (node (lf 136905775554793) (lf 7231925394598193938444) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14698111115) (lf 123156241842252) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150619963546) (lf 131956025983066) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843297) (lf 860290894866645042) (lf 1843297) (lf 1843297)) (node (lf 1007727) (lf 8560117993903508357140) (lf 1007727) (lf 1007727)))) (node (node (node (lf 7231862348606289805445) (lf 3162407) (lf 6936777503711955402790) (lf 7231862348606289805445)) (node (lf 319523) (lf 10201235480) (lf 319523) (lf 319523)) (node (lf 7046995977) (lf 9150548936441364922432) (lf 7046995977) (lf 7046995977)) (node (lf 16846250155) (lf 6789032397843495747592) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731956875) (lf 3227987) (lf 7748479288848530505784) (lf 9731956875)) (node (lf 11745452199) (lf 123155772080156) (lf 11745452199) (lf 11745452199)) (node (lf 5704933445) (lf 891787499385962504) (lf 5704933445) (lf 5704933445)) (node (lf 16443662547) (lf 8707709954294892953608) (lf 16443662547) (lf 16443662547))) (node (node (lf 85771907383428) (lf 10939924496) (lf 8560235114981610897478) (lf 85771907383428)) (node (lf 135802102669479) (lf 16912449588) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675210) (lf 1098983322371915796) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255135803) (lf 7305793435686459179020) (lf 8255135803) (lf 8255135803))) (node (node (lf 121506572230805) (lf 684626313834856464) (lf 121506572230805) (lf 121506572230805)) (node (lf 139101174472891) (lf 837769590141796404) (lf 139101174472891) (lf 139101174472891)) (node (lf 1925351) (lf 882810542673657912) (lf 1925351) (lf 1925351)) (node (lf 1827007) (lf 8560181044298291658772) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1122313) (lf 3309875) (lf 7453313361573549899818) (lf 1122313)) (node (lf 56628540203047) (lf 1008889885857579032) (lf 56628540203047) (lf 56628540203047)) (node (lf 1053962173196812426) (lf 1135024762163740748) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 138554371817700) (lf 7305577260705321746440) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1224996691971784712) (lf 3375457) (lf 8560199078488010473528) (lf 1224996691971784712)) (node (lf 32439284441139) (lf 864776895462899740) (lf 32439284441139) (lf 32439284441139)) (node (lf 51132995510293) (lf 738667311078342668) (lf 51132995510293) (lf 51132995510293)) (node (lf 112434676557187077582258228) (lf 8560235080896750436360) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1253401) (lf 1335348) (lf 1253401) (lf 1253401)) (node (lf 66524816023605) (lf 113262583201856) (lf 66524816023605) (lf 66524816023605)) (node (lf 53332555767885) (lf 1044925280483532836) (lf 53332555767885) (lf 53332555767885)) (node (lf 114852675792889672658419772) (lf 9002956940865608237068) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8117414157133615939732) (lf 131951059927056) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564847) (lf 1135012667535654964) (lf 1564847) (lf 1564847)) (node (lf 7852564517) (lf 990895278490615868) (lf 7852564517) (lf 7852564517)) (node (lf 17249018097) (lf 6272640672762163413028) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1138823) (lf 3326221) (lf 9002839860469435924516) (lf 1138823)) (node (lf 1269903) (lf 1116971880478769168) (lf 1269903) (lf 1269903)) (node (lf 1728707) (lf 8265006136212335362102) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 909835982755938374) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624254603) (lf 3473729) (lf 8707691962986127622194) (lf 13624254603)) (node (lf 1908901) (lf 981868287690899480) (lf 1908901) (lf 1908901)) (node (lf 16040714383) (lf 1117012562409111636) (lf 16040714383) (lf 16040714383)) (node (lf 13577380161132323242088) (lf 7231889363602151653384) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10403094675) (lf 3457393) (lf 8707773033276978577468) (lf 10403094675)) (node (lf 33538661834773) (lf 1134992876326518812) (lf 33538661834773) (lf 33538661834773)) (node (lf 6510272537) (lf 1044912086343999500) (lf 6510272537) (lf 6510272537)) (node (lf 16577880279) (lf 7231862344203410636812) (lf 16577880279) (lf 16577880279))) (node (node (lf 1269787) (lf 864791194952532022) (lf 1269787) (lf 1269787)) (node (lf 103916399648939) (lf 138552290541646) (lf 103916399648939) (lf 103916399648939)) (node (lf 1135030266232520860) (lf 860288695306485802) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139104127525053) (lf 7231925398996240449556) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 4630683653) (lf 3522845) (lf 9002902910864219226148) (lf 4630683653)) (node (lf 10805813401) (lf 7895909108658213191704) (lf 10805813401) (lf 10805813401)) (node (lf 963883583311200390) (lf 105558754033728) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1925227) (lf 1044950569250971730) (lf 1925227) (lf 1925227))) (node (node (lf 86321394720907) (lf 3244363) (lf 8560199075189475590194) (lf 86321394720907)) (node (lf 129204361715851) (lf 9150593950447406153752) (lf 129204361715851) (lf 129204361715851)) (node (lf 102158438002440724053245970) (lf 860277697908342792) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1974509) (lf 7231952413996934955016) (lf 1974509) (lf 1974509))) (node (node (lf 83417800140907063963435012) (lf 3391869) (lf 8707773037675025088580) (lf 83417800140907063963435012)) (node (lf 93091568025198314593337364) (lf 138550143057966) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51133398278219) (lf 882786897200971796) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956283577) (lf 7231952416195958210572) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 18143888187405) (lf 131952334995540) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738222026781) (lf 136354475212896) (lf 35738222026781) (lf 35738222026781)) (node (lf 1153045214564941984) (lf 1004410480989077554) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 115457138689183988937637950) (lf 7305757411287486660628) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4764803079) (lf 3326247) (lf 7305757421183091310630) (lf 4764803079)) (node (lf 1368227) (lf 131951596797976) (lf 1368227) (lf 1368227)) (node (lf 50033081294923) (lf 963883575726948428) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727060930637) (lf 7453115184498247565320) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11745222795) (lf 3277145) (lf 9002857885863061717048) (lf 11745222795)) (node (lf 16040452263) (lf 783712100559470620) (lf 16040452263) (lf 16040452263)) (node (lf 64327672045651) (lf 945830694914506760) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315731) (lf 7748515291257270468616) (lf 16846315731) (lf 16846315731))) (node (node (lf 5838675991) (lf 864780748853870616) (lf 8560235117180634153034) (lf 5838675991)) (node (lf 9076653869361651925158) (lf 12214501430) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956382669815962) (lf 860285396368900132) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980598971) (lf 8560172032700990390284) (lf 16980598971) (lf 16980598971))) (node (node (lf 88521223348365) (lf 7084252365015470014480) (lf 88521223348365) (lf 88521223348365)) (node (lf 138551351550138) (lf 1008906378532012084) (lf 138551351550138) (lf 138551351550138)) (node (lf 1925283) (lf 990896933730746424) (lf 1925283) (lf 1925283)) (node (lf 8658067569) (lf 8560199058696801173524) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 84122371432583) (lf 3359031) (lf 7305793452179133595690) (lf 84122371432583)) (node (lf 12282355879) (lf 819738700702728216) (lf 12282355879) (lf 12282355879)) (node (lf 59929625469003) (lf 1080987063388209228) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584210991) (lf 8559955857719852957704) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956873) (lf 3514795) (lf 9002956965054864048184) (lf 9731956873)) (node (lf 32439284424723) (lf 9150449837458353291292) (lf 32439284424723) (lf 32439284424723)) (node (lf 5839151175) (lf 765688908842614796) (lf 5839151175) (lf 5839151175)) (node (lf 139104933028083) (lf 9003056017858387312648) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 31338296188937) (lf 12483584058) (lf 31338296188937) (lf 31338296188937)) (node (lf 11511308769138242387992) (lf 123158187999296) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 53332555702301) (lf 1098968476817285156) (lf 53332555702301) (lf 53332555702301)) (node (lf 114852675792886373586534460) (lf 9003056020057410568204) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 270363) (lf 864770297587728400) (lf 270363) (lf 270363)) (node (lf 96718788228421268288241696) (lf 123151745384500) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638241477) (lf 1062952873400983612) (lf 15638241477) (lf 15638241477)) (node (lf 17248952513) (lf 6789167521225479897124) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1335435) (lf 3490065) (lf 8560136017098110894116) (lf 1335435)) (node (lf 1564823) (lf 963849490866536464) (lf 1564823) (lf 1564823)) (node (lf 97926681115943859833552900) (lf 1116992771199696950) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781927) (lf 1044943972181205062) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624369291) (lf 3178821) (lf 8117414167024857743410) (lf 13624369291)) (node (lf 1515657) (lf 8265069170114444247064) (lf 1515657) (lf 1515657)) (node (lf 15101190289) (lf 1135030259721961556) (lf 15101190289) (lf 15101190289)) (node (lf 1657395039200723048) (lf 9002776794681489833992) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 14161207443) (lf 3178869) (lf 8707854098070271393852) (lf 14161207443)) (node (lf 64324987412501) (lf 9150593952646429409308) (lf 64324987412501) (lf 64324987412501)) (node (lf 794709) (lf 1098955282677751820) (lf 794709) (lf 794709)) (node (lf 16577650871) (lf 8707601870102859120652) (lf 16577650871) (lf 16577650871))) (node (node (lf 6107389979) (lf 107215269232704) (lf 6107389979) (lf 6107389979)) (node (lf 138001394393259) (lf 16107044948) (lf 138001394393259) (lf 138001394393259)) (node (lf 794719) (lf 891806191083634730) (lf 794719) (lf 794719)) (node (lf 9445872513899808129212) (lf 8560090972305744085012) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11074084997) (lf 3473695) (lf 9002956954059747770404) (lf 11074084997)) (node (lf 10805780625) (lf 9297861658262689251352) (lf 10805780625) (lf 10805780625)) (node (lf 581701) (lf 1116998268757835840) (lf 581701) (lf 581701)) (node (lf 7181262891) (lf 1062970465587028060) (lf 7181262891) (lf 7181262891))) (node (node (lf 79174300680324) (lf 3391821) (lf 9002956961756329164850) (lf 79174300680324)) (node (lf 1053937981793255562) (lf 100066027552796) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 120410953375891) (lf 860285394489851912) (lf 120410953375891) (lf 120410953375891)) (node (lf 1990771) (lf 8117396129536604045320) (lf 1990771) (lf 1990771))) (node (node (lf 83418980840616371454885892) (lf 3539325) (lf 8707809066472044118084) (lf 83418980840616371454885892)) (node (lf 65424767508519) (lf 622644) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510733439179) (lf 945860935041040404) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445854497302812360888) (lf 8560117989505461846028) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 51131384569869) (lf 1008926169741606947) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570860061) (lf 138555109113976) (lf 68723570860061) (lf 68723570860061)) (node (lf 942183) (lf 990896933328093234) (lf 942183) (lf 942183)) (node (lf 2105535) (lf 9002857866071852417044) (lf 2105535) (lf 2105535)))) (node (node (node (lf 11208302727) (lf 3309867) (lf 8560172046994641551398) (lf 11208302727)) (node (lf 1315079680977813508) (lf 783709903683698712) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 99740291233316286277107722) (lf 119852807913548) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13429788191944845590604) (lf 9002641686692668473352) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 13892968591) (lf 3473755) (lf 8117450199120411656248) (lf 13892968591)) (node (lf 1433745) (lf 864776894657495068) (lf 1433745) (lf 1433745)) (node (lf 64327135158293) (lf 1044909887320743944) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329415253) (lf 9002893888271801679880) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12282175639) (lf 1080953530968047640) (lf 8707908148962381332554) (lf 12282175639)) (node (lf 1515577) (lf 105565599039546) (lf 1515577) (lf 1515577)) (node (lf 68725987057755) (lf 882795693293994020) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846250171) (lf 8560181039900245147660) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506840682637) (lf 9664102416) (lf 121506840682637) (lf 121506840682637)) (node (lf 138551351550108) (lf 1080966172666970164) (lf 138551351550108) (lf 138551351550108)) (node (lf 7315726437) (lf 1098983324787834936) (lf 7315726437) (lf 7315726437)) (node (lf 8658034753) (lf 8560235087493820203028) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 10268778629) (lf 3211577) (lf 8707746001783609655338) (lf 10268778629)) (node (lf 15503646887) (lf 9297978751853001097240) (lf 15503646887) (lf 15503646887)) (node (lf 51132458639373) (lf 963883575726997582) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194343) (lf 6567779555349635563528) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731940489) (lf 3260771) (lf 8707908139066776682552) (lf 9731940489)) (node (lf 102816619585683) (lf 1008892084881031196) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804116066455) (lf 860290892316508172) (lf 135804116066455) (lf 135804116066455)) (node (lf 138555110105330) (lf 6936642381429482881036) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 101715094462613) (lf 13825761358) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416639129) (lf 13825065036) (lf 12416639129) (lf 12416639129)) (node (lf 68725718556701) (lf 860290894061338662) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067180253) (lf 6936714443421567451156) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 221207) (lf 819734302119346192) (lf 221207) (lf 221207)) (node (lf 12953559201) (lf 119852807913524) (lf 12953559201) (lf 12953559201)) (node (lf 15906676901) (lf 909834889686761540) (lf 15906676901) (lf 15906676901)) (node (lf 3195139) (lf 6936777502612443775012) (lf 3195139) (lf 3195139)))))))
set_option maxRecDepth 524288 in
private def p36543 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xedc94dc19903854a6626f913a91f308a447c81c3106f227441b5297833e1d3c258853aa52b1d5c1d544278082109a33ec67f0cfa176a949c3ed02be0d52495c92d12553dae23984811ed54a467e684d322814a3e7f3914709ba4592831c7bb0f821e62263c6db098d3e467c8906309ba4182946c243031d131e09284c6a51715cc2be8c78a513010c33052878b4e090c3f585b6875b0fac1d65285841a08540c55283848616da430c88f10c110a60268428a50349ec11b821503dd49fe08d84c8a4fb187c30d87d085f7094c17d527b846e062a93cc4170236131a93bc757075948063f49200a4eb1fb420351b1882e131a407c8ed101d218e8d88862a4e703241664f738b8609d44058902875f0fac1d74f6987d61d5c1d74f65834a07c27acc65101420b027aac591095909a612a860304d13d4634586870bb52fb6128808905612f6e0bc81731df929ce5398bdb1eaa11cc7b94bdb94e62f6c2388f5897b711dc539cf691eca11f47a84a6594fa29945398bd106e62f6a539c36706d62fb2532ca7d14e629941b48a66a4e31f043dc8744a4df1f5c3b8526d82c21412935c3eb0d9a1b441d848bb881a18fc45d9264a28b11e423a9144a4d300cc9315267841a08540c6526584a2023c158525d84aa4972931c5e9083d216624085e90c7a1024128808900660ac442c841e914b23b44525261841a08540c9525f822200d419984df2382209e8dc813c8d7323b441346ab8d721aac3e8525d808a09a292dc5fb0f261bf292cc7950dfd20a64478828a4af11f423f8e5ca4ab173c2e88762a4a7171c2e48762a4a304d40e1524f87d21fe41248406a49b1fb43cf524b8cee0f9c06482caa4931a74923c9371272244a922c7db07ed490e2cf87e10b6149062f3802b23c548fe2f387690cbd48f62f5863d04a202248f482af247746bc421523990d2208a91bd21b0fce1f4291ac17902e63e92919c7330e761f42918c17309d604f2917c08f055d21a64988868a45b2e1c32b8bb8a45748ac2f785eb229948ae81685e7205d06562ed86f70ccd06460c8820f03290d1e1f28346a40f0f849035229812e11aa913c1a7034611aa912c94310c5488e478882f927220ba910c241243f05840c9521da362230a90dc7530ea2176a062c6490d1d030606080110189486604b846ca42f080407652158eaa163c3cf5213833614f2908c6770d3d483e04b846ea41b17cc322866aa417167c11a92070b62482644c88f591ee23d2903c23507f548160af824106f6064a901c74f033e0e52900c67d0fa147fe2d483eb0ec21f42212c04b084907d636d8125060d07ce0f9820d03e947f618f84f3021e04fa132c5e504c947ee11f8192901b2114499880ca3f3010c0f1814ea3ef041405f51f5836a47ce29a87650b351d1e3ab87d08e871d1c3dd8742a3e31fa43cc51ef9212211a8f6c7670906197a2e5c5cb0b8a10e28f5c76709e21bca8f4c24d0062099a8f3c63b0cb5479601d80fd017d478e12691e1865e099a8efc63d0cb54776120818ea3b708dc0c751d991422426493890881f7077407d80baa3af0cbc8e8c7690de521668e88858900f229440391d5909645fa401c80312421bca8e9c71f02d60d628e5c093239522ce45991d19262227a8e7c1bb0165473645989311085098e01982510be2098a8e5c0170022024407f80832393060c0be8220a38f17b401b84f3083d471636c87610611470e26f8111027d47062f7833304cd46fe38f816b0a0946f63b880ef126e24e440d51bb827e46e64248825921e2092408c8b3126220428dac72f0e6a1f420a8c7550aa5052e0a880130295198604a80ba8cbb10548da45b98cc216e432e51b78c7611dc32f51b58ca2028423651b38ebe0eaa8c6c117022a08823d1c5ad0d1a126a211c41108451e863d087b90f45215e12d918c9017202c42b48ad91da22b28d8c943122122a649888b28ffb1ff445451af926221628d6c5fd085124160b0822091a3200c468480190022412436c80310d922ae40088aaa35718148cc51a9916e249c46748bb88ba22ec42f51a78cbe46964598931120d468e3eb869e90a324cc42851a18bee467e2088424a33b10443008428a33704640a748bb900e22ea427c931109d21ae435885b924e216a8ccc25504d1465e08d814ea32b23cc40ec919103919c60b28169004519b633885c70cd9059e0b381630045464e0ae815b0045306e3aa81a70aa51c1606480ee87f30f841fc407d82320c1a03cc07900fa008a37fc7050b921bfa53eca7d18360dc41b28a74983729f460d8363152129f61b7836106da29f25b2d191076a2d945b3855b16c546465b88b750ab62dda8c7c4cd09c243728c6c1190da20c1a8c5c20f042a07c2876d18b21be11d4876518b88f211fc86d5189846e057c0c951878346069c23750f1a30e43c424090daa30f11ec23a90e2a20f120488351858422085c0f8518389da135487b5181a3023d3423f911ea303120423e8f48a2ff0934131517da2fe45f48c09021061e428a8bfd17f064a0c34190900aa3030c4c1948ffea2fb45f48bfd17f06320cbc7fe517fa02e0c5484c517da01a423c18e90d6a2f7018c0338220a2f30dfc0af8190a2ef011c21451758086053a8b9c4cf09c23f728b8d17122e6009c0158efaa2e745c473080311c9545c6014802f006a39328b7c23507ed) (ReplayFast.packedGroup 6 0x3b299cc65726154cde0d081a300454cd60d381f0a6671b3c93c5331903a20f290ed21d0911231646e88c4a65f1fe42db532d834a3da2995c6010e014ca63dd87c10f3d4c9e40b890ca64b1fac3ab879ea6471f6c1dc92dea6431c5c3e8531f88ae4c7633d8488a6371b543e853198cf60b2a98bc23b1ec94c560249198a627461c24d53118ebe0eba987c7550b161e7a986c7fb1086099a985c0c90cee4802984c199076e0712968c3c525a14c1e06480eca60b1f6422e52e7878a4b9a981c647057924162d58904a6031f6c1fc877325ff248444952fd828a050c01152fb80e603ba97cc23525754b7633b92dca5ef011c21152dd8fc64b7297ac20125bd4bce133884d114d4bc692592efa44a2062976c21d03154bae3a784570a794ba6066848aa5cf089c2bc92baa5cb1d842ab52b98cea4ae2971c0c925bd4b8602180bca5bf0fe495f80eca5bb4b0c46dd29f0d3920b646d882c906f20dc49f52db838a497c07652d9833e14f296bc211043a063296ac15f06b523c6478845ca42f485c0e252d38bfa1082968c7db07f14b3e0d38554a59b188421d52cb8bd64b268f492c7a3de197a962c82911b11a860d887610aa91a6e35087a90d354b0e11392c18fc60fe295fc81f11314af63f283f8a5771f941fc9209a412117295cc0cb09114ade40e80eea56b245c34f5223838a488c22e52a58eaa155294fc89b12394a5e22e929191ea246a939d1fd01dd49a64618818a4c719ec166525f903a20ca922c8d1114548c610e819291e31dcc49088f0a45f490c8ca80eea4272184420520b80b60174110483f900a20fa480c20b12014806076869d23fb208448e49198e9624628f6c0cb01dd47ae09286db0611478e0078019029d06562fd8194a3af417494851c1805248c28b7c5e723d545162f791d69297179c8f6494987c2482a4a3c5a1252d251623d91449287120493449398ea6480245dc08f117524de1f3927292670f849224931849a497a496c40924c5249e31f922e9233168490948f7806a4702476c5ef23c50996126826481f700ec07d48e1806e47f212fc24d04bd0fee1f083fa85970f9c16542b184a20ac2157c251055d118620684608b6308c4382445d8b3e16c213ac24f04e909ce127827284e3093c13842cd87ce0b321a2c40d08b90bf61f2834484c309341304267849a099a129c25305f922761f0916e87ef0f841fb43f587c20fd21f9c3e107e5107e204841e896f103c25b442f881610ba25ac40f096912ee20784ba8a7b168429e44898b4a122229cc5a10a71226e44e889a91172274445487d913a21f2410c89d1041082e47b820a906b23dc41a48c191ee2302463c8f7118d223e47b88e0903f23dc40f400d911e0032426c88f1099205e4478816900b23b440248e991da23a240ac8ed1029234e47688d2922f246448b48659232219243ac92d10e922c649688b0924324e449b48dd9272237245fc939117d221649c888490e724e443948ff928623fa404c9431011236e4a188da9187250c46148839286220a43bc94310ed243e487892091cf243c47348d7921e235a446c90f11192206487888091cb249c47248b7924e22da409c927102521fe499887e91f724c447d47fb92621fea465c93111951ede4a387b69283252c3db4903928a1eda480c9490f6d23fe4a087b68b8723fc2e148fd91fa170a47dc8fb0b85210648185c2907f24042e1420b9082082a41ec83f041520e641e820a901320e4105400d90120032402c80500191ffe3ff800c8ff71fec00651e1849a179c8f0439587c60e5229dc5a10a75122e2d2848a88b7103422d445f881a117a22cc40d08b112e620784b8a2e713a48b951ad84b24a92208c411235916a62d4929ea52b0fac94a44278822109a0a8c5a902a149d61f49274a507169c9414429882210a2936c5ab24d949de1f59276a4ff105c93f52438466490a903c7e5240d499631f9264a44f10549135229882a48a2907c415241d471e20491c6a3d317ac8f452b380c2172a8e2c25b2389480e1f19202a433105490c4425882210928bbc41122ed46ce1f591b29837163c60d42db87de0b6a24dc5ad09350aee12c82ba857f096415f42bd84b20af2958c41522ed153e2d4854e88431044210446b882a11aa234c41508d101f612d807c86af0fb41ab435b87da0d6a1aec3ed06b9130e20b84c287630fac1d843ab87d60eaa1d4c3eb07510a0e12b828285830964160430384b60c0a183c25b060d132e20b84ca898b105c262443b882610ea284c5ab0a11141e2d585068a0b16ac282435587da0d52185c25b06150c1612d83048613096c18442c384b20b0a21ec413087910e62098438886b104c21a4437882610da236c41508d911be20a846e8993105c26445018b561402281c5ab0a05101e1f484068b6f169c2db45578b52155a2a9c5a90aa515462d485508aab16a42aa5187882a461a1acc38306b13d6612c8f58a37f16ac8df41f584b607d28e9c3ed23a54abe02391a0a55b012c8ce52ab8bea1bf2954c1e7029520ae496882a907720ec10552a78ba21bf243dc92d10f53e4645289229f1f3e3c7c852a585a2026415f52a38d72248a950c61f0c2e1cfa94fc1af02a1036e06d80d700450d661f6871502be0d6282ec4d109d6139c7e244c7882e131a7c7d29f1f1e13cc82e529f89be136c7c6529d844e)) (q (ReplayFast.packedGroup 6 0x17dc21253f981164fde425881501654fd6246865ca7e714fc90753f180c210ea9f7c08f0c7e117a9f6c08b01654fae0f483daa7d31ac433653e382ea04f29f0c1e907d60fa49e4c79507b54d0e39284eb0de136461df8b5e9b1b207c0774d898bee10826c3c51d096d36061f583ed1aff049436d830a9afb19143334d7b921219626a8cd87015d349635d82ea99e30fac1f793d699770fac1f7930290df1b0c0878cbb05f621bc43486b9123e04f41b986f099770da41b3813d25461bc2573c1e307a92b765738d2515ba35fc6bd8d811aa2087c1098295052632ec0c58d7d02e2290a56ecae715ba36046a8821f07d61efc109821907da1f241f493e119e20a5c14a8293031635f41ea8a6503da1e5439f4cf18f8a0fac3df83e924ba0f5430181e90f312b761f583e91b120f5c6c48d811aa2362c6788d2507d6084c10c83e91afe07ac0dc8add1af70fac1f68d7a9b1334946c08d5107d60fb46c68d7f1b1235ee19883171b2235ec6c7c6d1060936266c08d511b1633c46928d8d1afe06e4109821903d60fa46c48ade9b1b362c1f5821304320fa43cb93e29b1336046a88d8b042608646bf8d8903d62af26c5c5ff24b936261f58d79876e2cea573cd811aa2012457393431b1d2b9e6bc8d891b220fb41f593631af61f143df83e90caa362c6bf879b06321da45f78ae7076e2f826c5cd7907d60fa41ea4d799b120fb41f593631af636046a880490f8a1efc1f783e92332171c2ff82bd1b1e35e46c581e70f320f5a6c5c6551b221f141f587bf1afe1e6c18c876907222f826c4cd811aa209a602482689b0b02240594d81a79235ec6c2831b061e0c5418e8d251afa35fc6c88d8907161ce46c685e50296078c678803122fe36046c3c813108d36061f583ef036a079c0f18d8b19e2360405980850112022c6bc8d870ca20b0a6c0c47f255a36026c4d3c91af6361418d8d25061e35f41f483ed071a061c65d8d89089a36026c4d3c91af6361418d8d25063a4ab46c84d859b0a0a846c68d89089636029f3c1e522e94f9636787910e054f8e0f683d495bb2b7c56e83b915cd4f861f583e907ad4f5e04a82baa78b04f48dc82649b1336141f483ed1b120e3421087bf0f92180439e4d899b1a36140b7838b169a4f1465d802b04ca212c35c93d71b22180437f8701233e1b3c02580471b1234946788111026e06e40dd8d7f0f2a362a9ebcd8d07164f1e3928b4ca78b109c30087251b21361612e8d7d278e36146c093d7169a4f146c682a70e4e36449efc601084d4f6e01a813d2372099a9ebd3d7278b17dc10f8213278936169e3821f042636140c753d987de0fa41754d859b0a4f1a9e9c615087536166be87bf0f9236146c887410e522d326c2c21f0426064c03d807f1afa4f4c5a6872b1b1a17d438085d11b094f4e10f821303261efc3e493d185461d126c2c21f0f8a08643e4843f1b0a10ec21c8505091a1b3c08d927f0e06053c2c78554a78f35f410f83ed0f920fa453293d127a64f6431693db1b0217c4226843f04ce32ec6c2884b00c210ec35c8505278e349401e93dd823605329e3d3c702ea13a409e53db8bea10829ecc3ed07d235f453293d78f7e1f243a253d5820e020a9e9c025007246746c053d187da0fa46be8a65279f1efc3e48740a7930fac1f683e9060a0c0c0fa93630da2042c6c48d251b22137c19980350bde099c42588490d72243c09e93c902de1c8c1c68a651af94f364878848a7971e4c1eb53c987d60fb418286bf0da21bc46c853c787d60fb4085810f060635ea9e2d19f2786012c0c553c38bee109a9e0c6cf24fd4efe33b869ca77b0f8c3a688fea5bf1f8c11892de8983174421c84c10a114c6e36c931a8ee71d343b953bb815208940e253b98c0245da9dbc24302c216dc3dd8506a76b1fec411813ca767191c333531d819a4c729d8c16103194ebe4068266a75b06c43b08552a7571fc43a053a9819e034401153a78fe24e8295fd2bf07f54e960cc874d07294e8e38e835ca74308f42db539f90f6221a481c88512054e764268840a737245c419522da45a2ed2654cca921fe1ca48b64ca98e4a1cac8814ab799522adc28c8aac9953146c2988ca8a73314b4295851315614e5e0d081eaa2bb29cc4a29133090245729cac123023e08827b2c1f11eca068c16053938aea15dc2b78b168acb1d2c2b2926ea72308b41e187db06da0fda9c7c3eb034a08829c6c1a5075d4e2e13b82da8e1b0564386538983b246329c3d36322f94e16025814ca707025432382bea65b0f4499652bd846a4af296cc74f25b14e060d2927694070d84501537f8da21c029bec19b0ace49429bdc217235a0eba9bcc2250fae02a499c5217844a207c41a9216a6ef465407653758876126a998d33101d94dce01d80baa6d74dac0d58302a6e3015413a536b83ea4dac182536f8c9e0b029b6d35903854dae36c8552a6d300f4041536785de480a9b2c2ef07294d8e08c8302a6c305ac28348f182c2141a3ecc7d911e11c363868346a6bf00640a3535d80de03ba9add26901dd497e077925f03854d6641a88888a77066c29d5357815e4d5640b88a6a6a7011c2085351807a482c011534f8082108a9a6c61d08754d2e0af818ea693069c2c681f0a68f171c2ea8700a68b0b9c33653438bfe46629a0c5f50e014cfe1fc81c5267b20d444c533b8196) (q (ReplayFast.packedGroup 6 0x377c4214dbf8be200e46df847d100f201c20f4d9983d24f22699c6c909712f3e5f087cf179e36bc6f08d3319fe00e42f8831b021e099c42586b9114a36646fa8deb125a04fc23981b51bce025c707803b089a331a6f5c4e91a65366601c85f11b5e34cc18d826710861024a158d991bbe137427784f31bd637b49f28df8a8eb1e44a34c5fb0e05377e56e824f07d60fb41f78bd317ba2f1417c9468979f2f843e782130432377c6808cf919d207ac01c85f1062a099c421884d179d210656e824f07d60fbc4204bcf821e10245e7947528f60e44a3b8cf4a8f70fac2748bdca8ef2b7412783eb07de0fa417c83b717862106137826d10821fec31b8085058551d62748ae0a8e732ec68c4ddf97c21f3c6ef87cf1b660c541f58cf11aea366a1bac33b06e950de0048252a64717ec322866e9bbf0fac6ef94371a5a0c545ee8391264550de1968b429bbf377c2748d2c9bbf377c2749322a83b0cec59c53eb87722cf29f2c5fb27c94f8e2e38700a64733c46944ddf862a0fac6bac391167524be44d892e97c31f3c6ae8be11ab23574150829f1ada113c65b4d6791360fea6a9c7df07f534c61e28b6a9a4314dc5ff4be199da34c46a98d6707d60fa46ba8d2109de2f826bac3eb07d2078c1ed4d539aae2b7419d83eb07da356c6788d5307222d426b3cd571ace356c1868add067635a61f68b389acf35d46b383eb07d2377c6b481e907a9377e2778d210086377a6bac4db09aa35d43ca8d689c6b171ca1b4bcf87d60fb41f48bcf17a20edc56d4ddf83c6465a6b1c11b27cd34c66ab8ced1a6234846b183eb07d20c345738d5a9ac72b7419d8d629ae308c49914d6387da2f4a698cd5715ba0cec1f6831117a5306e07f940697df004c00e91f68f9f34c45f78ddf0f9e33b25f0d3eb1ad11f3e6c083eb07da0fa41819363060a004c085801d0da22f841eb8d671aba348426e87c507d61f3c3df83e907aa07a460d8d690f3250246b1853717352f866ba8d671aba348426e80370d7e356c1988e3517c250fc6b84e358eca1bcc49180c30d7206d48e14bef87d60fb41818305002617248cc4be189e600dc1f583e906621da48e88be117de248c1db941c9bff213c1394ddf9a62377c2f085ed1c160a5c6ae4ddf9a620fac1f694730bc6363c6ba82971c8934c61768d310be217bca084dd589a64f8a698cdff28d651dca3e8d3128f651dca358dff28fa34c46748d8128ea3432698cd811a62375471a8ddf28eb00e4a3a4ddfa8f239126eac4e9007236041508ddf0666099c42586b9018206d48e181411baa05bc0b88cd50076020c71dc017017d377e01c8e3b1bbe099c42586b9027e52060da80c0a80f00eca03546d8026007405e4ddf87d60fb419383050da2377a8f0c41f23b2196a6fdd145279a4782698cd471bf60a846984dfb9b0234fc01c8dfb1a660c841338849121e52046a784db0d824514a368d4aa9030fac1f686d1061651fe00e8013017d37ee6c083eb07da363c1af8d3f0072353c6fd84db04ce212c452841f28da352c060847d03d2350a71dc10b1c7551f6a3b803928d636040828d0d19d251d4a3dd4791a3951d61999474a8a317cca28547987d60fb46c75477a8d636041768e031a6a00d4a37947328eb099c36084df0222210c425884911961ae448784b7027a1474378547385da5042a38c05502e201d2a37c333282151b61f783e90d620baa8e8c4df0d824742a35c3eb07da4d8aa34c26f055a23eaa1fc5c9287d519e35d8634a8cb09ac03782a69bff112c6ff5463802600649ea546180260074707c105017937fe17683eb07da37fc9b19411066634d26ffcd811c06103c6808add0c1a0bb412783eb07da0fbc1819363060a5044085801d1a6a1afc2ea803509be0b0c1328d9b1086232c47d84b90c7a18fc29a8e0f281237faa15c3eb07de191ca15545f820a4f62a2ec84d04c9252e31e894aa85314dc22f51efa3de196a486c65b28522432a2dd45b005a009c680545b999200cc657545999ea509468454578d9e46c26fdc329066634c24f0c36713c12b7656e828f1bf538ee08883eb07da360418586d11c755156044808b1b3650946ff54538652099aa28c6af0c69513e31f921324c951362e7866ea847508c2f285e31ab9508e70585f11ad937eea118dfb15b920e643d8838a897173c3335449900218a2a1cc5fb2871511e2ea8666a88b17142e7866aa8870fac1f68119061551069df8863126d48663229218a87f1754337543d8bf61e4437d543b8a7e130aa06d40d169950e633394378baa1bf2a1ac00f00320532a19c7930e0550c601d80ff012e07a405e542f860a0c0c2e8942d80320a0aa08c3eb07da384c6c78db29bf750446fd8e0b1c3a0a342218cdca85702541615427811202ba6fdcdfb284e0a346645429909a45faa13d41108820a346664dfba82211242278dfaa84b0fac1f7865101420b0aa11cadd08420fbc1f685c5050650860078422a83f18f447d541d8d7204faa0dc5cf08d92036406917ea78b043c18d93c4a833121c0718691094d505e421884b0ff61ae4053813ea82b234c4255413900a212aa08c3ed07de503e310806b05055036a06872b0e523912a06cdd90e4a377aa05c035064e05c49e254098c8a483aa03c083280b005c05e540387de0fa435b9401820a0baa9ffd33d03854ff635d84a2a7f7) (ReplayFast.packedGroup 6 0xc1c1848349071e0e5c7318e650c1a18f49098924814f17242e385dd0b8a00940098011001e044442886c1014e13dc7468e4d10163a0c21688d51196218448f8995063e39fc184838f072e249473e442d881e12dc25c84f50a6a10ec2378e871d12182c045863b08f626a4216883e89ef1b04088840f049a0ccc27b8e5d104612dc25c84f50a6a10ec2378e551cae182c31d85370b86396448788250de6470c3b281b50b35208e199882289ef0ccc27b8823a8ba235227bc8230d82044425b84f5087613dc773482386661b048f48849121e4d0a053c1110b9217742e28823014e348436081110bba3664703831f1bd637b2703c5c70b8a383c46788b71cbe11ec802846d091a381a72fc5c50892400c21c8d0d090e4014045863b0689383e25b84f50876381e22490029bdb248c4ca4d998d82402418f8d9912464d0a6ccc1111bd5202e19891d10372248c35c91c2814f17142ee8d990d8204442e485c7081e029c198832b060e0c2440588d5096e12e427a8535087611bc224838f2022406c81a903106920e5c23d8ff31ff226a4306944e90170e3c19c8861101636ec6f68349202a403449283971fed37b61c78ff5124a3fc41cb8fee924b18f45f640a78222103c6f68923124a1ae48e1813d00e2029a6f6c5dd132b1b049a140a797e22654053800c9b330444690c3331bd9208e3608111081e208c6cc8d211bdb099c4258deb8d724702690cdeb0d82044446a8d21096d37ae20786c11b32044441491c09b7718349b84d9986660cc4195830706123c7c78a8f1306720d241cb8f0d1e1e093c30680550c7a3dca411c823063e0ccc78848238d8204440b9813d104620944658849096e0994690c4f50876112478c48518b921774012801310a23c8472f8d211bd63cca690c1111e42502c7a1830706720d24792860d00aa09d46cc917e90a304442e485dd004a004c2078dbb20923be4126940b220637b48638d21065a0c1c184912506720d241cb9065211a183402a808904ea1ffe42887fe9a4341241268ef91a42099a6f6c0251bd705cc9e24dbb8b921774012801308a23a3c5a1831b065a3acc7688309071e0e5c6dd8e9e9bcf11ec1a24ddf86920c1a690c84b0d7204f45f88071282d34662e485c5004a004c0078d191fd23fac7c38e771e0e348427a843b09ee3f3a690cd210876111c7e74dbb8c7a45fc91d8bec9a431b0425791bf1b7647a442188cb096e044c6904dbb863a34861838f9e9a3312bc690843b09ea46fc6ef8d191dea36ec8b64ddf9eee396c6ddc1731b7534660888ddf02e634626efc1111b76411c6ef8827904e47a26efc31b060e43126ddc1110d8212dc46a8829027a0c7c1998307200d3486690903322aa3b940b989309a43044427b84471a333bdc74586c1049a12dca0a88f69a23134c2688fea9a1b171c2e2848d0872341600b846c99ff022c31d847b234e0d125e7c0310056394a42ec0350722043c158885d235e21b442182530b76099a304c5f100721efc1098cf90c120c541878cff19f62f3c68885b709c2341468686cf1bea212c452841f08fa112c68c8d150e72496a682c5f1007237d408986c909c2210c42588cb114a34cc25b841f0a6e13dc23e844b1a12341468c8d15091a1abc25146098c1233fc5e78d111a4251642708dba9b3321444224d219a221f1410c84550aaa4f0468684d51a412f3e1f583e903ce4f22304cbcf0c1214942258b4d0e723452304c0390be2099c42191af10d22f3c6cc8cf5284a0964a2c88a9109e2b743e287bf04321f2467d833b0c120bec2e085bf0d7e1b2413a8d0d000a105c93f85350aaa117c2398d190bf6191c3c8943d0bb6199c31587448c13096456e8009000e044c13a8d0d0b7a182430684170d9e49fc68a85350bea117c2ed84730c8e34626ccc39124ca342427084cf1a223434674c6cf183714fc93f4bcf807217c41338843109622942048ddf007217c420f8cf528b211cca394bc5831a0a940c748418fca117217cc5f10072099a155cbe1179e0aac68087cf1b6634d418d8b431a6a0fac1f484eb09ca384c6cc8e0685572f3c5f087cf183633a427487cf19f20aac67a810f063617c401c840907d60fb41f78bd317ba2f1417c8267108621344204d4388e63462155c10f063613a456e83eb07da0fbc5e98bdd05562f1260dcc1b09c2306c2748d4327c2139c6a74d3b844e4cfa696c1050181306e67885f1007234b46ca8d290636043c69d93c504ce05bc42586b9027e113c0da8c1b197934ee6788d951b4e34ec6cb8cf10542369a69dc10f063617c401c826710961ae4151813d02e232f2696cd2d0896370c1f783e90d765002696cd2d1a7636ea6dfc6b1241936ee6dd8add07d60fbc5b18b2f05ee0aae1558dbe9b8f00e49794d3b863a0c6c6a74d2d8be200e46968d3b27c2350c23888069a7f21346fa4d3b811e2b741f78d3b1a7e0c6c0878dbb178a36fe2f880390812093c136930c9b770fb45ab4d3f87d60fa49e58dc69a7717c401c8473083e229c426826706364f846df4d2d9a5a17c401c84091b7637ac69d4d2d9a5a34fc6a58dc70be200e418d82670812379a69fc793264534b62f880391bda34b46fa88431096232c452841f08fa350c0f487950b3614d429f8d3f1a67044c6994df58be200e48bf4ded8be200e420493e11b7e37ae18d82671bcf)))) (q (q (ReplayFast.packedGroup 6 0x2a87d12d1dce10fc76e512d889a111c896550d889a443a744c25d1d1239ec18d8eb2a06f40dc73b550ba39a117a0e3c1c703ee0722a81c03522fd40de18d8eaea0070ccc27994d693fb27f41b289f698a72a3c1b88c52954314642928aa09f0740dc7c1831f200540f604995029e3f40b478f84752079410e0d883b0816302c481e902d08e2410aa84ce891d1d328e3728ca2aa0f0e6418455058e1605544805405801e5012a7dd4fb16ba0d845bd5011a01e4044740550383a202eaa80d5011d0a10fc7435501888e113481154e78022539a808c443202153fe0148e84a9fb0e7416054fb86ca0dbc5a954f9969e195c59f54f783d20302a7ad18d028d53ce224844f225940e65a18ba30dca2e82814d3950995409613b8ef8816b04cc56440b1816240a423b9024816311cc23e9038800302d400080b0a9e3018473e54ef810a02ba5b5d4ef07860ed45b554ef96be0ef45be4f479e8e11cc7a24f1b9e36409423d8f169e3712042398f1aa9db11d47a654eb812a02faa74cb8d16c20ee45b654e7802e020aa72c6eb0dce2efa8b1d14d22c611d47bc54e3823a0c1aa70c23903d5537e0308438a9bb04fc00480b2a9b7027415f54d98342049a406c02b1019470e26f91c2904f00c4413485d862e2172437c32b10dd18263e78608a3a30cc48e854418cee5102971c23125c552ce30894b2a6ef08cc9bb54d78be2371aa3ec03528f951ee2fd947aa59b00cc966474787d61d1a91cc03324714c7e066931ea5d7067c97554d584624c1a95dc2332575534e0158dea9df3057c77c4bcf80722f3a9d2c3bf27494b4611392d0a69308f49a454d18486487a4a1c4091285249e128892691ef093447b489d8fca2272a67c25b04b253361eb83df034a0ec2a65c0890c7a0abaa64c53f08dd531e02494c583ce053aa61d18d029d4d8638f9360a983184430987d086eb0c3c1ba54bf8e160d1aa5ec01d0026040c0ef80bca977069c2a954b9864e0cac74754b780d210daa5ac215041e07b2260c01902ca1302a59c6410be6176aa58c619087152be3e687c70b5605a428394ad80ca0882a55c14d03d952a6a54831d06363f42a54cf99066642d2a53d4a7218a0ccc7cf54a7863a0c6c7f5512fa25e0c74852480d901a01d2304c6091a01529698d8308a94716b406a8220a943095c20986212435527e1138231045a270a58aca3d02662c52543d49f29422f940978a86a94304d40988a66a93f28c456f813315e1527625885671fb9526e1778336a9331a142ed537781924ddc92149498fca2522245c0cb0cea122a997c249265d525e04f854708dd371e01c8dc6a92b025416054938f7a1f0c3cc54918fce1cf2a47c23b080d523611481c2a613089c984548b8d860beaa44c56118d128862b08a20a90f0dec0c754858da21bf2a41c6c9283d51f61938266915b22b4425547b8f2619a2a3bc1e325c137560888dd4a8e7137c378545d83c6052a09ec03502795166021814ca89f025415f54338bf650ca29bc4d508e214da804d44f201229baa27c5150a5e29b2a26c5fb0e01507e12885df283d50f618383b0a8571adc3365429881213b44a591d91285328e3738ca2a84b00740a3541985d60a2c16d54178232051a92fc22524bd505645484b6a817061c0a5540186522d329f0c6d128e910a6302842896032c042b08c78a7970e2c0c953c9859e0a0a9e2c03122fd4d5608c8308a687180c01f9198a67f36149aa892ca3871b048f091c2a633129417384a2a5eb1714a2652f38bfa1092966c475083d371e6e3841ea56b0464951c6d106114976301925ca5230e5c1eb525b872e0f52403c039100d48ee1ae838ca47311fc20f5213823205328f0d2a30de547560669318a0cb08a4832845ca34f469c17385ad0b4e12928d3c5a70b5a128a892d03107f542363f0924320cb4a4434f49038e9e240c9b350358fc60fd2818d2b5112d406e97f8770a01314746035005823613127fcc5ff26293fd632284689fe7018421b4fef8fd616449d04f738b0202a411287d7078a4bd499f4f258ec206c41d74f198bd24782787c06b25993c363f787448e8f1fa43a34ef986fe0d6a74fd23904a5361e2f0934291a71ae44698d8684e701641394e8d811611e4a144885910a0e52744ce89063a0c7c7304e899cce0ccc73f4e7d8c2a10e273ac5d50581399640a91d49cc70e5c7ac4d879b0e04f2376c7250dd9397e21684209c1f1d542a745378a6e317a703c6470cdd37b6323866a9bd717948bf4de78d6e19aa6ccc64508d9348654a852f18c13466328846e885b011c020804d0096009400886010bfa17dc05384d30859208e31d847b096e208c4124d11890e12da412c08b08f602ba216cd11085a134473d442d8b8e1774216882509a23f6c2368449091a3f424d4c593034e16724cac1a70aad209641284d11fd9209641284d11f15214616782be904b11ec31d808b22fe210c42588471152205448484b7015e208ea0c865a885b134478540a7804a004c0088d19014e1144216480b871e0c2a27bc3d1061112de045863b1bcd10b62e485c70bba103c73c8e611cf6392c360842d23d2210c4258849235e232c40a890f0de645143b287671cd639d425b8e671a6614d4237859b1ce206d4045847b016512de184838f072e2494732442d849a17242ee831d065e0ca47338e6b1cd2) (ReplayFast.packedGroup 6 0x17942f585f122913bc67788e6d1ce6136c73d4ef1ac5a13cc26e8ef0ac5b3b7c26f8ed6ac57137481f56298d861bcab13c0432bc9589636086f2ac47409c7c084df205d586e02a880ca95f10d4a5896092c36150ca57562189320312b0fd1930325587626784e71de145a68b4914d09a244fa8b4c4cf09ce45a2b0dd4b12c1200642644a0f8db6283ab0cc0351cd9585e2f58266ac2b17c4a8855fb8bd248aaad2d5fb2b4940c63f190312585577e2b08c5eab4b577cad25613876e2d82b08c91710791f2e3e687cb2c1f4e54262560d802a007c061560b8c4e1a7ab04c7c70c3255f4aed56078f9a1f2ca894fdd9fba136c7e3548d83361584a4656058fc60fea608c19b0332304245fc8bf1225580e2218f5e96cf2d9c567560182e63e8aaffd29f25812d9e1db8b66aaf34a54abc9276abfb1f8c34e55fbabbe08b41138a38abdf1f1caf753598776480c9ac937ca44721d4a4d4941842a0874051919291171924247846890f321e4a5f487d87c61c2c1b282ef128221f4445915da97e07fe0ff839494e708cc911494594e645744a2848308fe44da911c0a90aee488a442c05904e921e64428878abf3083c2db55f78b1a4b3a0e4c12f039132662c0856b0afa32624ebc22d0446275aafacfa3211e0c6c8065519aa321172507c1250991280e2c5879893a3280c4e88a0f06e2272a4e8c36d06de2742501cb4d13ee0dcc4e349fd940627f45074a0394060dbc1b489f49407280c5a6552580b25492af9c03b010557c6219806cabdf124c478452f8a6214baaf6c015003e02f2a54d5b12951556e3e187c72ab557ae87f8f3f09024382af4c299050e0d6aaf3c5d30bae1a3aaf2c11b0291578e23a8fca8fb3195c3ec553d8da20c1a45dc39111752c56a9e8b14abc3034403655df846a08a41178a3095632ac422584511d8d2ac6886844d1d992a86550851b0a62149c6484aa195422aa42868ab0abbb4d8455b55918bea5642629cc5317d5576e30c8434abab091c2db55c58b8a5752ae1ca6714620f1c549553daa7a04d4554487390e6224a9cccc7915312ade9cc8ab6aadf55ecab755a5951a088c57a533dab861464ae241c98782569499e81c8abb317ccac855d78f9a1f0c3e587bd29825644aeac5c70d1d2f7e3848bd495db2bb457283b717bd2bb61e083b515d9574e324846caba3024c0488220ab9f003c00880e0ab9b04841cc8302ab97019421c55c98c960afaae3c09d044148263de87c711e248242db55c58a1a312aae1cc4f0a4a3112904c6192411570651c813514dd56fe0078017018556f60219425018556ee00b8438ab73054c1ae55b78c960af2adac51914d956ce02e816cab6304bc0998ae88cc3011433055af87824df2ad6c8c7113156ae00d8438ab5302040af837f23f5569e08c93e6aad3090c33f86810f7a1f1c47885b724134824ab455a5844e0f041fb55a381922cb2ad0c5d10baa1a3aacfcb6f16da115c5ba559d971e2e0422b8b9aab370db45a64d79ab3635e455e559b87820ed456055998dfa45f2a6dc3ab29b60eb2abcc1ad057d20de2bf8836aadb55b452c852f8a5e2edaab6d56d2af22e72928c19907764942acbc6410cd1565612b825b06ad564e325944ea6db15fc9d283bf03324db2ac8c6110c69563e320866aa9331a24a4c558d95a20f145de54ed949e14345285117a22e53b4887558b9fc2133c7e55589878e2b0aac2d58514b2149c5d055858a625612ac3c62708363f22ac2c525149d560e47894df29a156060218148aaff0584040838b23f555f6282850102d210e2abdc41708261402abcd56d0a5e293a4aac95312aa176a4c8c98f1322176a5d4d579176e144c5d455798a5614645d25577aaee14642868ba0aaef2e642928ba8aaeb40cc221902aaae714b45ce5571816a290c5278135145955be3388506aadb14a42908a54aad71b3c3805569a9be10d421c93b1003252bc0e7814eaacf069c0f655658452275aab1c56f0ae22e32ab0c3d10f3554e628395390a01557e04c82be98fb31f43738bfa98f314c463c555da5d62316462931eaab7155c10a8508aab31d2c0cd88378ee220dc0e155578dd62d32aaac4552639554e2bd86eb0eed554643d8346aa9f553c1b9836f1485553e5248371167955362c792ce92071684481554b803a0064070554982d60d72aa3c58d1de55516a538f8308923a22aa1d5452a862b92aa2c12f0262300aaa1c133162554263de87c70e7902d6a8480b51579542609781311685240e1f2890291f323e422e54a995b604c45e954a7a94e52a4aa190469d133a24a845543863e0ccc8035541879e0c22a9fce8b063a3abaa9ec16f025e2c52a9dc239294554e60b284c8a95700740d194aaaa6f0554a5f5209801e10e22aac5550a9e06ac8d8489d8fca482444e54a9a94e3e1a7c1d4a91f0554d62c58554aa67113c2249022a75f4ebc03a4c8f8a2e323aa98c039083d54be8c6816caa5b2e8c2ba8b808a5f148c2978ba0aa570db41b38b38aa5343c47a08f3708e63ceaa93cb2906e62902a92c60f085d548e239892caa4305ac1ad4dff9bfe210aa8fc01901053d867ba8e5d08923d82a8ecef52292110c8a9551b87a21e7a6bdcd7b108d54668ca80e884e7183c1395517a2be3dd423a9148aa0f0484a835515844e0f144995513a72a1322a88c0311cca509a000c0311cca)) (q (ReplayFast.packedGroup 6 0x21f65aa8b6d06d22e2a43bd18d007a530c0a681cf239121c6ac584e909a644fa41fc63d0cbd12e657c8c670af2318219ac09723c90bf612880890ff5081e127883e840b02548f241ff8be61ac433441f78222137c36084b8833b37fc8bf413986ca0bbc385874d0faa1b9443b8871125224d4a4d83350e5a1dc43b784e50bbe07dc44393a5072a067401a917f10961ae4298813883ef1b943a687d505de0d9443b89350ede1dc42ac870b12521cb4438949b09ca0cd409481ff03ee24cc40c83390e4621ec17e836b297e08140a9820710fa1a4c2958a0d189245741728ab4a2bb0e148ee4a0d84d6189412e932f141a2a3c1c684a1054e4d744e54a0da65e090c2db818d0fea01bc04080ef141907de1b282ef03ed21de43b888322b9251e91188868a77159c29d482d8ace4df44168946ae43032499857038e2614020d7c1af2e055b1e01d96c6ae3f026c236571d82c25c6e11b818cae3304bc60057178bf6199ab8ac5a315f55c460d892e5098e5c42b89c1b12e231d841d6570f87120904203493f927e226c1fc41c986da0722b86c61527e15c2e300919f002a176ab84c5a10b4638047028d03022612ec8d4845aadd318042104415882a17ecb745707ad4e1b3c365821f0a095c162758d48ae0706ac01156eb89c65baab80c4e709c61344704853f1c0912f625e87172af95bfe1508192ad135a242ed4509843a1422b7ec2170aad4b960d892e4adf71d643ae85daadf300540108148a84b0044a1256f78c261c5c2ed56f585ce0302b79c2e714355bc62d2859f19055bbe22d81bb1172239c2c248d9909a2362b76c4eb19695bae2758d44add319142ed56e78d4e1f42b72c5a50b42023c31f8460adc7168c2cf8ba4adc30a346c156df852a357ab5ed6c32d7a5b12b6ec7ef2db71c4c39e56d9909a593ab6bd2411bc55b5667f86eb23d15b4e31e92c6ada3025cb67c043017d5b3604b80be88b716942d0845aad97079497056c58b42167cb6244b58b42168c36084b4ad930a8c66556c7812e008a922c2a51ba124b62d085a309b61b04922892cad8b1d9c2c15245a48a12d2b61c5a50b4218ec22c445b8116116ab60c1bb0b095afe22d96bd9152238ab5dc11b00455ae61518e46811b46bc04682b1033a1fea8fdc5430992131438b88f080ef01dc8fd445f8c76117a46dc0cd11b5227611a889cad631bdc37c9498aaeb0fb438a87d09a33028468c517b80d65aea315c62f0c56176a83bc015003e02fa418d17b050520aeb588333063a3e5a0bdd07720fa112474b40e9845604bc05481c7106220cc415881d02f608140745533ad7254ccaba56bb8c4210e2b5cce8b1d0a110474356b7a94e11147c156b58e36141aadac5312b695ace74484471f054dbe1cf936ead633e0418f9000ad5f4c6c18256ad905a4eea7f2cfe51f9611c47ec55578dc6555ab55c6d70da61f42b54cc6717e21b9463249cd844608944e656a78d9a1b2c3e856a58c061c0ab51c7570761498e0669262ad4317cc31a569f83865a76417889307e55a6e388870f0bb55a663f185b123fa484295fc231257d5a5e0af82430e2a0d641c1818f256a4eaab4ac38325a95a4e4128811096d4afe95f80eead23119424d568f85461d0ab46c7e70f315a2e11c94e10f2e07b2b44c01f08dd5a1e37b9490ad0b13ec034843aad071c4c28348e18bda238436191e0a67f120499f567f8b9e1754b3f56818b8a1724abe95392cff132400c8438acfb10d4aed967b8c3a1f42b3cd4c10c6959de93381ecaceb1fc42db5673828a050c1f780db0442068c97e567184ae0b6ab37cf5905b559561459654acdb019421b566b86fe4622431c23107f10b3633b869d10c60b32b05c7dd2c15236e33d931d11b60b32b34d2bf01d9599e0af818aaccb00d413391b9026d598e36784c2acc3174431a565f96e22d0c1da8b62ab57174cad5565d853e063ab2dc6752c75596606592deacaf52dc0c6544b8b8a512a9f5cb3b27d62d3a43cc04b084507e6326846883ef07e40fb887883ff2254448887b110607fc1a35655851a062ab29c28b06b95946317862b2435504e8ea931d11b7231c43341418fc6236c1fa413b8282000c09d5065849a015434bd41304bd12263f090648403115c33a87d70cae15a43a586971236223c463853d04021222b17c111021e42a2579c5730ab62bcaa38c02928e147462f391d0ac4f17c4b1755fb83ca589aaecc6552bf5275e11589d6aa6b1d54a9a55378d4657621b5c36b2a6d4ba633d92e889831c5c260564f8bd64f12aa6c7552a99548638f9520a7030f449c048d38222234aa58c49329612c065808c72aae755cc527564d949e2e7428b8b9894a3142c2918a50ac272db4b098ac4a3af0184a58505d8c221a3a64dd1d720ba13a42678fe2991f323c64d564b98922bc42b08c46ac9317f421356478b06591647288a0ac8715ac2bb8c92ac57590cb158f8aac87136c2798f84ac8300548cf4c8f991e2a9c557c50b155d323e2918c8ea52f1f8494b869cabfb57f4b024d678fc608b46b3891ca9db53b428d8527173158fe527851b173158f630c84930d1d2d9e5b38b76ac7757f49605639ab8a563ab1bce550882396aafed29f2bf92bb65768b78ac6b2dc456483b716c516a62d48d98907f016441f503f899e40fab19c5ed208d58c62f2916cac5f17a42f19044ac5b) (q (ReplayFast.packedGroup 6 0x120468a477387721dcab91c55d0aee15bc5874e2f890211d4717570f8c3a1c4c9f856bb8a821d8a713c47f08ea389a4bcc82b12f15aa632086430fa128eeaa18a3b026a29c2b4ac7e70e892a3e09291be94f729ec547836706c62faa653c523194d59c60b2906aac671b3c264562d8132026c32956278f8e1ef43a255fdac5a589c81685df2055571e37b86f90bb534063f98d00951f29c41b08a8eab1708dcb39818eaa9355247da84e71f7d552627484eb2221306686e84d121c929ee5ec8a7b06da3062a97cfcd09c63f1aa89c7952d4953c627484e71fd952fe32783aca9371874389843ca8df09a43a15357928600cc9ab5437811602ba61ccc3d0a2a30e29fad0130e4a405a469c4d311a54e7e1c8943705614d763c89716a3bb47ac8e950a99cbe108a853c16120d71c4c282476d8452158422e46998eda491c34c50518e3e55224bcc979205d400629f8a0e8e1b0ef41779367273e1c326dbc48f018912ce310828b23a60a0a053c481014e120c855847b214e4d74259949b0b6a123408484a48967029c240847b214e12cc04d809f002e0bc46db84832156088480090a5091a52c4828843909fe173c23485450fa216cc35e84a2a003029c24090011d4a11249ae5001a6ba029c240847b214e12cc04f809b05e236dc110900102c2526c828c48d296d400625984f5802e00449ea44b3a6ba029c24084b308a23a92259d35d014e120423d90a7096611b42e794df293512ce24080a708f6429c24190ab26ba51bc82893f520d60224306824f090e123485280590966102c29f94c90baa49fc7cb802f09ea22bc8ee800c89eb10bc27a84c28967029c240946f20a211ec853848d214a0164205848726ba4fd483580890c1a093c8548295200200c4b2788430ffa1feca0f84b3085d4fd69fa949b888a4292a37c0a7090211ec85393fd214a4d74146945588923a92a11c64d0a8a11ba9fec48d22f54d76053848108f6429c9ae849127fa03e425353b58142194415f535d8902029c85693b5214a0a8c9ae5411ad5613229fec0a709021aec85653b5814e120485682f11b6e120c855847b214e123473e801700d211ac2a382210b6a4ff29d2c09b092211aa9aec4471d493e6e2e39466885b17442e4863483f315140fc40a790f2029c2168d891f3d10b623d8483085a1124053847b1f36430c43c8f989f3721e47cd50c39a1a12348cf800f0022506c21c50c1891a10e285fc0a90275209e1998826814f029c0098422814f42fc86080a6a17b180438140a7a6ba01bc21481290caa02946c484212dd2108c05384512179430686093a526ba11ec7558d8908a242da860d35d090611446c490c0a17f4e9423d848309d6134c85f90c31d565ba485c50c3add2430a85fd6e9217d4e962e48420a6bb11ec241842ca1471e543814ead8d9e3aae29f84c8885b10849a784230b8e3ab47548011085a53247554f95863a0cbc1998f948a7714ec18d832d214514ee7df83151f4112c625887af0a754d6e38a9694907315cc4a4436b82aa20e41b5530b844a02a4985532186ce57f2928c7f32e1d488e2e385d50e0547de04b91f6a3bb042c264513f89da48e2832c5d509913dbe177908e9c2716ac9904e0ba6360c2a701c57d24a137fe2e486669bc305ac38f827706b907ee9c083ad0eb61c0a078c03d2d7503ae07581fb01e1373e109821f031936ee065935b09151eb63d683949b6717142e8870282730ef409c4d9b834e55342c781ef2da207c26aec0df2d56544a69ac2bb0132571a680c37d18fb1c543a2499f8a82130a4ced6a92aae31f24adc99f133a008a4acc95b12b2008a676cced2b362a6a676c36f06e629a2664ca8518260d8c5f14b518c5a18c42ed46098c1233b2593d52f04412b9e2eb85cd0cdd28362e985cd0c6925e612e882b21620c6c7e649758be2179487049718bd2178c2f6916c90db178cb194853899e139c7b747ff8b9e171c31a472784b259c234bc3ef0fea1a0c3e842f78c661fbc1c0874485e746bc421964e85e31c9c6ae82f110da515401882f31a6a0bdc6d994110666214a17bcadd07da0c6c4bc82f716710bce3938d5d10da00c4a2a82f115ba093c1f583ed26c636cc4bc82f712ea2ce4179830f1b9e0a8414f8e0b199201543ff8dba85ef093c17b82ef04da25c434b497987da0fbc59182ef164921b6178872707d60fa468087cf055633c46d98d9b07222b9c6f0485387da0fac6bf8e03081e1c9c6ae8add0f9e00c4a2a811120ca332412f884b0d720a7c6ea8dce85e31c9c1788d351aba0fac59d831b28dd0bc642987271aba2b7412783eb07da0fbc593897904da21b4a2a803126c62cec6d982f1061e1fec6e788430542508c8bf486d87d61c9c6ae8d010f9e36cc42a8de1062a2cea42ac3eb07d22b9a429c3eb07da2d42393c85515ba0a5c705860d141a36cc1498dcf06760a54664805504ea214c436872724ba384c189948a90ab2b7414b8e0b0c1a28346d982931b9e0cec14a8cc900aa09d442a824f07da3404a2d94550e4e25d4402472795ba0a5c7058a0d1b660a4c6e7833b0f7e0fb43e4810f1a6a09a4709873f0e4e2d72506ca0d0526373a506cadd07d60fb46bf87cf28f251ac70194551c2634d4207811109be00bc1958a0d052a3322506c24f00aa05c49da4935891a53c2499c5eb23de593a494c36714ad) (ReplayFast.packedGroup 6 0x1c2639382c9129e03242cf83e707261c244b9904f934a1f94539c2e512f51c262cf872707ce096c12b9051130a0b944bd87e5257a56e44488709131d23be00a801f0176253c4b282571e460d06054897c859b1c9c4a780c91316167c114825b04b2023494a897703320ab43b282c504ae263417587e12f7a29cc4b9834111de0b3482785eb05de4b22477d7bd12e602343f687e10e4e19dc064859f04b6096494a897707ce17642e685d70ba626944778155067a25541c2908e91df1f842cf8809041623bc488888924861a741ca85590caa1d243cf43418e4e03241f3825b04ae3c8c79683412661270612d8259011a4a544e04f6f9ede023439382e305ca253c4b2898b131a492c33b87e110ce489447a891124861db434e8559131219543aa924c9edf262c12d8259011a4a544bd896512d22686bc9897c8a771c9c1fac2c505d502364b7853b12f6264c4d083f512ca023496888931242096c12a825722fa566436e97632f5a25cc4c48f6f036225da046d2d11122220c44c8835044e0a7c150896f011a25dc0d8898926fa26021fac53b132626844bd87db2f7e25dcbe0835f053e0a841fa8891110625bc046c74d129a096c12b808d12e64144adc837f130a263c28e8952811b1c9c12d82550496095c12c82ef20d23ffc82790a1072a3a8c156826d29a600ac0468842af835efc4bb853b132626844bd825b04ae25bcacc8f6f2ec625ca7b7c3611edd5efe12d82592ebd26864bd825b04b226841e283a9034a2592accc5d904b609542e69598ab73096c12b83812ec526864d0897aaaa311dc76c4f958e0e56e2384c70911fd26f60198d8492d725ac4b7453b8a765ef44b9453b92de14ec2ec825b004209542e68259002a45f437e87f324a2523c2038147041a0ea44de95f506c6254a29dc96f070a0e1c2e685d90dfa096c010825504b2005429d9733028e55444de453b93260e141c385cd0bb21bf412d82590a7655444b5c98f027225da29dc25b0042095400a81470a761b947ca896b12c204bc7bf57bd84b6095c1bc835706aa1eec1078406af770664ba3533584764cd2bdcc8c725d152761209274938325bc4bb83bb12c926f64b78993077a25da4dbc1612d0526961c98341068624024d1d6a307a926861dc897692d325941db897692bf5be42ec8021236225a44db895f137a52744e04967adf2176401091b112ce26844ab89a3293a2692bdbc0cb0eed5ed61189604af671ee49d0565b8462596a4b6c5cd002a162c8cf89448e4f25b416f896d05c2129c06f868d0e4d54163a7819f04561f74a8257698b42066c1129768a93b04c4a4e57b185ce19aabd7c7550f395eb62b6976caf2715dc97c47ad84b609547c9831d1ef90d1e3d683468a77096c12a853b204106c60d89792af5717342ec8702af531a1c16d57a7af4e133c2698fa4af4f3eac27490dc8eef1f7c95f47758eee1e943ba57a58826594435557a3875a0ea4327944eaf430694aa883af0db21ee41838379291d5e7e0f2979d812e4b8280dc6a50d665a9a4ddd72925a926d63ed901b07e926ce4d989bb0a1a26d24d9c51f0a2626cabcdc0bd25c200ec9d8579988261d6c3af862a840f183c103579789ce134489d579589c613842669140941708a4113822514155e4e12d82590ec20ec2a8cc2290aee02a4a8c57918826087406c80dd032603c40c751258fc6449282bc5f30ccd3a4e749905708864152bc7d78f1d8e1124886578f88861104766578d80e64afa6b3cd67130d5e2e1c49748af13112486c57879d72110476057858886113c87357838f2219baba6c7ef2e995e0697492690b614bbe2d892ef126d21fe43f8844aeff113c841577d8fe61fbc175577b8e2a0d6abbcc3cd291d5dde15f83aea2c70f3c1755139a1da3cf27b5c7c10f393d6e8b18f6b227211ec7ad5775876e0fe2bb9c81f0b61122633b8488aaa30f34baf529b877e4a6a443d551110d5dc68b98fc709a644ea87bc4cd1f89306660c84e7099e43dabb0c6c92ec15dbe11b81eb2af708540c7537781aa126a95bc7db257d261e3f1869e93070f3c92844139306104c4c3511ba236133c88849b981964ada4c1c50d1305258e4298f5309a23d6a47cc19b11f1257605493769233115c48c4413882655ec4ae85270a4a258a4aec4132af626e4298895caedb1d2c3ed8770aed717c4966576981524cc2bb3c7292a515d9638a93aa8437086c3e857638e2a0d5abb0c11310d70e44129886b24c95d7e0d283a8aebb0444b32575b86420be225dc5a30b4212ea006c00d117a1182403c5f1100d5d6634884870955243601585eb1219196e31d84730cb55d5e0f180ba85ef1c5417b57558f821ee43a048858c1e2212ba9c73f2ea31f043cd574f8aba5572ba6c6330e7d4a5e33b9296ae973e5429d574984760f4c93a5747826a1bac41b4417a232447426a910c8827104c20b974582c2140aba1c2432ce955ee389957aae83085410781eeae7f1fd49d047a381be1e8ab9ec2e1057d5cee36b84c2ae734bdc43c81eca6970e0c9a54f1f846e4e3a78dcf1b1e3d559e11b9566ae6f15fc57f57358bf619aab99d733065e14eab99d7331f160c647bd5733862e0cc480557318a5a290ab97c7d10a965042b96c78b0efe1f42b95c48d1b31573e24a95ceae53187438f93f0ae4f47240f648f98452158447c57259c82))))) (q (q (q (ReplayFast.packedGroup 6 0x1f8433b88c91186208448880ef08a21a7a1fac57712b90d061a0801f0bae11b483b86ea86830d0404683f507a625921fac7270e121a441fa4341929e25b4112872701920d04076881b105e25bc4be89771c0626024b6c7270e1225b4348808d058a458c4c9496d92de1c243eb838f011a0ecc4a782251232066c4b5c74b2e8e260248cc97703622622384c70905ca2632384c709129e25ec4c5897f0e4e02341d992bd1132207c2d888c7088e4ba23b9c99312d625ca384c98d0ee624641c985d7003e11b4172801f002a02ec04683b30e4e0f9c4a7896512fa25ec064822512da2624384976892331dcc17283df0119231621f8f5e9127231448c46eb91265eac573897d13261bac4b748938b9a59023b9c5d7003e11b4a57894f12fa25fc4bd87731fde264a3b9c727011a0ecc3ed92e310c6226444988c712424c7c98e898908f611e40d8877312ed52be83b808d0b9a00541e98ae72f5625f44c9896f233e1bae7ad86eb130152b643d818ca93317d43814ba5a8d21cf4315905694a359345288a550a222e929d4c06929594df60549216a06b1f5c372836f0ede4bfc81a5351a09e07b299cc237250a07aa93ed1a724f9251e4a39366a66f408418f8ffea6630374011530f8e9a5eea97ec0b7017221ea917c233245d4bae28093610e2e0c1a96ec097008e02fc2fe86452f614b26108805b243d49ce0368022a49b5784011524b8f8e1ef439f5237845601cc90dd2732c15482602593dca3271864b3d513f851e0b6a209c4132b15423e20995c681e3104c0784b5188262d4283fc4132e1541a620996c6a0b3104cb7d505588265bda0d7c413035d413e2099336a013104cb284ff188265a6a7cac4132ce53dbe20996b08c57104c3154f518826587a4a0c41312813cbe20994989e4f104ca594f2388264ea26d8c41325f9366e2098f5094e7104c9a8467d882619f24e0c413246d06562098194934b104c90d41678826059a43dc413232519c6209867080f3104c03c40238826008a2edc4130bb50d1e44a889110f6220c1a349a1a0122d324cbc021002a0532136c25b04ae09b44cb499f8e263c3210dc2190435263e3eb9338930f08c41fd496989c65e5a48cc56912311dce3ed877292af19dc4c3495587665cca259c06b096512f62e884bc8b5716acb83433d84860cf2477d4cf0119223e36b899e90db00c4476480d8bda44fa404c5f110d91a5e2f2947c80ef057403b45a78b4e1a5a2c8c70f2d0d14f604a936e81b7104c162872701b5128630c94ae86d715b4aac41c9845a072219ed5ef24110b362be96428157089cad7408d859a0dac046849d131625f4172897b10124be2046c08d0156175c00f846d2a9a0b3419e872712fa25fc4c4974f131608f42c884a10d6e41dc29e48098ade2602166c2cd0156202411c808d0b9a175c335897d020a14f2404c08d015616442ac880906d625ec97c898a90130b8c166436b86d60414209825b04b2023494a8977101a0e444be85d70b9a2024348866b01560dac11c85d90ba6005429e858f233e2604b44841b1e4e41fc23d9078901b25f42eb85cd10121a44335825b002a20348cf8981083642bc0538f2e901b04141b54809931a0b9c1b5474f85ce263229ec1f303e2461c4a292ad0f410e4e2e685d71bcd0dae19e836b076a25ba1b5c97b05ca0b3612d8259011a4a544bb808d015614ecba4823b1b361c9c1f385d90b9a175c2e98387070a0de44a7898d131226444aa8973019219dc2d09504815702ac4b24157804200540a740ab859a253c1b582cd02ae096c12c808d252a25ec4b4822704b60964046929512ee06644be87270b9a175c173866b131a0ba43f192c1131222643a7856b111e14f469d92eb01565a4c96e436b85c6253c166c1570e4e0f9c2ec825b0b9a175c2e980c9044a2704166924f067a0664bde8387070a25cc4b7899112aa0bbc6d8836a867b096c12c808d252a25da166c25b04b2023494a8977059a0e4c4bd89c102ae066c2d08727044a03241f387091012082c19e889110ce22244b9886307e6480c3d4833b126d1c2629a825b04ae054c384897306aa0d7c1f98899106a2604ad7896e8e13054c2ec802102b22614264849d2b56140a1c9c2cd02ae02344c486b705d10cf639380c907ce096c12b88091122218c1f987df06be5d8c4c742e98fd64c3a166c72701c60fd2164c9a72b72265a136d29312ad08a633b963a82af27044c5859f12ca08a412d8259011a4a544bb81991ede1c9c1f3825504ae09b47f88fff05920b1c166898d0fc226944b997bd02ad0b3612d8259011a4a544bb82551ffe0e4c39382571fe20b1c16482cd12e629cc2cf872707ce096c12b87e5257a2264448820b1f2a23fa166c727058e0b242cf83e7209d09b64c589650452096c12c808d252a25dc0cc8f6f059a09b419e82e90b9a175c12b80152c1a25f4335919f1e4641642409054867b25944d0897a84db038c2cf825b04b2023494a89770e4e0f9c2ec85cd0bae174c16482c70e1225cc13682e312f61f9495e89a51132082c0aa833d12aa423c04082a11d4642842f2880c8e131c9c16382e302af096c12b9051130a167c39383e70bb217342eb85d312f64af444c820b02a6055c1aa837f12a90b364c589650452096c12c808d252a25dc0cc8f6f003e00544a780bb059a23bc38483411e59) (ReplayFast.packedGroup 6 0x50daa98c7132af9542e31d8932aa0b301c5a654f58c76542aa67c09f01362a22a62c9c9060d530e3b585b897572eac2898bb8a9830facbcc87d092db022c4b64c078a56146460354b387121fcc3a054af835a06a401154a58e821c3c183534d8a262f9a27fc4ff26994e76021817d030635749ce80bd0396266aa34c5f31af94bb610892eca8230fb40af8220a7a3036406784aaa77f08e44d85337ae964cdc7bf53bd88c61d74b7e849aa7530e5c8f5539d803635740218db101794e563f5858b0b6d150e27c85410a864e229c7d34f10f206329c4c7d1212e52c29afc6e30afe1dd298fc24302c2063a98dc5f12a614bae06d82da80cf0b3c9da406380ce018c11051ab808a46aa7f1c01d02993f765738fc5839608826d7cdf9063a36ba26acfdd09aa3f8c2768fc489ab135426b8fcc9fbb3f747f35233813a0882917c23b034a0f340f5520b871606428e5c46d08d619342a9504d8442413c82651c98bf651a491186cb0d9a092c33451b58e261d128d3c1ad0441464e8c9817902e63df28c9ce8102ea39828c6c6fb22c61b2c36686aaa2c7598437d5097a34e4ea283bd1a72325092e8d3824aa037469c80d5073a34e5e92833d1a72d5d41368d394f4a053469cb934ff7a34e5aa27cad1a72e5d3e4e8d394109e3f469c78f4f2ba34e5cb2209d1a708252c9e8d38b269a6b469c69a4e0ba34e382a43bd1a710ed3c4e8d3960e9c77469ca524e03a34e59e26e3d1a71f2935768d395d09aa3469cb554ceda34e5a9a648d1a72cf920c68d38830982f469caba4ae7a34e530a544d1a7239129ce8d394c08d57469c3554747a34e1d1a4e4d1a7263527068d393889363469c9c749aba34e4e524d3d1a714e5266e8d3920a9273469c49c4999a34e48ca4c9d1a7138126468d391b4931b469c8e54989a34e46323e8d1a70fa108868d382208157089c1e0969d0155261611b94b5031d25fe8d396ab2051142e546850b151125f63cb866c92f73fc43a04977a34e072ca7a4973a34e4ea421c40038012000c057496f8fe25b6a4b6d1e912d700c46a849678a263242307c60f11f52586003966484a71b24129495f8a1629b24aec5d10e01256e08c94c492b30074160494f801e4d7a4a6c9c906c2272a48cc30700264662477c2b5075d238601e814e8f5b17c41938dc68dd30d8c60b46e1807a051a35ac5ef063a58a22e5c31f11c116b62f18037083d157e28c8c8c8a7733b461f8a8506e22f8a28ec51d0ae6577a28ecafd0ab62be21a0c5d50b9219aa19fc00f1c750b262118421001e172a156c575129109be34685ad07de3572136c51f0a4e2a62125c6b52dcd06c69bf811910ae4d6c0a64021a5d60594281401b92de008400d825b04ae06c41af82e5049609bc156826d06de2584949899a855b0ce41b2895a84df0d7c319874284970dc41b1836d059106c601081b10fee092a0d8c02105ca008400d8341055a12744c5833f03621e643aa897b04de25f20d8c08d07ae06c404683b312f609bc97c89b10abe26aa19fc49d131602341d98559113a25ea156c6b7004109be04683b31312157444e424b8f721fa447741579e263d0c18e8f2a8043008419f801b011a14ec20083fd02ae5de41e9894f067e096c12a824b0a3a1eb418f83331ff9092e2e685d70cd2006c19f895900421c9c12d82550496095c4b98977129a264c17782ad0dc21ba47fe8f2b209a425c137939d2c9d055e04683fd00420cfc00d8919079e055c4bb494f84b642644b982ef12ed246604683dd071e24620abc25b04aa25cc177815721323ff449bc3331f25174e3eb8657277d008601085d90b9a175c2e995b913210cfe01085d904b617342eb82570ba60d7c19f976313210cfe19f836312e50cfe010893712a60cfc4c649378bb217342eb85d313210cfe1af801b067e18943a1433f8e4e0b14175891906be253c00d833f13265a3c04683d302ae064219fc7270cee1f5c49b891112e60bbc19f49378fae4844393433f8e9a02341d98727244a220c49b8395067e080c9de495b93360d844d349198e4e253c04683b3058a0bac4c6897712320f341e78965132608940cd87d712d51dce3898740804300841af836506e2096c12b89732526254a010c727058a023441080208a3b023400f80152ead008601086e713010dae05396d32c9d008600d894f0e4e0b1412d82552132405c18d8fb305d6096c0108257002a14740a39293011a0ecc4c6897312ca1f74177822512ee24641b583cf13251476391825b04ae1dcc828929312a614744c2495984b6095412c90671fee0c748394773811a0f4c1e68772803717642e6870100360b941a08633093a253c4c5897b04661c9c064808d0766095412b92bd1132207c077806f054e0e2c2968952803717342ec801b0e012546910871327a1006e00d84ac8e130324917401b811a17642e6801b21465d0a00dc7f12b72175c046947b068216b400d82550b9a007c12b801501062544153872f12b24e842db932f042657b48cf870912b62514247846f236a06c43aa83d892b7008400d801f002a26641b0895a92b302342ec85cd214525460468727058a20861fe82ea8e1317642e68703002a17341a087f1233e16dc109820f041a4e842d6808d0e4e008400d801f0efa1f44249848f2d0654d44a2895f12ce25444ac87e301925e32375c2330192)) (q (ReplayFast.packedGroup 6 0x30fa7f3c4e71fcd3146628981507860f145715023811a36c491344d989b2408c8a0581597d20f1c57a4c51964231441e08c0c98970dc462557cf86de0db45544c1386de0d94609561f888e436253ccd510a091ba6374961f14de0d8453c561f86ce0db45eb53cfac3e423c9e7543d8242088264ec26d1529157e2af8c9c840f1b0c1035393811a3c8a0d6c01d035a50f294cceb709023b0a64fc57d0b02327a947c5d50c9e5f6c3e84eed8ce2141272ec67d2f9d25b623d896c9caf3bb472b84731cb93bb624084751dd9384e9478e1325321352581c5af27262c0a4b3c51f0a56259ac09c9ab1f252c0e25c85710ae62c0ac08c2f11c4e0aaac07c7132d296036aa78a592b362dea4fbc9f70fa1602eaa68bacaff72d3cbfd8b3cafeb2dac9f543b987722922ac4d7f52b122df2c04d5330e3a0cb4b26580787360c12c02c09f08d502de05b80b90045600e1cd8e3aafef5fdc52453bf87be4efc1eb5801a6c22942bffc5410b2555ceab9851f0a4e2952bfecced26815fbebf7851f0a4a2eda698c3b71a615fee1e28abcaff31f0c3cf43b994b60ee45234bbf8fbe1f6c5df57f794b60f1451657f587860f0456a57f39d9a111476449a393460f7abf8d3ad098e410a93ecadd24f95fbe5d0852b1739592e1f6871520e652442c8877d0df219f4ba75563a0ee5e0aa96d5632a594e465258b830a2e2e1a97fc7db0ede4bfc9c84af395e6592a0d4c3af035253141d546098c120aaabf6c5fb0df55fae18394ccae4714746388c610ace2bfa28ed7230a391bee67686fa87b70f6c8ff859aafd300dc77d471b8e36188aa60cff129815f9e1f58220afcb010c57353af80564eba690cd2118c94a9e2e292a6a20f21ec0118989031d0af632782bc840f102c1034f47a20e3d1abefc7ef0e7a1f24bef579787d60e8cbcb57e385765ac469a57df8fde1cf4b6e97dea20f11ec88357e1a1aa3cd424090c8afbf1f0464857dda0a245ec9b055bbaa8656ec1f590772b760e744b957db8c261c82addc2bd0576173cadd57d98fd21e6abebc6630cca2694b1b57d58f02190c33755e38e2605b2897c44d088e44ba5edcbdb2bc553f604e94fcafa71c641ae57d189f21f42be7c6530bb55f362f9866aaf97541c11055d98bda17c4aec9048af9317d43be8e02ae4f0ec43ad97269fcf39dc7f357c7812e126a2fcc5f926293e0e7c1897908863a22be2c5f32d42512c3c687811c055f0e3e387bd0e815f063ad875f16a12a3e54791d2ad6b1854b5a57bf8f92087c28357a58f825e92874d0e31d86110c87456abad5634d2bdec64512815eee3c985fb2f633fdc33457ada5421cfc38a8282aa87193caa157a58ca61c62bcbc2212f1f0474a6250438ec2410a80dc5fb20361c0abc6c1a9044204741d856b1802e5ac2aa1c39f05792a9e6a891b09477550c51d8aa6a3bb47748df54a788a2529abc1d09708755dfe00e80e0aef733b438085c50e415da62e29314ae6749f441851cba3962512a16d42d060d5c1e3c19706ac6f1c643e8431fa02e3ff418f8f7cac075cccb1b844f2c055d5e84b8436ae9f1f9c60b57339e9e3d5c2248e52804307d4010502389de1352709c4d509e64a3a374cbe90dd22a324fbce130e36176a4fad4a7089625e24e3c9f7138e0d9c4fa48c5918a3d3c2228f56918b112c4624c4d989a408c222902a989b112c21f90328a17142c5278c450a2e3122285c50b0a461444626572f9f26326ab96c04529d55c9e3af85da9cf3052c1208ae69c9705e40ba8e7897b72f6c0ba8e4aae1726ac8d857078f1e1f42af1cbdb1c9d3f663928f3e9e13578c7ec4f039e023c242398f029cef13a427584e5228d39be83b84388e3b1c747e48e7708863f3a38ec71d089e1104737471d9cda11247e047198e3a1c642ed56fd858a1c9c1f782b3073a21ec11056fb8c9a1f42b7bc7310e6e1f42814c23720515b9e22884451ca95b4e4bc8e89089e529ab63c6470bb55ac600e816cacc327040ec81cd2cc15abe4e4807cad570e7411056299e9658a47a2568f82f25a3ab54ceb52192110c8654f399c9e3cdc2218f3889ff01a427f56a79d6a1134864551d81320382a79c44b2191435e86b872b0e52448a913c23703d5478624692269dcf3b9c886844522093b9e21f844b22253a768f0813e9d335474a798edd08823b9a0bdc17b1d3a5dfc74c4e9d8882110c74e564daf1e593488250d7a1ae1c94869569d9fee3cac337569b8e423caab49c0952f460aeab47c1751cd55806b008eb4ad131f9c3cd5687842e08440f7567d8f821ee439f567b83be074c11056798e3e3fdab39c04729d559860b68220aca317ecbc1564da226113c7645643846e2412b20d0d706663e8ab14c44f1ca1587e7f88992ac1f1e14676560d8bfa19aaaf6cced0bb556fe1418831034a56faaf0d01f089e3a0a0c4c18903020882810c32b2041577e6ae80beaba318cc3f7927105ee571e93e8282ab5f3c343a185fb1fe1275682782208203046401140f3820203cc11049c3ab5e27544e3813513852756098813313a956be4e789fb025e2762951c239034a07b20b1d2a3060a058c7325599934a1e628edc87b23b5562ea7d8b39167a0da45a65575835e154aa6ec02f0d722054a6e53f7a7ee097a732d77b06b6184c31a4be780623994a1b4bd597ce29b41b38bd4aab319c428154378062) (q (ReplayFast.packedGroup 6 0x11d4240915eabbf075caef4f6389ba11cc2408f6296bb57c41b1837116b9495e92b8edd0906394a942cb3f17160dc45254d57861a0c846ab4959839a4a121d2c64f074a2564705546fa0b2155a4e3d785138e62cca3798c6b193079c831546fa8de0642c63c2a7316718ccbc24d8b8d76362c1535785938e5e14a90815f0326090c5d45785b1665e12c62c9ed01522b3ac61c7290e563ddac60c52b16f55cde581973718f523e63f288f8983f0d8460f58bf892a25ca1b4cb77176e0da45ac58bd88c61652627c9a50f3530966128361189d62ee84b822112e6036401158b98e324b52c5bcb8b316b2e0c2878b80954f0fac55392e4b1670b94ac54c3f96ae2e841b48b70982730fc6098be2a467026491958b1aabe5aaac45cd5d25c1271e35d988b1e1a1c4ca76494d929a271ac45d78505ca622a682c435086e173c682588bb1162992bc3d7871cb6112c7295787889a11447ab549ba9361d12bc2c6bb3139415682a97852f0d62be762844d21c962b600c80e1227161c63889870b157124411058a99ab20c546d649e193c22712c53ca4b16da62961b38b54b1475c4c2c955a3a3da568c07749e193c2278abe3c649241d03760b480dcaf1318f48f74ed989023b62ba3c0912f8d3c662408f18abe3291452c836514854a6619790e481bb0374af850fba532393a82ad0e12f123ada78cc0331e313d06b07877920ee5d1a79ed0551e7a11fc24090fa9e7b3d0423e8f3cb1431d5c1ea539985c24ed28c0cac30152278a887d1811e8a443c241910a9a4301249094a9b9a424e6429185211535627e10b806cab0351b4ac0589db13a43842288eb6b13b112c2268ec0ad6b357405e5055a1c6437c2418f3694f35ad42ed905514f147be2f591ef04cd626e76283331cd162666a884c2a55733b49555895b12a0ca41898e7eb12b3acc1878e8eb0bb4244807831d21c9587ec2e961f1d6d49ce051894124e535ee6bd917ea1e721e40c84b85a1de1c948794b618ed22e8a416c9e517062b145c28b81167e2d84112882ca8031ca4a00487fb12a493a1bbc37710fe099ac4bcfef0cd9625699798938d6e25f2c48d32f311f0414a7b435ba2f60d6ac46d139060d622ea908aa0b113012c5734ed388a23b4a3fbc2410fee101ac43c4ff09354bf60f1808d25f96216008814eb1070964c2d58818426087c0c9587f8c7a24ca918c21124612e662898b98b0fb1854bc1587b8b8a1092c3cc2b705b559be34687a301be59bac3bd2f916d961d653985dab0e7078c060435baa4210d4a5b861d06b561b6346986cb0e31c4c21d586f86ae13fc1aa586d81be0b6ac35c1052ce561a601680371cd1619e325864f13216196ac09425022e045407992e08deb0e8c0d946ef8a1a2a922ddc6f50b761bba7eccfd91e85618e2fd83410e01618616995c8b0bf1c4c528585b8e6a1cbcc2d585d889a10fc75c585b932633b4a4c4a6d8a2614b453658519d7e1d9c761584982420ebab20d64120195dc689c8308a2e71fcca4750f7860e07d4b3844e5a2e65dc427290f69fcf1cdc67698509cef3f9c73b4d71815235c2b15d8490875588eb159622b0b3366c16d42cd859a2c42c2bcb7112922e72c2ac5ef22d9614e1cf83d6946704d40998a32b0a31d8cb7b439986960e64110584f865e0c54858584bb09640bac26d3372221612e2689026a66f139c268910892ab255499b5849a4aa41da987c215261d611e0f081d5044161160d78556adf302340f196f8b0870cb417c58258f921efc39e581d83ba074411057a58f8e5e92a1ec3092b4238ea89cc11d287943b6c0e866c9c2726240a644d9a2020c7484a44d59c26135427884d8a0271fc43f586fe98fb1fc463e4f3b9e360c9c6474f09a1da44e4c1284711e753c0e7d7901306364252647cf031e1211ec2408fc28cd317ec7fb87790cd12abe5578c8eb0831924234583f8baa11a2755d4c90baa3aaac1ed53d0da25f9e090811d2fce0c12c1dcb43168a144452158398c9211bac1bcf6f2a111cfe3f3873ea9df038ca774597a11e165ac1ac7032df7568467646498c925bea25fc4bf20d560ce29f84c4ae2f488cb8b559b86e6566ac18c77d303d60be3bd981eb05b1be44c9582b86664f1ac14c7912871609e1f687151fed376e67d84811bb560968768f36a1cf6094870843f21cd6096222844b21b13c0601c8f00a6031ebc980541b891a506ca6f58238fe21cf2c10c7e70f3958de1f69636a84754e455b4ca7aba611b4235875d2ded32768d88c9a956b508c24d426d84da32742968c60955f329c5578ab4994f144465357e980665fa2780c031006a3c02c0fc7c10f721cf2586c5070a020594756451796222c3428b8a34b03b17ec3c2981b9fee19aa6ffc5d51bfd606627484cf1e0a11d47e95817a07642dc18d8fd6a61f083c0f543bd877a4c3abc8c2112f214c8611693209b8f08dc6e34c9f8aee327abc7c21f2f1d60562f5883ea27f1a3489f45cb89e6172a99fc033267d601e36c9806a77b1a149de57a18a7e171c237801d0b921322ba3c6650cc60b9c00d85daa4fb09ac93e400d881a003234cc7d70d3159de1e3974683f706940fd53218cee4c828fdc3cd2f4120b61dd882c8247048c8fd552f846e59da590c57b164145065818c9f16213ece196832f1f653f9e2708fe69cef39dca974e5d85ce006c72e4c399872) (ReplayFast.packedGroup 6 0x3d6c1978f1aabb7114483e51179e1e0b6cc3695da9e8f3d1c88b592bb2563d5c7ba847d1ee164aec95914908fe45aac95c4830902450ac7ed809325119a63e087b90cd11bd61f6941122721bd2a9fc5d10b9218d4c7e4ee9b0fa3a9e78782a68ddb17843764e879d4e3a1a605cee92a7e111cc954beb97d6252460546f5813a1bd2a9fd53f1ded64ae8199155063a42ca774c44508a26154753cea7063a3ba25e3cbc717d2302cc928ae2a6eb17f4335958f288a1044322800f26e964a65a58abd167a2c8c5a686770c4e089c89257bd8cd637b4bde585588a211147434207821e081a771c2672c2e615272fc44508a2397c77157f3afe61144c93c4472225649633b9030a23f19b49168c51223d5226c92948915f564962bb855d1631049e10e8127266121ce43983f2b2470b44b7e58f7b1ee2d32c90c54d08d563be7f484811e0d554676e95511da93f5623e84731fa962a676e8ed508f6394a010d361004153162ad9164968f63bca624b3b96822cfc5918b472aba2ceaaefc0c10086577ac4fc1cd028d04e65ab8ba117462d0c09c8b62b0f3032406689e6a6a3013ca5a81ed313e4d427c2c0a9145d3036a4f8a3097f749f41414bf7899e3e12311c7d10c46416256fcadf169915c62b88c01181a15ec5fb4571b0f22fc42b88bfab0f315bc2ba8c04a9831ac4ad74c2b877e30aa94cc321253118be31794c0afaf0fb4beb4977843225da9c3d3870649528ea0294a29aaf355cc5458038f72600a98bc3cd262d1c6e344871a8daf190c36b51b58fe246d206bc0d730f112fe0b284bea27f037c89f410184b60402b63c2592d8d1d3e3a7801aae5f1eecb9741638da2058abbdc7bb2ef556fe1f595bea5b7089496d436b8bd60daa947c64b251d53063f794c0afaf1fa4beb57c98f125f227eec0431fb946362fa918c92ef08344bb5035878640d2c01c7c330054bfe1e192fe9cf30fa473c4839ab1620e2c8fc32921916476c3083a4b2371c5c93f5761842a0874bb053f780624fdac8cd04f03e1645e13d82dab22b0a2cc3682eab22761843e85849860e61241824fa39f4643440dd8f34b2232b3c1e08b76b21f460c87251a7a34e008ac86cb8b149614a45c0590b815227a2c84c7a305d540fe273903ea607191cabc9302b20f51fc060932d06150e961d287d0a2830bac1459140b20b0e14a4e483996862cf45a488391579640e32393032abe6234abc5901860e0c140908f68af5f09dc17556419af22cf25fac7eb0b165eba2adc55b17ea3002810c04328fe05327dfc955064a0dfc1834fb3a6aa01f40af8f1e864b3ecc7df832520423dfa192c32506463e2a7d9d6411f66405c1988f7cabe31eecaf85565846655927dfc32706420ca47df58ff9d8a3adc26d8ebcb1fb0a0c153435586ae0d54afcc7bb2bf163ee0248ae695bf2b7c1b98a2e8f5f44e418141418f5e0502c7cd37d113163de5fb851517e563d6c0395cd2e6563cea8381ec98eb090c9d845678ace31d299bd337230a01b2aacc11b2ab1547e0ec81cd133544ee01e8187010540be009951e901344ec404902f0bc240aac78cfb506664442c77c3eb060563b603094b095cb3f2418d90ac95af2b5c57258eb847a07aa70ec44b087e3872c74c61927e1639e43b81eaaeaf03243bb54a3803651b48344adba9465d5a56bcad715be28bc9908adab1cb00ac03a4ee19dc21144226913497bf1c2c5ef58e38b6e083cb4158b388823a9a770cee11dd6110476a584d9dbe0c747524e038ef21e147015337811a62cca975007a00e407c18c9046a2374cdc88d577fa3c62b9cbbf814ea0f7354483d554982965522bd8c5b32f6145668ac984cb1c300b401b8e60a95b08dc6d894acb1bf5bec3804b1b9e1e46fca0742cd8a3a2c6c16658dd97ca309c1dd8af0b1b738d4be9838c9b33085c10881ea874f026c6cc41679fc605340b3811906b9086e1a5834d074e086c11058d988624d82c6bc05905f94cc606c9330b1ab3fdcb1e87d0b1a73cbc25353cd979e17bc13393cd0d69634689c8e0a9ed71eec7b558cf894e575425145a98b523fd238dc4310e356336178844d08963372c55d4973155632eaf88504b09f631c0c6515990a6133c273847522b136bec27844d2c39356e6d78d5ab09f612cc27984c92bf148c4af58c783b6073c11056bba0a25c848df4fe380223f8a36bc77f0dae5aeabcac6131e5541ee93f85412fa241eabb0c0a30ce1596e306819c9be71c946f94bd7a6c601f436c938c94df2fa45eb8bc714de4c8460543a784420e9cbb84b1396262bc44ec965b16095cee0b3835c8ad72b845f8856b17fd5c8e3aa973aa38b06e47b8513b901217bc2f2914aa2670c0c83383052272125cad0507b9aa249e258ed0ab20f644ecbb0913292d35e544b445638af615f42b18b1c98134714a5d4bf597fe15745f8455b98122fd42ad8bf6859b14741669722a2cb2f944a48c00a28f46fc55b496992d2451c267916496375c8c2b1857d163515460d38550a28361b425444b9a28212e2604c56f0ac63022c59c1f1034636c2bf3c07d060e056c0c65721941e3c948f54e7f9d1e0c6473f547587ce5c82a23c5fb202616dca3a8791288d3e1e7c38331208d5e16bc283052b42419abc2c3af0352085cad0988cabe31f043e387c913ed4076bf383068abf259c2af4f15a03a3dfc0dd8f14a2bf)))) (q (q (ReplayFast.packedGroup 6 0x12240a282a1052e0a3c173842d1f664a4c8be8b4d1072631c2b881610b1a127c2d997db0f1e62dcc208c389073122404681450bb308fc03b99188ae345f45a698c702c2301a06ac0d3019e122417381e701aa3efcba180d5019e0b9c24480d31f7e1cd439797bb0c5a03e411f82a101022564482987d03ce0ecc9fd82e30946543c2fa89b330b63dbc247922d128a54b4c3b40d5847e033c15084890102256407c890530fa034c0a28077044250440f393fb052e0b7c17380d527424e9c24f88390f7228343ff97c512d255d423489452549035615080f9047e122404089592822079c9fd82e312ce12240a28081054201dc4d994ad01f20b7c17382a12eaa4fec14b84a30f1e15c4b46950f12d22e6491640d3819e0a840408190819f020406740d18286373a067c1051de221e411f8f1f019e034403b8193243e10ec27f93e312b90346244838b0dfe3fbcbf740cf9e3e12247788143028a033c8ac92610912462411f82df04d20a9c41885c50ba2257430f95ba819f12241738217019e034406980d524623c8c81185cd0bb2579cbd5870130625bda78fcef1047e56a416f928f281e3c7c03b921f054e5da421d4f1f89123bc40a2814305c603e411f817f223e3c7c97e8220a69b14945a652fd891207340d382e725fa49fc1a087a1266f5fd455852fd92d2597c558528f9de203e48ac928e92cf259c1b4961ea51f1d0c11f921f2aed47e69c098a2a2b312240a18145047e05fc145911f0442073499b511f83ce4e4cc634ef1a4163bc24b0c961275d3bc611f93b12aed3ba69d88ba89d471ef43e1879a9d270e5c3d74dcfa5fa3f748fc939297930d04a22969a978f0a840c84b45aabe52fc69a4aed8bd64b1cb274489820e1224576823f043e5bfa576c1070912373c28ac8793199122608381051de20644aec93fb047e487c93082971dd2576428a85f5047e3bc40c9815f0322215c14b828f05c60b7c90f926124620b9c5738011002a00945e48489093e404ca2396fb31be2d44a4c872f0c6e19243b28b452a02543c2f5917f108e242432f856f9e8e0c84a9444898c4a2f1cbfd92772c262d9c6bc963515da2b0c594856f09112f1e31295012d523a4c751830f06762f1c28f8bd2979317d417182e717921e244d197c90efa29ccae498829d0f1d5c3f5879a8f1f0e4ca444571a4f24014a9f84652f86126a28ad5d91de20a5c171823f05be064c0af921f24c20644918807705ce2b9c00880150a2a15c43c7917d10723a1c906866d24ee2d0cb2091590a1a2fca743d17d2a1e50043f8862d0c62313c60fd4f9169520e693c86d3275654fa2b8c515093e3bc4918823f2bb20a5c16f819302be487c1738bc90fd6304c7438b448a2b3bc4918823f03222b9c00a80112bb20a5c17182df0326057c90f926100ee0b9c251988d0a2a1e3c8be88392eaa5a242ce97fb0ae24d3488f4515852e0b8c1738bc907aa1d5c28a862d0c625f0cb46849b317a4f3a28acc1f0a291e3e3d7807d0db21754bbb4515876618944d182bf276a4a3c3c78514abb33bc411f819302be056c90f9261032248c4c448ae731f65f9400882a705be0b8c41885c50b9e174430f82bf2e160c1c4d199312b7625745d4917d093e2d0cb20846d22b262daaddc7432d2a1c0aaabd4990ef626429f1d6951b652d165a1850d168940fe81f984a82474edc0919744a7471facaea538fa0ee10ea981c44d08963a2a885c4d11dad42ae2e8950727453bc60828ef09feb02343038c4e9f7f10b49a04ef187160e14ad48081047e0b9c7788429271e21e42118421042a00442e385c905be0afcbf389a31f7d3bc6855849f07160e14ad48081047e0b9c7788293054203e416f8ff518261fac7c14ff5811a442c3369303272a4a547fa912f031a08844c48ae7002206ca897c17f3009442e7c193950fd6442c933811715ce00440d9875727c61e6a885c35f120a0884a5b817f31f93e0ebfd8ab09de342ac24f838b070a56a4040835f047e0b9c1ef93950fd616dc4be9259052648ac150828b01f20b7c609910b2d5656ec0b0817f1f063bc2885d25907be0f543ab82e71346499c8f18e6f181664a2743d501225e3a1a855c38b2fdd395e72b98a8963b437c88590ab061a2c7284ec08b08bd426e31e91c69d47426c7518443213953961e08b429f1f555ca728b4e9de308fc0b780e31e262d0c77896231f1e01549d7522babb248aac9ac25700d6008ac99c5d526a964c64d183a8a54b317428c8c648f1f1e3c95259258bfe37b24b8c9710bbe179c8a558f7813e11b24aec5c512b915563aa8554b11b17cc251920d2b1e126a41cd17d107161361a0901cb00b013c4a0409d813a0e8c73a9770aaf318049bf53e387d655e4b7d93e29f7f108421196e90b92004c7df9400982744e460951d992e247648a585e7229147662ef85e12299471e2f3865f23b2471a73fce7f062a0cbc75957fbab125feabb3c47d100d3a1ea80984d087e3a1aa44c5f32f795006ac59928a69b4be49a64c39aece3d6a60fc07d0b924c54a9f4c13b11a56845a34bc985c60f7a28ac515160354a47ad94011e3514565e48515182663dc1b78c1e8a2b30e444e94890a2a2c02aedc4f90875457e2a3980498ef457c23d913497932bfc63b8c3d324a2f225afcb5f07762b0a74bd5db1d2d64be742845120554f3618e93ccb25b) (q (ReplayFast.packedGroup 6 0x447c24795ef0d125d0c3e3896500de0e2c90593ab2c4e498499985f51ede51bc2cd511f945a43062938ac8a157147c5645051959610ac478504f958e28b4af785191595408e55d868d158d22fe32b87d70d3a22fc2424fbf85ba2aea78fc6452e693bc603b81e530c93ab67f7814a9ceb0c0c182801d1ce9033633b9211019a4872717d59506ae1b442ed4dd7a6de644a158c63d0561373e4c892aa9b231914a3d4d679e025fa24abd5ff12ad35664ab929f257924a64948b789a8738bc6a18d0898730bc467d8d592c2a365a494c07705ce24a45ad4c2599f611fc6eb4c138bea458a604d18f21be133c87a4c078f7a5fe2602d3d31d4d2fae30a90c0974326ac7564b5f8b1a4e8256bc7d1069a419a08fd1b124f2047c0c74aa9969a14346124a0d80f649824e0c285138d1e3e35b93d881c3016c070478d80c244ea30cc44d0c311cee7f784ac824f085c0934733a4ce090c84b849d04864ec421b4619887e3b92251c0c1055b625c256414db0aa1e3c7454081810225640a682e7055a128c30c838101f20b9c33687e7047201dc39981cf286a5b6c593473385ce19b4c0f982089470b9c4ac814d055a19b43c696db0102256403b8381141a1862156c6310e661cecc0d414d854225640a682ad303e5a22156c08112b20b8c1c08619020a0b7c0a684a31382607c149835f15622aa49da8077055a64b41364aa997ae0eacbfa49c192de01dca1a8239274e073c07c8b26894721e4040414d8c32256404081e715b618644ac808103ce4e9cc0f82e307ae05340e6810505be0e0403b828b01f227042518945276a5fac1d885d50db630247f1846e894703e49df981f2a1229bc0fa94cd276a01dc17384a327221c6cb42937694df25a45c04a0da86a03e4b30414d8c3202040f382df12b20b8c03b804b303e5a348cf9213029a171ca66955f138126862968b868c33020403b814a8af3414455045738c9e0afa1a7c7d1069e571a2b4cb9f0c4e2e821ced50d1d9d02061508080872731942988a94869315a464c8b0e86032d3cab6422fb1e2406204ec09d0d4103762758aa8813b1864b104081941a0374117808107020d2407c8109013a5aec5d44081845e020417380f902126132117c0dd141a0a4c03b895506020a4c06e8955141a020432a835f00ee0b9c17182df020a0e34537822f0ab207cc56b85730af2607cc108c04845f0b9c117430187020a2c4d0422f845e2faa06ec10901f20a2c171810501022834149839306020e04173866d0f1a01dc251839d009e2d7cb45904f01ba2ada5afc07707aa0e643c0d051156d0e76b06967926e90c060408393021203e414582e3020a0b7c506829305ce0d0480e866d0f021e344be835f09464b4c02783012d16069c0d0935131aa124cb9796d329890c06173866d0f1a01dc1c684a325a60d0480e878112fa0d7c1ea8b5f31aa124c24683010d425e34166972f07392d7e5af93b52a124dda5afc3d5203a268cbc681ad042a4932506c08105260d7c1738247093e301c33683410fd60b7cb1c82e301f228341c0821b12aa2d7a506c2e70682091c03b901d141a0e32603c08105ce19b44be878d2ba902060408bc380ee55ca040c08102120b7c07c829300ee0b9c24f89590702301a5ccc49f05912d66a538e88873b5b4c8b24301aa865aac1ce84ff27110206180810505be0b8c1af807713660e040408b4f8fce2ce6b6d8a5081030ecc03b82e707be0f5c9518559010214b49168bb516ee2ccc9908b5895b7418ca484301893e2ce408482df01f20a2c171829300ee0b9c180838d0fe225bc60984373076003c21196d286030c048288435296e42ac56d4b3982120b7c07c82e305262ce45e1838118720d7c03b981f2d120ab45cc8954855b2d2459e8b3f055a2d3a61cc07705ce127c603c7f1182628364aa8a0c97870b8c5e1409d869602741104bc380ee0e349b08aa096730a4c16f828b05c62ce41c08bc3180d268682889a0980f01dcaee4bc3821203e424f83012a8a414403b95b516990c06173834b06021fac9df4301869644e4a1e83012f952d7e03b82e7169a2c8c59e8b4b1486189c33b8d6696730a4c08482df01f20b8c59c422f80ee0b9c537894914ce2f0c117929696732d7c03b838d0766607c59c9545173300845284b3980ee0b9c5a48b23167a2ce45a58a4325f24c84a7c85592d192d7e03b838d0fe20b9c24f8c132a8a01dc1c68a0d8fe25b6cc1d49b380ee55b24b3c0771541256603b95849073111c8a9478f888e40ca2ecc713292115c6ac68b788a2b5cc45a4423f9af22d7cb2041b1875a1f04c0f923a81a736445be40d196da22745c340b99cae05cc64740819492227452a40778172020403b82a1310102e604080b90a2a01da05cc077043e08fc040818c80ef122411f80770172034406940d59b62063a067cc03180a195c5f840778912034c0a18145019e0a84147808105be0b9c07c80d5011a15c42fa81b103f63efc316985b00ee4984a5895b71b6e49ca2b8c0d501a6033c07c848905420a5c147823f05be0b9c2b8935b0bb215640e7878f0b1a127c3f89755182645f41d68b3a8bb3033c06a808d0912034c0a282a10bb11e3e06785710c6255fc06a808d01a603e42448145054208fc17398c7039e21ecc3e97c32eaa5ef4173968909465a442c9457181aa034c06793fb01f2) (ReplayFast.packedGroup 6 0x2e7c1118956890b5a0c16495ab20d61c4c2a1859b1e5612f21f1c343033e5614ab994ed0d220b9c3a780c107c61fc4242858b0d5a1c4c2d596830a025efc0b28f928b571c4cb408421098259fc25e96510d5e5242260d06b2a62087c30a982f20ed12f6389968109f659fc23484bd1a860bc225ec7130fa229e4c1744858fe21c4c2db820f04265a0c835893905921ab46a887d10c561d544b798410ef225121f1c19f05ce0304348874f06865614ab987f129da1c4c1f185b7041e084cb41906b059212f43568484897b0b24b4098412cfe19bc4a244858fe216dc10987d11aa2152c3ae8ba512890f8ea7695852ae6067c1a184530e26166c25e83e30a0254c42e2848487c70b9c3f887130a821ab43e891ff07d25efc16482f1083627a45c78ba316e22d8c0658d708687067c2299573093e0d0c29389c507c6127452d80a9044a295c7b9898f14920b7452043e3aae61274ac2957329da127c00d87f10e260f8c7b7949105421dca1f1d58529da1c4cab987f1093e067c06084530686149c4e280a927b2106c2be801b07c611443e887510ea62d44c178f7087c71c4c1f187d1195e4d3c1784343833e5614ab994ed093e030422987f10e26293c4f4822300e60d0c24e84c10b560f8e00d87130eaa1d443a995390862123484783e28983006c3898f6f0d0a123c1f1d4910ee65f346c482a51cad0d0e229849f13d212745d180a9173e3dcc4c78b7104030b74597419fab0a55cc3f894ed1fde4e9c5af85590686149c5d18b9b0e960804260849d093e2e7c4f48657045601cc0cf83e312de46d436e8b4325fe0e1c5b843e393025f020cfcfef174612745cf86570cda1f143e187f116c6067c6a889c919da46fc3b9896f16ae0a9475882ef1685067e3f88b5f17362d8c0cf83e31fde494c5d1823d093a2e7c24f89e90f8a1f0c2d087132a721d8c24a864f302641ac0a9839d227e2cbc06496110ba513063e287c30fe22d7c11e8fef0e26130492a957d1aa2604cae5953889831c4c3f88b5f2d023fbc4c0875b0ebe54e42ed84858c2a0e76381896e8403149c5cd8ba30fe21c4c1ce8b8f04021f441f783eb165e55745b142018e265a04ace8b8f173626043398201173e19f433f86a9098255f4b19896e8403080422588be873b2e8c3f88713093a127c5cf89e90cae1f5c115807327b21f44339868d0d3a2cbc48d80c91b190d0eab995850fe22d7c9d38fef29da1c4c5278a5b14a6106c3a5839d090a127424f8a570cda271432b87d70e0a0d0c2d5d3d90fa10d0e52985a10d1a124c34e8a412a7214049b0891107ce51042e486db148a23fc2108343215d12165298559149a5a0422b842105e21f4433988bf0d5a295a1ceca4f083655ccac287f116be294c7f78a5b274e53b438987c30f8a0e74526968103f2115c210969d226e121432b8ed514ae18cc14f91b4873b5614a76839d043a1254b41439da9da5614ab987f1047a2d7c7f78a5b093a295c32b866d0f8a1f0c527841b12a6604c458839d12de36248b4439da9da55cc11e87c30f8a56143f88b5f302646fc52793a71fde5ba42d588712d4a00f49548857205a0e745218315215d22c6ac294ed0e26108c7768fe310e11c1633986770fa20fbc52045398b6e1fd425344afa2ee109ca97448588ae114410091350c66295a229d0c1145a01dc4e990511592147c567845315a21fd489d8ad32e861274563850d15960b9438990a7158614e411884ae88a72b2481190c1145a2b2428f8acf04862b14229865715aa4e543f88ac115861a44828807713a6129c2429699157609bc8538acc890b2b14229865715aa2b2428f8acf0fe24304516974315822b0c4b28625305e5d3c1c58e9d157e1d0c3a293df2e1e439c1b08abc88a72b2428f8acf218228b4229869b0c4a0e2c88f44539592147c56790c1145a5d0c2ac807713a62b045618231158a414448a891b123a22c440f88c1113647b438297b5158e0d7c20d848508aa1e8c21584530a1a18948da8aca95833efc8608a2d1592147c56787f907d201dc0608ac50486259489d8ad307124944ba1887f22b236248b18ad5079e5c1c3ca8abd2d2e2b04833870f0e262afc177811f22d2029c4b15163a18228b4564913b15a60e2492891590c4a0ecc56286570fae1a6c48989212aa62af28accac90a3e2b3c8608a2d2e8615641d98ac50e8642ac36e8ad50cae1f5c9248774a2771494564511fa36a2b3237ac27727161bd494950abae861e543a1505180de3a72827c28f138d3a768608a2d1592147c5678e9d29a20e2c811c52515a53a765648acd8a1a2b2a4dcc6c3021e3a7246fc0c90cee48da2d3c35b26c114e617389d312ca1f442d383e92f7e2aec561842b2f0112be3a4855905ce274c24e8ac7158a12bc2a08acd08ae14e44dc88de9f7f19dc7df47058e0a2aea4b2c96515a6408c2988a2ca0472594569852b0a322b3c56590232ad22b42811c96515a619cc3e3960b1236231c85589d3204628b4827851920a2122a811d0ab13a6259456986732c16246c40f8073045648dc8f680c9204542ae4b28ad30c4e19cc03b8a2d05c62b0c116837322492596356911f00ee129c88f80770d5a1ef43e3868d12ca1d141c482ea92cb259488f8ac50d1a2aec247868500ee03044e986ad15a21f1c31297cd2d322b0ca5996e90546395a4b2d0ab159e))) (q (ReplayFast.packedGroup 6 0x6945eb83a880c705140a181a507d608dc03b801b26b64624a08806301b64cc4a8e829124e24e32842c7ef210a0eb4843c85729494216bcc9270a1030bac83cc2cf054d41bec1e83b0a0bb36cc950505185da0d62827c7c92e9a4f62825c6bb30ce620c24982d320b9411e08b989e848b1fb412249c99d8a0c747504407b196087c4fb4245848a101a10dc9c90435402e0d784c89ff7088c1138a4887c30f941f08b529f8f0c945a64fa18bb6366c06b419f8f8e1f043dd800f0026067a799c7bb069a2d1a794c6c128e53ace108821d031d3a6e00e801105664baa03acf2900ea3fec14b80751ff64214227842920f101d603a90851d66114474d4f29820e3a6a03ac075051e412a759c075051a412a03ac10704d6038c74d8f3320de3acc8448075089a41e203ac02b00aa3ca4425880f02f201d2799ce9b1f8e3e82794c60122ee3ca4b278f329f8f0b9c22890850bea1ce431a8615088e42027d0cda101013cce96990869d67038c8378eb31096203c825805502f26392759c5ef0056514a6e4c2eb07fa0a9a12fcdc904be4bdc799425f84be4d3c759425f9f8e402c12f8843115200c44258815108e24247d090c70bd6208c85c90c3088e42d27d0d2d31b9342c422590c505461134759497789c248e212fc977218a3f1c80590471e66593c86380311bea097c85892f31f420c9c6e4504792ee43147e3900b255e37d48584dc9854242624bbcfc7201617946e494d31bd64f14a818eb3004a3ccc7d080ff273a25dc9ea502d807653aa259c4b31e1d409e38a873ea04701dc0604fe580ee050ca364fd583c634b27e3c42921620a547598297089e43124e0c295052627027dfc293052a0a147b5c429138d3bde2749843237204ea4bbc94f00b6003c4bb81d713353b56b278933108a16f4a2448138112216c4098909124a02cc1df883e9d630a640404ea783ba62fcc0e4e9d9b8e3bdc2258ede9b8f1134228914a9b5f27dc9c74d7bb07200747c94c4b949e35ecbe78c4a9af72d341b98be49ae31b447d99212989f02343f3862d0c62313a2b7c56f1e35350e1908f46984b050ca6c4bf78dee2d425e4c7bb2ea12e963c3877b19da61d256ac7df0e592b4e2f58d7a959f2b3ca3f830895a31d5ca8d4acfb1e607ca566c95d0c0657b2565d1170f452b262e785c7268e56620b6d47f02d92b1e7f28fd51f8e11dc7e14ac58b461684634427984f20baa516c2eb05ab0b5415349d38f32274c5164ac384aa0bac14298589583366c1754abfac8a107a55ed65307191f363e684a695771abca22945094f304540794a2dacfa1e624e9c7530ea22d42458c03127f24f123cec2eb070e5d2237acd85264e20fa1bdc58f0eaa1fb41e9879c86030874c4342ad86f6090480e41b183620b7445841b191620fbc2fe83010dea0ab406086b70bfe17ec2f985c9036219b425684a704861fac34680df272a16dc10d826f12fa274c4aa89f599362d0a4e9c1872f0e114c3a78daf167e02a44ef474fb2162e020d8c9d30d6e0c0437a828b11620fbc2fe82ad0bfe17ec2f985c90cda12b425387eb0d1a037c3a78bf50362086c507820f0b6a3daca488505154106c6c368d190f4625545a18c9b2a9209bc26184fb2c8208340d8474f8d6e0c0437a828b116217f4253986d0bf6274c15685ff0be625f492d8e770e9d274e156814a91630c0435b82eb13a61bd41c388b10dea1adc1bc840307fa0fa44e982ad0bfe17ec2e4866d32061dfc0a5984912aa2d0c2938a4293a70c0437a86b712cb0e1417546f586021adc4b2887f05d61bd42fd85f30e8656124c7cf3f08963cda37ac3ef12ca17ec2f9874306020ab435b82430cda129c3f593950d1a037c2db898f0dea2f224c7c243263e21dca6849658d6e0c0425648df969a290c5a58b2311be277a4a9d3f11d4d24e601e818e922b4fd43958729208d24468d889688603041c2f985fb06020b8c03b88c101010c0618086b70cda1dfc4be8077055a17f42ff85fb0be617342e485c7020e0b8c08280f902120b7c0a582a704d62b743a18325009e2d3486b964129b6407489c835104fa469a180c2e3060123061f6982507190c060718077020a0c0408385fb010217ec2f9874300ee1adc33693a32ad922fe8e98ab6860317f42ff85fb0be60fb41789825197629941c68c2518710ab635b866d055a01dc2f985fb1fde0c02458d32f2ad90ab635b82ac8f9b59bc175475f82fa371a3add7fb21ad1d3e4fa8b428437086c80e47058f225fb2351c6a309d22fda351d02709a63e02327c2a1209d18ae3f485f50ef2198c351960f30e916ae0fa93ad26d514de86690cf21a214dc86443e384d20a9c2fa862d3105095e1358add04ae60b21cec6af2f99067e60b95e282cb067c696816486871404bdf84bd0fa105961f183432b0a55cc3f894ed319e129c2da839d09820594b4185ab09411306b748d8912dd059638987f1319e16d43e687c3042a4e242808165094e130426485ab85be5682260c5b5272a14fc3368107090b543c72b8447089a449c23d8f4e873b53b4ac2957306860f8c3f898cf0b6a1c4c242821d043e1f4425e839d0a0112f62a09812873b05a410f82150b6a1fc427d89731cfa13042e285d107391216a7695852ae6067c1a183e30fe2633c2da84532d060b2424283e907de0fac178844b0836293c5b89635165e) (q (ReplayFast.packedGroup 6 0x24c4413884b22ae002400580070d72413c09d84c70db602a40dc8905055a16d40d6504fa07609347eb90b7302e043c9864ef7a5ee44d423e915b20de3bdc149904f21330a540c84ef7a26a413c7eb807702de40ec77b80c08913426403b946d2c66515c2a08489042216d425693190d025f4424d448982c2357424450998b661e1c2ce4ef7836a07a488a832d1ded421635684aca0df041497b913508fa456c715844d13fa3baa827ce2b0f1b010c0a4c1e50f1a052453cc11714f251b2469c849121e212c01a83330d82234c79447c98f8e1f227eec2191fb93e86a3596ae803f007c7d04d5b8bd6356a778c2191de1196e2f4865a9597037c565502d8432577a7f6c2192739263610c898c8f6f1fac3db4f338f8e3cca612c15b1849193e151864e86031f1c1804d678832359a7f5c0d92d2125c632a89708f8b027cc9046878f8a600a06bc68701ad3f6e1738e1c8177010c05d8fc583ae08647e24fd1846a16bcad280772ac93f36a4298da9f67639c0f849978bea616a0b1c5f502c5059e4cb81669f1739f4a4d41a987d606a23e4c7c92ef51226244979a9e830864c454a038fd23d023eac5f531051ede3aa8a0287cb0f943ea870b0f6d3d96046823732313c2e1c587429cf71bfc74e4e418096465a4e5c223044a089c4e54e1d836237b265dc647197662c26fcc07709591906320868e9be71414281861d087137aeb9b84b89b970e2caf94dad8666452a6a7d3f30a7e17549d284c9297a26aa00ac0151f9a11342258d4e9b4f03fc2514d97891a537a27bc66d068251fc27b80c0978f0a8c5e340159b1200526c5c107094d356e23d808b2c9e53d431d847b116215b4576462f853e4c7a00acfeb0c5e356c00a8e7a9ab74d3c7e682a308963faa6abc097003600eca5189fd10f659ea6a7ce7b05463faa678c605084d301e01d96cc8c5f10a47c54015802a3c2c22792f71f990056317802b1bd6211c484884b102a210c45485e5002a3fb460390c310463f6a603c44f1f99265635b85fd8cda041439d8d2c802b00542268fcc802b17f46a78451088e467c7f58fd1001e0054357861527a652c4b508713132619b2284d55b132a126c3e0850896d717cca9b86352f2a512a4fed5f3280e016c02e967a90ab02a44fe46618666535a2afcf0f30da59b488b4551a49e12b226bc4d7321e43f226bc4d721ea136c86f44d7a306135c86e43a985264c542e383a90cc2075c10c8551235a26222a8c3a90cc251640eb81cb012a08640218fe501b50ea602183a928da053a1d4c26903c607940eb81cb262a17242fc84290432010caef947f017e087404b902102fe3ecca08816123621d0c1d489110aa22154927855e90ab597c61f853687533d941d447bfa652301c4c941c18332070231fc1e51a590866a2f8add04d6086415082a327f6271a10cc7bf15ba09ac10c8b6b05ce18fc82783eb07da21549c3940c96d70a546c542198f7e2b741358219052a46ac4e3421995ba09ac05282a70432510c3e785c9084d1efe149940328d608663df87c90c7e1cf43e283eb07d208643cd8b6b169a4fac6f98df896d70fac1f48b6b1ab518fe134863e97c30a8c32793d88c7f33c431f83ed10ae041415193d9310218cc5f04cf1854218fa5f0ccf107d60fb41f4821914ca36b46e58d971aae35d231fd2ad0c7e63323c6cfe527cd18fe95683ed10ae18fa10cccf104320fa40f189a28c7f0bc40528be1007233c4021844b1c3a370c6d380ff00c21e34041902d1bb238ac187878f27b218fc720869108e647ba816c07700365e740a19068a05316dc55b492985ce24a27cecfef30153d961f5820d042e0694c7d4e038bb630a613f98b88c5717ec3158e02897b091c25e95d4934f0084263470d80ee129a317c4491fa10ace6338c5f185230743868c5c80c708dc03182b3178a018c90582b300c608744d382372696069403b818105225d54be1862f07620b6cbbe978e8c5f01fc03189a703025d547b283cd2f860acc10e823700ee006c43d96fd057218bc1754f65830201dcbb7902d2719269e15980630e721b5615181908567018c1c5819100fe08dc031838b031e06449a5874324e2087415983e32ede0f441f596270daa1fbc67690bd1e1a1c449a18397245e056c0b081b500ee006c43d80a1057256bca2b93f102de439cafe89a71e36323c193947d2cca212cb1786b9303204ea4d3c9a717e614345f849a78ebe30dc1b08c1c8ebf1a8c193830f1f2e133c7ce46d580c60e2c0c8807f00c608dc1c5818f03224d2c3a19271043a0acc1f1976f245e01dcb7e82ea87c701dc81642b3834a41ba0d6ca2325f22822031c38b028a050c0d283eb046e01dc00d80db002e269c3af806326b61c54148977d0e89018e1f581a5134e2a2403182370286051406d8091230a4c5c03b801b002e1d7c159932d07c65f040d694cd0da21b54bbe8740934f0acc11b83eb034a050c0a280db00c65d0c03b918917ae0f341f18633134e44fc25543e38e8649c493581ac856708dc1f581a50286051406d8063012a026415982b91eca4c5ca08902907a2269cb13874307c636cc41849a780ee18cc17540db80ee006c4d38f5080c7050c0d280770036079c9288063210a2f5c84c81e503ce05140a181a507d608dc03b801b01b60accc738f50a13301dc175508980ee48c404c80e097af) (ReplayFast.packedGroup 6 0x46bca3583b30c4a2b7410f821307da0fbc1f488d30be632ec5f080e309be25f403a8caf19f233d467d8d092c360cec494892702ee255c5a9407581c617c401c917f109620547139511286e01d2469c44d19c104b6096880f852e05c615182f1089a32da096c2970556193c178821f04260fbc2f893c51096205409685f319762f84071897d09be6044a8894371b4104b617885f1052e0aac9e2884b102a203c35c886b0546516c109821f178a0a841d9862507d60fbc0b8812d11a60aeca778be0825b201c2f893c5108e24244258815108646bc20483e92a2226f4096987f29962494c0a86770fae15fc4b8869f2006246c41a80e313964a6a096c12d15b905c656e8ddb090233846a5817128e20c9c20d90be92e317c49e288471212212c40a8843235e102456e8807137a25c4096cce11a96015409682fc92e361fca658925302a19dc3a687d70afe1a7c923926e91a70bc42f893c5109622946d48d290c0a250a447c2f11bb630e2435c0a504320a5c155485d94e61d1216dc2db30da475a413d5f11dd91e3623d91e68de714fc68c41bd8de606f40dd8f4a8de7471488e46c3911e326a0f5c23b03d519661138d528c1f06842a69065230d181627482f087330e642e091c6827f06e4017810f0d860e4474f813e89bf19146f344898a7e222c6bd43998bce1bcc7c8894286971da42f3863d107e241c8d788690d864e7a164c40b0c1d0af6a948e5702e2323a0e9d3b51a6a0af4adb83010fa1052603b826c827b176c4d28ff70f3d04de36890a2814f5ba4079800b2186002c2418149027a04dc02585e722a2109430297a12066453c26893c50d82120c8a888431092232c48791452226079c8cd80a71a6647cc35a413d8906002c09e81d30592430c7728cf120650b262f388d311ed074e8618ee522a2453cbd08426827b04f4241800b09d605cc8619151229e10a429f9033141e209c08780a68293430c8aa413d89be04440b988270016430c2149032826f430c7e74103af42467c00880131d5503d62f588d5109a099a079c00b21863d7c9a7808f888e396a005c00b08e611ec0478f5701ba17ac31d80f310f23c1a079c0f32dd23dda079c33311ee234c421884b1eda22a435c934f1cb64704004810f1e62283c29a8461090e111c1648f5e811f0414047802501ba002c239897125ee004c0218fc901e603d48a5803b0bd6099c42586b91db613ac0b9886a81eb0414005847301ba25c497b808f002600940218fc901e600ec76d85eb04ce212c35c80f5215a043c0b99481026d03d604780dd001611cc4b892f70026010c7e480f300763b6c368953d01ea43840b880c11486077cb3340f5a5ee002c239808f004a03742f589710026010c7e480f304ce210c19c884f00763b6c1788ddf0696417c02a888504e244ac16295cf2cf60302079c2f106660cb418d83272296443485690e10da254f4a83834b01e653da047c00b08e64bdc178897101ba05248a5808f0f1a3f24196831b064e443485690e10da253dc08180f52ee20e6480e408f801611cc06e92f70292452c17889710bd618ec09e80ff0036196483e808f29ee443424481b503ca074c0ef8fc9133600d442e8a7904ce42b40b7884310961b448d786b9056204dc1c7810b0616008c0489410891303fc2f582f126e6024c0488a791fda06247e490e1006a099c42586b91baa122489e4a7981fe0bc44fe465981fe53aa09ec00b08e64bdc178897118ee04f47e48a7927cd04f663b80dd0bd6002c23992f71db600ac13388471212210c0a4914b12e237ec2f58edb0056099c423890910961ae442188a902e604f408886589bf722a4005847325ee3b6c0a4914b12e203742f584d30cb344f408282f1017a51b404294570cb216d4b5a84fb088e44aa63bc0dd0bd6002c23992f71db600ac133884b0d7225c431d81e503d23f248868c77020a53ac83e808f10ba42b42699721227931de0da8e2a8293002c23992f712e203740a48fc9066631dc76d84eb1a5a06d40f4910d2482212c35c8e2a8cb318ec2ce85950eca14d432c975908c131de7e484eb01fe3f246fd86c10d8644f485680c103d231dc5b0910c9bf700d477581e91bf64432775c0ff01810526005847325ee0bc40a48970818702540f480c29c5705cc09d4971801611dc239914308f64bdc7b8486ba90204ea003d3db000e4eba06ec00b08e611dc06e91430852410206ec00b08f611cc06e902b1eae21ac7e48931820a0ea2435c00b08e611ec7ab925d001611cc23d8f57311e4434498829321c20c8cb96907d229625c43b4886b215a38ac14a8eda9c5703040da90e1025201bc0148171238644f463b819114b531de2c78a0e90d70cc408786c310d524c6239847b020a3d5a06ec00b08f64bdc06e42adace246fc18340dd88523c72005c00b1dee3d9c32a8c772dd245843a190ef0e524d3c775817910f23f5c0c880dc80173bdc7b3848322b6195463b800b055a012c956842508524d3c95491610bba40ec77591150ed249041978849121e24c49ee915692631344b1242ad9dee3d9c32a8c770852195477b8f6718ee3f5c81d934f1dd6002c0b996e922c213ac1998a6a80173bdc7b3865518ee4d3c77b8f670caa31dc43c8ef71ece195463b848322b63bac7eb8429207617ac013807702de38ac96b92672dd2458427588f70666)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x384a06dc00301b5355e0018d568f7f000c3df462b800618aa4fec00313f92dae0018b6a9d57000ca674ea78006547a74fc0031d4d2b360018acc9d27000c7584ba580062e926d7c0031b5d1c1600187049b9f000c6e74dd78006375a399c0030e6539be00198f495af000c56b4e6b80064e3a10dc00304352e860018ba0869f000c1a74e458006622271dc0031d2538ae00198fa9c4f000cc274e0b8006555a3d7c0030f5d37ee00197ec9bcf000cbf146238006188a6efc00332390e9600183a49bb7000cc814dd980063eca6eac0032f61370e001907a9b7f000cbc24da98006631a6d0c0032efd365600198d09b03000c8994d7b800662aa6b6c003313135a600197c69407000c5014d5d800659ea6a8c0033175352e001962a932f000c4cb4d4780065dc269ac00330f91f5600187d49a67000cc334d31800660e2694c003308d19a600186689a3b000cb854d1580066072324c0030c91342600198409a0b000cb7d4ca78006329a67dc00321d933e6001981299eb000c80d49f7800627da37dc0030df533c6001956299db000c8834ce580065c1a670c0032f913376001978299b3000c7374cd580065cca668c0032ded333600196428a87000c2a14cc780065742661c0032d3932fe0019388997b000c8264cbb8006472265bc003231925fe001897e92e7000c4b94cb38006425a657c00320ed092e001824a9923000c8394c778006419a61cc0031fed30360018f9497c3000c7c94bd980063caa593c003164d2f460018e0a90ef000c43b4bc580063c4a5e0c0031c752d160018d5c95cf000c6a84add800633b2556c003192120c60018830952b000c573490580062412544c003151129ce0018a728d57000c35549ab800626aa4cdc0031335266600189989327000c4c94991800626424c4c00313111f4600187d08443000c11046ef8dde149c28d8c8c8ddf1bbc556425984b229e483c9223289d2a3e5d18a5b0a462ee253cc1052e59096600182590dfe619c39a8b5119da0b4ca274a6994b2189c52b4a33861e0c9c7cf8f9708823e62512c30f064e3e7a508c3290029281e001943d003a62b24ebc6271699275611592fa93970e2cb4a4971b2024a52447c97124a2223a4dec03d233525c61c1871511a65a54680892987be018c1eb48d3851e4d6a447c2f7111d230611b9654911f4d6c03b97ae910b000c3f8807b05461d0c93891b52dd24e3c87340d39e4a0ba49a484531a62034a440c003042e0b445a245e58bca596a435c225044e2a1403b8a06901f629466447cf800648cc883478f800608dc4ea474f8006064403f91068cf306d433c8a95146629a233cc12f02622fc2327c0033069182623e94d68b7b123468244dd89ce13a400a4399866212043b4839887df000c7f386fe86d70dac223843f1d8d0dae882844d1d910cee1f78fb5067636247dd433b87de3ed419d92f71dfd0cee1f78fb509ba3dfc2de8e6b00560cec7de85eb2c9e210c425884711522054484882306d63ee2302c0472d9916f61f7934f1f6913761f784291f690fbe2268e6b08960a8c7dd43ed80065ff21f5d41510850fa6445848f0b164c621bac1b109bd0cee1ba8e6b06763eecb24844b1f690dd6969833b1f76113c7da436ba18611247db433ba5a60a8c7da844d1cd5020600180808647012ca0b42fb86420c341918f7a85f31a8c19097a6831701ec0c542f19e4e492a155c74f08a509c65138a250cae284210fd5772b0a4c7cbf742198d5a58f2109c07b00fe52ba0bbca8f3269000e56e826b02ee084c10c82a7269e000a10cc4290005084e10c82130846000a109c003009601040bb821f04260fa40c688c084335ba400141779b12000a0b8c429054d02be4e589d7181901d603d807f004500262f8803322fe212c45289430902211c4848815108646bca8882711379000e00180750012337414a80af0556086468a40af800601d40048cdd052a35b456e80af1a8e51ac14f8dc31bb20cec1878d68815f0024001807519ba02bc17880a50012000c03a8cdd052a35b4b9290031c8a51e46e1831b0c0a535a057c1070f1d002622582f080070a5c0b8886b15ba0fb412e80030c1234743e78cf9063a0a84a0e8cfa80070a8400185f500ea0bc40048add04d60a8c66389c719865d6c421884b1092213c452888102ee02bc21686350c2a3334442833b197e3604a218cd509ba32ca057c723015d05de2f889432ed648e46708cd119b204b6322935c815f2b741f586050a4e32cc1ba92b5197d000e1518009054201d431282f115ba09ac4e38003090211d46708dbf19a1000e12e83ed07d64e1c17c884b102a210c4348cc319ca2b741f783e929ae136c66a8d81197e0cec5e0948b17a22f64b4c800280eb1134178400990d6189417883eb07de0ecc0968129052e51ac40780390be20a84151807522fe1954421884b109e21a440a8be101c601dc32784812a2202bc04282bb111e05dc0048cbc84e308941b54177890217c401c917f109620546ca8177137a0894a13400995ba01541f683e9061e0cec9b882710b7a16fc33c893305f6002400193f700e640c453a464f85e21134657436b8902477ca658925137a20fc2bf87d725364e6c90841778be200e48bf884b114a250c2408815108646bc6ca836b124a4db44de407585e221ac096880f0c9e17c401c917f1086) (ReplayFast.packedGroup 6 0x104c06a951d042e07c49c68bd726225d7c3e086d91df257a470182910362181a265c2a31dcd0e7e7f780630c6504e603683ef073e0a8c0f8813903d2493c38b8ff31fde3b9cabb80632fe90e7e09c8077094e01b41f784cb095e08dc0c78215244e3fbc17283d705ca1aec03683ef099612bc11b818f042a489c38b81391fe6057c2c68bc503e2018c92c8c9b187e439a09cc06d00fe0fbc2d984cb00da08dc257818f00ee006c24e815f042a163438b81f11fde04e403187af1a963e4c1cf922707ae0fc414a82a32bfa0a8c391816f189a22147808a3306ed183e7e084451f91141e3af97a6873f07a46ab948f321104e61f785b3046e01b426584af031e056c03b801b0046127438b813903d2355c04a948f15960baa09cc3ef0b6608dc03684cb095e063c10a87170b1a3fbc03b801b244e04e42468d4b19e20e7c4a0413983e201b41f784cb095e163438b8237178a3ddc64d85b3031e057c7f785072ef204e2283c1f100da0fbc26584af0b1a1c5c11b8bc51eee326c0c7815f187e0a8c87344cb80ee006c007801702ba36a48ed43ef80da01ec036823700ee14e41f780d50b6e1ef4b9f932f003624e4257818f130a056c01d90690046126c04a8eea895f01dc00d814502fa1e3a06ac23700ee006c10e805b01b203521f7c29f00d90ace03b801b00fe01ec3c741f1a69e01b2058c07700361254030878e80db08dc1f7806d016221e4b8e9267095e033e2e28cdc816301b411b80cf01625c749338d3481630fbcba1973f019e59ac03686150c6a17d421680b1046e16dc3dc80770a721234afb87bb265e3fbc93f926d12d234d461f81a50565033e05883ef2e863fbc4ce8e7a81630fbcb9f8fef0cda08dc2db87b900ee14e4036848d2bee1254ba1932f036a05bc4a2947f067e07c4787843b27a617142e884cb0a0e0644b8d8ac702be5d0495391d91d3a244477b82931c7602c4b69975d1806033c5a6862722cd141e03b902d075205fc15341f180ee0584816971c80db0fbc036952f046e16dc3de80770a724b5c24d96cd008e5cfc9338191276e1ee4ba181f10aa63474216861883e316dc3de853909365cfc9978d19241e171c2ea8ef680db0fbc9db823700ee14e42db87bd0f725d0cb9f932f1fde006c0a1814510f21bfc998849b0a0e52ec4b48d1903e21e3c13c806c83e321e40a281432e863fbc11b8077003608540af817f10f630fcba381f12fd610b482a4507828a01dc00d81432662126c11b90050c1e3fac43d822087df16341f781611f32141a1f7c58d046e3e7c1f781a51dde2aa40c886fb19470a8430cced308961862554c2370b1a3e7c1f781a51dde018c7cb83f11fde079c37f8e2723122aa4b538c191945389e0f28145028608dc2c68f9f07de069477780631fde01dc00d817f1f6e389c99893a5094e1aec37f8e9d2f0e3b844ce84751da73b4c22384451db53b4e769912a87df08dc2c68f9707e23fbc03b801b07de050c0a281e503ce21e47c8817f1f6e389c1b59331274a53a425386b709093e467d983ef10f205147cb83f10b1a3fbc11b8077003648c40c991891ea205742d98d4b2c3e2aa47c88f95094d2aa661f852515513e56be187431f2a126a7d9c3ef10f2073c0f38f9707e23fbc11b8db319ba3c4ebfa836a8e670e2c37f43ef846e16347cf8fef00ee499c7778733094e3c4c0c892230d5a0fba789c077046e16347cf92671dde1ccc25386bb046e16347cf92671dde326c39986fb1e2648a4ace8ee09e27499c7cb83f11fde0f5c9134eef884610846c490a90b8a337472f914f088e3bba399d20b093a5c6c0af92d7032208dc2c68f9f1fde1bec37f87af2856326ca8780cf05265aca37dd71b02ba16cc0ad92d724ce06447cb83f10b1a3fbc11b80770e66337469a94b119e2352c2e285d100c61bec64e8f131ded3e5e7cb83851f653ede11b8077003605fc0a18145039e36a49988fb5996610da7d9c19103ce493a7cfd00525ae2f127cbc58d1f3e3e5c0b085078a0e5d14c8d971c9f2f3e5c1c5933c9f3f16347f782371f3e4cf43f880631a9601840ae80651c4d3e7e7cb858d053e3e660b08077003608dcb8d8e27028605140e78065266235446f985d124fd3e5e38b8b710a1a2dca7cac88b08ce2d4456e870f0e813e4eb8b8dff05e21d0ca34849a9f23271c82e870d85c20a0a319c70d0c663dfebfa8ee68e2f163403b801b046e058490f931f0286051443b92c9266237cc93f85d10e2e560a7bbcfef0dfd3db644d88629ecf0d7c3a14f57870e45ca798cb5124e124e60b082370f1e24e490f4f2b996639f2091c16104861234248812304413c9622a86a09e3b2a94b8c8b109e27328cc298ab097e32fc453b836114d5328e5d183c316852fc61b6836717a50ace1598bf094bf01dc2968a5e99431f443aa8d089807300c6518ca08c571e4c046862a9e0f17ac963917e869f09fc13e89a5069d3bfe14f91709def006c1758d9b28310b5e16b82ea9dc73bdc3d04937861e0ca412f426584ca3b8a345c68b05d50c7e18f8937002a0c6c12f4937863a24da77bd8a10f313bae2af82ea8d171a2cc8b4395a4060e540cc8b0e9dcb114c113822513c5122694194e68007000c244485d8006217209ec0030279074e00181d29a9f000c6a741898006062225ec00309793b26001904a9d63000ca9d4e138006)) (q (ReplayFast.packedGroup 6 0x49fc69b802f09fa12346fe84451c1a00841478db5040e360a27ec7c51a1213f41104885894638041f585e104c6357c49c84831c122504702853f110a283c6da488584c6357c2f083eb0946380449c89411c0a120c70489b91092243c29f85a10d6a195c64a853f110926e68f4831d200236d24a0c4b52db2235249cc461122312346fe8445088e5b2470646edac9e357a251c3eb04c6178423d85a5096e22e447396c5094638242d0859f08c2317c63086d38b1a127c15544a38b4a12dc45e884d2c9e10a46c4934f1ade114465c43eb84c61b5c1f584e72dd621e470443eb8bc2098c37684e707d621e408d89111c02306c25198330baa1b4ca6488f11fc524462d2863b08f612dc45489071222357ca63923f1bc5244625b88bd109a179cb6a43eb89ce13ac2d28d37085236240818d23269e5c1469e96ed07d6534a376c6ed09ce22b2376c87909d61bb2456c4d11c09218666b82a31c6d214e2d285a32a491ffe23d84811c011d7e2248e188ddb42a46a046d789c6098a352c08b0b4a168423c96bf11ad178601285e11c221a949a78ce28d4b00942f08e1108a2362472145e1804a098c2f684e7089621bc7218e310bbb10fc7108935089a338a2c1c4832d89128e2469701307e306a230c5a518a90dee6ce81f7adca380209fc107196100961bd813f25a6009413181b103ee11842f684e710de344c238844b1a2e1abc251844d263632c414e8cee894716842cf889f114622a447396e5115a160a230cd031a6e382423c845b117a21347fc8d5f0bde4f120fbc263004a4b4c1bd837503ee11842518d03088a111c7068ccb0d5e0a744be8e1d0bba357a251c43f08c337f42308d0683ef17840d885cb06f604fc969802504c61a946e184a31c0a134425a88cf116e5b940fb8d9c894717840d885cb04c60094969813f06f61a946e18cc30c3a11846878853096a128c4678765116e50fcb7296c719ed1a9669b846119d51786359878b0cd9172e352958e8947098c27380250d8212d4465891f089a1bb42e544618bda139c437437ba5a60dd4700844b1c5a0a8c2268cd2827f4b4c1ba802504c61d7c09f844b1c0104fe131802506ea4b4c275875f0bc21ffc488813f109222e422d96e508f236741bd8e08827f1ffc3af85e11222022c2d285a1121e239c46b8e09027e22f423085c10946624c6f144a38662361a09fc5e11222239c46b8e09109a04fc1bdd8931bc621b46af85ff03ef1adc6f6413f90c2178448888e711ae3824c498d9d11ce235c70485a111a207dc702802f1bc6128c0dc8331027e357c2298db524ca17fc1bd838f0cda19bc36b8d7f0d66221461c95f70e3e5b8a46bc5a10b3e11e4b6047ff8ebe112c681475f8b46167c275875f1a16345c2f986af073a37b4ac786430ffe33dc4cc87232dca33f445c817511ae14ca456ccf70eca4eca3afc4eb1272380471686af0be64fa41ce958f0eca190c3ff88ad13321c8c7148dd312fa0cac3af8de8927324e42f6886e9273022c70686af0be616942d093e9073a563c3b286370c861ffc2308723133222e46e8890f065616ea488c4f310dd23b62d0859f19a6336c23c96ee915b16842cf880d08fe13b4b2348858b4a16842cf8b91093a2eb2437c47508b622cc966482b8d7e306a3afc5a30b3e06e40ba8533258a04ea2eec0310945172e68b82a3196113c642688ea894736747008de30ebe23b222cc7f10ee50096082802486f716842cf8f9c804b1adc01280a50caa34b433687b50b4207f410487ab0b3e3fbcaa68cab240228aa012c6b708b2098c32292dd2432502419a96d12d9a48343358025008a19b41a080c10bba1d942c7837b036a3fbc175986d04ee0a2cc8384a31c1220ac69b8db509e226e2251c263094621bc2278d490b963712437c2630b3e3a246628cb5198221bc5f444a389da13cc6a24459a7060b84251426388b2392413189951a3d128e7ed84a28f974c640fc85b319b1137e2ff84de8e331adc70e426384c638cc38c8ce70f96385444284431c45221638c8ce708b23924b95848d002e39f42278e468f9711649698e4884c71164724826325a63852131c71919ce1164724847508b622f435b884d089e391c2f982971bda35dc1318daa8e33116472482a31c8e592438c475fa39a5b9222cc4591aee0a5c72384591aee1d7c673844f0f95196e25b91a50cb51f2e2148e148ebf116414a8d7688b31d7c70a844d08b11e3e23996c28ebf1d7c97b8d1e8ebf1d7c6c48e468ebf11642d294d3108622a422484b71c46430c719445999ce5ae467384590e33112c70a445988b2347c01885eb2786391c38c8e332186388c3af828d1b251d7e30585a50b4601648bf88ad085d1c6622c8d1f0e2f169425b96d91179116622c934f1c29116622c83351c6511662d285a10c7611cc22c8d3f1179150e93688f104861fc42a197428df7167c3d585a1187a30ec38b8a8504864e5462086fb150a1c5e2938c368df7167c61e87b1040607f40368aef186e59dc5f140dd81ba545a319c71904951316b4382b288272f146b68497094e1a0c3e5954b09890fbe7da8435155a069492a439f8d622daa0f8d7b52b5a122a09cc2312cd101b6036829f00da08dc09c821d031e0fbc0f3924f0e2e03547f981f11fde0e7c37f84132fea132a209c06d0272016c11b821d031e0fbc0f380770036) (q (ReplayFast.packedGroup 6 0x69c11e81ec8b1f11e470045838d6e160a2c3c45b10224fb22c1c7932e2d12ee23c845a896b4ab46fe44778b42167c0df876b0b1110be14b86ec87d71b2408984ba8753191431581fe850f02f468183eb054602f42c18d0284c717ec357959701e9081e012813f8f2250aa07ac6af196e415c061c643132102f6b748025840e009405e8d89269e345c2288cb0817b4bdc0124057817a05fc0c28b44804b098c061802500ae138c7044025804a015e22680f4804b04fc0618207004a098c2d0859f1a063844704876700ae238c1434057840e340c13180251c22030c7048767027e16842cf8057050f52042c3405784c6009470880c31c1211dc70082071a0603d409f88eb11d22134491805707525e740f185ec80af098c3fe80251c22030c70484771c021d9c07a85a50b42167c69b80571bfa12346418c810f6e321a02bc5a50b46015c224842f1c1a16fc8b783330656357c14d8dd081eb04fc0618207004a098c07a8d031c223824665828708ee301c700447788ee5af2143c0f501861b5c70440f584c6139c07a405d80ba016c7e240f5850e04fc061802504c603d471f8cdb096a35141d48d6b0072151c714979d03c61e845b08dee896b00940618e3f027e00dc2a38c071c5103d60128263096a00dc07a8ce30896390c21f8e21126a0a747188d7308e2198225ac287027e009413184b51a9a338c1d48d730896390c152843f1bba3884194893529ae11c471844b584c6179c07a844b11c600e4454878f087e12d42c78cb5075232e22c7c29d1aca24d46b044b59a920ea46b7428784c6030c10380251a36344c658847d09da5b1425a88e300721ff44548cef0f1e342c1438cf310a6341c22589351a2d04fe2c78105040e04fa2c7c0c3040e163c2e145edadae357a07ac5ed01e9163e016826309ce163a2f3c47d2d89170e0828d028b1f041425ac2630bda081c0128d1b1a2603d623e8abf2d89030e131859f01ea170c0618d3709d612d403b80ff199605cc55280770b4a127c54e44b58b1e030407a437b812e02541bd40c38186358c07a40c384c600942e18e1101ea381445686c1096a232c48f85e71a6e030c6f191451abe3bc41d440c381ea170c2f38d370086098c4568e05096a233c45b80c31b3a5b9470086b5820a5e7a2f3c2630b8622b470284b51196247c46a88290d82009470885e7022247446f186b51e52361c8e087291c1a491466546b58b8603d413183330656357c6e88e9329ed163e13180250b86384407a81e91bc61da40f28d3709d6163c7f78ba28b1f16842cf8bad0b1e2ee2338c44d087e337c667848d0c2a457c4b945c38b8619c42268cd30896337c21f8ccf091a2fac8af93190b6a32ca338c44d04c6139c0128ce30a8e112c01c85e199be0a5c65c45c384c603d407f89fd0b86139c22585e1054638b22f0c0ff1fda00942f08d4d1a92151c14e80391a45178601280370a8e0a8c72145c381fe27f4a518d5700da124498c40f5840e00941318d1b1a0603d4675803709e6151c685844b1a2e11342e18cb08a8f1e3c459952281eb081c2a38cef040e160c103826309ce112c68b80f51a1e009468d85e7054a33f439483290bc2227c45188a9121e1e3c378882b1a15178610382630072139c2258d17004a346ca918d0b0b8710fc49a8d0681eb00e410380251a36098c26d84b501ea0ca467e844d089632c41528d168a8f081c2a38583889a32c22a3c207053a0fae2258d168513046ca63420784c617842f383eb040e00cc240892d10de0a242518e2489e316942d08c59087e123470c44a38b3e13f4630428987d6081c13185e10902128c14480330bce120420f88a7109a21bc2258e2d089a334c14e8df51ac9128e01985e70902107c45188e70b06229c426889f235e128c8f4886d063a37bc6e091eb27520e3c4928da4894735ac2258e3d053a113466d42898b4214fc62f42078512081c25183eb0bc2098c214854710f213c46918d450ece160c47588e711d22134485892310da252c35a833b1a564ea469744f184c617841f584a3040e10a4144854710f213c42e190c31c36111471e93c3088e336a2e1c3eb0bc20094131859f0ece120c2c188eb11ce213448588f71296355468c8c670f6e3182278cd651c5234f42c184f111ed151e0818d89269e38b42288cd28513081c25183eb04c60a2471284b511aa213443c84291a7a23dc6b24289840e430c6c4934f215238dc3af8cd6840f128c1f582630bc2179c2d0859f1c0222141038e05081e1b0425a88cd11a222ac3699319091a37f44298d830a8e34644df8d9d0c7a170c30582891c19151e2518e010da6098c2f082071c0a4c642468dfd09220fac25a88cf11ca160c70488cd115622142d1859f0a8e11946468671041e140a338c8531b06095411082890ce2383401f844919951b4e13185e107d6081c70284b5119e23942c18e090946380401286f30f6e1b4a379c3eb040e128c70085a50b42168c6458c810246123455197030a62325a369c5a50b1a13f43698c87160a195c05496f3190913f62d285a318ba315424681232e060e4a103c4a31c020fac2f0802504c6081c704876709065b14473890b1296367427e8d190f6e319a27ec59f18c1081e2518e0107d616842cf853f1926128c70086f31b3a02242f0863d0a7e222c9d282630bce16cc2da8ae712fe) (ReplayFast.packedGroup 6 0x16740f391f91bd2081c6188e070722368a103c149025a10bc1df8025050e003423a84811c621e444d4859d040e0f1c0f3808d0bf64f94a3784310a1110be0a483eb8b3e2e1a103c1490b42167c64982070a4e2aca103c1490b42167c64981490b3e16842d18ca5004a4f0485385251959080e8d483ea82930a1c2d285a1040e01dc03682030292287458480a918b1052601282070486052436792790a864e5437f4149804a04b41038203025205242c58545085d0526972806d1c1e153c0a487c124d9080e2818207025a14a40368243004a4e5410185458dfe150e3898542840704a401286dd0f62080c0fe87ab0b464ccc62e971518de4b9461588368a53140c24e812d001a0a1c23a8481077e38c42c5866c8a071274103806d048601dc096800d050e00949e08661214e49b43dd85b73052140c23a84811c61140e2d086c118bd0efe006828708ea11fc7144207825a003414383bf08ea120423f8e31040e38a227ec44b04c638b21dfc3bf09fa16340a544fd825a052cbd995f6877f16842f34149804a1b743d885a5040607f43d585a318fe2c1c64483bf185d04b60a4812d004a404c27e9283029513f6012812d0292404c9d044f1a3c601b4a1a44bba026065437f97432742052a0cacfef250e052a0a4c12d02920ea42d2859f18b61234248848f025a05241d48195001a1064012859f09764f042a5854d1fd6118c4d784f115361c4c4c8956f007a1862278c59f135e065401288f1151257c42fa8618897712340968149075206542d0859f0a025c0c28197450f8208542a98c93195a14a455944778a0257e428141958b46167c6354149804a191420385fb032a1b3c93c93c10292152c04689f70cfa563a0cac0250c8a0654203c5fb0f0a1acc3334195801a00940968407091e06541e386450bf611dc3c98779011a27da23bd3230049101e32285fb0b5219ba0cac025093a3c7a096c02519d211dc247848d080e127425d812d032912ee143800d090216cc01284fd099e13c470c85450b1604ac6e78e36832b009423b848f080e16cc56e81950865101e00683c708ee1234247802519d200341438b0d2e065d143dd87c124b21c14046840709022a6a203c48f001a00942d0859f1c7210cc2fa84cf080e118c6494477804a33a40fc842f0b4a5c0cba28b8f172a14a452641f9a632457c0fc85b50b6632cc66c43bf877e20da219c00d0896390a217c00d0b4a168c63f841b18ad0f1e2d1859f18d6106c64643a9801a0a1c240847f1c7d0a666b8919a832b52649a083e91c15052636794328257110400640719ad61a946b2400d817a0a1c012800d1c1201c470685f50d760a3c6c181951c0211e425d88b9116a239c45588531bfa185414b86351abe1cd4397812b1c22052461c81fe832b1aec7048025053206546c88e10832b1aec01285f50b3e065431a83a70e6a006caea898a832b0a3c6c186151bfa214c0ca88ae874f1aec01285f50c6a1cd439782a30c92332c22385db132e37f436784992c110a6635d8025011a378c0c48e11090611dc4758195909a10ba0c4c5f50c8a0ea46be8735032a1de45394149804a16842cf87650f2616240df8de280e30034704828708a211146658dfd00e20a646af8031029238440c48e0108f2161c0da81bb281634da0c4c645091a5cac98c98f7074e0624a7382e7274619b20a4c0250532357cc768483025612346cb92b30ba2593c42588e908ee378c38087030efa3342038c4451bfa11446658625001a0a1c0a488e311d622a442680711c22593cb6f4071b1da018470480250bf601c43c987850ef2280c04698cf1cd61f446d7848d09f218dc7008e8d1c0901c6c76802508661acc038414988a2332c2228dfd31da189401283c70292280c3598432878f00347048287004a384424184771bc60f1c6cb858f0efa1e2465743c7850e0f1c708458f804a36cc6cb414988a2332c2228dfd0c4a00340a48286886737ecb8787448293382401285a10b3e01c43b287930f0a378cc6781bf091a163c2c44071804a17ec6be944b287238049f891b508f20524256400d804a0034708879100e219b207ac79101e901c600686b71c21003614384331abe0034038964f10861ff436b8ccb08a21aec70646d78bda37f442996e08bdb123403087ca886727040064071825627046af400d850e00340388d8b19950f1e09596de80e302b46af84511c1a01c4095c7171c0102b614b84511c1901c68af81f9263216d42d9844714e625cc6fe400d850e00942d285a10b3e0f1c0718077093e244470087ff011612dc31d89ad15321c5c45e8d5f102e041c665802700e202b4006812b04d234da1e3c287095a10cc14380250bda162c36b8e010ffe1c5c6af83c70d7e1b3c36897091b690f1e01283c72a26378a36bc58b0b660094246848f0a8a37f46e786d3888a38321e3c5a51c0212dc45e884d0ffe0094b528d5f006217ac1338587078e33fa2f6c5b3050e00942d0859b0ef617b433081232bde1ffc3e88c5f0e261b062928c728cc316842d18b19158a02a451445ed850e16842f389110ffd10ce25685b30b6a16842d18f5500da16342198c8b0a4e2aaa219c5a10bce1ffc246802508661c4c58645e798be170e2938a968867009465b8e0d088a11446fe8ccb091a124c219849526d21ffc67c8d370726134c70245bf8b1a)))) (q (q (ReplayFast.packedGroup 6 0x3fc00d8189007601a40948295053e0a8c6af8dd11c1a1a5c42188a906f6476c9b94029817a01a400680250052114470685f50c2a024c6af80ad0e7237441938105132a3b2400d8e111b3a585c42188a9074e07da056c0250d76030a049c0bd015901a6006802500d203d4006809303ae02dc8119424816f00340eb812d001a075c03b92e0812701a405b800d017601dc00d8093027e072c6598db0827f01a405d807700360034021809310f63d02049c00d004a02440499411120a215c99993b906f638141018db4817702ec096d5bd001902ee05b800d008600942d2859f03ca4f7470980bb1c0a382424a84cd0976320a05dd2ad004902de09584b5004901a6095800d004a01a4367813f008649e405d812d016e2d140fe816109f637940f195e4816f003402180250d9e49e405b801b023613c401141fd801a00943679279008604ac2d28091012e024c04a8299168a241427d95fb1b72386c6cf8e1708e222ea096c243047a579205dc00d004a1b3c93c80b7025a02ec107902c825b003401286cf24f202dc00d811b008604ac048933100465bc403284e1025a386a05dc00d004a1b3c93c80b703fa085404980ba83fb003401286cf24f204ac2cf8221120a13ecafd8e1b09c22e7205bc11b008601dcaf296f90396075c05b8f2302d2088209fc1fd08960a8c6a44069825600340348d411a72133c09f8207031208242258d48841304ac69c8615053a24d4b868d231a7a429c01c854728a23532103c06903fb113465a418980c257ca061c5f50c2a18d2034c44d089607f409f8207007204ac00680250036082466f8ccf0c2a01a45f594b119a6151c67186b1031237fc0614069802e01a403280ba84c701a400c80430396075c6a84209801a01764c68fed26e601749b44207899e21820fec44b03fa35bc151844d197107fe03b8fec83fb09a4012412b887e04ac05e86d2831318ac3bc899082931ac40a440c39e4e17d4b5080c30bb505262fa85cb288a19a44c896a0827f0414006412b854604aa096d5fb00ee5b2a095c0bd087e111c66540f5a77234da006c503001901c629f93a517410036038812b027e16d4096800d050e009422586710bda34e470f84e901ea162c29f82630946120471040f5801a04b4038812b027e16d422586710bda34e42748e1f050e00941f5888b090203d4710412b825a04ac0a48071027e0034143802503fe35240c48d4d1286227c3fe820703fa34e2103c12d02560a1c0068d4508fe01c4246820683ff112c006412b850e00340ff8481027e081c24e849f0255081e0a4846082570a1c00681ff090204fc0a480710b42129c247848d025611dc9db839318be1fc438984bf181904ae143800d03fe120409f932f0df604b42d18ac518da16fc0958afa83ff00340ff8433040e112c71e4207827e00940388645080e4e840a4800d050e11fc0dd8af883ff01c409f800d004a17740c4c6450d6207fc0c493a3003507f62218853196a0a446934149825a05240064071825a00340fe8071029313a40a44071850e07f41df827108b622a444f88b911ce04b40068207263611340388d23053a32d2038c20900e109c60fe83bf025a003414385a10b3e38a469e83a90376161447388a30b5a4c6c2268e2d1aca082614e88ec840f0034143886f0bc604b471e88d71a9107f609f82070b1616cc2ac812d001a00940fe844b041213a426783911a8217d435d85411b9e565c143812d1a9a1c5c14b8d2284130a1c0068475027e00cc01286dd0f6a1ec42d2854718aa319c34c849d18c507f609f82070b1604b42df8559001a0a1c01286dd0f6216940fe82090f5634f41d483c71c62120457c8c5518ce06e424e849f0ee209c449e844d1b190f1e09f82070b16003427e8024840f04fc0068287004a16842d1820707d611d42408e310bf61e4464583c728721c4c6ea43eb8b42317a103c13f050e00342d08207075211d457e806d0b850ea6096800d09d234f2103c025036a081c3ca859a840f06d42cd80250eca1e44096800d050e169420e8207037234f467f8d4c840f16946fb8cff1bd104fe2cf85a1027e0034103841b18e1081e2d0859f192604fe1f58509001a0a1c2cf80a9027e0b9c20d8a22827f16942cf8b93050e003424083a9004a04fc231848d26ba081a09fc287001a120423a813f004a38c43c8859c8a13167c09f8aff001a04fc2cf852887530ea4143813f05ce14221d4c13f001a167c1d48aff0a53106c58843a98a5201dc2a2859f0a862e1c0068287004a11fc1df83a91bde118ca3d4545827e04b400682870b4a167c5858c5b153e5bc423f81311a89150e0968287037206fc6a24529827e0a1c284c59f085f63145c3412b850e1ed40dd81b91c3604ac8184391825a00342748d48827f4c6409685a103fa08243d5859f027e07cca5a83b307220ea463881a72ace3ac40f68a99142a08ec37d83f91132207c4ea4391825a04fc0f980250b42167c2fd87930cde5f5432292cf077e31c209fc025027e0e421e3c79119e90e4698c800d0b3e0e440d383c7085e31842818509092a33341364509825a00342748d388a0710fc006442f801a0a1c23a84811c6212341034391801a16842cf8c710836324a103c43f1c4105262708d44825b003414380250b4a167c0968149085e11d424083bf1c624f842fd87911b7a) (q (ReplayFast.packedGroup 6 0x49426486a109321df43c48cd9002e574a125c45314962cfc5b6812f10e60cda0feca3d14620dbc51741518da205440fe830884730a9c1708bfa82a305440fec013233905461e786010da2096c0fe8ac103fa1b4418383cf072e1804a8387950f121df412d8c17040658dcab583532f4a05449d297a905d507f636883070c021e543c4877d04b619f460b8ac92c6d0686060816d82da1b441e88309060a00743c4877d07a63fbc0d0834d15ae375c3569140834305b41e886d106120074182801323d64ad400f8fef04b6476c8a3416d9fde007c0b691eb0da20c148a386d102da0c240d092b528fe489a0cfcfef2ad905b60d2932d02da171c00f8fef033e55b20efc6ad0fa1067e11b91ad282260f20b6c01f26fd035e3bc878501ae1f4412585fb2b1d035e36585fb00f31c0400fc6f9003e1de43c9808d00f2198c7f8824a80f3007c3bc87e71fde01e40fb8cd1301e035c03b8a5081af1f9c00f877900f207dc3c9808d0df23344c0786f70fa21c4420a954d2cc6305cb639849265a5d243c88fef01ae4d4c0b682991fda067c58e8ab12cbe302426790bb21160c346ba419f8ab646445b2853706c2067c27084cd2211067e60e8c230aba30820b6c01f1fde1f9c37c86f70f221de43c9807919a25d240fb808d301e1f4406b93530e221054aa69663182e5b1c99690210a161394b2f8bf10a6d035e8c59185053a55ca03cc01f0df2563a00fc6f70df201e43ca801f033e073c12b838b01ae076c3ce82391b6e05b43448ca683b70b9c00d867c81af01e41e8819f01ae1df437b86f903b619fc72e41db80f2095c1c5801f0f2a3fbc0ed86f90dee067c0e7879d0472553400f825701f2581c95681fd20d60e2c0ef425780f21be437b819f039e1f1c00f87950efa1f9c7f795bb10ba1aac3ce8db72dd201dc0ed41eb9cd618620cfc01f00f21e543be8cd10df2080c3f381f7033e261438981df9fde29420cfc7e7182e3fbc98a81d9039a617c03b8143028a036c00d8ff12c5a2a241538cd5056e0b8432984670951007e03c86f70df2077c0e782030e22067c146801f23c9067e03c87e70efa1be437b81df039e07dc66882df04060b143938ff103c649740c8907905aa194c68a819f2d99077e03c81d103ba49743be87e703be07dc6688c17016233543ce80fd054d077e03c83d30dee1be4082801b0cfa0baa0e7c2c50e4e366a0b6c0112955035e16995b680f31f9c03c8ad1265a4e043ab80d724ba02540ef91e530c207dc66887d1182e0a9c388983d05b256fa06bc07927021d5c0468fef01ae215c12b974e81af01e437b81a50eae023437c8fef29c2035c6688f6f0cfa12a206bc079034a53840f587e7242a4e0450786f7055a2b442ac80630eae023437c8fef05025a5438a953d002646648ce82790dd2142c5f892f905f2257a03cc08d0dee1be47f7837b2e92035c0b681f303fa1dec0e7807904f60a0639786ab1582382a13dd80f14a109e6bd3985680f3035c0b681f3011a08e4a709397034601e40d1877b0df23fbc16f82bb04f21f1c7f8872f0ca64784b74861884f31f9c3e882579ede4c620e7cd9905664ce20b6c26901ae0dec04686f70df21f9c0b681cf00ee051412b877b0fa2366c33e879c84af02343df8f6500f618b414082a6839f05b406b87e7242a3fbc0e78fe30fce4ab469881db928a09b20e7c0d70df202340b68fe306f61f9c90a86f71fde15643bd84251a621f447b78d9b04da15bc59d416da56a035c1bd87e7242a023437c87c10f8e1c4c7f887110e5e4ca438a81cf03b605b4a1a8b27043a22049d2865282db076c0e780770286051406d80172c5a3764153828305c241e43298467094d035e1bd808d0fce497406b81e526521e7c3a986f70df22fdcadd40d781ae0a3406b837b020a5d2404686f9051e02c451682eb2f5e0b5c13c827b0f7e095c6ae8713032205b206bc2cf06f65d2404680d7020a1bdc37c87e7054e1cbc64882eb17ee366c3a986490ca5035e167837b0dee1be406b808d211e03f4ba491e501222fdc058868a81af03f42e7875323ca301c06b8e5d0f390b3e1bd925d27ae525416780951a664794153437b87163fbcab9429d846e0acc9e5870085334a04ba084c4801b00341f24291801a51d2143c00d120109c6006883a8417003441e4209801a082a103c00d11fd080e3c4877d0fa107f69878795296907de4c883ec827f1dec3e8412d8fce274a095d4b5046e06340f68217056502f63ab9560817763245e440b185ce1be400d86f70cfa02c405d80bd19a103d66f98436817b60bcab982e72e7e030205dc38b016102de0bf81851fb902c693886f90dee1fbc173801b0cfa1f443888c170d6e02c472e92b105ce301c19f870d138d02c638882e72ce6025419f91e52792271a056c33f2be65c3c0369747263101a610d8954805317d456e85da804b074474f400d8052113401280b7001a1782012c0b7001a02c4034802909d200942d1859f0be202b466f80bb198a05d435d80c30e4651f446c8532817702b405b800d0542337a05bc44b0051024e07f801b031200ec049400d8162003405b8097283502de151800d00d200a42748037089638b42a389951c8502c609580ad199e00a422582a31c3d02b62268029825600340128029277237f2049c87b26e601b40589318805302f400680291996) (ReplayFast.packedGroup 6 0xd0417892d30fce2f64389849f155a1d0c281c2a32c3d1406ab8814b020513f684f81bb1e59095e00d8d9b04ad13ee38c86b7094e12b4c36887f05d51336a428d8f134a027447744c59c9e113479b44bf93923a0225ac03931c100de01b803529fd12a62e78f9a894747f44ea4499a96a49ea23fca7328cd11dea938b3488e30ccc14e840688d325acb2740f5892a03d21cdc7d107362f02034c0690649119e196832f002911862be8b2e88b70c943ad8b4c88730bac14797a882cf059c1c641698a0a14040b48e7c883b032407792692639106e2f588b0882b1c940058ca8880f101c9a78ec4880f362422891008207106c20e8fa50872040c7d886b712fa10a42038414820710747d284670872106c20e8fa504ba040c77e93b9020a0054a7b840682073ebc2ef841b083a3e949a780311cd2534c421884b108e22a440a890910463ea408190a91f5510e620e8d891f49107620e844b1f5d1076151844d1cd1106e20d845b0836107421c8fa4883b10a420dcfad08363bf42308fa508fe10747be4461a5a63ec47be841b1dfa3eb46ad8fa921863e9c2308faf269e11247344461a5a63ec47be841b1dfa3eb46ad8fa921863e9c9e184471cd110e62278460883710e47d792f7083510e697b843888cf10a47be441b88360a8c7344461852a39a222dc2971f5d10e62258fa4886701dc00d85c50b9e30a220ec4e1100d106e2268fa4880f1b741928406882b5ba400a44078dba3ebc3a193c687db080c95343eb8e5e1924014402d806600b401c8e4c87a70f4c14e989a87a73a04a5c8e6086e72e54526837316dd08ae118822b1491042608486bb080d0f462ff99251585042639d840707d618b431881090e2a56e4062899282131cec16f83d107a6101c14b83eb0c5a0a8c1d980e3003e0d7cba48fef0dd20fb42ac810925f236dc67287130a1504261af97491fde1ba41d983eb003e06d42ac81e903ce4be46c4810919910f461e984070c4a0f441d983eb0fce0d7cba48fef0caa4834be6954d304e30e43748a7b0e0e1f8434d891d113614b495e8a5d151629d45338a810cee240a203c3eb003e3d9a1e9c3eb003e0d7c3a183eb003e1f9c1af97491fde18b43188297189e0f4c3a083412d8e1c54996938714da1ba21f6c7e706be418c3a043eb86be5d24c0643e58ef61e1c3e843d38fce007c3b943c7853e020205fc6bb017d0efe9458c6487535f0493843a78cc653021c9c10720a90e46176971286fb0834abd4263807a517407e9477207a0244544422d898e54840fa421b8436134c2748ed6843739b42678e7283c709040af94868273080cc298cd080f3012430196a500f2053a09bcd1d193503165e1849f018904269158f1b2a52395c64782bd053a2582062c2df05ce0a84aeb80c526320b9c7f795c52b421c0cbe140c585ce575cae282a102121084082828f0c221a3c32582e3018a190409c89452f86078c09b83d483c718441738641018a0a8c72b952902f20b8c03b81e31e8e35e452441e38c221a3c32595c50f861ef48d99311042a39946df413985ce0b8c339862500ee292c5c48b6d045a44941b68b3e826f1e542cd8137208502b6b8186cf2a71015e17086bb05ce015c19f8cc7015a02fe7b582a6815b0b9c35d80572c4e030478680ad23c9015e02b838b05ce4c6405f89fd274e501a05fc6bb0271015e35d805705ce1a04ba391e5017e011c30c413980ae4bdc30c40b78fbe04e2058c091016e3f8a02bc6bb0fde0b9c1be826300ba0e44021873d1e1a02c431f805703ae078c9d3908526321254a75821b2ebe0b9499b426380361c44131439180364abc8bb92ad0b8a1cf4131c2f904c650121bec6bb05ce0e44b7a87ef05f21cf478680b11b660df421d84392e3a1274ab9439185ce0cfa1bec0611b950dee1bd844d08963bd21bdd14908a23b72186d303325d0be63e087131cd50b669ef8742811f5b9c0478f5e80b7016c24d40838022005c755808285ab1f4482c8d30859f16f45f5848d001e00640b4931922be16d46a840578086015cac042bb9092170440142b78056586207dd4e7007657cc81e80fb13350ab624880e0853b0c9c508429984865042140c481100d09e698c93bd0b29096e04a937284af3cbc070424b825e0f0419d415185c604140a8421fa9ca2dc20a8c21f0da2513403b821f05be0e341a6815105ce0d7c04e82ed0dba095c2e389b30fd6127c1748fef2b8a11a4229957102961f446478ffb0eae092a12bc21f26fd092eb09824a843f027436887310fce0e0410f4151813a1b44abc87e70e62054410fc307320200746ef4151870255e204ec2570da21e543be8793043e1e2460b86f904b619f46cd809d237e0ecc447828102a2467caea80130dde550428f827914bd0a063ca877d043e007c12b888f02961e2460b86d10df2096c33e8d9b013a46fc1d984e5165e09e41e78d0106fa0a3c0b14279911e1c5417595d50702142c3778aaf2b7618946ac409d824a47ac4d3809d0991095e12b821f0df21e5436883070026467c0fa94e320d6215c272963e84af087c37c87950da20c1c009919f1b1e1e240fa83cf0b56215c00f83b3250613942298b5717362d0c5b88b9d06c2158444e421f84ae363c1e7879510ae1e2410f838d25065fba12bc7950f12095c5d492831541095e38f820326c246fc8f587950da2))) (q (ReplayFast.packedGroup 6 0x15be08c9385077b02ec0a743918e862d3219bc337173e14345d3436f8b024df219bc36f10f20cda1b7c3370d4e295c0b086ab176a090c9a7818c866f2e7c3538a570d562ed40b083370ff24cbc1b790a7136e457419e8dc286df1a9c52b86ab176a2d2c19b8bbb070a1b9c997806d007e493c910931f24b20a8c4de803d04be24540a7830f0236306219bc6a714ae01b403b89ef16f20cdc5dd9743111e2d6c5a5855908a60894334836107e6226433e9216866f2de43538a5700ee27bc0368453044a15f43588bbd0ae215fc96886e3112a15bc43a8baf077a2d2c1ef813506de0e4419b46b18d4e295c0368453048601dc4f79395250e2ebc33e8559033634ec3348b4a8d57147c5cf46a78a4e2e7a1dec453177a2de43ed822716d20ef45a5467d873e2e22195c67d167d049e0278126863f0ffc1754311863e0c44194832a89732c0c25c8dea84ab2e7c5d18657170100fe12a806d007e1a9c73c829524611a9e84c825584921fe42db924f25520974927887f312209243fc85b7052a0a5c21482550c0718640fc80dc84ab10a414b82490ff216dc12a924f0d561a9c92c92230c061abe7f887448d5710a412487f90b6e493c3ca86a7852e1d0c353928502051a9e525887f05ca19e42298fef170217340998c1e83df493c11d81a7266a02c40f74299a4c248c414c45e7817626122eec06d16ed16b605d9227261e366415992668ab702ec09544af81765d04b4382b32e35073692b81cc8163041405896ce894b37841c643a7ac3a179a0e6ce591db23bca0a2c01d2ab104fe3e4813e828705b437f40bb8176036e1c5806d2fdd02ee05d82dd0176151425280bb05ca156c0a1814500da08dc0e680db095e0e9cb3582a730f616fa257c143028a08dc0e680db01760b9403683a7094a156c11b84af054d12962ad8237262a10a42e284a5039a0a5490f8cdd0c3112962a280ba874f4f4454440bb817601dc03682e1095902ee11b855b094a16b40318f0b256a0d642df807701765fd41eb826905d60a9c78693df2e1e132a05dc01f0e7e0e9c05d45bf90622834141434b804e1bd218cc3190695064e11b8192895f487c2ee44a5828605140368077003616fc03d84af266212922dfc06d046e487c5d4455b8d7601b46fc441b99c2304a1ddc5bf268d0b261dd855a856f11ec20d42ad80da114a07bc0f70559035606a9230831705740c5424f8e2221720c4c24f059100e601c82b681ff03fc0c446a5844621aa2c7c2e70b1d10ce1bf84328d33060489746978bea3b22347c25515991a2ebcb8d948d1317d45d245db8fe23e2a195c31306563dea188c01504be0c4418f415787fa055c49b85db1e410d965aa836517151a0e5198c4c8cff0e7c4f8467d873e277a2bdcf7501e664aa2bac6570af64c04b1d45638aea1f621a4c56306922c5a2b3c56708a515b606284a68acf15b42b38c668ce3246c8d145a58b4a114a320c453029619022d2c14b0b4919be9aa8ace8cd30f042294665888a5ee2331c1730205192e3258661a69e43ca325c63532191926553859a8c8319e408146359b1218ceb74874285f30be439e41f9891a07e2315c4e90205184619583291f11179e8858ede8bc7314cacd8a7106de2ae22b6c57f0ada317a25ccc9f164212e22f0ca3d06da2bda2eecf0f0c31176e1898f108baf1fc4318899112f50b5624782d48b9b53c47e584eb2299172e0bf8185044100b60168bcf1d0a009c78b45c3aeaa16ac93843a780360e9c3ce45bf8296007c91145ad8b8a174438895ba8b5718b44cb45a99ace16a48b893c31dfe359c2d482d922e116a67808f17005e3e022d2c6790675168eb8e8ba88b4351dc00d9373007603ec14f91da8b3f1f4493887d50e8105dea9081772add163e34186812a95162635b84a68b0f2de417389e28b0b2e2417389e48afb1f7c3ee8b788adf1f6c49f976c81bb395c22880dc8abb1d34923876e8ab706649b245519f1e40e22a7c5eb1da9075e19d8f15064e3e8a0e5c08d251202540e581d70202008cb4982d11311153686b87431f8d152e19d95f5064e0c447ff454780f633b22a2d24f0fee37e202dc06100b500fe01f80490321150e0c8808d2ede00ec8ed45378da20274381407982361b3c03c420b8416219416545338bae1734335452982be538a285c24103c63accc1e44fb80ee2592184c30905ca14243cb8550873f02a4229430986120bfc3c8874314ca0912184c509051e13ea17fc797011a1dfc17f86650cc618ca17fc5090f2e154417f8245301a1e2c3bf87912f86305a17fc797011a1e44219850b05fe234c81342ff85fe1e5ca4e85091bda0bacbd7986d094d0bfe1cf8797293a142404685c90cca17fcbd782eb25aa4a4c15387c72e5201fc03d830900460bfc3e64309803a3a6c184450b8d4e5f5a284c78b0f2225643b9807729d913e60a58a8702050bc67e88a0b15e909163c5877f048a0bc42f9847e85e309143c5877f0f220bc47f792d30b6a06c487385cb0d6e32bc5ec84ff09f2064cac244f9a1ce4fc46d394df09f2263c24f8c1905550bc635b84ad00ee55b4122c5090f2e156435782f1095a14a403b824517b21c4c28589490ddd14a6062908485e31e443a192d30f2e3fbc3c88bf508b20bc435880c10682130c60c82ab1e6e11341518e4e8a131e443a142f18f221dfc3cb808d05ce) (q (ReplayFast.packedGroup 6 0x3a3a056cadf03fa0dc42f04029818a00a435d81490bea519c309842d015a030c1568cb715420ba4a9c40c580520ab4ab640ad80521aec20d40298d7600a2042c527170100a604280c500520a5c1518149054217d405681631c9612b40b48157265e493cb7487950a6e1c0c3678507183d02b606282ad029612b415093a7094e4aa4056917305d5058e1508438810b031400d8d3316a21b3c1508bf70546096431687350e5e167c1698029052e052415682eb276a61840ab8011010a3f8c8d09193057a2f6c43886d70435031601480c50a4e2602062c0c50b55049e0a5867c80530ab401485af2ae502b6316872f0e6a0a8489f868d0b3d00a6156802914aa18b439785f5015a049c082989100360bac37983de824f02b4093872f0e6a633c253856d0f2a0b8c1ed41278c5a052439a82ad093e006c5258d89024e251424783ea824f0a8c15687951b12292c0a482a10b36078c4c8848f01f3124c24240ad82921cbc39a82ad0bea2d7c26393a7047a14dc95481d503d203e424f801b015903e66c482a31a123cac24240ad852e3624151804f05421cbc14783570c5a052415680ad0d2e0b3c24a8d352ec20882056cd890e5e1cd42fa80ad2cc6049c11096b105aa1212014c6630052175407c80e30c5a1cbc2fa9223011a634c4c9402981f21a2404682a1249e0ea4316828f052e1cbc39a82ad0bea1b743128bf716a238bc01486d10ce6290c0b18a932346244c4908565077207ecae14565949e493c2b2854b15162d7c0a541638fc60d8434f8a7f123a0f0c7b640f987520a84927808d0c5a0a3c3978735055a17d407c8e2f005203144a640f987520a84927828f055a058c07c894c82c734cc15085f51cca5d8c10a931102c505a6175913f094d03e624f80f9018a05a4a76468987520a84927862d051e0ab439782a10bea29ec73297631c5e08540b18d3326210ea61568a5705420a8c23e844d249e0234316829702921cbc39a82ad0bea1b7452486891322264c1f587490752296c1dc90d5219a432480689b522ee356c79a46898c4a19cc8928231018a2712331c2ad14a904ceae0813102662b8a21cc66308f90ab614b86bb0bea0ab430a82a128ce0a8c0c880bb0872429c8f18c0488730a842fa82ad0c2a519c1518191246201dc00d86cf26662d449108d3308710ab615086d500ee1c0435d8689055a5642344c7010d1212a43a989908d131c0435d807700361a2494384ac8e030a8c150926101761aec1478c1326b61c1c38287008e0f0a3c35d8c1326b6215c316872f0e6a0a849189261017601dc00d85f5048215144c483dd2e4e62146eb47058f86215c95683df075a3c4a380c6bb18261cd456e94988dfb02ec7f291748df702ec4d145678e161a121a4c3490acd1bd637e97f50d9a0eb2379c6f7039e264a370c7f525051a1656a892f1aa500de01b8f808ac739b418d8ea48a3f01dc532450da72a54e225ed33f1d2911f623e82971b123a0475b88070a1a149c28f8b83149653445c3447d82923b0c6c48eb708fa11cc75f8ebb1b12128e0fc961e855b006c5fb85ab0d0a15b2111c2e7003640244c842019ede080a0e9c4490915055e0e08b9d02ae071e2968a4e838307045d189e9066e055c5c08a4f05ba2cbc06484a30ba507061c3815713d2293c7f7824924ea0ecc1e782ab08a6088c16e8b2f019203b440d882f044602d40e08b6282af055c156833724a20ecc0e380632f1627a45d18b63173a1d3411985631701071e2298157895a0804928974329ee15641c4803f111e12f40da83b30556074c09481c71066207437089830f2a2d0c9b181568dc3289c1129306897b0cdc16e8b2f13d24de45c0436d82c201fc36086e102890d1e0a58a3b020505560cc836d044e0f040aa82ef068e0fdc3d287a7110e0b220b4c7f10e2605a425e87d08daf01cc234434f8d6e0d3a350c0bb233519b635092cf07a914ce90480bb1c810f1e36b866c869f1bcc25683c70bf61bcc16f82e300ee14cc3368cfb2b1e1e140a88731071a0d3c3c046f383621bcc37a866d0fd61e44aea46f5878e1bce3368ded094e64541c3986305c60e1c1bc83850de6092414982e507fa0b741a08ddb32023fbc0a5895511bd1bce17182e509591bc611f87572ff502f605e873a8a2b1f9c6279752817b007c35d86b7017a607c8f840bd803e1adc35d80bd03c260bcb4440bd8d6e1ab47df8fef003e1f9c05e86bb29221d0c2ec981f1e161c445e4829f15ae075466e8c0b0a291bbe0a589c302051bb603b990c81330264050849a8dd3085c98946e1a3c62a540a7811b01e91abe9f8926119b9096e3f986ae81fb03f412d4443888662cc75744438886113c85946d781ae0302369c0c1067e01b4af946c181762382181c30318ed1ace11385611081163e05d8190898f01b452543038606163c3d74465969a14ac5a441e38eb21d7479841d383224d3c927824103c64cbc3fc887f007e0b940c882a305ba01b40e983cf00ee129c1be899b00363acc3a7818f02b624142cd876108ca155c1809457098e1d145808311167d074e03b84a703220df44cd801b1d661d3c036818f02b624140e980a308ca123c4bf8bd10b361e549a7831113e91ac681793691d4e1b82355c2211356402a353c5eb2c6119f6b479600869332641a4457f8c2a5142079c0f31ee915c65118a2113b1) (ReplayFast.packedGroup 6 0x1aec07040638d76016e9a7805b01c2027c3f782e7210a4c6478687430e2a5c3c04c8eb30936047c03182371b2a01c461282e7017a027c00d85931fd601d204cc743133e02ec999810c80b7016c070809f00ae0b9c00d899f0e8649c42f38099007a4ccc172807b2aea0b340a783b301c50266786970f013e0b9c3f7908526320384759849b00ae179c938824f0e86267c00d82e105ca4ed412c405b85ca038404f82e7210a4c6400d8f0d2e1e016c04c82b906e61e8c24d82bf01aa5e4413c43739eb2018c08f42b980ae1adc9cc894480b73c34b8792710fde093c3a1899f01c2027c02b82e7210a4c6435b801b00b63acc24d82b90bce09661b983c708c6423cbf88258878f3c343a186cb133e130a1b9c4e50556231215ccf0d2e1e027c173908526320384759849b00ae047c05e806307ae5dba08fc5950a7e043693887ef049e1d0c173801b0b2a4ef4847859c80b7006c05d803d2666043402d89450ca661142cb410d80f6060a070c09f133e294204fd34f01c21aec170809f05ce1b4c086849d05ca01bc1ec40e18d760a54170828d013e047c17386d3021a127417287f505ee1d144cf970f01c20dcc35d82950fea1d14b878c4d05ce1b4c462849d05c20a3404f811f05ee267c070870f24e2093c3a186ad021a006c03f82430dc2422403d84890f9e007415c817d061628cc19542b9803a0ae4847864881c301b411e94e71bce40bcad980e11361047e03782e5093a043417386d30d6e57f43fa869107b21c8c3a2899f0e1e5c3c4628c4d29da00c49e2847100fe090c0368843108a047c6d08801078d0f6635b82e707b2094c3958445166a2e545bd978113e10f6643e8b8b06b64d84c5a409f85ce1b4c35b86bb052a57f414682e1093a1fd4348865d090a027c391874308d6020ca7385a904861b8403888c5189a4f144218845100211c41e3c3d92256417c89e907d1f92102c1e344718d6e1a44225843f22a6420c240987e88d70bdc17387f5090a1274369810d05ca006c070846b09122d7c1b9c9e1118a0e7cc53409f85ce1fd4242849d08aa1b4c17082950d760434172801b118a027c070846b16be3b94244847706e611c44e8448980fe090c2a3409f8136027ca73824300da5044229885510f9043624e82e50fea0b9c03786bb0da6439c03085db021a12160fc84892835043635b86912a522dfc5b685852f6e2e2a029c053021a1fea238c41d28ca236a234c58716fa03ac1199195260910e69a3868e886b012c2b7441b81524cea1f7c2272ee9082e1f3820a87d71484597416baa4205ac05d88c087b702ec24c43d98c52182c306905a862f0b84a0742fb8a960bec081832d062e3ff21e3c11131ad0ee622892be875311c4081439d8bde1a9a16cc38b05b21d0c9568601084e064216cc5f7084a06449e182d88733134c2688014872701dc25b975923cd0dd626e8edf09d639b2171cc9b134e05a216fd85d089a12fa12bc00f208d04ce3348b48810304cc78e407780ee02041d4826c848f0a4c186421baff60694bfa41fb83f218620a0ce5708a2094a083d03507860502082d5ff0d35038ec3b8b8681bb3b0c75b84bd1c9d03362de894481474f440514081820e0b7c04080cd01ba038c5cc8429054e4d84a1082830b8a1082071c0810726020406680dd236a038c08282e3093e041c30c917b06b60a9c12e86030a3e07ea06ec0e3019a0204082849f020e086c123861922f616f4153825d01b9091e0408392843703341cc896681c70334040849f020e1bb43f88635236a0e92066c07704ae643412b84a9093e091c0668f2b31ee39f4028808106b60e746c4829706ea0414171810700ee038c10d8f1b1cae29f40bc93ae819b0b9c12b84a9073a3624312808105be0414171849f020e01dc1dc821b090a115419b847706e603343f1857d16f50ee612b84a9073a362414b837501020b7c082849f020e038c1dc90111e7243a4234951116562dfc04594128773095c17180770a75095e3f88d8901020b8c24f80770752292c0a880292eaa1164556880f04ad0ea603b8164874b18649388aac87330204319421b9b12086a1c9d3450a124e8a1bad22b005257f20a8cc7d0e2a00a49d54081820e020415082df048e0b8c24f82e702a20dd42d996e91a0a186455684351f6a1dec2e7854907de1d8c1d08f8286eb091cb3a93a30dfe02020a8c375020e0204171849f00ee0e34bee81510dfd0dd6083808105be091c24f82e70fe21cc4b3a83750fa2571468284a10a1a193a1bac08105ce1fc412396750e620a84c1783750a825a043274375810236cca9842538016545a0abc2e302ad044e089825286e34164aba42d58d42484a167c04b12b50af62798398855b12049ab425987b23dfa12bc50321cd0916354848f0ad9086e26281fd043607f425190f0843709149f441fd9e7a0dd478441fb9e7a3c240fd82e70c8a123468698cf26321fac33341fb85ce3c2479e920d0725060e0c1936883c704141e34183830600f40c3807700363aac2488cec829f02ec92881fb269e00f40a7811b2ce2045c0c181e283f701dc00d80bb030e060c4478857007a2a540a7801d022e046cb3886f70df2095c9289277047e4d3c3f385ab0b8633c477341e3aff636cc66e84ca82d313744bc41639936055a062c2d30749030e0618015065e3982061c32d0662))))) (q (q (q (ReplayFast.packedGroup 6 0x16ae00d95988b47006c34c459f80ee61e22cbc01b2ec1161e00d98448b0b006c311457d80ee2c4a2b7c01b266115b600d8fcc8acb01dcc62454f80ee46022a6c0772f39152e03b882c8a93006c77645478036592a2a0c077138514fe00d8cbc8a6f01dc505453580365e42078c01b01e1147e00d8b50835f006c0d7450d80363fc2284c01b1edd140e03b89cc89df006c7a844e980ee2742271c01b1e5d137e03b903c89bb01dca4f44db80362692268c01b10f50bae03b82ea899701dc4e744c780ee27ea011c01b0045131603b89e8898701dc4f944bd80ee277a256c07713d912ae03b89c4894f01dc4f144a380ee27c2250c07713b9127e03b89e6893301dc50d449380ee2762247c0771401122603b8a08890b01dc502447780ee287a23ac07713fd11c603b8a1488d701dc50b446380ee284a22fc07713d5110e03b89f8883f01dc4ed441780ee129a20ac07713c9101e03b8a18803701dc00d43d9aff61bc43cf43c7a01e0ccc87243a580521d121c8c7f1013e18d41d2425984b211621b5c60f087e112c7e7433f886e4c7c255424f823600f436093dc833f0dac763810925a63b3a084c39106d63b1c1278691021201dc74188792dd2129c19d8ed111ee5fcc42188a9033d093e19f836b1d8e042472883c708f6093c76543c786d63b1c0848027078e1c94b748ed0878f0e4419f8e831ca204242a78026824f05bc09343bd80920b520cfc33f1ca2121c246819e872310a4763836b8212112c013433f82124bdc55842e780ee4202084c1091b123b1a084c1091ca200a476884190d760a5c741807709ce0a8475a832906d6535c23a82e6821300a476882971d061aec4ca8ecf0212139c20c807706520daca6b847305cf129c2468eca8343170420f86df0cbd067e25b8eca82130a8475a408d8efa02343a986f9211e528438d931881830f946508944808f5bd415f804700ae3fbc0f285a3033d011e02382e700ae03047f782e7018212bcab6404785ce1aec02b83911f7e61cc060947f0132068432580470c0a0644084919d0fd21adc8319493080e0e6c20a8311169906867df83910d760b9c0608099054e3fbc35b98730fd206848f890632926181c3aa8d6929424c6424d92ed021241520d0cfbf07221aec02b82e7018202641538fef067e1fa417081a10efa2fec16188be87230e443be87e90d760b9c060829f1fde0ef430c8025995e07440ee9319197e00942468300877b4ee41c8c2e701820a7c14581dd03a25ce417386bb0d6e47c406081dd0ea21d5c3378fef30e63efc00d80570fd2181cacc93192da61c6ca824369888642b4a2a90a486c71aec30c434581820732161c15f0132064a15cc6b7268e5f6213cd5550cd9096601491b484131fcc4a841f3a68e1bfc93b82c2821b01dc25640e780520a9a072cbf1149e30541b18be4812f26249c240939b12009c9a7805388a23a0a013c10d1562009c04b80a50126434c1a782930395009e04b934f1d9a009c04990d3069e44846f8833b03e64454005840d011618ec149901f049a5ba4891833311ee25b48f792cb1086212c07380e51152014c40a845f068a4fb40cd8675041219c20f9d34f1d9a430cc93409780ee3d2c04b86051562043604982b8812f024c869809701620cea04bc09321a60d3c8908097221a002c9dc912309d62e0204bc09321a60d3c890800b1702025c274833a812f024c05890d28127025c049802b06760d7c0ba90991495025e015833b0126096488684e903e5024e12c910d021a12047a5800b012e113476680931dcd043612c910d00560d7c89086b704f204347a581bd08ea4454322935d09be153213cc259221a00ac19d84e902ea0d7c5258191052a09e20f9c259221a00ac13c833a837b00ac19d81bd03e6114a12cc42900560d7cb74854c80570da4766802b089a4432015c429203e00ac0e592f3221a09646fa402b932a0d7c1b48ecd203e00ac89085eb22fe2124487863f223a0dcc88692ad2246435c194876709c616ea1b9c41915610da61b982951a5a072c6968f4b269e443480f85f106d10dce9a780bb06e603fc7734373852a4d3c886901f0be23d2c0e58369a78a096642588a504b10afe14f809885730a7c86942798f5a407a12cd01f0be23d2c12c89772239096680f85f11e964f1442188a9069e434c35b825921420c3c15c87910bf609e49d990748573435c1c842798d6e1e442fd8d7d222a11d496693ef099e14d49e0911884b3046412c8049077a348212cc11927ce407c7a5803104b2072c891834f25e617bc869910d0652099c42588a504f25dac88a81f91dcd09e680f803104b2448c2f7834f21a60ca4133884311524bcc88684db2232400450791150a6a11d49f7871920e909669f095a703973d2c094901f2242072c13c907501420964886828115623b9c04685ed00c203c420b4279825200248868259a69e093e86197f28397593c42389091096205442188a90bd600c488a800b1ab6022c31d882527da12dc3c6865f08be08940cd867503864e6c8d140438086072a0a7c4ef2ecd04364ca912081c70b9c170845301c6043408fc52b17150436173852b13e22dec59a87e501925462071c9ed06d22ddc5999757176d035635d80d5013e5fba070c09d0dfd0356b878f0c813301c404f931900c602ec06a837d199a2ea2038c09f2ada) (ReplayFast.packedGroup 6 0x3efc0eb408181024af40e8427f8496220c44887570efa1dec1ab801f2e860e9405781d1066e0ed4960424b8df2136c3a987550eae1df43bd874906ae007c3f3824b07065d0c0a581d1076a0cec1dd82c9072a0bb41d585b7041e09fc2fb43abab6229da1d2c6f90fce0eaa1abc2e502ad092e3ab877d003e0e9412581d182960742125c01f074a052c7e885af0df2136c3aa87570efa1d243e087e5076a0cec1ab83bb06be0b241ca83f705da226447a83d10d66092c55143d18df2136c00f851715d26364bee435782960cec1dd839505920d5ca548a7687772a0c0978aea86af0bb413f8356874b1d543ab8749003e0eec17783a4877763746138c470592480c8288c148757011c3bc87c30f8212745c0842101810e0e6248c93186a2d9c58893672406308c17683590296092c55242ef87e2007c3bd974304221d543ab874906be0e0c1778337173a1f84b028899112223d444183ab15c21db45ff43ab87e208441d583b5876a0f0457543ab8fc211743f083ab059230842b08ae887572bac3b68c3285930b249b38b0e85df1d5c1c18d8f06be1decba187550efa007c36e83f1008e0eac6118c01192630d45b38b1105de13f44a343ab86be1d5400f851d12910e963e087e707490e2657083ef17b90d061708cc6861357840494303844a106a10ec0bb0a85019610e806485ff02ec99c4209871208220f7c2a108f90516009814481ef16340f7409b813603da178c74308b50b7e0108b0082731cc409c40d38766034a15dc119210d0ae60208e5e81eb0c0c6c0406580ca03d212bd895097d09563618e7682ef1c7c0bb41ed8bd647a415d92ca83470afc05d971d071601b45d44161965e4ba4621412b80da04ac0b08ba88257068c2d6806d263204ac24a8d5c834701b498c86810176068c0f692270dd2171c213926683db4bdc0d1c06d26321a0435d81a32e8e479430c41a38d761a0405d82e5046e489c9cb8d9903461ba403a849b0c9a593415c821a83bf1af40ef412b817607b4023812a83db12bc05d823705ca0f5c0d2802503d901c614f8070842314dc7e8825505e1078e0ab8b70824310041cd411d89d21922010c41f0042047435b828f0afe0bac1518abb069e5d54be185d70c8e5ea410892312cea0c249f4402d8506095c418402180421adc20f857f05d5008638c86b7004261b420b4021851a0b1408e834f0e86008435b812125a62024153907905ba09dc74e8619061a17f49fe802d03622d341338843235e562c5c28725124e41c20d8c93705bd052693086fa8243162406f85ff0d6e0d3c20f8ded068200fc2de411d81ae15fc20f40d781ae32ec3c287910bf61adc20f8ded068216dc10885bc81af32ec3c885fb0d6e035c20f866b250e0eea06bc021069e32ec3c982fb25a61de406b85fb0d6e37b40a481e306560eac11f802708963d12010c41f28560d3c08e829502420a640108c7d03621b6c8df8aa083631fac1a7811d052a048414c803f0d6e0c242db821107a1048608e85ff123204742ff86b70baa19aa08ec2ff023a0c1c35b8340823b17cc14781b10be60bfc35b834f1bda04743a192710da2160cc24411d8d6e37b408c834f023a107c29e8191002610442bf8121003207d453285f10b9e175432182833092133427b897d09ad17c608c834f023a14f40c8801d002617c455045f3823204741a7853d0cba17cc153465d883e15fc08e81190a7a1adc1a78589054e37b42c9d13f0c2514f61a7841f251a518a17fc41f05fe092429e457f869e21fa17fc34f083e50ac3f582fe8a7b14f42bf942a8a5f01b4297457f883e0d3c3f5857f05ff0bfc2db457f883e0d3ca90802118fa090c550453d8d6e179a297c9bd031d00861a7815128a210cc2bf80211541135e0fe84d7170113fec618fd8896b18a45c5441f8d6e0432049c09320310d1635b869121c641b4807987f1e6d09962cd98eb0b250956118841e80733fbc6964037896a00e401b41e983d205b469641e9a70234b20e8ca8731ba0cea012c0250c660a8414f83fd1a5a07a4058834f021a105c7f7868d0b76037c29e986b1a2a074427f87d10fe21bfc73b825506f50746012841707fa16ecc3582a1053e1862012c1d100ae1af402382a117de0a7c1498d2d03d202c40da834f2e7e4c6430c8025091a1a1c37f830d00725b4c73b82651702212c56386b90a5e04ea0e8cd2d03a207a40ee9738867f002c41c8ef480ef01dc19f420180ee0d12021c0770085006e00d8200828701dc0a1437180360dc20c1c0770305058e03b81628c9f006cc1b41c180ee070212dc01b04b501d600d807486db006c1b6464980ee1bba05ec0770179191603b86b0828b006c0a2457180ee15c231ac01b0d550c7e03b831e8c6701dc4104177803605da2c4c0770b11168603b85a08c5301dc33f45d78036175a178c07705e1188e00d897a865701dc19544cd80361332309c0771a49020e03b808280bb01dc02e40fb80ee03ea0b6c07702d90f4603b83d08c1f01dc77242d780ee0b5a209c077082510be03b842e825b006c09642ab80ee0aaa302c077140d02be03b80ae8427006c109413d803604f22fbc01b2fa517c600d88268bdf006ca5745e780ee5eba0d6c077035913de03b84f68bc301dc9b445db80ee372229cc0770a71170e03b8a2c8b83006cb9d45bd80ee2b0a2ddc0773229)) (q (ReplayFast.packedGroup 6 0xd3c5e48c4f2921007e00d80210a29006e014801b070e012402d801b01024cbc0c8827a8037016c37c801f00361df421086f11561006e06b801a808319e4229401b81021f9c3cf8041011a016c37c84170842142400d8cd10a1a0b9c329848d0c31012600f814b00921f044e540498082016c00f814b0716039c0409743083e478c3f3879f013a0d645fd82dd20f20522020c6f9233202040208013009a01240608713024d03063f382930e89023637c842101021adc3f3812f0f3e1d5c06086f70df2076c111804705ca016c00f8ab10c32584c04680cc825f1bdc37c81db0446016cc18854719a2271c18b861881831bdc37c81db0446011c17286b700b6020400f87e7093a0304c18820319a21c4c1c840c1a64a4ca406096131561016e014829f27be016cc0780810082007c08697430296518c093d45709c9020637b86f9003e1f9c3ca877b010204bc0ed8223182e1f446688713024e4d3c07e4127824e1c441708fbf01ce08e4a1691e305f60644521412f81021dec3ca87e72dd2105c28487d113221c4c07ec12f1dce018455840818dee1be404081db09c6105a040c77b19a21e54040924f24a21f9cc2f87d081031be43bd87e70fa2143431b871319a2305c3c8879500821bdc00f8765010205540b089710ca20ad4b88966303520b6407681911d6621c41d6829501fa1a2c35185a904862b4c7838453097a2c8c1fa8b4883531dec3f387d10e26305c0408cd10082007c2808bd5035254ac52141a98a22299a0b0c01f047d055600f814b0ef633443f38c1705761e5407683ad047d020600f8669010103b61068215042e063c43b926081031be43bd87e70fa214343898c170f2a010437b801f047e25c41548651056a5c442298b2907c2129c3078b5316e62dd40648159033609c410588dd0961010600f835716860104334821f15e10106020879502aa02043f380ed0fa20d5c389899119a2305c00f81610ab2615a0b0c0e505b205848f1812e82c303940c8807b025f39ac773404182aa1be404087e701da1f441ab80d70e261c444c88cd1182e2d0c37b801f0f3e0ecc04e804101ca04bc0c8829500f639ac2138682825f0394094927923c606a409783611846308447c8ae8825f31142898c4880831be404080ed19a21f9c3e88711003e2d0c3898155025e010437b927923c606a44c8816121f2112c16c90de8353154c1b8803d24c1058600f81550599010600f8b4301021f9c0768cd10fa21c4c0aa812f13221be40c887130e220584007804130e2439a0b0c191233e4fc4873412f8296145c081812f149d055604080ed0fce334460b86f9003e05540b0974317e22e04696842103f905860aa8357010203b406b87e719a2305c5a1801f0f2a19a40b08bf1170234b432497e11e6a4d3c0548127146905863f3801f01022d0c07681550f2a19a45c0858b0ab20d5c06b8cd1182e0b646968f4708aa34640d497e106c2303c2478c2115d23044b5692d882ab02043f380ed0fa21c4c388899119a2305c5a18357003e055412182d921561abc87386191dce0c8414a8c4c82ab039427c40ed86ae1bdc37c801f0fce138c0e780ed0ab206b4ba1815515e2310c52781c31032230c0b0842b0a36638c62241c386ae12241818b8082ab0d5c00f80ed0ab206b4ba180af0df21bdc271802101021f9c3cf809d0766073c0ed8337165e1f1c5a187e307f2224491281e309261264265926323aa09ac15485b7041a083cb51835d090a055424741ad8df21bdc271802101021f9c07685590f3e0ecc1ab81cf03b60cdc5978673003e1d941088b9d0fc206b40e183f90452255c24988991122177c06492df103e489407782cb09060d2a0e1c3b30ab24b0c44c88c7038615c413c849883874b0c44c881f206211442d841ad8dee1be40ed8337173a03b42ac8357039e2cbc271801f09122bcc62186eb2572122c22a842b0aaa26dc0e340ed86ae1bdc37c81cf03b60cdc59784e30ce607440768b9d25f206b43758709211a074c62140ed83ae07441ab86f70df2073c0ed8337165e138c0e184891886089406481c901da4b6c40c81990336230c6138c472572162c79241c986ae070c24481d7038b02a45c041c383ae074437b86f9039e076c19b8b2f09c6007c3f18227258622644488835244a078c24c91d50552071405281c90296150419d81c3253a02740cb96a309090726010974305b21e542c58b8111163d1a0e2c227168607240e293090996065c24297430f2a3da20f1c1d703a21bdc37c81db066e138c3398b8f2586089c44c88c7103e47b424584492061075e0e883570dee1be40ed833709c6007c2498af1160a15f411887e307f2596444c88c7257211ec5c041d196860d5c00f81d10cd22bc20e8c6f70df2076c5a183c103c502061ab801f0eae1d540408ae1098e2f745f281d118020e9419b87e30712226441a856b076e06649dd8b8083a30d5c0408be5003e2b843ab8bdd076e1d545ff84c70ac24aea040c75706ae007c04083b531b902061ab801f04fe084412588831122222441a87550eae1df4040833b02964ad41ac81d1257a0fcc1b08c2283a33124623948d15e102061ab801f04fe084412588831122222447a875501020cdc5ce92c109122bcc921408186ae2dc40238357003e1df43ab824b1106224413f808102521dec17792bd1622) (q (ReplayFast.packedGroup 6 0x4a4740811b024f039c76240458bf2049a019c41900660a5c09340339d02040c75b80451c9e00cc14040459d023adc0818045029e3afa022ceb7025211cc75d8d4f008a3af2094c129170104462678ebc808b133c0968473311e34b431f8ebb033e06d4081986923ee04440228e81065a46ecc21412d899e2e02095ceb709c23afc094ceb70c7e18aa093cec108963ada06ec65521f63adc4038e80806704a43158eb680133adc01981290c5600cc75b8e4f1d2a18f40048ec503de3b0404485e90caa43ec4a18f1910b20374156889f11421a540dc81b7037646bc48494cb107e03243a691bc8067040c0048ec504d23a0408d80e68013393c74a8eb70caa43eca148ebf024e040c019812b1d02046c0044033824e3a5475b8e4f2852022401985e90caa43ec4a1885901ba0ab444f88a1033246bc40994cb0192497a093c65521f63adc8018e81050a00267488e4f1d2a022431e82511d6e00cc32a90fb00123b04153860d024e532c15882c7071e04b415e84f32136067c06e8765036a0f72096ce951d6e393ca148ebf011200cc2f4865521f6040c095894301ba22840cc881324be0ab2095c6dd31fe0ef41448ea10632067a093c5e90812217c8d7885b114a241c0d088fc8013189414b8e812006002208dce4f2c9e210c454828f20aa4ff48bd8d111d75045e2738b8080eb01d40418117023602c443c834f0542050208dc08302fe01b42a6811700ea21e4093834f048604ac08d8539039a12342268447225a44a42418f4e82575d0c0fd82451331046e0fd84a90235049e12187b90c9a4a0c08dd4971af65c7c1104117822e046c4ce811b022e020c03a88790dfe0a8474e411b822e03e40368453010601d40949287082e21e45c08559194612542e58197269a0d7c1c28b6d0d4a0f04b4f41178716020a07cc0830dc221e424e87f502fe01d465180f9067a370c2788df281f301d40418879194612742788436810701d4a68808310f2271c787836281d30c3c1b440c780361d0a041c24300ea48c44c48299082e534403680830fe20b6415d80e9018e4e5400d91751c5640143a197c30936346489f87430c26055c4b18c19207e24dc19540c7848601d4a6880830fe203a416c861901061fc406385d50b9200a431140c7848601d403680832e86166ca6887f101d2105c93c93bd0a3d020e03a94d12aed01d603a8a8903fe061c121802101065d0c9438539092214d443c86ff128a29ba041c021048600f403a8a891336061c04f82a3052a07fc036887911c2046c20b8083018e1244a948f1b04a61cac07c92710036161c2cd40f9a4b2350c5a640c78e86124416f408380ea2a2414a824300da0db40c3809f054605f42978417092a037c470811b10f2008406381ff00de114c5c080f90b361d94041874322d2258c60c903f126e2bb42218bf9169a18e4112921a8107166c00e801b0ef61e540f983b10a9501d60c3807501da4a0a03ac117042e061c3de81270256126c0418074825700f403081af048605f40c38127042612342d987f90fd61eec3e98217032e07fc094806d10f20d24095894508a62db4b0986a527fe0fe2095d2f5287e1abc31a8504824f027c20b40f9813e2a2407c84170f7214d42d9855281f3027c54480f90486266c14a82a3272a105c0c185350aae1f04938942b0dfe181c146858481f3125c20b40e98d5e185430e874481af18b4388874481a3149c52540cd8c96271a060c0c101a2006c4ae93470fd21ab456e907f0199034600d92592b0a1b84bf740cd8d760a7c1728ab101a21bc411f80cd0fa103467f7812b2ad9033617094db069a2d1c4b8801d2e79030635e86ad15ba0b847df82e5053e1aec37f92231b66015c1c582f70e62334483f80c123fe034455897fb0436033406b85731fc6099206bcbd704c9034637f8db315ba488c83f80c10c3233441ef81390742033495481e103f2013c4b98cdd0b2e125469440cda74255ca060d7f507ae2ac205cc01f0985023e1cf80d080b7003c00b894f048613ba026c01b0172023c0268d89169d013604780c1009a02e4525801f00b6009402d80bd053e0e7cbc3408f8172016c02680bd003e006c0a580cd08524d3c6c4842314960094a48800f002661c4799808f2d6e3e12066c0bd02960d3c00d87b7003e1f9c5278e7719361e0c01c85b50826292c4b787130d760a944cc800301f2105a060c6bb021902e61c5805a8103006c096405b80b6020400d87e70e821c3c3a180212eaa1e64be18773017a052c35d804d1b12293c046c01b0fce326c64e943b1ada06aca9a810c810301bc00d87e70e821c3c38a87430d760084be180bd0102007a02dc01b00421f9c02d87410e1e1c543a186bb2f8602f400f82a30103064491891e300fa61c4086841709361edc68c814880b7006c3a1804d017a052c1518d8906ea293a026c0bd003601cc02d8d2d009a1d0c151816f029636245ed837503890136010801b0fce023405e804d00b60084696835f0ab202f40b7814b00e6007c1d9851b0a4e2e0404080e917f90236831968d0e7a1d443a9851e8103043405e801f003625bc3898d89054602e4100824519c9016e05e8452809b01cc0b7957302de006c35d8743053e1adca8485d9008e02f43f387b7093a5f7c0a58d6d0c32023c85482ab08a604c4739404985c2043200fc01b003e) (ReplayFast.packedGroup 6 0x580a01ec45307660f0401e956d00a3007cbfd403d8716119201ac03305ca00141af8b6d08a600d401e8a4b071601441e08b3e80a3114c5b68b87113a14ac1df403d934200d635d849d0066114c1728b6d044e34b41708005052600c40038691082a2cac5bf803500e6292c1c580f918ea62da01ace8b083a542c72d4033800a068c0198085149500ce00281a302c900c614f8004800f001414f86bb0d6e3bd40038031088e454c019849d006a292c03981730a62146c7f4846b08c64ab44b7403580ea090c63a965680671aec35b8007000a0b9401880331eea015c69681a3153500ce77a8293208a00cc43c8fe880672db41af81731496036c1c5837f08a6084419584b5037206ec1998567011e11d2018c6bb0d6e0dea003c6bb0d6e3bd41bd86bb0d6e5ba443c8fe9085205cc35b86bb208a45b41ce84eb066623dc003884b0d7204ec0da80a92dea3dd2002c031017e1aec35b80051dea0dec223915300d645ec1a0849d10f20644ab64005806202fc35d800500164ff430c8421000a1aec005803308461aec002800b006202fc9fe86188067171c01880bf27fa1aec008846d05c2127435e8619001e1804bd697ee8063027c1728063013201bc14680e32a422ea2002c005005f027c031811f170d001632580cd1f7e0b941708b6d1656001420a826b0d761adc348917b16fe3a64a9988db0cf618ec48692ee800b001424e826c800b121c1728b6d05c23efc066864b0d761adc3488023062e4ff40358621087600140b590ef2dea438487f865b1e7d008e34086bb093a192c35b86911d324154a998023017600dc38e92ed064e126cbc493b502f5008e2298d2d2c06593c4238b8712124b9c2dc40058d760b94066864b062e4ff40358621087605ac38f96f503be1a0424e80050e8e1d541ea96130b2a06f2002c49d090e1adc348859d097245ac8a1915b0cb63dc2000c00105460022000c04501ba403c00490e112ea008487180050002436c0118f37010e0a34829805d020600bc01a9503058a210c0ce91af00b2249c86c906d07c603fa017d0e1010e18ec2068975049a040ca818843235e23ec35f8d2d01320bac8f2823b012202548369265071e351a011c0010012011406e802121e2438c86d863b000a403c4ba90e1051a4f1415b893317ce414c42182250c1a213c45484b71b7647b401792f104e5000600280450012037401090e3201e25d487083351e6e00c4000906d0c7a008c04d8033051a4f1482983451086211c30682eb235e204c0178bed219243641c78401063e63b4246835b1b2900ce01090e30c7a0cd479b900f12ea43840fe85ed21b2182c017c40b00620a349e29053108601640c491af109e0bf413a86bf17da042c19c880a80470084871863d066a3cdc044900f058a0bcc1574001808a03748078009066a3cdc018800512ea438403393b51cc6414c16290c90c1a067402c90d903f2437c0fe81bf00010016022800901ba0084871900f12ea43848488033066a3cdc0188023007a040c18d91e91086212c4278815005e41b403393b520a60b14306819d04e6001486c81f921be07f48e7402fa01e0cd479b802121c64244011803d02060c6c8f4884b102a043c018824d005d008e19a8f3721220084871900f12ea43840458843109602cc0438815109e0cd479b8031049a03bc081810f004641b4017c089005e0442011c3351e6e00c403393b50142414c162819d04e6014486c8023091a518c170807681df21a419a8f3701de0b149da906d01e2103ca4140f1849e4372077c031247a41b40338f590142414c1c7819d0226014407890dc81670cd479b808b1086438404390910042438c8078975049a0c5418d90c90206093c86e840f0d9223eca0f863720da46b4a7e8a890c89022e010811721c500ce022909100120374807897521b600cc79b820520da022c8bf80350206098418a82632191022e0228f37108634b402290e10012037401090e301320cdc3498695010e18ec206900f12ea09346e691af11f6499436386c505ea081c40c80eb097900ce02280dd0042438c86d863b081a4244807897521c209346e6803121e2022c08b88431096211c4548815121212dc01980b3104a479c32f80cb0e96089407786950d2636ec40c82070c161b1447d4117ac9e403a088d0df0bda4364205880500b20442043c60d0221000602280dd0042438c3b5900f006225d487093c50002212c4248847102a223448480b32986021c34a92bf07960f241969299062a0e3c08192b521210446146905281bb0a5400440798666040a022d34f0013002475b804525a63b0a022c0091d6e01142148e80808b002475b804525ee393a022c079008a3b02017c483005d01e60048d891d6d01162f580312c9e210c45480451d7618ec6ad847b116200cc78391f51d7d01160048eb72186111475c403388f64272017c1bb005e3612004c00900423b0a004c033001210640224009883203740048e4f00f23afc2f486551d02046c093985109da20349e6860911423a841978909033e46dc1cb8f591d75037603c8ebf006624c47409767083204aa03cc41902223aec239812900661064022807908320372088c419006601e435a8655025901e608886550832045c87d8078825b43ec5c0411780661ad475d847300f301e408b8ec480f300cc20c86dd00f2)))) (q (q (ReplayFast.packedGroup 6 0x582c31387b30e59043e58a8b4c821b1fac3be927d0212043414182dd00361fac9418a64821b006c038805f00d61862085c7eb0b560a14303410984ee03e6997806281d303a4a9940f3889a4382078cd2d0656580a077c7992e461352055c0ab169a14645f940eb98d2143c63940e38dce0c4c6399359185903767f792850c81036e0818729002903566d68fc881a7503c045407b863a424a00bc00f002e01ec27740cd8b5e015a046c5f508fd0016002808c80ef001403b40a3800a028a065c00502c5030600281c0817f00141a340bd800a18ca05cc005066d02de00285e28167001451d40a5800a13ea050c00505ad027e0028c1e813700145344099800a15a2048c0050c09023e00285e6811700142ed4089800a170a043c0050b750216002842c80e70014a9f4071800a3382033c0052b89018e00282ea80b3001420b4057800a0432028c01b000a5fbc20b9585024655da023c733029500f618a825e806b0a7430890488067113c013403180362b6a017cadd0872007cb52402387660142005ce7f033d001e3158000800b008c17082e5000a002c037829f000e0afc03880d50422114c0178b6f165200c45bb402f805e568c40e889725a25fbc02689b7175500be256851308be26dc29584a28017008c17080050016128424f802f017e09ac931866510cd00be005802f0716128c29284c4805f002c25585270989002e017802305c20b940058b2d019600cc1af8b2b006a29042988073166a4adc0268b36806b0d7c01182e1165a032c0d1838b073e02dc59a4033800a00cc22880088067008c05f917b05c2002c01786bb006600d4520851b06ce2cc459291b5300100d601180bf22f61aec330861880670b8400580050e562cd2005c02f0462008c17082e5000a167c019800b2b46207444b803506be02fc13592ef0f520fe401e872b172900f601182e5009a2e5c1e18b40806b4adc3bb8b97009a2e52019c00508a219ec011859f005e08c417082e50d6e568c20e92ef103220741359225112e02fc8ea835f0552481c95b89870eee0fcc1d98033006a2e345df845700ae034c5d94035809a0ba45c58457176100ce1d9802f05ca00f40198bb8805f0b940178b6c8063129c119803108a247b2018c81911861114974402f85ca129c1708b2900462dbc35b93190b5e00bc2a785dd04562924039841d08f611e4aa3959e805f008c98c85af05ca129c1708b2916de001435b802f0bba08f41158a49267601cc40c841d11861154acf92e9034e163422097392aa100be172802f16fa008c98c84a705c22ca45b780050d761adc696860f08a64cec449881916ea489446191d525d20aa4215844901a63d841ef8108805f008c98c82e5094e0b845948b6f0d6e3fbc307839f2676206491288c324c64c74135959f017e03043db402385ca1274018802316fa129c5bb804d3181008e018849d006a2ee402c8035005e008c24e82e105ca0014026804715b20e7c58f80c90e5602da023c05905ca013424e82bf008e55b202cc035093a12b2023c04705c21af40d180bb046e0b0c17f83db017e062c3c18bfa806b00bc35d80350a5a144c29580590946006c05e85d91e1628da02cc031098500d601782e1000a114c01a83b3257a4be444c855908a214b440f80eb0b6202942ad8a40806b00bc22982bf00621274170800500662cdc064803506be163c54740358fca0ee2019c047017a55b40d182fe805f008c24e82e105ca06d429b802f0fca15dcbc9845d0cd223cc40e84bd01525354591402f893a12b4018849d17721274172804d005e1f7c5db402f893a06d4099849d036a10bc172853700460b841fc92e31132118490b4023893a2e1c172849d006200cc017840700460e2c295846a805f0b945b687e5046a00c41708005171a008c026835f07f614ac44c84512ee62f2a011c03505ca0b8435d849d006200cc0178b6d1f7e1ab435b80bf0c96008c78783170c4212cc38f81df09b61d1c3039613013a2ac201ac2e505c212740188033005e2db47df81a3058602fca0780228067292c296847118f6013463c4031893a00c4136803105ca2db424e8035034600ca01ac031005e0b945b6849d05c23efc05f8023062e0b0c019c45325ce2e1a017c29f005d00c635d849d05ca00c4019829f057e03546968035118900ce0b280310d761adc01986190322123405d8d2d028100ce0b280310eca1aec24e82e5034634b401a97fb07be58a2018c031057e5ba443c803303460642019c6bb093a2944b6e956c806300c43b282e507bd00c697b8765093a0b9400286910062114c2c0803500b200cc7a483c518a211442344033891a1d9435d849d1f7e0b9400296e910f2166401982f125ca0a7c22897f5033d01663b2859d08a61d947ae8f4908920f142348c50806b114c21792e70a9d00c643c82bf25ee1aec24e86bd261e5ba40188b392ad900ce21084232ffe171400795db03bd00c60d18192801711440024007853e027a002c6bb0d6e001c01882e5006634b401a800b000a153c03140058d6e1aec00380331a5a00d417282e10016183c2298031000a0d7c02c806700c62324054889b0cb20fcca8a8629076602e2033c49d08aa1adc03180a909424c7424f40638af603cc0fd4059806634b435d8007006a002c22982e50062001435b9319091a00f4bc9856501e6) (q (ReplayFast.packedGroup 6 0xbea1a85e0802b0e1c01f8014803b141ca2b8168802b1fe41c382dd249e054400a801d24e20a9c3a180d317f6003c8ce8618803b0e1c9978151249e624c12c80031b1200a49d5870f003a49e40fa8311013e17341ab401da65e0e1c3fc802900b200543188623249e362412c80cb03ce000c02d859b180a4ef200ad32f00060e1c12487f905461d0c3a286cb217a035c0a8924f3126623c12c83f10182254c00e953d28ae00540f388710a0e027a00ec013003a518c2688083031d0056afe874300de1c8c470953d000e16a428386a306ee02d41b5400590ae54247d0400380d6017c3f580050006006c3bd808c8007014402080150206013402f80050546362401780210fd6326c1ba80030072323c0bc8a4a80a30054026804100be00146c4802f0042162c2da87eb1fde1f043e381f7193635b467c8be108b24e94a308c8f01b9013600a8041005e040c0268c4b01ca006cbb2404d80be0014151802f1fde493c527988f05562f6a020cfef005e55c200ac2a1000b00bc02f80210b161fac7f78039000a010400a934f084242a421196e90b8e17240078011002611bc264804d05720cfa026c0b3004210ac17c810f0c4e029c8b34015805e3fbc0028041002a00e40268021053e0502026c05f053e07ea002c02f00be008400a803900b216d43f58069000a2a840268c8f00a207e41f4849126c20d0c1c683fd1791013602f858b084242a421185c70b920044009846f09923f4c782847b1fc10016034805f004200e42c585b50fd6006c4b78413000a3f7cc7790a91f91001602f85b50fd6162c00d896f0826164402c864f005e1144026800507324d3c739404d8182013423b851b099501a602f80590b1616d43f58b8100d2006c327896f0b22104c002934f215239cc2288fde80d300bcc864015805e031c034810300e20054927853a80e300bc034810300be031c2ac8fef00e22d34052811d015a02dc04087e3078263e443140a58206017c7f7924f007e623c25a8795053a3bea040c02f1896149c5484071805e01a4081805f018e036c3ca96e9249e312cac380b680d3017c06385591fde01042a0810f00d22a1c927988f073e1e5427f40698166043c313854107e2137429880692f6a449429288990f6629ac51a937d06621a12034c5251895005602f8795018e00bc2c58fef0082114c5c086410a06036c00a853b169a0f3c071402f80e218bc02f805900e20a8c14a934f005e01a467287950b1616d43f58fef1ada326c5c08081031e031c0af83012f1e50c41888b4d15c2131c05484fe8103017c017879500e24d3c2c587eb00d235b464d82a30b6a3c2c0c08025170201641518295269e33943ca80811af6173c2ea837f0e4101c602f858b005e01a467285b5031a01641808d1903220ff4043406980d20a54149819080d301a402f83e90f8e00bc3ca988f00e20a8cc76982301022e041718b3e810300846478f5b1e3660ac129407180be623c1f485b5032206342d182d3017901a69a78191014a1a3402c402f80be00842da802f00d24d3c96b93b124ce1fac02c96e90d1a02043cd4069805e007c02f858b0b6a1fac02c868d01be09bc0388191276206340af813f003e1fac02f85b5193602ac149806880e300bc02f85b50b161fac02c826f01be1a3400f8021052a01c45e48069193649b4055cb4d0a322ff2038c0590d1a01441f283012cb900be02f80210fd600bc3cd87511fde01c4696842904ba16d414a819125ae4ec409b8b810536180a017c0710852007c3f59347005e086414a8ca3032101c603896e900be16d4038934f27624b5c93380210fd61e6c751808180be16d402c8421084617140088cdd156901c65e3801f00be00842c587eb1fde1d940558ff500a201c4b318059090e020469680212bfa02fc05740818fd6017c01080ab1fea01c43bd85b51fde0204927818f01da3acc0af983d01fa49dcb094081803e017c2c58fef06be641404040718c5e01c205fc871191e3d8c2698f5319fe44c2057c0b91702323c7a38f1b04a60cb44eb40ab803e00844ae8bc9015623c421880588157017c01087eb003e25743cd87491d0e162c2da8fef04aa10cc05c8b2f0cee0f9c07a8955169a2f4c5ef8ae1098e2ff45ff87dd044a03240ac819b050d01c600f805f0b1616d47f792d7276206349339411178a054c03885d112ba5f9c64d895517022b842638bff165e02a4112819b052101c602f85b5031a05749d8843b0c31017e01080f900be1e843f5879f0ea24ca400f895d027a18047f782dd07b201c494385a480e334b4887405f8042017c14580ab003601c2055c05f250e02ac1c687eb1fde3b8c04e857881570ff402f40819702114c5b680ab01d5017e3f5928300be02fc0408ead01e21fac08480af01de4cbc62540af81e2017ca9080ae821303c402f809d265e0d5453240f180be3fbc3208d2d03fa02fe6c4934f02e102be9978a6480e31fac3cc87571fde4cbc1ea405f80d60a3c02f406b9fde01d40a5405f8212017c3db87eb0f321d4c3ab875100d6042c3108305050a3fbc188828d01e101ae7f7842108461714007801100262144141830b03660b744d1405fadd2006c038810d015e017c0359054815f042400d8195021a040c3f5877d24fa1b741d98fef05060b7494380af09f202fc1f987e3112a225c4958917021e) (ReplayFast.packedGroup 6 0x10c0f3896923962e02021c14b24da10f430c403b801a00d61c0837f2b0900be05e800c8033212c4528843235e0decbc3894300310036003800104ba0034017828f05aa003c01a82dd007601cc03e403b800e0004a90920525524cbc55b4035800e0b54008803b00023f545e7802f051e08b4014800d006a018c2c982c50072008412e922b000253ec8bf80b90012306442180cb089a213c139905280770e5cc9982c0806b00bc1479521001a001c000808526aa0e5c3098aa1246240943e3938a805f0034070801d8072000474e832931390036003800d003a046401497c3168e1fc402b401d851e54840a8935b14a10036003800104ba0a9c3a188571a02023a003c007013a003437f401986f65e1c4928e96801b003400382a10da200041c087372a7a601c87b801903d50036003800104ba00a400e82a7001a0b740358d0101c1007600e840107fe000412e804f000e00a4368950701ce0b747378d0106a20d4c9bf8221006a04940174035824215bc033402f80022c6c30c401d800e02bc3689507013a1bfc12e80010052039c02786d10c323c3c9fe91b521ee028c0bb400d84ba0004073809d07be02240478068800f001c012800104ba003401c4007800e0074150834f00020decbc38481089a00041ba8806803b001c15080070072035412e8001006e00741458035066600bc830403580720a2c06a801d1f1a09740008037005f01542f282c5017900760008e6d06663b7a003c00104ba001c006c3d3053a040c22683c6800f0084003844d04ba000401b922b04ce212c452837529ae073472b81f92a1e250c21f8e54800f00040c88007246a0032003c25d000200dc915826710961ae40c880091ca639b41ba800702ea42fc255400784ba000401b922b04ce212c0048e531dba39b476f837502ea1ca40f694dd06ee1d940da83f107bd000601c806f053e001c02e8045000e0174146829f007201bc12e82a3003a01e4038805102060004368832d004e110486580ff00c226ec03b84950a5254f41599460803b0a7c003805d003a03ec01d8eb309be00bc1209891120a2ea2017c0070b42025407d829f00ba3acc00e82a3051a018c05482db21cd0076003805d053e010a003c007005e0a7c0414007853e00e40378045004200e400e807902060cb4bf08006803b00e401a80a701a2142c12e8eb306fa0904482818f02b6007402182a30132034a068c0a70042010c151806f051a0344054c039064e562c4dd836a806b008412e803900de0a7401a810300020ccc7a18481000d029e0108043054601bc14680a7080202a4068c00101a2001a054d46300720c9c5ae836b2a425ca4c74839b30dd029ec0680a7000d010e01c825d008601e4028810300520cb4a798026808702a402182a3018e24a2021c2a30085011602293df0539020e041805681af123402c40a7804201bc05384f5004200e412e83271e76506c1b540a781a20002021d4630072097402b87f118fa1d1402180a6800f01bc0008007100d01e6190807881a709745128f0281a3112caf540cd841a085c722926681930b7406440cb898a2dc40f88b8e819303242928b2e819303240318015166903260318b330192032c10485131661032e5998b2f0a460032064cb3307d62f341f58b3481830e748bf40bf81d2415203ac37f00f9016ea4286f4802701d421496e90842108c02885c900260dfc183805a80eb01d4bf740b7870a151205ac4671f0d02ce14e83a8815f027494840ad81e6002204bc1d9012d01260248062815739c42278fd68153005402b40a7ae1e1a0c87340a5833e1144013409f800655b204dc00307bd013602683de80f30c9c19d4035806a405403c9102811b000c00a86fe810317142e786170c36187c12d83ec80ff48140a5407185f600e2035c041285d01a60ee983c80bf02c401c89310dfa5174ade91732e92017c08c86ff22f9017e37e945880b7255401c4043aa7a5292020c041079a34b2020cd2d034a01041bc82dd080a5e8c5f78b472b2647ea020cd2d034a5de43dc83af14f234b40d297790f720ebc04a821d05ba513c2ea93b50f76493c7ab823b0082079402192cf1966508a020cd2d05ba0694bbc87b9075e513c7ab80411c6a014619280388083000c3f683cf0eae107c0f4879a801b292c05c80cd0082003452a8a49002a2962006c00d0956016c001805080b7033452a404180820136001805680830134020800d095601462298f7314b50136066865714aa000c52d40418fba12ac00680cd00a2010451c930b0099010600187dd0956003402d8a3f2616010202dca4f000650ac39184ab001a0e7c69686e30dfe3de2028c00d095603345188a8d00062a4cbfb836f127a4d7c527404d85ba2982006c0cd095629540018a5b001a296400a8a490456293c0268574801b1c8c0668a550006296c32b80510072016c16e924f01ee29041bc8a530cee174c522874b122e003202dc00314b629241e184ab0456292404d810480a300e40668a550006296c32b86e500a22924aa7810680a30ecc0668a550006296c32b87d705ba0f345208a470aba174a026c3c30071010616e8a6280732d0c01c8b3d00ae00549a6403980420fc401c805700065fec1ef809f065634b47a640399686015c036816501a1005e1bf8243237e53442d391dd002e14d403f85ef2821))) (q (ReplayFast.packedGroup 6 0x44024806d000656241ef8027052a003a008c0052b0a55cc12c94ec800b0a840024009833e1134004400f88960022000c001201900360008f208017000480b40098002024a003c00100a600aa002c29f0526001c1c38009000e0ff401c80b72ada0014000800f0619002600383fd007202dc149800d00120004b74830c800f0a4c003800b00720044000814d061a004cb7480088023001c00580392ada000418680030dfe003e43c8008800f0004003800f0526002c186814d002255ca009cfe3286a1094025853330e217142a4843a802308f49d384c108420754067400fab0a002e1c5800700da08dc05d8ee8800f0a4c000804d000e008c1844007800e027c01c8007009a0a4c145800b001b0004184830d255a0c8c80384511cfd002e0008309061a0024300805b042a15b2004c0010612030c22880b4800f001c0048001048d00261c58012800f0e2c04d97ee800b00547bb40018072001412e800b000e007401c800b000e00bc00482dd000209741ff800d003e00a400c80e6801b00e40058007005e3624956801a800f002416e800b00720014000825d0c4a0a9c007924f00e20084003800d270a2944a078144801f097400580010c4a0a9c00482dd00720ffc0078011003e00660468081001a16fc016400da40a0032007c039000a000412e8011255a006412b4009801600e4002825d0012003c00ed17d00520072007c03900160024007800500020974031801f0052039c83c808f004a562c056402f800a0974188802901a500260058039005e1144000819f06420022010c25d0002189401082a6805f097400580010c4a0a9c007800500c6023c83c80252b166272012c0c724e25332010c0050002097425980be803f0014000825d036100462288011000a000400483271ccd00760138321062a425200dc005126e1362007c00b001e00e4002825d00e24ab48be400f84ba002c0008d89000a003c0258063011241e40a49047012e268a00cc005126e1124259807b21d50046187831b0205003e12e8005001600e418880011b120a9c03180a120f2006c36586cd04065332005c00f054200e40028001001600440cf83151d4a112c7574011807200142288027062a1134856400b801e002c15080110032079c3ca8046803312ec02b4011803200e400e844b0021007600280010ac5006601c8005089a11445724011800a000481b400fadd2002e15080390002007400583fd0149002e00580b100720014012974a801700e41a782a1001600045e780c11086212c42388a9102a24240008bcf073a001412e8c0b1d3a0decbc3805910460c7424690b708a23aa2005c2a1001600940588010801700e400e834f05420014000825d001e00640e5845100150076002832f0079006600282a10516003c00c801f00964aa400e81d900c60084c0f94cd05a2384a010c3d7001e0764954804b000a12941c690290f761ef474d85c0803f012c954828b05420d3c018906302cd0076150834f028e0f7c08a803120c62af200cc06300960014000818501760f7c1ea9923019a5a8a007c039000a000412e8b58800b003c002801904ba017c00e801f2772014200fc019001e010416e8403080a0de407a401d8032003c02091eb00be0b740028d89000209741ff83fd080262440458e6f032234048a34019803a006400782dd007200146c4800104ba0ffc1fe8401011639bc059920504fa0d440258119059e051c080853f262e0364048400f801e00763688005003742f400d932a801f003c00cc0051b1210d4008c0390002119c052400f801e00d40078011010e0162008c3971ce9003e01c8005086a02ca003c54500c500160028007007200a400082a1007600ba002c03303ea00e4007801105ba001c00c801d10ae00141c586ff000605b42298135067619a4c88852116f5007601c800122360e9c1978dc6803300cc0078001000a0e2c00c86d12fce090cbf74019800a00cc01c825d001e0d3cafe800700020084058936300fa2f3c1c785d50db245fc9bd85cb07460062002c033001e004416e8007071a007c01b8857000a1fc41a78001003a2a3a01bc007001e004416e8033071a07d401c80210da21cdc39894e30a0a031401c800104ba157cc044033801e004416e838106fe00e400380012ada000c558832f2b123ddc74e401d95623a743b4837a801f0044003800104ba0a9c13b800f10ae0072008c011054200e4003800115620cbc74e86d10086000400882a10072001c558832f1d3a09741968619069e0dec01995fd006e45fc42188471152242402281f52a7a139403281f9307a52f42da978702820e4c0558fc2808b00441508001000e2ac401c832f1d3a0e048bc809f0dfd00ce008834f04ba0a84afe8039000e0004558837b065e0cb474e86d10066010e42b80750702050c0a540338002186412e803722fe212c45280331f92114473640338002548c06b80aa8043000412e846706e608ba008c021000e018c7ab80110176493cab640218042001c0198857007200bc000803b80760c8419798ae807711340cf40338042000403f8062805f4a64c8f91108043001c008c25d00a200a4007c001007201e40048103065a00cc864400d9a0255b2003c0070232003479980b100420004150828b0076215c03e936303ea57342e88397005e61b416a800f0022) (q (ReplayFast.packedGroup 2 0x156405c87750013195c20a40078002015c9279891007e00540018039002201b437f8551001a002cabb839f002e0d92000c0390022012403680032b120f7c000829705460022000c0390022012403680032b120f7c007800108522ac2000c0390022012403680032b120f7c002800f0322001c000400f8072) (ReplayFast.packedGroup 1 0x50002015c00180b90072493c1d9932f000e130c3eb800b1276245c064867700121a72005c0010006130c00a84a30dca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36543 : (runProg 6 (evenMask 217) (s36543,get4 s36543 0) p36543).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h84 h86 h88 h90 h102 h104 h106
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36543 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3320,Z7217,(R u1 Z4 1)⟩,⟨(R u15 Z732 15),(R Z4831 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u88 Z1647 88),(R (R Z5568 u90 90) u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2575 113),Z6539,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3585,Z7453,(R u84 Z184 84)⟩,⟨(R u84 Z953 84),Z4991,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z1943,(R Z5818 u106 106),Z1943,Z1943⟩,⟨(R u127 Z2840 127),Z6752,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u88 Z393 88),Z3773,Z7686,(R u88 Z393 88)⟩,⟨Z1274,(R Z5163 u102 102),Z1274,Z1274⟩,⟨(R Z2236 u108 108),Z6062,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3015 u90 90) u106 106),Z6891,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z599,(R (R (R Z4286 u22 22) u86 86) u106 106),Z599,Z599⟩,⟨(R u84 Z1429 84),(R (R (R (R Z5383 u22 22) u86 86) u102 102) u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2368,Z6254,Z2368,Z2368⟩,⟨Z3212,Z7043,Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3399,Z7247,(R u65 Z31 65)⟩,⟨(R u79 Z757 79),(R Z4884 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R Z5633 u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R u113 Z2636 113),Z6595,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3635,Z7585,(R u65 Z239 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z5036 u106 106),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u104 Z2076 104),(R Z5850 u106 106),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6806,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z449 65),Z3847,Z7730,(R u65 Z449 65)⟩,⟨Z1299,Z5189,Z1299,Z1299⟩,⟨(R u44 Z2254 44),Z6102,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3068,Z6916,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z645 79),(R Z4526 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1483,(R (R (R Z5401 u22 22) u86 86) u106 106),Z1483,Z1483⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6318,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3228,Z7106,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3465,Z7287,(R u65 Z65 65)⟩,⟨(R u79 Z790 79),(R (R Z4937 u22 22) u86 86),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u36 Z1821 36),(R Z5724 u102 102),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2727 113),Z6702,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3677,Z7627,(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1074 u86 86),(R (R Z5076 u22 22) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2125,Z5979,Z2125,Z2125⟩,⟨(R u49 Z2920 49),Z6826,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z485,Z3880,Z7758,Z485⟩,⟨Z1355,(R (R (R Z5332 u22 22) u86 86) u90 90),Z1355,Z1355⟩,⟨Z2327,Z6147,Z2327,Z2327⟩,⟨(R Z3120 u108 108),Z6980,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z692,Z4698,Z692,Z692⟩,⟨Z1512,(R Z5418 u90 90),Z1512,Z1512⟩,⟨(R u49 Z2518 49),Z6435,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3253 127),Z7128,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3525,Z7361,(R u65 Z118 65)⟩,⟨(R (R Z886 u20 20) u22 22),Z4962,(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z1897,(R (R Z5798 u102 102) u106 106),Z1897,Z1897⟩,⟨(R Z2779 u22 22),Z6731,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨Z349,Z3739,Z7649,Z349⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5108 u90 90) u106 106),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u44 Z2147 44),Z6022,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2972,Z6848,Z2972,Z2972⟩⟩,⟨⟨(R u79 Z545 79),Z4114,Z7816,(R u79 Z545 79)⟩,⟨Z1395,(R (R (R Z5354 u22 22) u86 86) u102 102),Z1395,Z1395⟩,⟨Z2352,Z6199,Z2352,Z2352⟩,⟨(R u127 Z3166 127),Z7007,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z713,(R (R Z4786 u22 22) u86 86),Z713,Z713⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5531 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2543 49),Z6494,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3272 63),Z7161,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3327,Z7225,(R u1 Z12 1)⟩,⟨(R u15 Z739 15),(R Z4852 u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5577 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2594,Z6555,Z2594,Z2594⟩⟩,⟨⟨(R u1 Z200 1),Z3595,Z7467,(R u1 Z200 1)⟩,⟨(R u84 Z1000 84),Z5006,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z2001 u40 40),Z5827,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2849 127),Z6756,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3813,Z7691,(R u104 (R u88 Z399 88) 104)⟩,⟨(R Z1286 u90 90),Z5167,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2241,Z6070,Z2241,Z2241⟩,⟨(R u63 Z3024 63),Z6899,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z608,(R (R Z4294 u22 22) u86 86),Z608,Z608⟩,⟨Z1439,(R (R (R Z5387 u22 22) u86 86) u102 102),Z1439,Z1439⟩,⟨Z2372,Z6270,Z2372,Z2372⟩,⟨Z3216,Z7051,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3420,Z7253,(R u1 Z37 1)⟩,⟨(R u15 Z762 15),Z4889,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5673 u102 102) u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2669 u20 20),Z6615,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨Z262,Z3642,Z7591,Z262⟩,⟨Z1023,(R Z5040 u106 106),Z1023,Z1023⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5858,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u104 Z2891 104),Z6810,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z459,Z3858,Z7737,Z459⟩,⟨Z1303,(R (R Z5316 u22 22) u86 86),Z1303,Z1303⟩,⟨(R u44 Z2258 44),Z6110,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u44 Z3087 44),Z6938,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4593 u102 102) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1494,(R (R Z5406 u22 22) u86 86),Z1494,Z1494⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6342,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3234 63),Z7110,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3493,Z7292,(R u65 Z69 65)⟩,⟨(R u79 Z794 79),(R (R Z4941 u22 22) u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u36 Z1828 36),(R Z5734 u106 106),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2738 113),Z6711,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3688,Z7633,(R u15 Z308 15)⟩,⟨Z1142,(R (R (R Z5081 u22 22) u86 86) u106 106),Z1142,Z1142⟩,⟨(R Z2134 u106 106),Z5990,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u49 Z2932 49),Z6830,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z507 u106 106),Z3885,Z7766,(R Z507 u106 106)⟩,⟨Z1369,(R (R (R Z5336 u22 22) u86 86) u90 90),Z1369,Z1369⟩,⟨Z2331,Z6159,Z2331,Z2331⟩,⟨Z3124,Z6988,Z3124,Z3124⟩⟩,⟨⟨Z697,Z4738,Z697,Z697⟩,⟨(R Z1524 u22 22),(R Z5477 u102 102),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u113 Z2527 113),Z6446,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3259 127),Z7134,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3553,Z7412,(R u65 Z129 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R Z4970 u90 90) u102 102),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R Z1918 u102 102),(R Z5802 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2801 u86 86),Z6736,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z375 u40 40),Z3747,Z7658,(R Z375 u40 40)⟩,⟨(R u88 Z1228 88),(R Z5120 u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u44 Z2151 44),Z6030,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2983,Z6855,Z2983,Z2983⟩⟩,⟨⟨(R u79 Z556 79),Z4178,Z7842,(R u79 Z556 79)⟩,⟨Z1401,(R (R Z5360 u22 22) u86 86),Z1401,Z1401⟩,⟨Z2356,Z6218,Z2356,Z2356⟩,⟨Z3195,Z7014,Z3195,Z3195⟩⟩,⟨⟨Z717,(R (R (R Z4792 u22 22) u86 86) u106 106),Z717,Z717⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5538 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2547 49),Z6503,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3292 127),Z7170,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3372,Z7229,(R u65 Z20 65)⟩,⟨(R u79 Z744 79),(R (R Z4869 u102 102) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5593,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2621 113),Z6563,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3614,Z7568,(R u65 Z221 65)⟩,⟨(R u84 Z1006 84),Z5010,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u104 Z2007 104),(R Z5841 u106 106),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2859,Z6767,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z415 1),Z3826,Z7696,(R u1 Z415 1)⟩,⟨Z1291,(R Z5174 u106 106),Z1291,Z1291⟩,⟨(R u44 Z2246 44),Z6086,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3049 127),Z6904,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4308 u22 22) u86 86),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1452,(R (R Z5392 u22 22) u86 86),Z1452,Z1452⟩,⟨Z2390,Z6290,Z2390,Z2390⟩,⟨Z3220,Z7067,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3454,Z7257,(R u1 Z41 1)⟩,⟨(R u15 Z766 15),Z4910,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1808,Z5683,Z1808,Z1808⟩,⟨(R u84 Z2688 84),Z6623,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R Z271 u22 22),Z3654,Z7596,(R Z271 u22 22)⟩,⟨(R Z1048 u22 22),Z5045,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2084,Z5955,Z2084,Z2084⟩,⟨(R u88 Z2898 88),Z6816,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z472,Z3866,Z7742,Z472⟩,⟨Z1307,(R (R Z5321 u22 22) u86 86),Z1307,Z1307⟩,⟨(R u44 (R u36 Z2262 36) 44),Z6122,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨Z3101,Z6968,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z660 79),(R Z4618 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1499,(R (R Z5410 u22 22) u86 86),Z1499,Z1499⟩,⟨(R Z2478 u40 40),Z6407,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3239 63),Z7116,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨Z88,Z3500,Z7322,Z88⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4946 u22 22) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u44 (R u36 Z1838 36) 44),Z5749,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u113 Z2745 113),Z6720,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3703,Z7639,(R u79 Z331 79)⟩,⟨(R u88 Z1158 88),(R (R Z5085 u22 22) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u44 Z2139 44),Z5998,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u113 Z2947 113),Z6838,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4014 u102 102),Z7791,(R (R Z511 u90 90) u106 106)⟩,⟨Z1381,(R (R Z5340 u22 22) u86 86),Z1381,Z1381⟩,⟨Z2343,Z6170,Z2343,Z2343⟩,⟨(R u127 Z3151 127),Z6993,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z705,Z4749,Z705,Z705⟩,⟨Z1536,(R Z5510 u90 90),Z1536,Z1536⟩,⟨(R u113 Z2531 113),Z6455,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3263 127),Z7144,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3563,Z7431,(R u36 Z150 36)⟩,⟨(R Z938 u20 20),(R Z4976 u90 90),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1929,(R Z5807 u102 102),Z1929,Z1929⟩,⟨(R (R Z2805 u86 86) u102 102),Z6740,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3759,Z7665,(R (R Z379 u24 24) u40 40)⟩,⟨Z1238,(R Z5141 u106 106),Z1238,Z1238⟩,⟨Z2155,Z6038,Z2155,Z2155⟩,⟨Z2989,Z6873,Z2989,Z2989⟩⟩,⟨⟨Z579,(R (R (R Z4259 u22 22) u86 86) u90 90),Z579,Z579⟩,⟨Z1410,(R (R (R Z5366 u22 22) u86 86) u106 106),Z1410,Z1410⟩,⟨Z2360,Z6226,Z2360,Z2360⟩,⟨Z3200,Z7031,Z3200,Z3200⟩⟩,⟨⟨Z721,(R (R Z4797 u22 22) u86 86),Z721,Z721⟩,⟨Z1606,(R (R (R Z5552 u90 90) u102 102) u106 106),Z1606,Z1606⟩,⟨(R u49 Z2551 49),Z6521,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3296 127),Z7177,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3392,Z7238,(R u65 Z25 65)⟩,⟨(R u79 Z749 79),(R Z4875 u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1712,Z5605,Z1712,Z1712⟩,⟨(R u113 Z2632 113),Z6579,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3618,Z7577,(R u65 Z232 65)⟩,⟨(R u84 Z1010 84),(R Z5025 u102 102),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2015,(R Z5846 u106 106),Z2015,Z2015⟩,⟨(R Z2881 u24 24),Z6784,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z440 65),Z3830,Z7720,(R u65 Z440 65)⟩,⟨Z1295,Z5178,Z1295,Z1295⟩,⟨(R u44 (R u36 Z2250 36) 44),Z6094,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R u127 Z3057 127),Z6908,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4434 u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1479,(R (R (R Z5397 u22 22) u86 86) u106 106),Z1479,Z1479⟩,⟨(R Z2398 u102 102),Z6306,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3224,Z7098,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3460,Z7268,(R u1 Z45 1)⟩,⟨(R u79 Z786 79),Z4917,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1814 u100 100),(R Z5719 u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2701 49),Z6667,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z284,Z3666,Z7611,Z284⟩,⟨Z1069,Z5054,Z1069,Z1069⟩,⟨Z2108,Z5963,Z2108,Z2108⟩,⟨(R u88 Z2903 88),Z6820,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z481,Z3875,Z7747,Z481⟩,⟨Z1341,(R (R (R Z5327 u22 22) u86 86) u90 90),Z1341,Z1341⟩,⟨Z2316,Z6135,Z2316,Z2316⟩,⟨Z3112,Z6973,Z3112,Z3112⟩⟩,⟨⟨Z688,(R Z4668 u106 106),Z688,Z688⟩,⟨Z1504,(R (R Z5414 u22 22) u86 86),Z1504,Z1504⟩,⟨(R u49 Z2510 49),Z6415,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3248 127),Z7120,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3517,Z7351,(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4950 u22 22) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1892,(R Z5791 u102 102),Z1892,Z1892⟩,⟨(R Z2775 u22 22),Z6727,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u79 Z341 79),Z3732,Z7643,(R u79 Z341 79)⟩,⟨Z1167,Z5098,Z1167,Z1167⟩,⟨Z2143,Z6014,Z2143,Z2143⟩,⟨(R u113 Z2956 113),Z6844,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4086 u102 102),Z7807,(R u15 Z531 15)⟩,⟨Z1390,(R (R Z5348 u22 22) u86 86),Z1390,Z1390⟩,⟨Z2348,Z6186,Z2348,Z2348⟩,⟨(R u127 Z3162 127),Z6999,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z709,(R Z4761 u106 106),Z709,Z709⟩,⟨(R Z1549 u90 90),(R Z5518 u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2538 113),Z6482,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3267 63),Z7150,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3574,Z7445,(R u84 Z173 84)⟩,⟨(R u84 Z949 84),Z4987,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1933,(R Z5812 u102 102),Z1933,Z1933⟩,⟨(R u63 Z2824 63),Z6746,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3764,Z7682,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1248,(R (R Z5158 u102 102) u106 106),Z1248,Z1248⟩,⟨Z2229,Z6050,Z2229,Z2229⟩,⟨Z3002,Z6883,Z3002,Z3002⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4267 u22 22) u86 86),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u84 Z1425 84),(R (R Z5370 u22 22) u86 86),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2364,Z6234,Z2364,Z2364⟩,⟨Z3208,Z7036,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4817 u90 90) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1630 u24 24),(R (R Z5556 u90 90) u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2571 113),Z6530,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3300 127),Z7193,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3324,Z7218,(R u1 Z5 1)⟩,⟨(R u15 Z734 15),Z4836,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u88 Z1649 88),(R (R Z5569 u90 90) u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2576 113),Z6546,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R Z189 u100 100),Z3589,Z7458,(R Z189 u100 100)⟩,⟨Z969,(R Z4995 u106 106),Z969,Z969⟩,⟨Z1944,(R Z5819 u106 106),Z1944,Z1944⟩,⟨(R u127 Z2841 127),Z6753,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u104 Z394 104),Z3774,Z7687,(R u104 Z394 104)⟩,⟨(R Z1282 u90 90),(R Z5164 u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2237 u108 108),Z6063,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3016 u90 90) u106 106),Z6893,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z602,(R (R (R Z4288 u22 22) u86 86) u106 106),Z602,Z602⟩,⟨Z1430,(R (R (R Z5384 u22 22) u86 86) u102 102),Z1430,Z1430⟩,⟨Z2369,Z6255,Z2369,Z2369⟩,⟨Z3213,Z7044,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3412,Z7248,(R u65 Z34 65)⟩,⟨(R u15 Z759 15),(R Z4885 u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R Z5634 u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨Z2645,Z6599,Z2645,Z2645⟩⟩,⟨⟨Z244,Z3637,Z7587,Z244⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z5037 u106 106),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R Z5851 u106 106),(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨Z2886,Z6807,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z450 65),Z3848,Z7731,(R u65 Z450 65)⟩,⟨Z1300,(R (R (R Z5313 u22 22) u86 86) u90 90),Z1300,Z1300⟩,⟨(R u44 Z2255 44),Z6103,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3071,Z6921,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z646 79),Z4530,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1490,(R (R (R Z5402 u22 22) u86 86) u106 106),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6319,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3229,Z7107,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3488,Z7288,(R u65 Z66 65)⟩,⟨(R u79 Z791 79),(R (R (R Z4938 u22 22) u86 86) u90 90),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u36 Z1822 36),(R Z5725 u106 106),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2731 113),Z6703,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3680,Z7629,(R (R Z298 u86 86) u102 102)⟩,⟨Z1075,(R (R Z5077 u22 22) u86 86),Z1075,Z1075⟩,⟨(R Z2130 u106 106),Z5982,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2921 49),Z6827,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z486,Z3881,Z7763,Z486⟩,⟨Z1356,(R (R (R (R Z5333 u22 22) u86 86) u90 90) u106 106),Z1356,Z1356⟩,⟨Z2328,Z6154,Z2328,Z2328⟩,⟨(R Z3121 u108 108),Z6981,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z694,Z4733,Z694,Z694⟩,⟨Z1513,(R Z5420 u90 90),Z1513,Z1513⟩,⟨(R u49 Z2524 49),Z6438,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3254 127),Z7129,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3536,Z7387,(R u65 Z126 65)⟩,⟨(R (R Z887 u20 20) u22 22),Z4965,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1911,(R (R Z5799 u102 102) u106 106),Z1911,Z1911⟩,⟨Z2781,Z6732,Z2781,Z2781⟩⟩,⟨⟨Z353,Z3742,Z7650,Z353⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5111 u90 90),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u44 Z2148 44),Z6023,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z2977,Z6850,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z550 79),Z4116,Z7817,(R u79 Z550 79)⟩,⟨Z1397,(R (R (R Z5356 u22 22) u86 86) u106 106),Z1397,Z1397⟩,⟨Z2353,Z6202,Z2353,Z2353⟩,⟨Z3175,Z7010,Z3175,Z3175⟩⟩,⟨⟨Z714,(R (R Z4788 u22 22) u86 86),Z714,Z714⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5533 u90 90) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2544 49),Z6495,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3273 63),Z7162,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3328,Z7226,(R u1 Z16 1)⟩,⟨(R u15 Z741 15),Z4855,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5581 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2597 49),Z6558,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3596,Z7475,(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z5007,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z2002 u40 40),(R Z5838 u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2850 127),Z6761,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z406,Z3814,Z7693,Z406⟩,⟨Z1287,Z5168,Z1287,Z1287⟩,⟨(R u44 Z2243 44),Z6071,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u63 Z3025 63),Z6900,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z612,(R (R Z4298 u22 22) u86 86),Z612,Z612⟩,⟨(R u84 Z1440 84),(R (R (R Z5388 u22 22) u86 86) u102 102),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2377,Z6278,Z2377,Z2377⟩,⟨Z3217,Z7052,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3434,Z7254,(R u1 Z38 1)⟩,⟨(R u15 Z763 15),Z4894,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1765,(R Z5674 u102 102),Z1765,Z1765⟩,⟨Z2678,Z6618,Z2678,Z2678⟩⟩,⟨⟨Z265,Z3644,Z7593,Z265⟩,⟨Z1037,Z5042,Z1037,Z1037⟩,⟨(R u104 (R Z2081 u100 100) 104),Z5863,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u88 Z2892 88),Z6812,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z460,Z3860,Z7738,Z460⟩,⟨Z1304,(R (R (R Z5318 u22 22) u86 86) u102 102),Z1304,Z1304⟩,⟨(R u44 (R u36 Z2259 36) 44),Z6111,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨(R u44 Z3091 44),Z6959,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4602 u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1495,(R (R Z5407 u22 22) u86 86),Z1495,Z1495⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6347,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3235 63),Z7112,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3495,Z7299,(R u65 Z70 65)⟩,⟨Z811,(R (R (R Z4943 u22 22) u86 86) u102 102),Z811,Z811⟩,⟨(R u44 (R u36 Z1832 36) 44),(R Z5736 u106 106),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u113 Z2739 113),Z6713,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3697,Z7634,(R u15 Z309 15)⟩,⟨(R Z1153 u24 24),(R (R Z5082 u22 22) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2135,Z5991,Z2135,Z2135⟩,⟨(R u113 Z2940 113),Z6831,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z3886,Z7767,(R (R Z508 u90 90) u106 106)⟩,⟨Z1370,(R (R (R Z5337 u22 22) u86 86) u90 90),Z1370,Z1370⟩,⟨Z2338,Z6162,Z2338,Z2338⟩,⟨(R u63 Z3127 63),Z6989,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z702,Z4740,Z702,Z702⟩,⟨(R Z1526 u22 22),(R Z5479 u102 102),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2528 113),Z6450,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3260 127),Z7135,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3557,Z7413,(R u65 Z130 65)⟩,⟨Z917,(R (R Z4972 u90 90) u106 106),Z917,Z917⟩,⟨(R Z1919 u102 102),(R Z5803 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6737,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3749,Z7659,(R (R Z376 u24 24) u40 40)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5131 u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u44 Z2152 44),Z6031,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2984,Z6860,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z557 79),Z4182,Z7849,(R u79 Z557 79)⟩,⟨Z1404,(R (R Z5362 u22 22) u86 86),Z1404,Z1404⟩,⟨Z2357,Z6219,Z2357,Z2357⟩,⟨Z3197,Z7015,Z3197,Z3197⟩⟩,⟨⟨Z718,(R (R Z4793 u22 22) u86 86),Z718,Z718⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5539 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2548 49),Z6510,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3293 127),Z7171,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3375,Z7235,(R u65 Z21 65)⟩,⟨(R u79 Z745 79),(R Z4870 u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5599 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2622 113),Z6566,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3615,Z7569,(R u65 Z225 65)⟩,⟨(R u88 (R u84 Z1007 84) 88),Z5011,(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R u104 Z2009 104),(R Z5843 u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2860,Z6768,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z426 1),Z3827,Z7702,(R u1 Z426 1)⟩,⟨Z1292,(R Z5175 u106 106),Z1292,Z1292⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6087,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R u127 Z3050 127),Z6905,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4310 u22 22) u86 86),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1465,(R (R Z5393 u22 22) u86 86),Z1465,Z1465⟩,⟨(R (R Z2395 u102 102) u106 106),Z6291,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3221,Z7095,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3455,Z7262,(R u1 Z42 1)⟩,⟨(R u15 Z767 15),(R Z4912 u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1809,(R Z5688 u106 106),Z1809,Z1809⟩,⟨(R u84 Z2691 84),Z6627,(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨(R Z272 u22 22),Z3661,Z7602,(R Z272 u22 22)⟩,⟨Z1063,Z5047,Z1063,Z1063⟩,⟨Z2099,Z5958,Z2099,Z2099⟩,⟨(R u104 Z2899 104),Z6817,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z475,Z3868,Z7744,Z475⟩,⟨Z1308,(R (R Z5323 u22 22) u86 86),Z1308,Z1308⟩,⟨(R u44 Z2265 44),Z6126,(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨Z3106,Z6970,Z3106,Z3106⟩⟩,⟨⟨Z669,(R Z4650 u106 106),Z669,Z669⟩,⟨Z1500,(R (R Z5411 u22 22) u86 86),Z1500,Z1500⟩,⟨(R u104 Z2494 104),Z6410,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3241 63),Z7117,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3503,Z7333,(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4947 u22 22) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u36 Z1841 36) u40 40),Z5750,(R (R u36 Z1841 36) u40 40),(R (R u36 Z1841 36) u40 40)⟩,⟨Z2750,Z6721,Z2750,Z2750⟩⟩,⟨⟨(R u79 Z334 79),Z3704,Z7640,(R u79 Z334 79)⟩,⟨(R u88 Z1159 88),(R (R Z5086 u22 22) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u44 Z2140 44),Z5999,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u113 Z2952 113),Z6839,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z512,(R (R Z4058 u22 22) u86 86),Z7794,Z512⟩,⟨Z1382,(R (R Z5341 u22 22) u86 86),Z1382,Z1382⟩,⟨Z2344,Z6174,Z2344,Z2344⟩,⟨(R u127 Z3152 127),Z6995,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z706,(R (R Z4752 u22 22) u86 86),Z706,Z706⟩,⟨Z1542,(R (R Z5514 u90 90) u106 106),Z1542,Z1542⟩,⟨(R u113 Z2533 113),Z6463,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3264,Z7146,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3564,Z7433,(R u36 Z159 36)⟩,⟨(R Z940 u20 20),(R Z4977 u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1930,(R Z5809 u102 102),Z1930,Z1930⟩,⟨Z2806,Z6742,Z2806,Z2806⟩⟩,⟨⟨(R u88 Z382 88),Z3761,Z7666,(R u88 Z382 88)⟩,⟨Z1241,Z5143,Z1241,Z1241⟩,⟨Z2156,Z6039,Z2156,Z2156⟩,⟨Z2990,Z6879,Z2990,Z2990⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4262 u22 22) u86 86),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1413,(R (R Z5367 u22 22) u86 86),Z1413,Z1413⟩,⟨Z2361,Z6227,Z2361,Z2361⟩,⟨Z3201,Z7032,Z3201,Z3201⟩⟩,⟨⟨Z722,(R (R Z4798 u22 22) u86 86),Z722,Z722⟩,⟨(R Z1627 u24 24),(R (R Z5553 u90 90) u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2568 113),Z6522,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3297 127),Z7179,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3393,Z7239,(R u65 Z26 65)⟩,⟨(R u79 Z750 79),(R Z4876 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u36 Z1723 36),Z5606,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u113 Z2633 113),Z6587,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3619,Z7578,(R u65 Z233 65)⟩,⟨(R u84 Z1011 84),(R Z5027 u102 102),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z2029,(R Z5847 u106 106),Z2029,Z2029⟩,⟨(R (R Z2882 u24 24) u40 40),Z6785,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z441 65),Z3831,Z7722,(R u65 Z441 65)⟩,⟨Z1296,Z5183,Z1296,Z1296⟩,⟨(R u44 (R u36 Z2251 36) 44),Z6095,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u127 Z3061 127),Z6909,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4462,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1480,(R (R (R Z5398 u22 22) u86 86) u106 106),Z1480,Z1480⟩,⟨(R (R Z2399 u102 102) u106 106),Z6310,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3225,Z7099,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3462,Z7269,(R u65 Z62 65)⟩,⟨(R u79 Z787 79),Z4918,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1815 u100 100),(R Z5720 u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2706 49),Z6670,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3668,Z7619,(R Z294 u86 86)⟩,⟨(R Z1070 u86 86),(R (R Z5073 u22 22) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2109,Z5966,Z2109,Z2109⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6821,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z482,Z3877,Z7755,Z482⟩,⟨Z1343,(R (R (R Z5328 u22 22) u86 86) u90 90),Z1343,Z1343⟩,⟨Z2318,Z6138,Z2318,Z2318⟩,⟨Z3115,Z6974,Z3115,Z3115⟩⟩,⟨⟨Z689,Z4678,Z689,Z689⟩,⟨Z1506,(R (R Z5415 u22 22) u86 86),Z1506,Z1506⟩,⟨(R u49 Z2511 49),Z6418,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3249 127),Z7125,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3521,Z7353,(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4951 u22 22) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1893,(R Z5792 u102 102),Z1893,Z1893⟩,⟨(R Z2776 u22 22),Z6728,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u79 Z343 79),Z3733,Z7644,(R u79 Z343 79)⟩,⟨Z1181,(R Z5102 u90 90),Z1181,Z1181⟩,⟨Z2144,Z6015,Z2144,Z2144⟩,⟨(R u113 Z2958 113),Z6845,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4088 u102 102),Z7812,(R u79 Z539 79)⟩,⟨Z1392,(R (R Z5349 u22 22) u86 86),Z1392,Z1392⟩,⟨Z2349,Z6190,Z2349,Z2349⟩,⟨(R u127 Z3163 127),Z7000,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z710,Z4764,Z710,Z710⟩,⟨(R Z1550 u86 86),(R Z5519 u90 90),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2540 113),Z6486,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3268 63),Z7151,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3575,Z7449,(R u84 Z175 84)⟩,⟨(R u84 Z950 84),Z4988,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1934,(R Z5813 u102 102),Z1934,Z1934⟩,⟨(R u63 Z2826 63),Z6747,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z390,Z3765,Z7683,Z390⟩,⟨Z1259,(R Z5159 u102 102),Z1259,Z1259⟩,⟨Z2230,Z6054,Z2230,Z2230⟩,⟨(R Z3012 u106 106),Z6884,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z586,(R (R Z4270 u22 22) u86 86),Z586,Z586⟩,⟨Z1426,(R (R Z5371 u22 22) u86 86),Z1426,Z1426⟩,⟨Z2365,Z6242,Z2365,Z2365⟩,⟨Z3209,Z7040,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4819 u90 90) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1631 u24 24),(R (R Z5558 u90 90) u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2572 113),Z6534,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3317,Z7194,Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3325,Z7219,(R u1 Z8 1)⟩,⟨(R u15 Z735 15),(R Z4842 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u88 Z1650 88),(R (R Z5571 u90 90) u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2577 113),Z6547,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z194,Z3591,Z7465,Z194⟩,⟨(R u88 (R u84 Z997 84) 88),(R Z5003 u102 102),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R Z1945 u40 40),(R Z5820 u106 106),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u127 Z2846 127),Z6754,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3794,Z7688,(R u104 (R u88 Z395 88) 104)⟩,⟨(R Z1283 u90 90),(R Z5165 u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2238 u108 108),Z6066,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3017 u90 90) u106 106),Z6895,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z603,(R (R Z4290 u22 22) u86 86),Z603,Z603⟩,⟨(R u84 Z1437 84),(R (R (R Z5385 u22 22) u86 86) u102 102),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2370,Z6258,Z2370,Z2370⟩,⟨Z3214,Z7047,Z3214,Z3214⟩⟩⟩,⟨⟨⟨Z35,Z3417,Z7249,Z35⟩,⟨(R u15 Z760 15),(R Z4886 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5641,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2647,Z6607,Z2647,Z2647⟩⟩,⟨⟨Z247,Z3639,Z7588,Z247⟩,⟨(R u84 Z1016 84),(R Z5038 u106 106),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),Z5853,(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u104 Z2888 104),Z6808,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u65 Z452 65),Z3849,Z7732,(R u65 Z452 65)⟩,⟨Z1301,(R (R Z5314 u22 22) u86 86),Z1301,Z1301⟩,⟨(R u44 (R u36 Z2256 36) 44),Z6106,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨(R u44 Z3085 44),Z6931,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z647 79),Z4534,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1491,(R (R Z5404 u22 22) u86 86),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6335,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3232 63),Z7108,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3489,Z7290,(R u65 Z67 65)⟩,⟨(R u79 Z792 79),(R (R Z4939 u22 22) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u44 (R u36 Z1826 36) 44),(R Z5732 u106 106),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u113 Z2732 113),Z6706,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3682,Z7631,(R (R Z299 u86 86) u102 102)⟩,⟨Z1129,(R (R (R Z5079 u22 22) u86 86) u102 102),Z1129,Z1129⟩,⟨(R Z2131 u106 106),Z5983,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2927 49),Z6828,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z496,Z3882,Z7764,Z496⟩,⟨Z1363,(R (R (R Z5334 u22 22) u86 86) u90 90),Z1363,Z1363⟩,⟨Z2329,Z6155,Z2329,Z2329⟩,⟨(R Z3122 u108 108),Z6982,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z695,(R (R Z4735 u22 22) u86 86),Z695,Z695⟩,⟨Z1516,(R (R Z5424 u90 90) u106 106),Z1516,Z1516⟩,⟨(R u113 Z2525 113),Z6439,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3256 127),Z7131,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3540,Z7397,(R u65 Z127 65)⟩,⟨(R Z888 u20 20),(R Z4966 u90 90),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1912,(R (R Z5800 u102 102) u106 106),Z1912,Z1912⟩,⟨Z2790,Z6733,Z2790,Z2790⟩⟩,⟨⟨Z354,Z3745,Z7651,Z354⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5112 u90 90),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u44 Z2149 44),Z6026,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2978,Z6853,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4126 u22 22) u86 86),Z7839,(R u79 Z551 79)⟩,⟨Z1398,(R (R Z5358 u22 22) u86 86),Z1398,Z1398⟩,⟨Z2354,Z6203,Z2354,Z2354⟩,⟨Z3177,Z7012,Z3177,Z3177⟩⟩,⟨⟨Z715,(R (R (R Z4790 u22 22) u86 86) u102 102),Z715,Z715⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5535 u90 90) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2545 49),Z6499,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3274 63),Z7168,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3352,Z7227,(R u1 Z18 1)⟩,⟨(R u79 Z742 79),Z4856,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5583 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2598 49),Z6559,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3602,Z7488,(R u1 Z211 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z5008,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u104 Z2004 104),(R Z5839 u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2852 127),Z6762,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3817,Z7694,(R u1 Z408 1)⟩,⟨Z1289,(R Z5172 u106 106),Z1289,Z1289⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6078,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u63 Z3037 63),Z6901,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4302 u22 22) u86 86),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1443 u90 90),(R (R (R Z5389 u22 22) u86 86) u102 102),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2378,Z6282,Z2378,Z2378⟩,⟨Z3218,Z7058,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3451,Z7255,(R u1 Z39 1)⟩,⟨(R u15 Z764 15),(R (R Z4905 u22 22) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u36 Z1774 36),(R Z5678 u102 102),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u84 Z2682 84),Z6619,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨Z269,Z3649,Z7594,Z269⟩,⟨Z1038,Z5043,Z1038,Z1038⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),Z5864,(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6814,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z466,Z3861,Z7739,Z466⟩,⟨Z1305,(R (R Z5319 u22 22) u86 86),Z1305,Z1305⟩,⟨(R u44 (R u36 Z2260 36) 44),Z6118,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨Z3093,Z6960,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z658 79),(R Z4605 u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1496,(R (R Z5408 u22 22) u86 86),Z1496,Z1496⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6402,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3237 63),Z7114,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3496,Z7320,(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4944 u22 22) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u44 (R u36 Z1833 36) 44),Z5739,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u113 Z2743 113),Z6714,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3699,Z7635,(R u15 Z320 15)⟩,⟨(R Z1154 u24 24),(R (R Z5083 u22 22) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u44 Z2137 44),Z5994,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u113 Z2943 113),Z6836,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R Z3911 u22 22) u86 86),Z7768,(R (R Z509 u90 90) u106 106)⟩,⟨Z1371,(R (R (R Z5338 u22 22) u86 86) u90 90),Z1371,Z1371⟩,⟨Z2339,Z6163,Z2339,Z2339⟩,⟨(R u63 Z3128 63),Z6990,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z703,(R Z4742 u102 102),Z703,Z703⟩,⟨Z1529,Z5504,Z1529,Z1529⟩,⟨(R u113 Z2529 113),Z6453,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3261 127),Z7136,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z139,Z3559,Z7424,Z139⟩,⟨Z934,(R Z4973 u90 90),Z934,Z934⟩,⟨(R Z1920 u102 102),(R Z5804 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6738,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3756,Z7663,(R (R Z377 u24 24) u40 40)⟩,⟨Z1235,Z5135,Z1235,Z1235⟩,⟨Z2153,Z6034,Z2153,Z2153⟩,⟨Z2986,Z6861,Z2986,Z2986⟩⟩,⟨⟨Z562,(R (R Z4254 u22 22) u86 86),Z7852,Z562⟩,⟨Z1406,(R (R (R Z5364 u22 22) u86 86) u102 102),Z1406,Z1406⟩,⟨Z2358,Z6222,Z2358,Z2358⟩,⟨Z3198,Z7024,Z3198,Z3198⟩⟩,⟨⟨Z719,(R (R Z4795 u22 22) u86 86),Z719,Z719⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5540 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2549 49),Z6518,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3294 127),Z7172,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3378,Z7236,(R u65 Z22 65)⟩,⟨(R u79 Z747 79),(R Z4872 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5601 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2623 113),Z6567,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3616,Z7575,(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1008 84) 88),(R (R Z5022 u102 102) u106 106),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R u104 Z2010 104),(R Z5844 u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2870,Z6781,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z434 65),Z3828,Z7709,(R u65 Z434 65)⟩,⟨Z1293,(R Z5176 u106 106),Z1293,Z1293⟩,⟨(R u44 Z2248 44),Z6090,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3051 127),Z6906,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4393 u90 90) u106 106),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1470,(R (R Z5395 u22 22) u86 86),Z1470,Z1470⟩,⟨(R (R Z2396 u102 102) u106 106),Z6298,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3222,Z7096,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3456,Z7263,(R u1 Z43 1)⟩,⟨(R u15 Z768 15),(R Z4914 u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1812 u100 100),(R Z5689 u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2694 u100 100),Z6662,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R Z273 u22 22),Z3663,Z7604,(R Z273 u22 22)⟩,⟨Z1064,Z5051,Z1064,Z1064⟩,⟨Z2104,Z5959,Z2104,Z2104⟩,⟨(R u88 Z2900 88),Z6818,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z478,Z3873,Z7745,Z478⟩,⟨Z1310,(R (R Z5325 u22 22) u86 86),Z1310,Z1310⟩,⟨Z2295,Z6130,Z2295,Z2295⟩,⟨Z3108,Z6971,Z3108,Z3108⟩⟩,⟨⟨Z671,(R Z4658 u106 106),Z671,Z671⟩,⟨Z1501,(R (R Z5412 u22 22) u86 86),Z1501,Z1501⟩,⟨(R u104 Z2495 104),Z6411,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3244 63),Z7118,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3505,Z7343,(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4948 u22 22) u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1871,(R (R Z5789 u102 102) u106 106),Z1871,Z1871⟩,⟨Z2753,Z6722,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z335 79),Z3706,Z7641,(R u79 Z335 79)⟩,⟨(R u88 Z1161 88),(R (R Z5087 u22 22) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2141,Z6006,Z2141,Z2141⟩,⟨(R u113 Z2953 113),Z6840,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4060 u22 22) u86 86),Z7795,(R u15 Z518 15)⟩,⟨Z1388,(R (R (R Z5343 u22 22) u86 86) u102 102),Z1388,Z1388⟩,⟨Z2345,Z6175,Z2345,Z2345⟩,⟨(R u127 Z3153 127),Z6997,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z707,(R Z4754 u90 90),Z707,Z707⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5515 u90 90),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2534 113),Z6470,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3265 63),Z7148,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3566,Z7441,(R Z162 u20 20)⟩,⟨(R Z941 u20 20),Z4980,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1931,(R Z5810 u102 102),Z1931,Z1931⟩,⟨(R u63 Z2814 63),Z6744,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u104 Z383 104),Z3762,Z7674,(R u104 Z383 104)⟩,⟨Z1242,Z5144,Z1242,Z1242⟩,⟨Z2189,Z6042,Z2189,Z2189⟩,⟨Z2991,Z6881,Z2991,Z2991⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4263 u22 22) u86 86),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R Z1418 u20 20),(R (R Z5368 u22 22) u86 86),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2362,Z6230,Z2362,Z2362⟩,⟨Z3202,Z7034,Z3202,Z3202⟩⟩,⟨⟨Z723,(R Z4813 u90 90),Z723,Z723⟩,⟨(R Z1628 u24 24),(R (R Z5554 u90 90) u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2569 113),Z6526,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3298 127),Z7186,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3395,Z7244,(R u65 Z28 65)⟩,⟨(R u79 Z751 79),Z4878,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1726 36),(R (R Z5618 u102 102) u106 106),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u113 Z2634 113),Z6590,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3620,Z7579,(R u65 Z237 65)⟩,⟨(R u84 Z1012 84),(R Z5029 u106 106),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u104 Z2064 104),(R Z5848 u106 106),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6790,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z446 65),Z3832,Z7727,(R u65 Z446 65)⟩,⟨Z1297,Z5186,Z1297,Z1297⟩,⟨(R u44 Z2252 44),Z6098,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3062 127),Z6914,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4518 u102 102),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1481,(R (R (R Z5399 u22 22) u86 86) u106 106),Z1481,Z1481⟩,⟨(R (R Z2400 u102 102) u106 106),Z6311,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3226,Z7101,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3463,Z7270,(R u65 Z63 65)⟩,⟨(R u79 Z788 79),Z4919,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1817,(R Z5721 u102 102),Z1817,Z1817⟩,⟨(R u49 Z2707 49),Z6691,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3670,Z7620,(R Z295 u102 102)⟩,⟨(R Z1071 u86 86),(R (R (R Z5074 u22 22) u86 86) u90 90),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2121,Z5970,Z2121,Z2121⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6823,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z483,Z3878,Z7756,Z483⟩,⟨Z1349,(R (R (R Z5329 u22 22) u86 86) u90 90),Z1349,Z1349⟩,⟨Z2319,Z6139,Z2319,Z2319⟩,⟨(R Z3118 u108 108),Z6978,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z690,Z4682,Z690,Z690⟩,⟨Z1507,(R (R Z5416 u22 22) u86 86),Z1507,Z1507⟩,⟨(R u49 Z2514 49),Z6419,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3250 127),Z7126,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3522,Z7356,(R u65 Z116 65)⟩,⟨Z864,Z4955,Z864,Z864⟩,⟨Z1894,(R (R Z5796 u102 102) u106 106),Z1894,Z1894⟩,⟨(R Z2777 u22 22),Z6729,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u79 Z344 79),Z3735,Z7646,(R u79 Z344 79)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5103 u90 90),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2145,Z6018,Z2145,Z2145⟩,⟨Z2965,Z6846,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z543 79),(R Z4096 u106 106),Z7813,(R u79 Z543 79)⟩,⟨Z1393,(R (R Z5350 u22 22) u86 86),Z1393,Z1393⟩,⟨Z2350,Z6194,Z2350,Z2350⟩,⟨(R u127 Z3164 127),Z7005,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z711,(R (R Z4784 u22 22) u86 86),Z711,Z711⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z5525 u90 90) u106 106),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨Z2541,Z6487,Z2541,Z2541⟩,⟨(R u63 Z3269 63),Z7159,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3579,Z7450,(R u84 Z179 84)⟩,⟨(R u84 Z951 84),Z4989,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1941,(R Z5816 u102 102),Z1941,Z1941⟩,⟨(R u127 Z2834 127),Z6749,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u88 Z391 88),Z3769,Z7684,(R u88 Z391 88)⟩,⟨Z1260,(R Z5160 u102 102),Z1260,Z1260⟩,⟨Z2231,Z6055,Z2231,Z2231⟩,⟨(R Z3013 u90 90),Z6889,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z593,(R (R (R Z4278 u22 22) u86 86) u102 102),Z593,Z593⟩,⟨Z1427,(R (R Z5372 u22 22) u86 86),Z1427,Z1427⟩,⟨Z2366,Z6246,Z2366,Z2366⟩,⟨Z3210,Z7041,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z730 15),Z4827,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u88 Z1643 88),(R (R Z5566 u90 90) u106 106),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2573 113),Z6535,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3318,Z7215,Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3326,Z7224,(R u1 Z9 1)⟩,⟨(R u15 Z737 15),(R Z4850 u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1655,(R Z5573 u90 90),Z1655,Z1655⟩,⟨Z2593,Z6554,Z2593,Z2593⟩⟩,⟨⟨(R u1 Z195 1),Z3593,Z7466,(R u1 Z195 1)⟩,⟨(R u84 Z999 84),(R Z5005 u106 106),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1977,(R Z5822 u106 106),Z1977,Z1977⟩,⟨(R u127 Z2847 127),Z6755,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3810,Z7689,(R u104 (R u88 Z398 88) 104)⟩,⟨(R Z1285 u90 90),Z5166,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2240 u108 108),Z6067,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3018,Z6898,Z3018,Z3018⟩⟩,⟨⟨Z605,(R (R Z4292 u22 22) u86 86),Z605,Z605⟩,⟨(R u84 Z1438 84),(R (R (R Z5386 u22 22) u86 86) u102 102),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2371,Z6262,Z2371,Z2371⟩,⟨Z3215,Z7050,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3418,Z7251,(R u1 Z36 1)⟩,⟨(R u15 Z761 15),(R Z4888 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5656 u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u36 Z2664 36),Z6614,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨Z256,Z3641,Z7589,Z256⟩,⟨(R u84 Z1020 84),(R Z5039 u106 106),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),Z5857,(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u88 Z2889 88),Z6809,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z455,Z3854,Z7733,Z455⟩,⟨Z1302,(R (R Z5315 u22 22) u86 86),Z1302,Z1302⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6107,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨Z3086,Z6936,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z648 79),Z4546,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1492,(R (R Z5405 u22 22) u86 86),Z1492,Z1492⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6338,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3233 63),Z7109,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3491,Z7291,(R u65 Z68 65)⟩,⟨(R u79 Z793 79),(R (R Z4940 u22 22) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z5733 u106 106),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u113 Z2733 113),Z6707,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z300,Z3686,Z7632,Z300⟩,⟨Z1141,(R (R Z5080 u22 22) u86 86),Z1141,Z1141⟩,⟨(R Z2133 u106 106),Z5986,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2930 49),Z6829,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z506 u90 90),Z3884,Z7765,(R Z506 u90 90)⟩,⟨Z1364,(R (R (R Z5335 u22 22) u86 86) u90 90),Z1364,Z1364⟩,⟨Z2330,Z6158,Z2330,Z2330⟩,⟨(R Z3123 u108 108),Z6984,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z696,(R Z4737 u90 90),Z696,Z696⟩,⟨Z1519,(R Z5427 u90 90),Z1519,Z1519⟩,⟨(R u113 Z2526 113),Z6442,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3257 127),Z7133,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3542,Z7411,(R u65 Z128 65)⟩,⟨(R Z889 u22 22),(R Z4968 u90 90),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1913,(R (R Z5801 u102 102) u106 106),Z1913,Z1913⟩,⟨(R Z2800 u102 102),Z6735,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z364,Z3746,Z7657,Z364⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5114 u90 90),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u44 Z2150 44),Z6027,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2981,Z6854,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z555 79),Z4146,Z7840,(R u79 Z555 79)⟩,⟨Z1400,(R (R Z5359 u22 22) u86 86),Z1400,Z1400⟩,⟨Z2355,Z6210,Z2355,Z2355⟩,⟨Z3194,Z7013,Z3194,Z3194⟩⟩,⟨⟨Z716,(R (R Z4791 u22 22) u86 86),Z716,Z716⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5536 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2546 49),Z6502,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3291 127),Z7169,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3357,Z7228,(R u65 Z19 65)⟩,⟨(R u79 Z743 79),Z4857,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5591 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2610 49),Z6562,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3613,Z7567,(R u1 Z213 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z5009,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u104 Z2006 104),(R Z5840 u106 106),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2855,Z6763,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z414 1),Z3823,Z7695,(R u1 Z414 1)⟩,⟨Z1290,(R Z5173 u106 106),Z1290,Z1290⟩,⟨(R u44 Z2245 44),Z6079,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3045 127),Z6902,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4306 u22 22) u86 86),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1447,(R (R (R Z5390 u22 22) u86 86) u106 106),Z1447,Z1447⟩,⟨Z2384,Z6286,Z2384,Z2384⟩,⟨Z3219,Z7062,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3452,Z7256,(R u1 Z40 1)⟩,⟨(R u15 Z765 15),(R Z4907 u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1791,Z5681,Z1791,Z1791⟩,⟨Z2684,Z6622,Z2684,Z2684⟩⟩,⟨⟨(R Z270 u22 22),Z3651,Z7595,(R Z270 u22 22)⟩,⟨(R Z1046 u22 22),Z5044,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2083,Z5954,Z2083,Z2083⟩,⟨(R u104 Z2897 104),Z6815,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z471,Z3864,Z7740,Z471⟩,⟨Z1306,(R (R (R Z5320 u22 22) u86 86) u106 106),Z1306,Z1306⟩,⟨(R u44 Z2261 44),Z6119,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3099,Z6961,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z659 79),(R Z4606 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1497,(R (R Z5409 u22 22) u86 86),Z1497,Z1497⟩,⟨Z2454,Z6406,Z2454,Z2454⟩,⟨(R u63 Z3238 63),Z7115,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨Z87,Z3498,Z7321,Z87⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4945 u22 22) u86 86) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1834 36),Z5741,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2744 113),Z6719,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3701,Z7637,(R u79 Z328 79)⟩,⟨(R u88 Z1156 88),(R (R Z5084 u22 22) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u44 Z2138 44),Z5995,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u113 Z2946 113),Z6837,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z3986 u22 22) u86 86),Z7784,(R (R Z510 u90 90) u106 106)⟩,⟨Z1376,(R (R (R Z5339 u22 22) u86 86) u90 90),Z1376,Z1376⟩,⟨Z2342,Z6166,Z2342,Z2342⟩,⟨(R u63 Z3140 63),Z6992,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z704,(R Z4744 u106 106),Z704,Z704⟩,⟨Z1530,(R Z5509 u90 90),Z1530,Z1530⟩,⟨(R u113 Z2530 113),Z6454,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3262 127),Z7142,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨Z141,Z3560,Z7426,Z141⟩,⟨Z935,(R Z4975 u90 90),Z935,Z935⟩,⟨(R Z1922 u102 102),(R Z5806 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6739,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3758,Z7664,(R (R Z378 u24 24) u40 40)⟩,⟨Z1236,(R Z5139 u102 102),Z1236,Z1236⟩,⟨Z2154,Z6035,Z2154,Z2154⟩,⟨Z2988,Z6871,Z2988,Z2988⟩⟩,⟨⟨Z565,(R (R (R Z4258 u22 22) u86 86) u90 90),Z565,Z565⟩,⟨Z1407,(R (R Z5365 u22 22) u86 86),Z1407,Z1407⟩,⟨Z2359,Z6223,Z2359,Z2359⟩,⟨Z3199,Z7026,Z3199,Z3199⟩⟩,⟨⟨Z720,(R (R Z4796 u22 22) u86 86),Z720,Z720⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5541 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2550 49),Z6519,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3295 127),Z7173,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3380,Z7237,(R u65 Z24 65)⟩,⟨(R u79 Z748 79),(R Z4874 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5604,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2624 113),Z6571,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3617,Z7576,(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1009 84) 88),(R Z5024 u102 102),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R u104 Z2013 104),(R Z5845 u106 106),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R Z2880 u40 40),Z6783,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z437 65),Z3829,Z7710,(R u65 Z437 65)⟩,⟨Z1294,(R Z5177 u106 106),Z1294,Z1294⟩,⟨(R u44 Z2249 44),Z6091,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3056 127),Z6907,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z618,Z4426,Z618,Z618⟩,⟨Z1478,(R (R Z5396 u22 22) u86 86),Z1478,Z1478⟩,⟨(R Z2397 u106 106),Z6302,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3223,Z7097,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3458,Z7264,(R u1 Z44 1)⟩,⟨(R u79 Z785 79),Z4915,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1813 u100 100),(R (R Z5718 u102 102) u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2700,Z6663,Z2700,Z2700⟩⟩,⟨⟨Z275,Z3665,Z7609,Z275⟩,⟨Z1065,Z5052,Z1065,Z1065⟩,⟨Z2107,Z5962,Z2107,Z2107⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6819,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z480,Z3874,Z7746,Z480⟩,⟨Z1311,(R (R Z5326 u22 22) u86 86),Z1311,Z1311⟩,⟨Z2300,Z6131,Z2300,Z2300⟩,⟨Z3110,Z6972,Z3110,Z3110⟩⟩,⟨⟨Z682,(R Z4662 u106 106),Z682,Z682⟩,⟨Z1503,(R (R Z5413 u22 22) u86 86),Z1503,Z1503⟩,⟨(R Z2503 u108 108),Z6412,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3247 63),Z7119,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3506,Z7344,(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4949 u22 22) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1873,(R Z5790 u102 102),Z1873,Z1873⟩,⟨Z2767,Z6723,Z2767,Z2767⟩⟩,⟨⟨(R u79 Z340 79),Z3729,Z7642,(R u79 Z340 79)⟩,⟨(R u88 Z1162 88),(R Z5088 u90 90),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2142,Z6007,Z2142,Z2142⟩,⟨(R u113 Z2955 113),Z6842,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z519 15),Z4078,Z7805,(R u15 Z519 15)⟩,⟨Z1389,(R (R (R Z5345 u22 22) u86 86) u106 106),Z1389,Z1389⟩,⟨Z2347,Z6182,Z2347,Z2347⟩,⟨(R u127 Z3154 127),Z6998,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z708,Z4757,Z708,Z708⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5517 u90 90),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2536 113),Z6478,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3266 63),Z7149,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z172,Z3572,Z7444,Z172⟩,⟨(R u84 Z948 84),(R Z4984 u106 106),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1932,(R Z5811 u102 102),Z1932,Z1932⟩,⟨(R u63 Z2815 63),Z6745,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u104 Z386 104),Z3763,Z7677,(R u104 Z386 104)⟩,⟨Z1247,Z5146,Z1247,Z1247⟩,⟨(R u44 Z2191 44),Z6043,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z2992,Z6882,Z2992,Z2992⟩⟩,⟨⟨Z582,(R (R Z4266 u22 22) u86 86),Z582,Z582⟩,⟨(R Z1420 u20 20),(R (R Z5369 u22 22) u86 86),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨Z2363,Z6231,Z2363,Z2363⟩,⟨Z3203,Z7035,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z726 15),(R Z4815 u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1629,(R (R Z5555 u90 90) u102 102),Z1629,Z1629⟩,⟨(R u113 Z2570 113),Z6527,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3299 127),Z7190,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3397,Z7245,(R u65 Z29 65)⟩,⟨(R u79 Z752 79),(R Z4883 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1737,(R Z5623 u102 102),Z1737,Z1737⟩,⟨(R u113 Z2635 113),Z6591,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3632,Z7584,(R u65 Z238 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z5032,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u104 Z2065 104),(R Z5849 u106 106),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6792,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z447 65),Z3842,Z7728,(R u65 Z447 65)⟩,⟨Z1298,Z5188,Z1298,Z1298⟩,⟨(R u44 (R u36 Z2253 36) 44),Z6099,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R u127 Z3063 127),Z6915,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4520 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1482,(R (R (R Z5400 u22 22) u86 86) u106 106),Z1482,Z1482⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6315,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3227,Z7104,Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3464,Z7282,(R u65 Z64 65)⟩,⟨(R u79 Z789 79),Z4920,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z5723 u102 102),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u49 Z2719 49),Z6695,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3672,Z7622,(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1072 u86 86),(R (R Z5075 u22 22) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2122,Z5978,Z2122,Z2122⟩,⟨Z2912,Z6825,Z2912,Z2912⟩⟩,⟨⟨Z484,Z3879,Z7757,Z484⟩,⟨Z1350,(R (R (R (R Z5331 u22 22) u86 86) u90 90) u102 102),Z1350,Z1350⟩,⟨Z2326,Z6146,Z2326,Z2326⟩,⟨Z3119,Z6979,Z3119,Z3119⟩⟩,⟨⟨Z691,Z4693,Z691,Z691⟩,⟨Z1510,(R (R Z5417 u22 22) u86 86),Z1510,Z1510⟩,⟨(R u49 Z2515 49),Z6434,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3252 127),Z7127,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3524,Z7359,(R u65 Z117 65)⟩,⟨(R (R Z885 u20 20) u22 22),(R Z4959 u106 106),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1896,(R (R Z5797 u102 102) u106 106),Z1896,Z1896⟩,⟨(R Z2778 u22 22),Z6730,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u79 Z346 79),Z3738,Z7648,(R u79 Z346 79)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5104 u90 90),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2146,Z6019,Z2146,Z2146⟩,⟨Z2971,Z6847,Z2971,Z2971⟩⟩,⟨⟨(R u79 Z544 79),Z4110,Z7815,(R u79 Z544 79)⟩,⟨Z1394,(R (R Z5352 u22 22) u86 86),Z1394,Z1394⟩,⟨Z2351,Z6195,Z2351,Z2351⟩,⟨(R u127 Z3165 127),Z7006,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z712,(R (R (R Z4785 u22 22) u86 86) u90 90),Z712,Z712⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5529 u90 90),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2542 49),Z6490,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3271 63),Z7160,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3582,Z7451,(R u84 Z181 84)⟩,⟨(R u84 Z952 84),Z4990,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1942,(R Z5817 u106 106),Z1942,Z1942⟩,⟨(R u127 Z2837 127),Z6751,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u104 Z392 104),Z3771,Z7685,(R u104 Z392 104)⟩,⟨Z1273,(R Z5161 u102 102),Z1273,Z1273⟩,⟨Z2235,Z6058,Z2235,Z2235⟩,⟨(R (R Z3014 u90 90) u106 106),Z6890,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z594,(R (R Z4282 u22 22) u86 86),Z594,Z594⟩,⟨(R u84 Z1428 84),(R (R (R Z5382 u22 22) u86 86) u102 102),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2367,Z6250,Z2367,Z2367⟩,⟨Z3211,Z7042,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z731 15),(R Z4829 u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u88 Z1646 88),(R (R Z5567 u90 90) u106 106),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2574 113),Z6538,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3319,Z7216,Z3319,Z3319⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36543 ok36543)
