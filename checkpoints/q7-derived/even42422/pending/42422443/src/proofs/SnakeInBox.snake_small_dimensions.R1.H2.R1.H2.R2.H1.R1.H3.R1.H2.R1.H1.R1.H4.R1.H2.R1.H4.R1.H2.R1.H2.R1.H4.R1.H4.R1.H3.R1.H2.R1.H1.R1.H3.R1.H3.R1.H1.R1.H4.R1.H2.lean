import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s15427 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 105014366863396) (lf 155653) (lf 155653)) (lf 61026049777679) (lf 110620845065368920025317422) (lf 1597464)) (node (node (lf 42333143932939) (lf 909801896486141960) (lf 42333143932939) (lf 42333143932939)) (lf 516143) (lf 68727329366077) (lf 85766202163224)) (node (node (lf 1237139) (lf 11006525476) (lf 1237139) (lf 1237139)) (lf 62127843418129) (lf 3359007) (lf 981870488727535644)) (node (node (lf 10805805200) (lf 129756331606096) (lf 10805805200) (lf 10805805200)) (lf 129757943210148) (lf 3318163) (lf 12483035194))) (node (node (node (lf 1409359877) (lf 1062954527366152242) (lf 1409359877) (lf 1409359877)) (lf 16308920467) (lf 132507192107241) (lf 10939727916)) (node (node (lf 1171471) (lf 93467883945996) (lf 1171471) (lf 1171471)) (lf 1459221259480481796) (lf 2105583) (lf 113254932676632)) (node (node (lf 12550643867) (lf 103365233573926) (lf 12550643867) (lf 12550643867)) (lf 67626072629275) (lf 3375405) (lf 1080966172666970156)) (node (node (lf 30239724199943) (lf 8707908141265799938108) (lf 30239724199943) (lf 30239724199943)) (lf 9076870068535266164902) (lf 3178861) (lf 6443073600))) (node (node (node (lf 9597689991) (lf 630578720125583368) (lf 9597689991) (lf 9597689991)) (lf 94905178124558541550600218) (lf 7986896979) (lf 102265520914490)) (node (node (lf 1187857) (lf 909804098328018956) (lf 1187857) (lf 1187857)) (lf 44535388921925) (lf 8657838145) (lf 927827290380140572)) (node (node (lf 12684894365) (lf 11409457194) (lf 12684894365) (lf 12684894365)) (lf 12987084341976450596896) (lf 3391803) (lf 6443073580)) (node (lf 127554490237064) (lf 15906726059) (lf 3252619) (lf 14630518874))) (node (node (node (lf 1006739467) (lf 103363220307976) (lf 1006739467) (lf 1006739467)) (lf 68723570860077) (lf 1693423836756623464) (lf 1080977171206242382)) (node (node (lf 1204243) (lf 950292) (lf 1204243) (lf 1204243)) (lf 131405666967751) (lf 3375377) (lf 927827290380304412)) (node (node (lf 1564827) (lf 129754989428796) (lf 1564827) (lf 1564827)) (lf 1925283) (lf 3293509) (lf 131948912050230)) (node (lf 24741897609229) (lf 110016824868412175078228012) (lf 107212852977692) (lf 12818743391)))) (node (node (node (node (lf 1106053) (lf 860285396771553322) (lf 1106053) (lf 1106053)) (lf 11142328850567594819598) (lf 16175194287) (lf 837759151358033948)) (node (node (lf 24740957888517) (lf 8707773004689676255240) (lf 24740957888517) (lf 24740957888517)) (lf 11806492703664705601568) (lf 16980598973) (lf 360472)) (node (node (lf 1261025489527685140) (lf 909817289648930852) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 16107839694) (lf 3522847) (lf 95661806960684)) (node (node (lf 352291) (lf 15838642284) (lf 352291) (lf 352291)) (lf 7047274535) (lf 3473761) (lf 981886979791339578))) (node (node (node (lf 2483134469) (lf 1062952873400983612) (lf 2483134469) (lf 2483134469)) (lf 1466533) (lf 132507057856721) (lf 10939269174)) (node (node (lf 3154239495) (lf 9395798028) (lf 3154239495) (lf 3154239495)) (lf 15503843527) (lf 2023663) (lf 8053587992)) (node (node (lf 14698373275) (lf 127554489745446) (lf 14698373275) (lf 14698373275)) (lf 14698504347) (lf 3506477) (lf 113254932676652)) (node (node (lf 11745419399) (lf 111058459639876) (lf 11745419399) (lf 11745419399)) (lf 1621361843598311524) (lf 3342701) (lf 119854821228608))) (node (node (node (lf 13355835527) (lf 9126969352) (lf 13355835527) (lf 13355835527)) (lf 102816351084699) (lf 137455464243378) (lf 1597504)) (node (node (lf 79724190736521) (lf 11408850964) (lf 79724190736521) (lf 79724190736521)) (lf 42336231399437) (lf 3187075) (lf 95667980976156)) (node (node (lf 270351) (lf 1062942977796112426) (lf 270351) (lf 270351)) (lf 106994141370981130044981282) (lf 3350935) (lf 131948912312364)) (node (lf 58827026571307) (lf 16846250155) (lf 3539321) (lf 138554572243056))) (node (node (node (lf 2885902347) (lf 9127755784) (lf 2885902347) (lf 2885902347)) (lf 68723839311901) (lf 16980599027) (lf 138549404860512)) (node (node (lf 5570207763) (lf 1044932977064558612) (lf 5570207763) (lf 5570207763)) (lf 1071971074416656526) (lf 3178773) (lf 1134992876326354972)) (node (node (lf 855771900466610318) (lf 13959299140) (lf 855771900466610318) (lf 855771900466610318)) (lf 7315726437) (lf 3293511) (lf 983094)) (node (lf 59926403964941) (lf 1135039063399416036) (lf 734172510832263184) (lf 860290892048072712)))) (node (node (node (node (lf 1597573) (lf 1564740) (lf 1597573) (lf 1597573)) (lf 1071961176664260750) (lf 16040911023) (lf 1134996726765027356)) (node (node (lf 86321394720907) (lf 1062924286635638792) (lf 86321394720907) (lf 86321394720907)) (lf 565315) (lf 16980484285) (lf 95662612267032)) (node (node (lf 1946378251) (lf 8707755005684329529380) (lf 1946378251) (lf 1946378251)) (lf 1522279352254488642) (lf 3260709) (lf 5100716076)) (node (node (lf 1400995) (lf 97862038356018) (lf 1400995) (lf 1400995)) (lf 16040927463) (lf 3162467) (lf 622656))) (node (node (node (lf 4630814725) (lf 129755190820972) (lf 4630814725) (lf 4630814725)) (lf 30239992635415) (lf 1153054011731837160) (lf 1597494)) (node (node (lf 9731956871) (lf 129751768203276) (lf 9731956871) (lf 9731956871)) (lf 58829979623499) (lf 8658067577) (lf 16107044888)) (node (node (lf 33537319477269) (lf 7674737338654227218470) (lf 33537319477269) (lf 33537319477269)) (lf 2072733) (lf 3227955) (lf 8053588012)) (node (node (lf 11208532105) (lf 127551134302276) (lf 11208532105) (lf 11208532105)) (lf 1925227) (lf 3482023) (lf 13825065036))) (node (node (node (lf 7305658333200028598407) (lf 93467615510536) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 9224227824150620029082) (lf 1675405039932162148) (lf 13826023502)) (node (node (lf 114908697043081) (lf 1044928579017981972) (lf 114908697043081) (lf 114908697043081)) (lf 59928820162573) (lf 3293443) (lf 837755297698627612)) (node (node (lf 516119) (lf 11946049586) (lf 516119) (lf 516119)) (lf 1876163) (lf 3473729) (lf 11677384750)) (node (lf 129205167055019) (lf 68726792478797) (lf 3391869) (lf 131948912312396))) (node (node (node (lf 11476770955) (lf 801715505965973512) (lf 11476770955) (lf 11476770955)) (lf 16980091067) (lf 16846315707) (lf 9664200720)) (node (node (lf 97866870866067) (lf 93469494558756) (lf 97866870866067) (lf 97866870866067)) (lf 53331750412365) (lf 3326229) (lf 10469965852)) (node (node (lf 4362346525) (lf 950340) (lf 4362346525) (lf 4362346525)) (lf 7852630117) (lf 3359055) (lf 12482773050)) (node (lf 59927477723149) (lf 138554573168868) (lf 13087408144) (lf 765688908842614796)))) (node (node (node (node (lf 1335435) (lf 15839256684) (lf 1335435) (lf 1335435)) (lf 11289920813158002606098) (lf 62129856946281) (lf 10939269164)) (node (node (lf 79174300680324) (lf 738667309266403340) (lf 79174300680324) (lf 79174300680324)) (lf 1630403) (lf 1007727) (lf 102258876825624)) (node (node (lf 3959644171) (lf 1062939679798427684) (lf 3959644171) (lf 3959644171)) (lf 1630359) (lf 3309863) (lf 12482723884)) (node (node (lf 10773348923200854310916) (lf 1044932977064820786) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 16040911015) (lf 3178857) (lf 983104))) (node (node (node (lf 1006706695) (lf 6567671468958578475016) (lf 1006706695) (lf 1006706695)) (lf 1531963) (lf 1153054011597586640) (lf 138549404860470)) (node (node (lf 13892706443) (lf 76971317428236) (lf 13892706443) (lf 13892706443)) (lf 1053962173398212802) (lf 8658034785) (lf 85765531205660)) (node (node (lf 103914386186381) (lf 111062083518506) (lf 103914386186381) (lf 103914386186381)) (lf 778319) (lf 3359031) (lf 16107044908)) (node (lf 1351817) (lf 7181262891) (lf 3228021) (lf 16912449612))) (node (node (node (lf 9731907719) (lf 7453250292487068925960) (lf 9731907719) (lf 9731907719)) (lf 35738222026797) (lf 7986798647) (lf 1597560)) (node (node (lf 936828446616682632) (lf 13556596756) (lf 936828446616682632) (lf 936828446616682632)) (lf 100949364644900102929465358) (lf 3293449) (lf 837755300651417628)) (node (node (lf 1319055) (lf 108864268189756) (lf 1319055) (lf 1319055)) (lf 1892547) (lf 3178821) (lf 95663954690094)) (node (lf 1053937981793255562) (lf 68726792233005) (lf 3359103) (lf 1080977168320561230))) (node (node (node (lf 13624369291) (lf 846751501300236296) (lf 13624369291) (lf 13624369291)) (lf 1564735) (lf 2072701) (lf 9664462864)) (node (node (lf 1237015) (lf 11006410788) (lf 1237015) (lf 1237015)) (lf 53331750412305) (lf 3391773) (lf 1134992876326453276)) (node (node (lf 4362346513) (lf 114362765934666) (lf 4362346513) (lf 4362346513)) (lf 7852564517) (lf 3277139) (lf 1080966172667019322)) (node (lf 11068532865973856010252) (lf 7584211023) (lf 1080953530431176720) (lf 105015306240020))))) (node (node (node (node (node (lf 155659) (lf 1044940127917113380) (lf 155659) (lf 155659)) (lf 11142112669538808283150) (lf 16175194347) (lf 138549404860440)) (node (node (lf 24740957921293) (lf 74772294172680) (lf 24740957921293) (lf 24740957921293)) (lf 1564859) (lf 14020102025499227553852) (lf 10469212184)) (node (node (lf 1237127) (lf 127554355527716) (lf 1237127) (lf 1237127)) (lf 62128917192721) (lf 3408159) (lf 1080949679992864796)) (node (node (lf 1335331) (lf 13959594064) (lf 1335331) (lf 1335331)) (lf 1892455) (lf 3375457) (lf 138550948364346))) (node (node (node (lf 2483101701) (lf 105015306780722) (lf 2483101701) (lf 2483101701)) (lf 133603213598867) (lf 132507192107217) (lf 138549404860460)) (node (node (lf 3154255887) (lf 6567806579146423091212) (lf 3154255887) (lf 3154255887)) (lf 11953940561512599404548) (lf 2105535) (lf 119852807749656)) (node (node (lf 12550627475) (lf 11140628518) (lf 12550627475) (lf 12550627475)) (lf 12765696389844703002650) (lf 3391789) (lf 102262634922028)) (node (node (lf 56628540137479) (lf 1062958370958917700) (lf 56628540137479) (lf 56628540137479)) (lf 1908841) (lf 3244397) (lf 131948912148544))) (node (node (node (lf 10134560903) (lf 8707493781512778776584) (lf 10134560903) (lf 10134560903)) (lf 103916399648939) (lf 7718199347) (lf 1080966176089964602)) (node (node (lf 44531361882121) (lf 1062926485658894348) (lf 44531361882121) (lf 44531361882121)) (lf 59928820162635) (lf 17249050865) (lf 85768349777948)) (node (node (lf 12684861581) (lf 801734196724121642) (lf 12684861581) (lf 12684861581)) (lf 12987084341976450596896) (lf 3440955) (lf 8053686316)) (node (lf 1400875) (lf 16040943819) (lf 3375481) (lf 16107044960))) (node (node (node (lf 2885787659) (lf 9127362568) (lf 2885787659) (lf 2885787659)) (lf 68723570860061) (lf 8389615707) (lf 1135026963804553306)) (node (node (lf 1543675923) (lf 97861098684436) (lf 1543675923) (lf 1543675923)) (lf 113813078204559) (lf 3457297) (lf 85768349941788)) (node (node (lf 1237135) (lf 12617416764) (lf 1237135) (lf 1237135)) (lf 1990819) (lf 3342661) (lf 622646)) (node (lf 59926403964965) (lf 139104396091627) (lf 13086670883) (lf 860280996443275272)))) (node (node (node (node (lf 1138821) (lf 105014769909802) (lf 1138821) (lf 1138821)) (lf 131403384971431) (lf 16040943823) (lf 878304192388087836)) (node (node (lf 42334217674757) (lf 909801899304763400) (lf 42334217674757) (lf 42334217674757)) (lf 11806492703664705601568) (lf 17249050861) (lf 5100634136)) (node (node (lf 1261021641035644936) (lf 1044925280483311652) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 14027440272) (lf 3178789) (lf 95663954444332)) (node (node (lf 417827) (lf 846774591044419634) (lf 417827) (lf 417827)) (lf 7449927719) (lf 3490145) (lf 981886981401952314))) (node (node (node (lf 4630618117) (lf 127556167467076) (lf 4630618117) (lf 4630618117)) (lf 12685041829) (lf 141303419347153) (lf 442403)) (node (node (lf 5301723143) (lf 111060070252556) (lf 5301723143) (lf 5301723143)) (lf 13893165191) (lf 2023615) (lf 622616)) (node (node (lf 8043618171440365453450) (lf 129753513033766) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 137453651968154) (lf 3359023) (lf 119852807749676)) (node (node (lf 15503581351) (lf 1062963868517138500) (lf 15503581351) (lf 15503581351)) (lf 16175145191) (lf 3211631) (lf 131948912312384))) (node (node (node (lf 11208417415) (lf 801715503818244104) (lf 11208417415) (lf 11208417415)) (lf 138001260109995) (lf 68727597867123) (lf 10939531328)) (node (node (lf 114908697059469) (lf 801734195516096532) (lf 114908697059469) (lf 114908697059469)) (lf 59928551710733) (lf 3219847) (lf 783712103512260636)) (node (node (lf 221207) (lf 103366038880306) (lf 221207) (lf 221207)) (lf 1892581) (lf 3375425) (lf 8053850156)) (node (lf 90068884478223274941366282) (lf 15772246187) (lf 3187075) (lf 16912449656))) (node (node (node (lf 5033517067) (lf 6936777487219280986120) (lf 5033517067) (lf 5033517067)) (lf 68723570745373) (lf 16980599019) (lf 9663873040)) (node (node (lf 5570453523) (lf 111055641018388) (lf 5570453523) (lf 5570453523)) (lf 1071971074416623758) (lf 3195157) (lf 10469605404)) (node (node (lf 1318945) (lf 671812) (lf 1318945) (lf 1318945)) (lf 7852597349) (lf 3342663) (lf 16912449590)) (node (lf 33538124849165) (lf 131957302051044) (lf 89619861700624) (lf 846751503112175624)))) (node (node (node (node (lf 1138823) (lf 13557555274) (lf 1138823) (lf 1138823)) (lf 1071961176664227982) (lf 16040714415) (lf 10939187244)) (node (node (lf 86321394720901) (lf 738667307118788620) (lf 86321394720901) (lf 86321394720901)) (lf 581699) (lf 1153060609606910140) (lf 981880382318559256)) (node (node (lf 3959660571) (lf 8707773020082839044132) (lf 3959660571) (lf 3959660571)) (lf 1522279351784587282) (lf 3309861) (lf 6442893356)) (node (node (lf 1466531) (lf 1044932977064706098) (lf 1466531) (lf 1466531)) (lf 16577798375) (lf 3260771) (lf 13825065024))) (node (node (node (lf 9463472261) (lf 630578715964833800) (lf 9463472261) (lf 9463472261)) (lf 65424633258023) (lf 1085498367919587536) (lf 13086851126)) (node (node (lf 11745239183) (lf 9396191244) (lf 11745239183) (lf 11745239183)) (lf 58829174300683) (lf 8658067553) (lf 6443073560)) (node (node (lf 33537050976269) (lf 103365502009386) (lf 33537050976269) (lf 33537050976269)) (lf 16913219740) (lf 3277107) (lf 622636)) (node (node (lf 15637733541) (lf 129750157590596) (lf 15637733541) (lf 15637733541)) (lf 7449976939) (lf 3506545) (lf 786508))) (node (node (node (lf 1122313) (lf 6567806576947399835656) (lf 1122313) (lf 1122313)) (lf 9224227824150619963546) (lf 1675407238955417700) (lf 14631329882)) (node (node (lf 114909770817677) (lf 11945787412) (lf 114909770817677) (lf 114909770817677)) (lf 59928551661581) (lf 3326211) (lf 7600896313666168111132)) (node (node (lf 86441664369572614215221262) (lf 127555295051826) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 1876131) (lf 3506497) (lf 11677466670)) (node (lf 129205167022219) (lf 68727060930637) (lf 3416479) (lf 8053850188))) (node (node (node (lf 13624254603) (lf 8560090965708674318344) (lf 13624254603) (lf 13624254603)) (lf 139100906021021) (lf 16846250203) (lf 79171280175120)) (node (node (lf 10182728842672787832836) (lf 7674611236765148987428) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 62127843434573) (lf 3424537) (lf 138548935098396)) (node (node (lf 6509830173) (lf 114362497499206) (lf 6509830173) (lf 6509830173)) (lf 7315693637) (lf 3408207) (lf 102259682181178)) (node (lf 11068316684945203691532) (lf 1957999) (lf 89619861962768) (lf 12818939916)))) (node (node (node (node (lf 1597579) (lf 1564788) (lf 1597579) (lf 1597579)) (lf 11289920815357025861650) (lf 62129722695761) (lf 10939367468)) (node (node (lf 85771571798154) (lf 7453223273088327909388) (lf 85771571798154) (lf 85771571798154)) (lf 1663171) (lf 115457138689183988937637950) (lf 102261024309272)) (node (node (lf 6107389979) (lf 93469628776486) (lf 6107389979) (lf 6107389979)) (lf 2023575) (lf 3162411) (lf 102259682132012)) (node (node (lf 1351813) (lf 1062947375842738226) (lf 1351813) (lf 1351813)) (lf 16577781959) (lf 3211625) (lf 16912449600))) (node (node (node (lf 2617319431) (lf 6936606350433440595976) (lf 2617319431) (lf 2617319431)) (lf 33539064487979) (lf 1990771) (lf 102265520652346)) (node (node (lf 11745222791) (lf 1044912086343778316) (lf 11745222791) (lf 11745222791)) (lf 981897982089117834) (lf 8658034753) (lf 85766202294300)) (node (node (lf 10537361549) (lf 114360618450986) (lf 10537361549) (lf 10537361549)) (lf 1585337444088922192) (lf 3424567) (lf 983084)) (node (lf 1908901) (lf 16040960235) (lf 3277173) (lf 13825212494))) (node (node (node (lf 9731907717) (lf 8707628889501600137224) (lf 9731907717) (lf 9731907717)) (lf 35738222026781) (lf 2023667) (lf 16913031292)) (node (node (lf 936836693155233932) (lf 13959299092) (lf 936836693155233932) (lf 936836693155233932)) (lf 100949364644900102929432590) (lf 3326217) (lf 9297996768450533867548)) (node (node (lf 1564833) (lf 111063291478076) (lf 1564833) (lf 1564833)) (lf 1892515) (lf 3195205) (lf 1080959575597514798)) (node (lf 1053944578863022218) (lf 110016824881924623630630988) (lf 3383707) (lf 1080983764853325914))) (node (node (node (lf 13624500363) (lf 7453331357280361742344) (lf 13624500363) (lf 13624500363)) (lf 532543) (lf 68727732084845) (lf 131951059927056)) (node (node (lf 1677910035) (lf 108862657576996) (lf 1677910035) (lf 1677910035)) (lf 62127843434513) (lf 3440925) (lf 927827293198991388)) (node (node (lf 6509830161) (lf 127556905664586) (lf 6509830161) (lf 6509830161)) (lf 6778560549) (lf 3359067) (lf 102262634971194)) (node (lf 1433647) (lf 7584210991) (lf 1134996725959720976) (lf 129755190755348))))) (node (node (node (node (node (lf 548875) (lf 12819152934) (lf 548875) (lf 548875)) (lf 11142328850567594852390) (lf 16175194343) (lf 89620667007004)) (node (node (lf 42333143965709) (lf 1062924286098440200) (lf 42333143965709) (lf 42333143965709)) (lf 1564847) (lf 16980599021) (lf 85768349646872)) (node (node (lf 13745439023113) (lf 129753378816036) (lf 13745439023113) (lf 13745439023113)) (lf 12396716465226540220432) (lf 3440927) (lf 85769960816668)) (node (node (lf 303139) (lf 129757942218856) (lf 303139) (lf 303139)) (lf 7449944167) (lf 3408225) (lf 102261024456762))) (node (node (node (lf 4630585349) (lf 103360469024828) (lf 4630585349) (lf 4630585349)) (lf 1089973376418857106) (lf 132507192074449) (lf 107214061092910)) (node (node (lf 5301739535) (lf 765688907030675468) (lf 5301739535) (lf 5301739535)) (lf 12027736546106338197510) (lf 2056439) (lf 6442975256)) (node (node (lf 12550627467) (lf 108862791794726) (lf 12550627467) (lf 12550627467)) (lf 12765696389844702937114) (lf 3440941) (lf 524332)) (node (node (lf 10847144907794593103878) (lf 111056177938500) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 66528037642343) (lf 3260781) (lf 8053686336))) (node (node (node (lf 13355786375) (lf 630578722407284744) (lf 13355786375) (lf 13355786375)) (lf 103916399583387) (lf 16577880243) (lf 1135009371618508858)) (node (node (lf 10035172900632860393480) (lf 11006148628) (lf 10035172900632860393480) (lf 10035172900632860393480)) (lf 44535388921869) (lf 17249042672) (lf 1080949679992438812)) (node (node (lf 846764701413228684) (lf 8560090984400371990570) (lf 846764701413228684) (lf 846764701413228684)) (lf 942183) (lf 3506491) (lf 138546787221548)) (node (lf 32438747504683) (lf 16040943787) (lf 3424633) (lf 983136))) (node (node (node (lf 5033271307) (lf 114358336749576) (lf 5033271307) (lf 5033271307)) (lf 35738221912093) (lf 8389615675) (lf 131952334995552)) (node (node (lf 1812111379) (lf 909824986230177812) (lf 1812111379) (lf 1812111379)) (lf 1071971074416656582) (lf 3490065) (lf 1080949679992602652)) (node (node (lf 1564823) (lf 13288128580) (lf 1564823) (lf 1564823)) (lf 8929278100447367282850) (lf 3162439) (lf 786486)) (node (lf 33538124898317) (lf 139104396091621) (lf 138549404860483) (lf 860285394489851912)))) (node (node (node (node (lf 1204357) (lf 12819251250) (lf 1204357) (lf 1204357)) (lf 855780147877691534) (lf 16040943791) (lf 89620667170844)) (node (node (lf 42334217805837) (lf 1062924286098554888) (lf 42334217805837) (lf 42334217805837)) (lf 1441222253865320480) (lf 141304224653501) (lf 6442811416)) (node (node (lf 1261025489527685128) (lf 1062939679261229092) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 131955422773392) (lf 3195173) (lf 4295409708)) (node (node (lf 1351843) (lf 846774591983943730) (lf 1351843) (lf 1351843)) (lf 7986798631) (lf 3514795) (lf 1080966172667281466))) (node (node (node (lf 2483200005) (lf 12818743364) (lf 2483200005) (lf 2483200005)) (lf 1548453) (lf 141303419314385) (lf 1335350)) (node (node (lf 5301985295) (lf 114358605185036) (lf 5301985295) (lf 5301985295)) (lf 1035941177349128326) (lf 1958079) (lf 13825064984)) (node (node (lf 1286173) (lf 11141021734) (lf 1286173) (lf 1286173)) (lf 2072795) (lf 3506479) (lf 6442975276)) (node (node (lf 1035923583015338118) (lf 129749620506692) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 16175145189) (lf 3285391) (lf 8053850176))) (node (node (node (lf 13355901063) (lf 90169080578056) (lf 13355901063) (lf 13355901063)) (lf 7010609527555859234970) (lf 68727597867109) (lf 138549404860480)) (node (node (lf 114908697059465) (lf 93463052107796) (lf 114908697059465) (lf 114908697059465)) (lf 59928820162629) (lf 3260675) (lf 837755296893321244)) (node (node (lf 221199) (lf 11945934898) (lf 221199) (lf 221199)) (lf 1925349) (lf 3408193) (lf 131949449314348)) (node (lf 90068884532266470469812234) (lf 9224444023324234301610) (lf 3219847) (lf 1080977167783411788))) (node (node (node (lf 9597722763) (lf 801715505026449416) (lf 9597722763) (lf 9597722763)) (lf 11658900734477227884572) (lf 16980598971) (lf 85771570872336)) (node (node (lf 12013723795) (lf 1044946171204288532) (lf 12013723795) (lf 12013723795)) (lf 1071970524325265550) (lf 3277077) (lf 119857237147676)) (node (node (lf 2214830105) (lf 15570108484) (lf 2214830105) (lf 2214830105)) (lf 7047258181) (lf 3162443) (lf 1080977167783411766)) (node (lf 59927477723173) (lf 138554573168874) (lf 837759150552727568) (lf 1044940126038065160)))) (node (node (node (node (lf 1204359) (lf 13960208464) (lf 1204359) (lf 1204359)) (lf 8781505959233624260750) (lf 8855513644349823500462) (lf 13086670892)) (node (node (lf 702640716170477700) (lf 9395404812) (lf 702640716170477700) (lf 702640716170477700)) (lf 614467) (lf 1056891) (lf 95663954444312)) (node (node (lf 6107144219) (lf 8707908128071660404772) (lf 6107144219) (lf 6107144219)) (lf 12470512453668770955282) (lf 3326245) (lf 138546787041324)) (node (node (lf 10773348923200854310916) (lf 1062947375842623538) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 15638257863) (lf 3309923) (lf 786496))) (node (node (node (lf 11074117765) (lf 6051162634893771505672) (lf 11074117765) (lf 11074117765)) (lf 11437512784544503578646) (lf 1153054011731837136) (lf 119859854393398)) (node (node (lf 13892722831) (lf 801717704049704972) (lf 13892722831) (lf 13892722831)) (lf 99740291179273090748661770) (lf 8658067521) (lf 119853210615832)) (node (node (lf 10478020867438799962132) (lf 11409063978) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 794719) (lf 3309875) (lf 13825065004)) (node (node (lf 1368201) (lf 1062960570519355466) (lf 1368201) (lf 1368201)) (lf 7315742795) (lf 3539313) (lf 16107044940))) (node (node (node (lf 13745036271623) (lf 6936741458422261956616) (lf 13745036271623) (lf 13745036271623)) (lf 9224227823600260169882) (lf 2023543) (lf 1597536)) (node (node (lf 114909770817673) (lf 12616957972) (lf 114909770817673) (lf 114909770817673)) (lf 1695823) (lf 3178761) (lf 837755299040804892)) (node (node (lf 1319067) (lf 11946328114) (lf 1319067) (lf 1319067)) (lf 1925351) (lf 3522881) (lf 95662612414510)) (node (lf 837765199679471754) (lf 68727060930605) (lf 3506557) (lf 131949449314380))) (node (node (node (lf 11476787339) (lf 8707664918298619166728) (lf 11476787339) (lf 11476787339)) (lf 16980091037) (lf 16846250171) (lf 9664299024)) (node (node (lf 1243006692703223812) (lf 97867541135396) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 44535523155985) (lf 3490073) (lf 1080949679992700956)) (node (node (lf 4362346521) (lf 127556637229126) (lf 4362346521) (lf 4362346521)) (lf 7315693605) (lf 3342673) (lf 927843783054721082)) (node (lf 11068532865973856059428) (lf 7584211051) (lf 927831143100301328) (lf 105014769303572)))) (node (node (node (node (lf 7158066364012550996100) (lf 105015306502194) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 12550824083) (lf 13577380161132323242088) (lf 10939531308)) (node (node (lf 85771370446980) (lf 8707601870102859120652) (lf 85771370446980) (lf 85771370446980)) (lf 1459221259950268482) (lf 2105595) (lf 524312)) (node (node (lf 10537361555) (lf 8707628905994274553894) (lf 10537361555) (lf 10537361555)) (lf 16510402710) (lf 3244331) (lf 927843783054671916)) (node (node (lf 1876133) (lf 8707908135768241799218) (lf 1876133) (lf 1876133)) (lf 16577781927) (lf 3309929) (lf 113254932774976))) (node (node (node (lf 4764803079) (lf 630578719186059272) (lf 4764803079) (lf 4764803079)) (lf 32439015923739) (lf 7852679251) (lf 12483584058)) (node (node (lf 13892706439) (lf 1062926485121695756) (lf 13892706439) (lf 13892706439)) (lf 1053955576127045770) (lf 8657969249) (lf 10469343260)) (node (node (lf 12684861595) (lf 127554758180906) (lf 12684861595) (lf 12684861595)) (lf 1585320401457250336) (lf 3522871) (lf 16912449580)) (node (lf 15637717129) (lf 16846266603) (lf 3309941) (lf 131955220676686))) (node (node (node (lf 79174032212100) (lf 765686711228645384) (lf 79174032212100) (lf 79174032212100)) (lf 68723839311931) (lf 2023655) (lf 138549404860492)) (node (node (lf 936836693155233928) (lf 15570108436) (lf 936836693155233928) (lf 936836693155233928)) (lf 114912858300615) (lf 3260685) (lf 10469507100)) (node (node (lf 1269911) (lf 114361826410556) (lf 1269911) (lf 1269911)) (lf 1990891) (lf 3227973) (lf 95665565466670)) (node (lf 8633913991695749628042) (lf 110016824881924623630630956) (lf 3408255) (lf 131949449314400))) (node (node (node (lf 7453250302387237781643) (lf 8707709954294892953608) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 516155) (lf 70926889558125) (lf 9664659472)) (node (node (lf 1677910023) (lf 111061680865316) (lf 1677910023) (lf 1677910023)) (lf 62128917192781) (lf 3490077) (lf 9298086840443081441308)) (node (node (lf 6510092321) (lf 129755928952906) (lf 6510092321) (lf 6510092321)) (lf 15906709733) (lf 3391835) (lf 1135009369000771642)) (node (lf 25841409253391) (lf 7449960495) (lf 10939105304) (lf 12818743316))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 12819185706) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 11142328850567594852366) (lf 16175194319) (lf 107212853133340)) (node (node (lf 42334217707533) (lf 74774575874056) (lf 42334217707533) (lf 42334217707533)) (lf 1441187619047702560) (lf 139105067180221) (lf 4295327768)) (node (node (lf 18143619751945) (lf 11006804004) (lf 18143619751945) (lf 18143619751945)) (lf 132505178595473) (lf 3490079) (lf 1080949680529866780)) (node (node (lf 319523) (lf 15570206824) (lf 319523) (lf 319523)) (lf 7047274567) (lf 3440993) (lf 1135009369000869946))) (node (node (node (lf 1409392645) (lf 1062952873400721468) (lf 1409392645) (lf 1409392645)) (lf 1548467) (lf 141303419347177) (lf 11678277678)) (node (node (lf 5301723147) (lf 103363488743436) (lf 5301723147) (lf 5301723147)) (lf 1468229558381068294) (lf 2056431) (lf 131948912050200)) (node (node (lf 14698111115) (lf 114360350015526) (lf 14698111115) (lf 14698111115)) (lf 16846119115) (lf 3457325) (lf 5100797996)) (node (node (lf 10847144912192639614982) (lf 1062960569982206020) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 1621357445551800420) (lf 3309933) (lf 119853210615872))) (node (node (node (lf 11208351879) (lf 738665108095533064) (lf 11208351879) (lf 11208351879)) (lf 138001394393259) (lf 16846315699) (lf 1335360)) (node (node (lf 10035389081661512728588) (lf 11140382740) (lf 10035389081661512728588) (lf 10035389081661512728588)) (lf 59928551710789) (lf 3162371) (lf 85769960390684)) (node (node (lf 270359) (lf 909820588183814186) (lf 270359) (lf 270359)) (lf 942187) (lf 3178813) (lf 119853210615852)) (node (lf 25841543503883) (lf 16846250187) (lf 3449251) (lf 16912449632))) (node (node (node (lf 2885804043) (lf 129751499767816) (lf 2885804043) (lf 2885804043)) (lf 68723839311917) (lf 8255135803) (lf 131948912312387)) (node (node (lf 3422724115) (lf 97862038208532) (lf 3422724115) (lf 3422724115)) (lf 936862535504150670) (lf 3522833) (lf 85769960554524)) (node (node (lf 1564815) (lf 13556596804) (lf 1564815) (lf 1564815)) (lf 1876069) (lf 3211591) (lf 16107044918)) (node (lf 59927477723179) (lf 1135039063399416036) (lf 107212047581200) (lf 846751500964691976)))) (node (node (node (node (lf 1335429) (lf 12819333180) (lf 1335429) (lf 1335429)) (lf 1071961176664260774) (lf 16040911055) (lf 10940022812)) (node (node (lf 81000833945388945089052676) (lf 74774575988744) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 1597507) (lf 17249050813) (lf 95661806960664)) (node (node (lf 1261025489527668744) (lf 90167738662948) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 16107839632) (lf 3227941) (lf 442412)) (node (node (lf 1368227) (lf 936846584397201458) (lf 1368227) (lf 1368227)) (lf 6912794663) (lf 3539297) (lf 102262635233338))) (node (node (node (lf 4630683653) (lf 114362028032080) (lf 4630683653) (lf 4630683653)) (lf 12617924772) (lf 9445818464107210014928) (lf 548918)) (node (node (lf 9731956875) (lf 127552744914956) (lf 9731956875) (lf 9731956875)) (lf 50033081294923) (lf 1153058960071049406) (lf 786456)) (node (node (lf 15944730714125) (lf 1062940778772856870) (lf 15944730714125) (lf 15944730714125)) (lf 1794205) (lf 3162419) (lf 131948912050220)) (node (node (lf 1368229) (lf 1062977062656868420) (lf 1368229) (lf 1368229)) (lf 131957033582820) (lf 3457393) (lf 131949449314368))) (node (node (node (lf 13356032135) (lf 8707601867903835865096) (lf 13356032135) (lf 13356032135)) (lf 9224227824150620029098) (lf 13724936103172250681444) (lf 1597516)) (node (node (lf 88520417976457) (lf 909820588183601172) (lf 88520417976457) (lf 88520417976457)) (lf 44535388872717) (lf 3285391) (lf 102265050841116)) (node (node (lf 188431) (lf 114361155321906) (lf 188431) (lf 188431)) (lf 1990885) (lf 3440961) (lf 138546787581996)) (node (lf 102816082649227) (lf 1941613) (lf 3375485) (lf 119853210615884))) (node (node (node (lf 10403029131) (lf 7453286321284087955464) (lf 10403029131) (lf 10403029131)) (lf 12685107357) (lf 16846315739) (lf 9664036880)) (node (node (lf 12013756563) (lf 91270471270436) (lf 12013756563) (lf 12013756563)) (lf 1712209) (lf 3293461) (lf 10469769244)) (node (node (lf 2214830097) (lf 15838576708) (lf 2214830097) (lf 2214830097)) (lf 7047258149) (lf 3195211) (lf 131948912312374)) (node (lf 59926403915789) (lf 138554371817700) (lf 89619861864464) (lf 105012488208392)))) (node (node (node (node (lf 1204363) (lf 15570821224) (lf 1204363) (lf 1204363)) (lf 1466419) (lf 1974385) (lf 102265520603180)) (node (node (lf 702640716170477700) (lf 90169349013516) (lf 702640716170477700) (lf 702640716170477700)) (lf 680003) (lf 1056879) (lf 442392)) (node (node (lf 3959644179) (lf 1044925281288912932) (lf 3959644179) (lf 3959644179)) (lf 2023623) (lf 3162407) (lf 102258876825644)) (node (node (lf 1315106069256880132) (lf 936846584531517490) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 16040911047) (lf 3342691) (lf 16107044928))) (node (node (node (lf 90169349832837) (lf 6272523563778688778248) (lf 90169349832837) (lf 90169349832837)) (lf 11437512784544503480342) (lf 1153054011731804368) (lf 10939531318)) (node (node (lf 11745222795) (lf 8560090967907697573900) (lf 11745222795) (lf 11745222795)) (lf 129206509461643) (lf 8658034801) (lf 131948912312344)) (node (node (lf 10478020867438799962124) (lf 108863060230186) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 778331) (lf 3326259) (lf 786476)) (node (node (lf 1908903) (lf 1062977063193772136) (lf 1908903) (lf 1908903)) (lf 7315742763) (lf 3178869) (lf 983116))) (node (node (node (lf 1188959098322862084) (lf 765686708007419912) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 1548349) (lf 8121147447) (lf 16107724912)) (node (node (lf 720655664502898824) (lf 557076) (lf 720655664502898824) (lf 720655664502898824)) (lf 44535523139655) (lf 3211529) (lf 8855274910680699322396)) (node (node (lf 1319063) (lf 12617023548) (lf 1319063) (lf 1319063)) (lf 1990887) (lf 3547567) (lf 95663954591790)) (node (lf 1053944579064422562) (lf 62129722466349) (lf 3539325) (lf 1135039055815114828))) (node (node (node (lf 11476885643) (lf 801715508247674888) (lf 11476885643) (lf 11476885643)) (lf 138551150198940) (lf 16846119099) (lf 113259361976336)) (node (node (lf 1243008891726479364) (lf 103365099356196) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 62128917192783) (lf 3375389) (lf 85769960652828)) (node (node (lf 6509830169) (lf 129755660517446) (lf 6509830169) (lf 6509830169)) (lf 7852564549) (lf 3162451) (lf 102261024358458)) (node (lf 11068532865973856059404) (lf 7584211047) (lf 89619862126608) (lf 1564692)))) (node (node (node (node (lf 872488965) (lf 1044940128856637490) (lf 872488965) (lf 872488965)) (lf 16308986035) (lf 13577380161132323242064) (lf 13087014956)) (node (node (lf 85771571798148) (lf 6272640659568023879692) (lf 85771571798148) (lf 85771571798148)) (lf 11953940561512599404548) (lf 2105591) (lf 5100797976)) (node (node (lf 10537361547) (lf 97867675353126) (lf 10537361547) (lf 10537361547)) (lf 1794139) (lf 3326251) (lf 102261024309292)) (node (node (lf 1368103) (lf 1062952873400762428) (lf 1368103) (lf 1368103)) (lf 15503777959) (lf 3342697) (lf 119852807848000))) (node (node (node (lf 4765048839) (lf 7453115184498247565320) (lf 4765048839) (lf 4765048839)) (lf 67623924949035) (lf 7852679219) (lf 927843788759089210)) (node (node (lf 13892968591) (lf 76973599129612) (lf 13892968591) (lf 13892968591)) (lf 1053962173196812426) (lf 8657969217) (lf 85767007600668)) (node (node (lf 10805813389) (lf 129753781469226) (lf 10805813389) (lf 10805813389)) (lf 1585337444088922144) (lf 3359035) (lf 113254932774956)) (node (lf 1908873) (lf 15906726091) (lf 3342709) (lf 138552290541646))) (node (node (node (lf 1138699) (lf 97865662087176) (lf 1138699) (lf 1138699)) (lf 33539064438813) (lf 1693423836756623476) (lf 113260637192270)) (node (node (lf 936836693155217544) (lf 15838576660) (lf 936836693155217544) (lf 936836693155217544)) (lf 114912858300559) (lf 3326221) (lf 85767007764508)) (node (node (lf 1269903) (lf 127555966140476) (lf 1269903) (lf 1269903)) (lf 1925315) (lf 3260741) (lf 524342)) (node (lf 33538124898341) (lf 110016382146554406048989228) (lf 3506559) (lf 12818571284))) (node (node (node (lf 1155085) (lf 846751504521461768) (lf 1155085) (lf 1155085)) (lf 516151) (lf 70926889558077) (lf 783712100156669976)) (node (node (lf 3691192343) (lf 114360215797796) (lf 3691192343) (lf 3691192343)) (lf 53331750395921) (lf 3522845) (lf 981870487116922908)) (node (node (lf 10805813393) (lf 127557308317776) (lf 10805813393) (lf 10805813393)) (lf 15906676901) (lf 3490139) (lf 119859250413626)) (node (lf 61026049810471) (lf 7449731119) (lf 13086588952) (lf 12819136548))))))
set_option maxRecDepth 524288 in
private def p15427 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x293625f828a89cb13942a94a4b8166084251fc4c1051513e627c8136944702cc4fb4a1f89820a2c4f98342942b044c09b4a1180e60272507c2cd115127fe09b85b589f20d0a24ac495051515562aa85b48b6716cc1a144f589ea154a2d9c58b0b6527de204821093d7104c10849e98af2157a191c4630645275e2a9858b1465141e2b085068a3f147c284459582a61652273c0c7083e139c2da45df880e0baa2eec377147d176e2cb83488bb323e41bb89068ba702dc10645d18812083a2e6c1931445172e1428a14868309ec1a045bb85a6283a2d8c025142116be0f68a1e851309ec144429f85220a7a2c6c29113fd160619b89f68aff00b44eb4557830a27a2189c02f13d50a3613d828c840f0a0410341cd831207320e5c18903950a9e14982a6846f09fc11b41a7830e069a0d2c18703490826140820884070a0410142b5852a0ad2102c2810409065e0c281968437062c10d428784f60a1a14ec29105390a8e14882a2852f0a5c18942a585260a92188c29706210c9619b832485b30ce416c45058aae14122aac5570aa914f62ab853c89cf155c27341538b1a054a27ec58d09f915262c6857e89cb163427244f58b1a13d2003c549000d14562a4851489bf152426f44db8a92136a29bc5490a6d13462c084d08b5b16c42d745278b62149a2d5c5d30ba115f62e9857c8a83174c2a045238ba6148a2c9c5db0b25134e2ed84d28af7176c2bd45718bb615c229fc5db0a7d14e62ed85388b2f16b42dd44018b9a10022c8c5cb0b21131e2e584c68aef172c2bb449b8bba126a2cac5df0935164e2ec849a880316ac20043498b260d222c8c591069114262cb83488a0f16541a441538a0e054a282c50902a51406282815289a714040a9400789a6001a268c4d1000d13362668006898f131c003424184fa0902191c33706450b6e19c82da862b0a5c18a433f866a0cfa19dc33506750cf619a833c946705f45194a2d850628b23bdc1910ef528761418a1c93e313044f84a0d8772283215dc29b057527d614d89f493b70a444ed402986ea00a24fdc29b13f5279e14989e693a30a144e849478506251a107c285041d0856142821483ab06440ea41d9832207620ebc19103ad0ae614d82b884ab0a0c12a424f8506093a126c283049906b60c781ac83b706440ed4225832608920eec19103b90ab614c82ac857b0a6c15e42bf85360afa50cc1911431292608485c78b0e13ce2e384f28a07140c0a94a47805e0a82522c0f714160a8229dc5c70a75290e0238168948310242184a3f88a20a8451ec5610b7928ee0738a26947313bc2de43e387c60f941b24a37832611b42348224946b02ec05b801c85430a441504a33866a130419f4a31850a02cc4e84a2f82e2096c089813489ff155c27f4a2582fa2892516c46d049d0d0e19a83429457101420183649453161c2e2c5c70b89230616382d31181289e148802f01ea282c15047238e461b9c36c82590d8d289619a84c1067e27cc145477b85360f2c1b247238ef61cc412d872284a30a0c128451f8a92147a511c225003a073c092825294430e741cc84ae8433062c10c477b84be09943bd4a1f83e2225a50ec46d04a113662ce858109b10e5614c83950559094e141825294370a0c236825294330f2c03d81da84270a141094a179142229c0f388b0942b083c509c411081a0d92375c6750dd6020c3994a1186da0a82507c02b053d28360c4806b039915862c0856089df16042774a0b8ac613c62a484f0941302cc06d4289896a0a22503c291059a0a7e1b9829e83330dc40118198940b0dc424083e08a5f13a406fc5cb0a5d036606f815901b1280e501837906ea26ca501c90d06e2243a11ac27f0469280626b855a93e309ec4f849ff804a0a7a15dc073057527f61f8801d023a05a2295c5db0a5513e62c2846b8ba613e204fc46b08d20d9204dc09b0016027a4fdc073057927e64c082c712f127de08a8324939f02fc4e749f580e60afa1a0c33502fa27c41a089f38aa6162e2c6858a93e305f414649ef850611d420184ae93db0a0c23b84ae93d7039c07b49e986de065a4f3c38f007e0a9a4f2c0570a1a135e2e684d6833306140f6819893c7061428581968a1f168c28749e189220fb2014c185005207bc0cc49df876e07a41ef45c18aba168e2e085a293bb120422944cf899e16ec22949db86ee00bc15149d981d203da4ebc3790331275628884ed8b5a13b24e9c40708692746204821288730a6c4e844338866128421c49d1879601ec15e494788ea093a28bc9470a2d273e20982e884230a14108456d88260bb22b4c5810ad1146e4e7851a8acb172c2b644c9899215924a3c5cb0b3115be2e5851a8acf159c2b7459b876e0ed44a34579899e15e2265c4cb0b3514ce26785328acf132c2b349cf8b961682106c285041927362e58516939714c428ec5c10a3927262c484e38b62138a1f8c101020600721f6c3f1069a0fb24e3c43506fa10da2e7c53f0bb6173a145c27b0515271602c805b0039270e45081ef127d270644b890503d223c24dfc1ef116506560c28194937b258420d895e908f211c17988938f660c0c33a48478f6a19ee3e182ff0cf50bce17e82f30f7520d6023804b02d120ce41a8833003e008c4494833906a211c0148832906b0084013802d106926ee0f881e7114126e60f381ed11e1) (q (ReplayFast.packedGroup 6 0x2bce52d81d495e30e441c984ae846b115c11a421180e201b41084aef872e0ab2576c04902d12bae0bf80b102d12ba607389d495cf0e240d24ae5816a05a2571c40b06c90d06260834080f301e419482be95c301c40ed4adb822a05cc09b4a6982e229a23e6c2c305ae1f3210cc43f0431275601689d4944f282c07b44f9897213e24f1c5690a250f6e01782a10ab2037c07382191542289a0c2c55d0b460f6a000c1850a12164400089e29593273426a4ac786ba0d3c1f74ac180e207622b5c4db0ad516662cc84c913cd2abe16b803e94c70e2401d81a493af0f040ed438f82fa1304152c9d7051900fe01f838f054928e621e880913b128a60bb84b9067e28a423040ab825a02aa4eec43f08a520c601d84c69047133c2af482186962b2240ec2c9054503d607a8562815711e419940a7814e02ac263480b8b8a1182404ca3908a50e3621f80e7054215642b1855f01be13c41c647fd877e0ae23fdc4770252094a3fcc89511b20b2446b47f584e22872297c52f04351f8624883c107dd1f7e1e083ea8b870efc15e457f87960afa287c417061d140e1d2844e88a30e1c01e82a487a320bc09985bd09de276207ac4f101e901a64168069045d0e362cb827984360c4c131845281030dec56d40698fe61ffc408882d00d20a0c557406995520dec01882911002061c13c80690ff21f7c3fa87fb0ffa078c1db843f032a2b0428585110b22165c1c6838b08a6114423d847d0b26170c23040699552095c1bd8031052220040c382790afe039c1e8880b0fc220c40f181950a16144c277856101ee03d4151812d02da0b34287803b020a131c03380690a0602021e8c8191552095c1bd803110020f44563819487a310fc0738291030e142c289851101be13bc2b0859706260a8c22983d10b220e245708a628aff20040c388091042208c0f1857f13ba207253bc17114ed298e21f82190436114c228823314c611f423085c50a85143e3f7850f15692b8621f80e70a16144c28880df09de165c10c821b062603d42298451046608f40b684b1026e11842e284fa95830dec56049d593aa03da56fc37b0062065229bc2c7076a0f82001c0030435142610d85370a11151e06f8546905b20b411487fe95bb04b404e4ad5898e13a2283c3890a0d20b656a837b06f220b256dc031032d2b6600b800d01312b5e0098098956b00cc55a4ad5958a2042568c0170139277621e80e90a1615dc14b482f887a27722dfcad10b7d143e3f780d1105d0f7e28783de958f078c4034abd80ae13641d34567870e0e9a15ac5670569201655e8196900320140db8800957300941508a0100ad200640281af1001147e1dc851f141920ae14182851007075c55c81d490032b1c401836f06da2002401c82b06f6200a569c35507cd2b4628a8196959f0d2c566c35507d52b2e1df89fa95930d541f74ac790221ffc562c0311587139c0cb4ac18062139c2ab4abf8062065455ec5130ac20a8a0eec3cb00f607723ddc0230aad19de1dc82b487530dbc1d4855685eb19dc3dd82f50cf12aee1cf804f03592ae61aa801303592ade1df89f4956b0174559c013012d2ac616e8438955f12440a182768d7709d435d4aad877e0f9a555c30701b92aa6141828515492a9e141828514bd2a9603881d4854f0e1c01e82a693ab27540cb40eb888603ac14b45df887e1142232c3070bbd09f613e84650b2514e629c854a89cb05e427244478322063c1074445888e1112241c465090515e61e083e6869315e41a44111893e12a421840af815e02c400e40818102044409b4217842e08ba27fc26309fd14f61a18aa10a7a163a551c071013913e60b9811509f20cfa546c17315192a8607f8457046d2a7e45781ef12052a760bb810c937f241c4df8988953703fc54d4a51822a294254dc4b90b8f05dc2e34a998012004c04e45ab88c616aa54bc283024205a254ac12104a5271e24e847108ea271c1b247d58faa1f72549c413017e0baa548c1e10ffd2a3e47b88a703c224ca529c259038a294a539c0710a430f040ec414987f609640e281f70a42149c2958551040e0524526427384e629ca51fc17d147d1f660e2825903ee1484293852b0aa2081c24b828a8cef0bc417f86768fab1f5417887d88f6f0bf43db4a8d8226119c541c241150604da4e4c08502de0bfc063ca651392031a08fc4bd02f6047a543c413150d2a2e1e481da951328d41094a87817e084a542c9cf143227aa541c4fd0a8913fe089846509fe04da4f5c0bf13d529b61418a6c9503057c06e4a7f89e6153c1464a7d88d604da53dc17d143d29e64fc896894ef0a2c52cc13709fa154a273ca590541047e1fc80a509cd047608e811f138927f604989fc94c3044c5304a75823a047c00e4a6184c629822bec0ff021915ce2be857294e7048450d4a71859225ba537c45b095d0abe15783ff05b129b62388251088b111425743a98752132c2864a6b88ea094a534c11304b604da533c0a3018d2996259834294c7044c530c4650481297e1e081d68b570a2c24185ab0a9929760e282408b8f0d0c2e3810c94b70834109840d03b5296628a856294af119c157832494ab0a2c27a810c85b702b416d45d788ee0caa272c28b09ca031a111c4710246088c12a450388d6140a27fc48309fe175a529c11b14a3119c1204a4f88c60c922d9c5b3083d) (ReplayFast.packedGroup 6 0x2d2c51583a900220f9404e8019145610ec1dd840713f61084211847901f2101c2028b0300a606d415287930e6a2cdc37b810d09e607e42a78265050d0a9649d898312fe25e40c483b906d6114c49882950bb507e637886830d7a1b3c12c8a5483eb00042108423080e12f459e80d9033602740098aef16a903b61be83ea80030cc407682ef079e0fcc000841c81db0eec0fa83eb04ea05fc1ac84ad06a6067420a8b0f016a024409d80dd02d22714076822e83eb07d41dd83cf07e60fac0ce837d097a014c0fc41f587760fac0ce837d097a014c0fa86f70ad61bdc25d82a48ad712ec146854f09e61abc2be8764897b070406c8a9916a110761a1879516b212e42d98796875309c410f868486cf1e8c39786e5142a1de20fcc1f906871aa43d787ad02ee1edc102c4bd0b6507e63ca8b590d3a072425c85b30ad507263cb8b630f29000637b82ef07760f3c1f983eb06ce07d425d828d0a9e154c2a685510a7617142c585230b5a107c1a184bb0fa21dbc38187490d6e1d6c333808d08ae09940fb8539046a07240fc8b2308be07141c4843f000107d637d86ec82931a6c36a82590d8502263ae874b0fba1c143c784bf083a07140a4820503ea02241c483a88d6b099412d87208d37099412d871e8d2b1a5434686b514a61a6a365c6d50dfe1b0c52986ca8d0b28b45948a1c826b12ec09a86848ddb1bdc37646fb8aa6162c51987c48ddb0a1c14684bf0df51b2637686cf0d92294c35e46858b1613f419f869b145e1a12380c6ef14d21e0237dc70704ca1d3237bcb5902ea05c434246d98a9213f43c586fb0db21bdc52b87008f171e2c09b49ff82f602144ff45cf8b9e2982598c17b1661290e2568b5d148606b25b3c2f50ce9202e22b880a855700cc02e4051855601425a9c65516a6194259bcb370d5d1ab635686ae96cb08bc25680ef81da03ba593c125164d2d8e17e879086b30a6414d835916c302d41734b5f897212ec3d5480b8976202a058c0b100a12c8e25d8b2296bb012c5a84b5982fa2d625adc7ab0a721dba5acc17302ee1a02353c7ab02ee1a9a588c157162110561a5841496af013c5774b3d82ae2cf25aac4a906391a96352816d0dc50e461c8839903811e763cb879505ee0bf43ce4415869a10523c5c11502261e2a5a9c2f10c9d1636163835f86e616321acc35906bd2d4625684a709422a025a7c3c305792d3605a8308969712b45a4c06f00da05a2024c04905591a4e0378692878b0f140ec4b4780ee05a2540ca21035905560aa8a808f271e543c987908037100c0eb81d904e201dc00d4b4595de0c725a1c15f04a92d06258833e9677055c59d45cf8b9e120a59fc0130559285650a833e96170f140eb476188122b8a356c2f70d5915ae54d87608a7b05dc59885870b8a12e407f853d0ad62a6a2a3c26f043e2c2a170c39705c104d60b6828b0a9e154c27984fd026909b62a3826c965304940ec45019652140259ec16301b92cee0b180da8037100c253825104a6064c10f81d9003628aa1afc35f08290fa61dd83e896670f145604135826a0422571c3bb07d50c862078ae285b30c8416c4adb843e0942008c0110036027239fc22d15fd15ae2b58a008bff1cfc39b45fd8bfa17fc1b2461f8c3a187c1b2469382760272348c191031e2c2233fcb330865043e34786910cfe1a4c260817d011a043a235c173067a1614046846b15b52ce603a81d88f7f1f1c3dc82f10f7d2a360e2808d151915ce52b8573015928562c2808d08d6285259bc6ab05e21ab23c9c2f10f252cd61708b0303811cd639b873505e21cca599c40706152cc625c83429593021435e4a5b94c6296a2b5cac914910a9e01e82a70ad6015a597c269144908d607f8234942b05cc12f8a14965b12e4595c1770a791c56134871489b300f426c85668e7f0bf417b873e81df03bc0b4429f858e0a7a2dac0230062215a0a3c30901b1043e2da8ada8217043c0a3810a826b052c09a4b298a7608d205dc2ad01760832587c34d069628245874b278246271252ac4bb14a92c3e58780da94ab05d452a491380e6026244ec90d113a0b244894b2587aa0f5c3dc4b15825209523e4c7c907b21ed2531c0b71629145e1c48a630a2e0e9a29cc4bb02ea14e2591c17510152b260108ac8964305fc18480dc963f115c07f8594963b12e40bb83429567002455945c781fe171a58dc00913690f4e39e83d30e650b86170804f055926d603781390139002e00589b4963300f455c4539954214e4145480b8516202c2a74b1782ea287a58ac07104192926524834296270cc404d4b1182c6035a587c0b50829136626c8056961b050c04d4a0188ae11822c6c02500ae28042c64b0b82420942584c0b30419226e059817f01b9226644d89090596226244dc2d3058e226a583c07101312b5656a80f6936b004c02e49b382aa057c06b48c3936626d416488c2959300ec5318ac900ad2c160bf8144960701141564b01887e039c10d4aff8452094257ec0b315f705fc06b4af981ce086228fc2950a3d271e25389c687a30dc41e84a9f953e261208fc2fb023d2afe1bd8abe903b00b40cb453780562072157c3730a6d02b605682ae94af046c52b41cb83d2072a532c17314c916ee14885ba8b630a442d84465816a119257bc15502be036a498c387071224c257ac36d0b19072e03183b70395))) (q (q (ReplayFast.packedGroup 6 0x84a3c0c0b5080e0c1c17446f787822b82337c4c3148113e612b84f9142d16be2d7890503d622c2193c6f70cdd0afe1e38327057d1dfe16e86f086af0d5c1a783ae8a370b4c4a6421983ce0f8428d8a0c83bb075405c81dc8347037c0c3843f01ce164426381a304311dde22282248a0b09fc07f85048ee711c456d476f85fe27fa3aec03b0eb70db455c475983aa01d45a3475791fe1d5c44b410b821605d453f4757858a0b3c4844755877e0afa3a6c36106a60fba3a4c4a506391d1e1ad8353075d1d163a3874504ba1c6a3a3c26704b21e1a39ac1910292186a341c37306da0ddc4db43df86da1a0a1a6c355069a0eba10ac191042900a61ba83df005116a62d48a048e5f0edc1f040638312018c26345bf86f216fc2a4472b81d21c8e21e83148e4328ac21b471f85ca1c5c1744719825211dc128471782be0b8c19542e785ca0b9c254870782c60c72239c1290bad11be237847306c91c1620382e88db302d4175431186ee0c421c9c39308b60d922bac6d906390cde28a87ba86230a844f48337087a0c42036c06d00e60ba226dc05709b615d2381c48106e20f72280c0e501c6039c28042f596ce0bd43d982f90f61077658581dd05d11c0622a84a9046e067c109457f80f615fa37fc30701662744378c04f0de10266007801901311bee41a81ac8def021c56446f1873e0ab205bc40913a202dc10746ed848e2a2a05bc0b703b50a2e133828a8dcf05e412c828a8dc70df41d746d982c60baa36bc377062610fc404439b873612ba36acaf1075d08560c782148d9f0d5c02446cb86962b4a364c3c705711b16253849d08611b0e253849d08691afe1d583ad013d1aee3e3879504d21bba25bc371105d0f4601383d081130f3c044435188da0d421ffc4b716bd0b6e1ff82da8a8f11c42a345098316142235bc797071e1f0a35ac0d1086505264e081491386078445844bd8e4e12f435f4045808a2bba356c10d09ea0a1a354c37b0d4f00c440246a5884a036234dc42301b117fe2ff87388d2b1c941a08736867b0dbc01e833c829327040f189c280230524008401b803629322aac6ad0d6107d60fa87b48037155400d467780d619da347c43b0e5d139e56f837b0062139a341c377122d1a061bc89888bb317641bc837b12e1199e21e843f10e11776166835e8ad723ec58c88f8801b00345684549887a114a29fc867109a078c42844a19302078c49d441f927a257c0ef890288232cf40aa80dd15ca0122202c4a70942124a179c2f30f650e4617887bc86b300ec19ec02313ca065a192c02f0bb9055e01e803b124904d61ba819681130dcc5014011883e1b8a000c0890812101c20284030002128425384a906b2014c58183310926095c138832d063a2c2c15c80f902ae058c00880db05de119c1c88135067a161c2798a9d064a1c921c8ca25050e153c2a584f30a7e043434a401180fe034421981bd0ad600443c943598112101c2028001094e1284198849306b22bbc54c80d9084a08b459a4359881212a418e8157167a10941c840118dee00421a1c8ff03de22b2044c3310cce022420984111606128400084a707e612a4184849304ae09c418e8b3b00fe0d641a142a58a920a92333c0890166104c2548b21028e0c2454c8b3d1689176e481893d03c626122d9c2c3059a259a2d6c93503c623e22c0c8fb03c624da2b5c98112d224ec47f89f903c62afa044c3310002129c250849304e20cb40444415882a1b74392825f0ee115264dc893f03be24120f4c93303d2258227cc1e5137624fa233c6f70ad50e46116839103822d445218a9913650a96499896103c623da044c25707e60224152441f8eee097c3964415882a099412d8718882b1af412c86ce86cf06340cd801c86a309c412943258d3e1a3c3518699151a1a02152c25704e209d42b5813506a20d9c25b833f0b06162429f857b0b5a0a9435d87270e2e1cac17e846709f2160420f42a5882a1d5436f87730f3e071452841358f4e1ddc37187a10eae1cb408a8467011a07145414089854a15442d6854b0a7e154c2a484fd0dee0fcc0448a250d9604d42d9866700361a0c09785db0e821d1c38f82c508ce0c922edc08d0bb51a0e5348137022a1e22333c6670e821d1c38f846714d2160616585808ccf0f5c2edc7cf0f0a294c3ac45b38fb61e343a48a530eb515ae5ac86a486cf1eac3538b5f06cd12f612d82650e3502261f986ed0e46152c2a68551144a14ac29185ad0e961f4c3ee83d7011111ae12f877288771ad436282590dad1076007801901390d0e1a187950f221c9434e8797097205dc20ac2fd07ae16ca1d4c17d02ea1aba179c2f30f850d66152855309fa2894380434386861e943d783d70e610d463d287ad0f5e1cc43d486e705fa11aa152c6f70dda12ec1454011850e154c2a584fd0db214fc25d86c914ee29a408a877e80030eec0008409054a00441f5827502fe02cc348841308120d441848b211412016402d809116ca0072152c19d07d507e625f828c802312a4000840908261044008814716060c2459d831c83eb0bdc3d840118022000420484130611006e25f841e80230004008805b013a06d45314011877600042048b3d07d6104c0ce837d03822d5c5aa4001866200042118407080a07d4581801116762d52008c00103ea0f9402d801b0776033c008809d0032) (ReplayFast.packedGroup 6 0xe6e25a83d904ce16aa18ac0e906290e5e1cb839a814b02945444443814a11ba1c9c0a5072511060528720881702944fe43fd814a29d21fcc0a50d7d0d9e052836687e70294593411d814a0472190c0a5064102be05280ae87e3029450943e7814a271a1f1c0a507c50f7e0528a2a873302942e64365814a172a04fc0a5013d0d6605283f0869302944e2401d814a007219fc0a506c90cee073843f0a110ce60ba86ac861b129c21b4303831a1cd217cc0710dd90ade20582b6851302940fd801b1469097613f8b1e8313062428f42338732290a10ac4a111fd02fe0bd82ff143e1862050c0bf066202820ffc51b116907f605a82e882fb22840ef889682e72c7410b8586823f18ec089860c817f047c0c98191014228b40c7817d0c2e181430e811302e6085405f89210c26006c0fe81ff066a0a0411984c10c3108560c98191014228b419f861882fb047c0c98191014228b400d81c50c1205f4132863a82fb107419d4085810a186a08fc17d032606440508a2d023e18620bec19303220284516821502fa18ea10ac191042a097c4994215842a09643064215832224ca0bec19303220284516811f867e24ca050c0a1031a06443a682a48143064c0c886190c46047c0508269049a0484302411f8c4618641b1835306c20d6c2fe86130c4206340ba8289042e153a05fc1931295028612e86188037189c0c781911612006c31380bf06920c3200dc6270142006c3488303042a0be41a485f880370284313811f0326063c0c88691088e174410683f3094e17e40af82550bda06340c885ef02fa17ac12c893b11fe078c00d411f8c8e02840bd8a1f023e064c0c8894f047624ea08fc6270142047c0c9818f0322111c2e8820d094e2d0c3214215817e063c0c885d10cc1047e0bd8a1f017e095c10a863f0c2e06340c88339023e079c0f688f2867306340c881e503d623ca050c627017e197c1a4866507f20ce40c9818f03221a44223820d0bee0c0c25380a102be095431b86410c9609fc0c9818f032212fc0bc894f1276249c11e8233847e08c411985948693063c0c885d08607189c05f8303069217da181c627017e0c0c17d865e86930bdc2fa425d84ba185a19fc33f0c0a096c30b433f84b20994304421583260644126824f02be129c10a40bf817e104c10a433b831a0644547428f8e9a0522094c129051d0c8e0c9819104e228b211ac79f1611085e29d821704690b9e2098b4e85b70dec1ac42d984a209341e48ac0856302d455542a786f60f7a14dc66710ee110c447429982e605c40b78672851f064c0c8847704a909f6455896705a625f213dc37d07cd06961bb82a0830f071445041778aca19da0a8c0010869052e46188c113520b2c45f410985fe05ec59880870b12138c53340e580021e12056c0010861029632c865501ca0a6c05280ad05de18040a5815101821e04084415185de2c742c385c50a76163c0bb84c309720cd423c863101fe2cac0d2818700760084185823514020a3c3e787bd080e09f431280a102ce12bc22a850508be140421f836b08a616dc06f84c70232182a0a5c0e50caa02b430082ef153619241988b170c2a099430340ad85320a6c17380e5014a2d4c20b865509720cb4153827b0b0e160c30086530c62194432785c50ae2115c5958a01153602b422f836b0a2d029614c865501ca0cb414d815105ce02940a582a78182042625c833b0b0615c42c385c509721804318865101fe280454d81a5004214f415382da814b12e419a884704f617c42c1817b0c02195c32981090c6219442b880ff08ae0fe405284d305b2164a13ec29905361294253889884f72c7459885e6834b05dc524415181ca0c3c0008916829724c432b411b82ee2d02072c0e50ca9042613d864881f711cc19940e58cb60394597864881cb180432c81770cb612cc07284f30b0e0cfa072c65b02ee12cc19a828f05320cfc2c385830b8a03942bd87a7021a181c2f180f90296054407d832f0c6618d418e8463149e0c8c22a85930562046c22f8461070a0a5c226834881cb05dc2598335051e14ec072811b0c6203fc22b823514022a84084845f0316039c1b58389007600844ec84e9139a037c2c8833f15ce182c2c183fd04f9046e220844b08bd039629d817701ca042407f863081cb05dc259833500420cfc2c1858f034a039407b84e901be1784329811b0c62182e22b82350f1e117a2f0c28f053611cc197860b0bc2181c08c8831154106962bd802105360c8c3298473065e182c49f860704fa118411a8505154208041c280e70072069407b84ef0a3124fe22b860692630a6414d82ef05ee2d84328491785320a6c184830f121302d4176453786f614da44ec08314ed086e11d821b13962832312c27f0502189244cc70705d920d616388b0905f124413b4805845a05223edc3f904091f3e2098299053602fc17647bd85320a6c20382ec85cb101c172456d817e15b23ddc89911391ede2458485095d173e13185ce8f5f0c1c21947ad890e20823d5c0b5060e036a022c40700891ea61dd83bd095d1e9e07f8a9c8f1b10243c642b781720ada3cfca87087100ae167802b0545084e1e082128f1f10fc10d478d898610da108c21101391e2e24f84a9086d000e11d80030399084e4eb81d700ea084a15bc2b705d11e261bd8ac48f0f289c15147858166)) (q (ReplayFast.packedGroup 6 0x137426f84ed0ac6276405f896a818b01ec123822d018a2ccc552826f0256065a0e9c3750d01065e3c0810f82f217640878793071e1eca095c071155210b406980cb001a04aa087c8ff0d4e25a2062c1bf036e08b41d583ad00f61e04123819104ae036458889b302ce1a94177842d095e0c5c1c9832b0162089c1fc8477106626fc08785d90f76065c237851108f2165c2df80c512a1043e1d18455032200dc00e81d3021e179c3d08b230fa5179e1a08a290f49043e08786b28b0f1e441a087b28ae70cac19940298ff200a2087ca25021e1a84351869f0ae61a621fcc17f04de1d621e6c3cd067d0fce1d683ab094a0fe423a827686f70fcc13b408986ee0dec0448918891b0df437186cb091a121c36a4581869a2b0223bc22701e111d614184af13de161a095c12b095d0aee0db8785154a01fc1d6841d04ee0fe4261832d00d205c425781b185760f341c9406d837a14040aa8b3d032600d4208817f072a01b404e415d832205740d843f3844e0952118c0910e9a102a115c437095e035418d8168836316040b4407d8506016c21b80d5019a0c1c3a6847707e601f40b487fd063627b2092c22b031a016c02c81b1061a2cec092827702fe08c20d8c22b06fe06c40c6805b01aa03341f78475077e09dc08e8349020203c22f2c0910815091e1e4824688ef0fcc1ac816888eb0a0c1f9816904aa129423a8471067e0c641d0436788ee2c52092c22b04aa049409183668bc72d2404e4247848e075a2f0c46d093902b626180ac82cf056c0b380d68baf09c41ad849d845a0702186c49d0619174618c85b28b9b131425745cb94421bea2a6c4890a9916ce06980cb02d1148e26285228b5720ac4d98afb02fe2ce41aa86fa8b3f03ec13b4595806e00722c7c6a713aa039c45a458984ee175c199458788e20cfa2c1ca6f08ba0cfa2c0c31b095d15ee3af879915421a720fdc487048e09da00dc1fb0036073c078801c8887110c2244571806a2c1a2a6c48f095d0e5e0a0818086bb0e5c156412b863605a41228277065a04aa0edc1db06ba08921e3c3c7095d151e02d809c8a7b221419e89a2841f084c107452d87820cfa28bc1fb00360a140ed83590a2d148e12384ae8a3f091403b89d68a2f09140b44509890e1234257440d8196034c22f809c87e310341f8854703b50fa600083e88a03056c0b380dc82bb05741f9875886930d24057807c89fb1b9412f877889cb128c256843089c7202407b44e181420fcc12944db804a0db426c446987de11a419f44d58e8a1e42046c08d010e19b2269c0830db912fe0ce87de89531ea43db83ee894326cc582411784a611d408b449980e20b640ea4497945a251c0c1449589861014218446f8666110c195446d833e200437d41178142067408b436388da0d8c36e446d84ce0994379413f827e04ec0b444638166024c22fc359152d0f9e222822e87a70cbc0c08168875f29bc1f1433786de159c19b859e869f02841a7436384d61e6a191c4210a420f04109807706450d861c4836f074e167c28a808086b720840d6435380760e2455e4119858204620bbc02500ae13541608176869f0f9c129434386fa2b341d7433588da28841f1432381420eac1be842714da0cfa182c21d00390c0e1a18980858b23fc45681eb12b90a8e24f84a908690a5e2c08976851f0de440e4029918a225446f88d903de0ed40144281915a23fc0f0893a84330edc10c423181b62bdc07880ae84070494091801c83e70d4420a41c586fa2ab20c9caeb1531061e4548969058a259a0c1c19d07dd05e653c85b312fa0b044b74171860e274a0b7cb1d13e627c2042c43d010904d61bb8a4682530c4c50581a4823f047c1e98738823f2c943e4411985ae00f426d8304822f1dcc19f411586ee28ea07ac01703b503161bc89dc817f0db401782a28147276c01780f481330d741a783ea8013002456b4095887e0dc424083b708a616dc2b780df0005021607482968033089411387fa801f028412b801b0132003c2fd832304ea17bc2f685e90bd605c408980190a8a154c24a8a5c803313f400780a1013217ec13a85e9064617b408985ef02e2095c09b800f013217ec05085eb04ea17a404685f2801f028405f82750c1e028405f832304ea006400780950146031412b8115010a154c14340858646185c08980a104ea031404284fd0142095c09b4115817e0c8c31e8083014202fc13a8019001e025400d8191030d028e062801b01460a040c9818f0322186408f860d0c76020c0e2828f0fe2228c44f8153046218a2062c17902de183205fc099017e05e432640bf8132028405f8645025209bc3318611022a188c041864d0142095c52c80a104ae0a1a05fc0990c46006c05181c5017e046408b864d018a1384271852b0aa2081c24b86e6818b0284326801b038a17940518257030619a451f854b0a9a14ac291820308be1f6406281f3004600ec09a40bf8036028c14780bf066a19a205fc01b0502054c05f8638851f006c0e280a104ae14b42a282070932297205fc0ff0c050266147809908f21d34050825706c606341a9836106b606440a48303017e187a147c479031a06442f58099051d031e04180c6826b1344289813485ff0bfc53d446181fe0ce222fc0870cb901360268aec83b3020c272407b80f60f2c0ec444d817a0072225c26514f5) (ReplayFast.packedGroup 6 0x2bc0dd806d035e02c4014808a815f22a40f8896e811703741d3859d0ac20a74150827d011620d2036c8af03e22612012c01b12ae032400d8861003e030420b802500da257c1b68353035e2482036c01b01922184057895d003e036406680c1075606cc490803b0bba2584210806c819b006c05780c1082e11944ac80c910c20364066895f09b6255a066c01f0036257401e80c1036628c40678acb0646256c4ab80cd1265033e4ae803d018225842ee8956819306e400f40af803e006c20b830700b2257c4ab836d018202bc4ac86f112420e240dc8861004a00ec55e40af92ae030426d81b910c101660dd801e80471a4c2d9401f819e02bc01180590382067c400801f0036030420b80db02aa2cf4186811904a61054064817f073e104208cc30d01421bdc53982510f1a024a06dc0af019e01640e0801b0182105c18386f10232032620f80c903be036a08cc059015e007c01181c10856034c0658423019e067c400801b14e606a408c81ab01420f9c1f1411980e2067c40080a108160d8a06dc41f0b6a24dc428836f09b1033e00d80bf91ee1e244ab402380b2070400d80c1082e1ebc3788023017e240c064c84d11f6136c47c40bf83da219c4c2833712ed008e47b895f10c225641b7802309b102be00f80590036030420b83ab036e28c4057842914e60554280834f017e036c20a817f0562104456580c911de213447888fb11fa23e401d80cd85ae05da064c1df127224d449b88510b6a046205fc8f71242218416d8956815f06dc518801f00b2006c05082a5166601ec55280bf02aa2cf421a849909860324049c363043a05fc04980af152d0326060895d12422584430895b00760b0c1af8956817f06dc518801b054a01ec00f8ac107922a940388059018202fc21680a1081a024c2498362817f24844b0886112ae256c01d858c803f016400d80d10202036421481c100fa105c060801b00b203640808429060e0704378801f02ce10ac4d9805b814210541b187730669007e47b88a712be2564430836f003e136202cc05b00b2006c06680bf037e06d42198a3114e6107c20b8197024a047406d84330272032406787810462284209cc79304ce1efa092c8f712420d844ab411d900e077c3ff40db91fe077c49d40bf8036034406681bf036a02fa068ca8f02fa07ac0f288f0817f28c40cb8101078201ec59c80db02fe014c1b1895d01f202fa066c01b01a2040406680d5954e05aa066c01b036a28c406880cd01aa0494547811d06c50496068810114be092c11740d5803603442428100819b006c0da8a3101a204042158423019a03540ae84e1151e105408ec0d501a2028408e8144820316bc47b88a703de258203ecafd0b55006e116815100fa006c5118125038204040aa8b3d0866065c0cf880103260d6a080c151024a070403e801b1446034c09c842b0846040441081f71532175c13b4101833e2004080413982a204940e0807d01a6006c51181710362067c400818f012204e404981e386b216ca0d8c277044e0d9c1994171898610c45a88b1b046504960b8807d02a206c40aa83ad0036078c1f783bd0249078e248817182a206c403e801b0d8605540b884c302860dea0b8cb3d02aa14040c986c3042a05c421a835d08060a5c4fd81790f620b5c49c897d03c623f20d8c07d003607ec2168425060e10a4113814307560eb413b841d07e60d9c0d8847483f71094214827504e20aea0fbc13908d9054602d807d136a006c0df80d108660c34092c14309220dea056c4c302a101f611680ad00fa036421583070852059c34d801b144607040808821136617840d6817f0026170c2c44101831e121c51083ae80fb04040de80ad00fa065c00d8183077604920cbc4c3000210da080c01b037e01f41868af70202101c3d5843702fe130c1bd4101803601f414081bf061a02b43c98281166e2cec57b805304ae089c12a80f1067203fc316805b015e036c0bf882e80fb02b421583070036108c0df810100f905ae4038a910fe5040605684910e9901f6080849100fa09da080c05b023a0cbc3fe8349020211da095c19f100206b43d68a8081f3061c16782c1115503761b680c586d225ba056c01b100900a61c18389070e0ab4492401b84ae070c01483cf154e147c00d807f14e60be40fb85250a52149c29d858b0aa202b4518819f0166095c06280dd02d60a1c2bd40c5881202cc177842b0b6612bc07c87010d2e1d9458e8768815b29cc05980710782016c0678516803700a428f80ad01b22c4434d80c5016628c40d581a915f608b40fd8227025609dc01b801a825710ac5538191075d031606c842b08522a9c290824700262a0424e40ad805206d451881bf015a01ec11680530189044601788c4818b095c05f87570f12061a05fc7630d5611843c840ad87822ce4123851f154e10ac211822a805300a451881b708660a1405681a90166034c0d78071035606442058409044e10c4261811105f2064413b81d10702112419f40ad805228c40d480b3081206440db81b5035e10c458889b315f6130c13b8227039e03c42ca4029818a10cc0148ac1154a1ad40698355048a1782014c0c500f6105c056802904de167a014c22d153e26fc1b5822700f603040ea827700be04b401480bf0f76275407380e912a102fe1b580bf0b1e225a05fc027011e)))) (q (q (q (ReplayFast.packedGroup 6 0xdd624784c486df24f44c38953012a26121b4c3b706c1096e4f681fa8113022450142498f2e29ec3e141db8e521b0412d871c81df01dc077824903b5095612a881086cf127c252849286cb0b2c43340c58d0603144d88371135d0d8e43089210076255c430875b12bd04e64a3813886c30dc41f085c113b50d7e0e08a870b010bde17b857886bb0ddc41140d78036035c06c41d383a624141b4890281af2d3406b413982720cfa1a9c96f0f1224121a7c971126a253404a896e8697058c07882ba8693247c495892d012a246a0fbc98503ee257a19bc80500490b2e428886110d2025442f4243910a2204165883c81030d2419b80810a16143426484cb048625d44f38928866f0cdc481434992ca248c4f385690b3a159c4b6421f924e25a447f8973043e020219bc8fb066e23ba19cc9030f1225b219bc5990acd090e1d385670485047608e880e82af055c55c4335866a1a2a146c28d10c506f60de88f911ae2ba44a641bd8f1206f448343358e861c44596874086570c5c3d441bd8f1206f44624083810609da191c443066506460c883228327064c004409583ce0252049c40f01250a2e25a828a805303540144327832214b2191c3f107890c861fa83f70b2107ae0f588f8860b08bc01b830483cb257445681e512750c1e47f86a912d107ae4ab81eb11510c0638483410e15040e46b88d3118e232446c88dd05220ddc0818af48143028425e42f787821a1452f42f3946e0e62178c68706821a32174c70d06821c4a139cad9013609cc11240f581ea12ba173c3170f6d0b6e15d832105d10a9e28486ca82f705ec153890f06d6242a144ca8705e20b9a111c0bb157508364628abf11ad02ee4f580ba830f061c111820c81770b6c378834b01750836144820c8497092c33d830105fa19e2178c4390ba50bae4f5857f0ad907a617981e905fa0e4216fc9eb028d0b6e4f586f1030e1b3c10642d191fe2afc4b442c39092218c42f812910d10aee05c844c8553011c175424b91261ed2049c2a90125049e03c812682f70a9c1bc836f1361040e0c583b90a0d03d61e4824b01ea1dda063ca9509a90286050846b0dbd020e15d833280eb05ec063404d820629ec041401d809a05a403a801c83b30bd40ec429d94da0a7215dc36700f611ca046c08d0dd503261b180c8811b023419342b98e1e105439d880b0e49075633f8430824f0b7c0b4410389a619c2028c10300a102f647f878912d1014605e805080b3016419980fb024e075202cc0fb00b215ca0c2c373030a281a15ac77b14da2862158c01b06150a76535833e810719e404186ee851b1e24426420587f608120fcc1f9051a0ffc3ee42878596269213ec2f70fb509a62bf89ce8283050409e816884c30efc03c42558fee206c094880c84a700bc522424f80360fb2122c43b09fa1a3a108c01b04220fb2118c2310571090e1c489248467052412181008407080c13e423187860f1a01fc03f11dd08ae4b484e711fd03260648724843f278c4f342138e3215fa101c20314e222c2101c2c70405084600087b684070b2c45441fb93d628642b641f7915e23744c3895312da04cc24086d683eb129c000837a82df1d0c345872702de1d020f7c07b029107a60fa87b283c3257445688db026607620efc6f50f461f4459787d683b325a44a789830252236a0dec12911e906ce13281d8832f006c1f44129805e04a2052c4470149061e0bf8364827311c409c417f8d22003a0a3c01b028d05f6132889c82ef231446481e1112905c611d833a81f303e40c38979059222b2067c0cf0e6105ae47c896f03de22a202dc8fb11fa23bc47f805b11e1049600d800f024905760ae88b1141e22b20aec15d12d20b4c4c0415d85a20b3c4b7415190320b4c3f94139843e093a092c3df0799046608c883f058e210a08cc2d30592222204fc3e509860f8c04f8a6e822f160c25740db8e1a2cb439840af85e20d0200dc01b015d033e36382690e9d03361a0874a81931cf413486bc80db0ff403640b18e4a29ec39b40af8e4a0e3c39b40ad86d60d4a050c25904ca1b42049c45d0741022e48381e1128101f645488f903c224d2036c20304ed016e1dc805a80d709dc113836680b701ac16b82b5155d01661e481d6803f016400f86cd04c21ba2014c7f3103207bc3ff402589f207a450b40238b5a25ba00fc25904ce1b6a00dc02301922cf40aa8029003e01b41bf801b031a009403e83ef077a016a03ec01f004606ec0cb406d8036009400f818d0052008c0648b3d02aa1b0c056805b80da024c128405984ca09ac12f877c8053007c01180d9037a10cc0cb837f15ee006c01283ef104201b41e081168047007c0118423003606340128029006a034c02c8229092e1054198806c80b31bdc539807108c60842014c0c90046108c21580291366006c00f80250452125c58284148053007c1bf83c107de26cc00f801b0052084c1148a1c8053059c4d98025003601f402d4023803e0324014808b006a016427283190045022e18386ff004a007c00d89b309f2022c3628aff03ae07541aa8b3e81170c1c01284f90de2006c05083ad0756109421683950092004c579831708e900a600f80250036028401480350196034c02c849506c6024422f806d80da1e6c130877080db099c12c87828053032400f8307004a105c58884f90872) (ReplayFast.packedGroup 6 0x963d883070cea0bec3da401f808a05ec0404019803e0046008809b025a0064416825480230064141815b02c2004411681450049004600c82ef0052004412b80b080230064400819f0382014c014828302b60584177880f05d20bc4066814515360042012c415101d008e407813304a9006600c801f88520d0a00cc01900460064007801f061606d4049830f0846027a00fc0190616002c0da8a87037205ec1778025044e007c1138082804b14840688694804700cc004805c8033008c004809b061e0c2c2158019045a09bc37b89eb0256070200cc02301360c3c211842b0616009411481af0031009611783e70382009402c8a73065e0baa012c00913d609cc1ad402380460c3c2158423035e00dc012801d061612441cb882100b6098402886fb0636096c175401d844e003c55d804f063202ec06b839700da03c400e402580460c3c2158423035e08bc02c842308560bbc185805b004a1a54197857f01a1016e2b682ed02be05640b187490b95016655d80bb062e03d2028c3bf072e049a012c08d11521e2444b4023861e070411480198336108c215800f0616024c04f8183077e0cac176815f0695004e11783e7044a0a7450d8820801b004c00d83430026003406c80230376040417781bb02410036009801b069a03b401181b7037600940aa8b3d032600341af8ac1072a2d543c2400d837608bc00d835700a202d409f800d044a00641a8833280a3006c1a680ed03760a9404c402580360bbc184835f054a0482011c0130376008c0db802500021e1413882750746006c1a6848d03ae052423382b88047008c00981bb036e0094000801b01ae1b640f4821e80470bbc00981bb036e0094000878504e22a9400d80c1091a022434a80230a7e055c00084890341009600d8013069a09ec0db81bb004a03641778147016a2a1c57d8695066e07bc02c40258036004c1a6827b036e06ec0128155167a064c0a1805115820d7c3c2828903d205e4183405182aa006c13d806b03ea27d40fe8179072a047c02d86a912dd009600d80cb01a60c2400d8013037606dc1af874700a217940d8401f825a06f2009c0250026024400f80ad004a05ec00f800101820b9c0c740ad844e0cb40e08b3d01661bc455d82690445026600d85ff0241007e0488013004a007c0e080d902aa2cf455d8193035a0e7418e401f844e006c0e081551136067c0d584c507da02b404c86bb003e1e742ff826704ca1be405786fc803f033c152801f087203ea04cc01b07da25744de809903bd02b64e789eb08260e0415a409980361e742aa87d50a722d6c057876c812302640128013012208ba00ac01512fd02460e08abb167a055406c801b03262d440d681970db20d544fd8ac1015a006c06082150bb60a5c29f809108360cf43e688fc815b07040cf82570295026601281c1035206ac0cf8013045e095c00d8099092209c454282ad03d203740a5409980360dd406c80ad113605540bf83ed04ee0dec1c081d10416045a048c0db1209005647f8865067a25ca009c09100362b3c04c80250382076c00081d3045e0c240778abb035a242400980150eaa01ec00c40ef8122006c04c80250382076c00081d3045e06a452580ef006e0bcc00bc017043a275a077c1db0002292c012801b061202d404881d3045e034c07785b3063608420edc24f0121074e048801b13c1065e5a881ad073a0a9a090c01b05d203341788173024205d43964121819a05cc10b872d0a9e07e206ec01b0182161c12483d702420372066c0cd0e61024601281c10122065c0e9822f01a6032c11180ef0ba1074e55d80ad05c2068600d831701ae17320cbc0250182074c0c7c339051a15ac3c4833d12c904863c4812082971cec38787250a721a22090c9151222213c01e875a81bb26bc29e890c81b7219c19e8976815b129c17c8a4a812300940488101038226cc5828833033e0bbc05680cf08f2036c3bf83350f76052c3c485bf11720a1c4d640db962202ca067c689019e1aec59686b90e2a1c32059c3670639024601281c1012206a40598afb044e095c58889b3033e0bbc00d80f1015a052410580db062e1534291827681b7063c00d82df061207ec0e78594812300940e089b3012209bc13880db029207bc123857281b7095c0cf82ef015b1cdc3448a7b01b5024612b82ef100605240584025835e0094056837f045a08a40cb809103420372050c0a1048a048400882fd0fb5068600d819d86620fb206ec78502aa0b6406e412183b6048436982590dc1048612f82650ee90376060841506c502461bf8197006a063400d83ed01a6048404880dd07f904862f1831b0f6d024604881e2815b00940d7822d045204840aa819d02aa126406081a1015906760d780b30f0a296c253873e8323006c0f44121845206741168025006a06bc0658121018206841b1412180e22bcc04e812103221e1416c41a1869e0dbc1a4875d06c902b64ae892110c2258c4af88d5137a02b206ec01b00a20c22056c0210159035e18b854c804b009400d83ed003600941bf848509160fac57183bf095e006c06c80d70612056418b82ec804b08b406081af06c6036425082ef1366006c233822903ee03741bc823500f600941268349069e0c0417480110d1e08140d08ab905950de610180a10fea03ea121c8390a3621d208cc1190485)) (q (ReplayFast.packedGroup 6 0x28e443840678902023441c824300dd013e114894d009e06e4114880d0019013e1148955002e00841b882a10ab6132c028848101160d14027850f074d0146114822d1295013e114800b009e26541148955009e08b44c58481131e264c20d800b00a207fc20d8229045a262c4aa80931286079c1db87030b4a165c25b899080a31ee43da840500a1013e00b822912aa04d42ac8577010a08a44aa8017005e002c1168999133626344cb84810836008c1a3804e807304a408a816d01be2c040898af9087e039c0c5802f0522028412083b70b2200e404e838504b900e601c8067098d028622b827f01fe039c0c5802f0522150c2a285410a7617140a9849b07b62804053838508320ecc1008400813f044c24184ff0b9e1754031803902a5023e1368b0080ab037c580400792ce218c454829500ca0ed42d484f109be03cc0038055011d027628285c91401023641c81f110e901f61b88377133d01be041834706c1016e099802701ce10fc11d852f01ed00ce04a807b134d00561bb80e7087e09e2005c1b90066002c1bf8017045a08a40c6801500de016c03e812d058501f604d801080b701f4431886910c2217c094812d0829010643f8879025221aa019c0190002006c005837f002e08b411481bb037201641f588010fde20443f687e90fc61f941d8838905220ddc0b8400b80160cc402083ec8017016c005402386ba0692005c053002e08b411481bb0066002c01187f280ef04cc407406f8a02016202dc015006a08b404d809d0036016403783ed03e6203a019c16700b100560dd837f045a08a4000805b002a006403b82f714be0c3412840178066005c46f407d945a1b2c09c40178372066c0d781bb11c208a403e8019002e1fdc0058a731226235c469884911b6236421f82c1020501f63fb80588067235c470808d090201f4019808386e2114c51e85ba806700cc44a407d91c208a421f843d11cd00ce0dd807d11c202340418229013e01e40198093087e12041b880a111d623342cd823b013206242d085b70a061c0a050c2c711b1027e03e88e1011a120404183710452024c04f80ad0e5e02842d388e30ac22bd405240ad9196233c466843f09020dc415784cf0b4902960dc884a814312041b883b70e5e168404cc56f01be026204fc8e911da234411d8218813310fc00140938ae22aa402c407d845208b4048808d11c201f446940918796084c570408d845a2352041c22d01062352045c453147a16c2041c1f1010606e43fb8895001a15c2041c22d11aa079c464408187f6082203ec095119101e603c897a80f7039c21f821a80f30b1c4b6400180360002038c9f103f101760a6876e8097006c17a400180ba06d402580710001017602e800080e32a1c00e404b8002067402580710a8e0176142800c809700041f6819d079e119c02581cf150a0644050849112b9012e0ce800108ce0fb414283c1079e012c20982e71525012e15e80f90f621ed413e87b280030fb455383c109222ce403d8a730fbe0dfc1088001062e0bb418481e9058a0482023c047097212ec3ca40478f8a13043cc404385ba0072008c01b00260044025800a8083006c00980110096002c0208047008600d404d832f156e273c17a80bc8087006c009878b160e02ec38389f680830aac55a8041008604fa025c4a300f1011e02e8013003601f40cf8801001602040cf88011566011c025813e810301741ad807d8036004c008800f03822b1c1bf81830452066c22083bf0946002c56c809b05b604b40ec405d80ba130c009801b0662006400d8437080e0bd404688ac80f312b421b405d80362c4a009c01b00ba2c4c02e807f0376006c0348b0d06fa1084213800f01362b641f7813b0782004a02ec05d00f20eac1be84210852109c00d800f01f20efc19f807d0922111422d8a6f08861b2415f857501720c640a0832280fb109c03c84210036003c1d5837d00ba10a407c83bf067e06ec1f3405d83760df402e873300fa1f840f5405d83760174354889680bb06ec214805d06fa1ccc14087e10589017603c81bb07560df421084270036003c399805d095229bc19f8327077e05dc04589db0ab2158c2b28515051e23f4478867705ae0c5c47d4079837603542148069102201e43ff8abf102101e6167881480db00bc3c3406b86ee114a02ec3bd08d1016e00a852080b306e40064051898610ba027c2cd030900ce47282c711c5005e1bf80170ec2083a00bc19b06fe061c1e0801708120faa00bc37f030e0f040528123002e1fd40c14025887e039c271401f876e073200ec2b1061100561bf87df035e06ec1e0801b13a202dc0af8011061a1cfa005c0190016092c1f688ad0d2a023413a82c5097e0792005c019001e002c116837f0452066c0f082f5080e10dc2618ac703060efc15b870505b60d640af80f08017002c00c800f0382005420384370986208400f81a913d62a4c54281cf006e0074182401f95760aa40d6401585ea1bc44568307002a021c34a400b803e06d400581b90032092c0128a870a420a0434a4025801606e400c85c301f2009200fc417036a06e400c80330986007c21b40338016014c00c882100662c0c18c804f0e661d8c35587910f72099c230404f81f20efc3aa82e300f20f4a019c0190f1600cc022c4070ae900ce00581b900320bd42e180f9060d) (ReplayFast.packedGroup 6 0xbc0748032805f00bc106403d92d61aa4480403b82f2273c361801b01c22b64110803b024a08cc0ee403b841a00ce4ea806d11f1001e00d8007001e00a4019403980361b0c18c84070666007e197871f0e2e0604194801e806f0eac00983190376006c1ca8049006e0bd4559815d006900de00d802500460bd40ae810102dd00d60dd88ff0026260400d803503da0c0c04d814312b900d60dd82d0806704f41a58022805f231446f81ed11a900ae015811111f100ae018802d11ad00a65868036804f0a64026844b0f3619c453280750b0a053453e400d8f8e19e437787950e6e12d40d9814d02f9000e001800c804b000c09f402380060502010c0030461007e0018168802f05d42be4015809607a2005c4c303a9001e002822e80070594255831d1022002c00180150fe61ffc01885570a2615840038815008614dc409401580fe01a2005c01700160a0c0ad8161050a203c4038a5f155220643f981f10029005e00281c30016056c0b08069023a01fc00ac1450d7a01dc3fb400b902e005c00a881100fe0b3c0a888150852002a00bc01500fe204400287ff00522afa00ac00500d1002e40882c9102612440e2400786da00aa001c02f0046005c0018021009e0ddc1c640058376013c0178023002e002c00a800709020dc421f81e704760edc58080990a6216842db851d07ba113c00f83a5000a0cea003c007002e00bc027843f0046002c240806f1269001e0498006802b25b4011802f00161204027843f00de005a005c007006a00bc0278017004a002c02f8015160214d42778add06250056027802f087e008c00b806f04c604a2005c02f002e008c0018021009e002c00a803b004e037c580823b012606bc48e40278ab204d200ac29101ce062c26384cd09d216dc2998014804b005c017804f000e009c58080df0016031401180250005009e011804f001608ec0498948804b00d421f802101ce13a42db80f708a604b41358027129228440194007809e00bc21f8023002e000c01080e70316002c0628007004a04cc01c89af00b603dc4a484e9099201044d18293007a0e1c2288ad50b220b541598439134d010600b80230266000c010804f01ce03dc27584d7001601040d789ab125e030c01d80568083005c0118133005e000c010804f01ce062c005805b01ee25242768ab1035e269c497829500ca00ec2664039804a04cc0738252804b10fc01080e7117a094c150806f0262156423f84ff00a9001e011802f0902002c062804f002e001c0128481087e01bc45d4007804600bc240800b018a013c21f8017000e00e40378095114900e62408024800f008c0178481009e005c01c813303e2023c11c8a19001600e4011802f0902013c00b81330dae07c4001802101ce062c0dc8203000d00e6011802f001603140278003090210fc229808b0b6e22e42bb80ea805f002c4c48017009e039c4b8837304a600bc0118017025a04cc04d88b2805f206c02c4023845a258c116800b0046209c414804f087e005c001802101ce267c03e82910376268404585b10252045419284b10ab2041c08280df013e2c02011c04f002e000c116802f0042008c188882480470dc421f8021004604d4192847d08f6156401c855a805f08b44ab4003802e013c07381b9001608b41148073000621fc3f587e700fa21e402081c3005e20ec048802710f604b4163806c805f00bc148843f01ce0b4c04185bb014601b423e847b0ab2157c0b6812f01be165c57c8b010bbe03fc53084570a8615142a0853b02a6126c11b80610766068a020c1b9045a000c43c807310fe005c017804f087e0a44005807d0fce1fac073818b10aa0edc02089db014601b42ac855f0aba05b42b780df0b22165c2d18af91602114c2ef80ff047e08f423e8067026e018c4ef81cb01520c8412e406788b213ec27b853b0b260e2c11b404180e608b400181b910f2005c11482d3058e20ec43d8035142204b4020400380e6005c02780e7037208b4114807900d6221c42e802f03ce0edc03380f709d215bc06f829b0005019e0358133108a217411d8887025a079c01a806680d710fc1b8848100f600bc36b8095004a01ac09688370b7a00d42b0829f1422216203dc09510ad01e60398017009e039c0dc8079110e0dcc049884502660b4c036407980e6013c21f8371090201e42db845280f301cc02781b9002e037c2bb8b01012601e441e83d1110501e6240843f00d6020c36b85b904be168c157883f0afe0c7c395884080e7013c0dc800b002e08b4448887d110a01e442d8073062613a427685770abe276c04981190afe0c7c395888c80f3002c0dc8891002e2214027843f045a21f411d805b1602210c29a80df006a13bc2db831300d604b4135807b14222222039c12d0266009c421406f805e008a033c6931422093444582c70e35009e01a8aa2804b009c0998024809f06ec11481b90016005c027899d10ea26544aa836b0b6215642bb856309e2157c2cb899b004203a439189d90a92014618f80aa809f08a44aa8051090206e400b804f10e6207c4c98021001a019c45b82d303e201ba033c99312aa12041b880350ae225140f3836900f201cc04b812d14722662027c22912aa01440dc800b002e013c43687e500ce003401a886d005e255424083710ae2214c0f38369058e21bc0398097025a))) (q (q (ReplayFast.packedGroup 4 0x92c00b4015802a005e4b480050f1223fa000c1bf000a014c00b802100020ce41a9801f08361abc1a0869c803f00840008053000a005c0da81bf06720d4c00f83d5083603943b587cb15361f1a010c1bf000a014c00b80210671005e3cb86b1002e1d9a010c1b51612007c357838f0d39007e029801f0f321da400bc3a900e213d400b401f800a011c02983a5003e1d7c3ca81c90b8d007e02383a9021601c42a7854b005613cc295810d002e053c07e80e30ea218ac317808107f6069c1038519038e134200ec0530d121cdc38787a709e6153c4f887248027001c219400f8382001e00e88d7002606fc0dd8007003a006c00f816b161a25bc4b88863001e06644ab401f800e00b400981bb003a02240ca800f8a2613bc2858577005a25c4007896a803b001c0dd801300620224561400f887a0c542df805113b1001e00380130376022401588f9120a23144838901001e23f414f85590aee0212007c8f90086007447d82d50542156426481b7007d001e00982a30376001c007804500360bd421c82150455003e172810e800f004c151801b000e130c19689d305ea00840bc8034800f0eac00981bb037e0eb401b840706321b0c00d801f007204b4003800f0afe0b8c012802302ba031c05f400f8112006c007870502f200ec15d8029007a) (ReplayFast.packedGroup 3 0x19c40038003002a0bbc3c8808707b222c40028143001d004639280110ea6006c33887950f2204243cc40098d6e099c00d8009002e19f417f87c4802f00240ba828b0aa6162c08d839b065e1f02004c26700110056001843280270bbc00180128023000c003866e801f1e543af879902e61a72004ca250f65000e00280170662208400a80010036000c00882ab035a003a001c001003600240014015802e000400d8019002200544f589cf07820cbc4fa40158002006c00c8014802f000400d809b00070044000c001002e0c3c000c00300020072006c0c9001a1a5401383410db900861c787c6803f12cc02e89c8802f)) (q (ReplayFast.packedGroup 1 0x6c20b8267001a002433586ab05fe1aba001c0070006001400d800b0041001600880050dba006c33887910f36032400f8794800b0044392879b0036) (ReplayFast.packedGroup 0 0x100261a540018479000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15427 : (runProg 6 (evenMask 217) (s15427,get4 s15427 0) p15427).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h84 h86 h88 h90 h92 h100 h102 h108 h110 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u92 (R u90 (R u84 Z1422 84) 90) 92)
  have u96 := (R u92 (R u90 (R u84 Z1431 84) 90) 92)
  have u76 := (R u92 (R u90 (R u84 Z1434 84) 90) 92)
  have u124 := (R u92 (R u90 (R u84 Z1435 84) 90) 92)
  have u44 := (R u108 Z2242 108)
  have u107 := (R (R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112) u124 124)
  have u106 := (R (R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112) u124 124)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u42 := (R u106 Z2136 106)
  have u105 := (R u110 (R u108 (R u106 Z2163 106) 108) 110)
  have u98 := (R u110 (R u108 (R u106 Z2173 106) 108) 110)
  have u122 := (R u110 (R u108 (R u106 Z2174 106) 108) 110)
  have u74 := (R u110 (R u108 (R u106 Z2175 106) 108) 110)
  have u43 := (R u107 Z2189 107)
  have u111 := (R u127 (R u107 (R u79 Z2446 79) 107) 127)
  have good : Claims4 f s15427 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6194 u98 98),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1148,Z2829,(R (R (R Z4084 u36 36) u76 76) u100 100)⟩,⟨⟨Z256,(R Z6840 u98 98),Z256,Z256⟩,(R u63 (R u15 Z1573 15) 63),Z3195,(R (R Z4910 u76 76) u96 96)⟩,⟨⟨(R u107 (R u79 Z551 79) 107),(R (R (R Z7209 u24 24) u88 88) u105 105),(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,Z2046,Z3460,(R Z5185 u124 124)⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R (R Z7550 u24 24) u88 88),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,(R (R Z2593 u98 98) u122 122),Z3756,(R (R (R Z5668 u36 36) u100 100) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6442,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u90 Z1271 90),Z2886,(R (R Z4306 u86 86) u124 124)⟩,⟨⟨Z300,(R (R Z6932 u24 24) u88 88),Z300,Z300⟩,(R (R Z1736 u36 36) u42 42),(R u127 Z3250 127),(R (R Z5004 u76 76) u96 96)⟩,⟨⟨(R u79 Z647 79),(R (R Z7309 u24 24) u88 88),(R u79 Z647 79),(R u79 Z647 79)⟩,Z2315,Z3527,(R Z5360 u86 86)⟩,⟨⟨Z934,Z7730,Z934,Z934⟩,Z2645,Z3810,(R (R (R Z5721 u96 96) u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6725 u105 105),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1471,(R u49 Z2926 49),(R Z4498 u112 112)⟩,⟨⟨Z353,(R Z7015 u122 122),Z353,Z353⟩,Z1925,(R u63 Z3274 63),(R Z5080 u86 86)⟩,⟨⟨(R u110 Z713 110),(R (R (R Z7410 u24 24) u88 88) u122 122),(R u110 Z713 110),(R u110 Z713 110)⟩,(R Z2478 u46 46),Z3591,(R (R (R Z5386 u86 86) u102 102) u112 112)⟩,⟨(R (R u84 Z1019 84) u88 88),(R u113 Z2733 113),Z3854,(R (R (R Z5779 u36 36) u100 100) u112 112)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z6795 u24 24) u88 88),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1509,(R (R Z3096 u28 28) u44 44),Z4638⟩,⟨⟨Z406,(R (R (R (R Z7094 u24 24) u74 74) u88 88) u122 122),Z406,Z406⟩,Z2009,Z3392,(R Z5140 u96 96)⟩,⟨⟨(R u79 Z749 79),(R (R Z7520 u24 24) u88 88),(R u79 Z749 79),(R u79 Z749 79)⟩,(R u113 Z2536 113),Z3639,(R (R Z5605 u91 91) u96 96)⟩,⟨Z1082,Z2778,Z3902,(R Z5951 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6298,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1154 u24 24),(R u127 Z2841 127),Z4142⟩,⟨⟨Z264,Z6861,Z264,Z264⟩,(R Z1629 u28 28),(R u110 Z3213 110),(R (R (R (R Z4942 u36 36) u76 76) u86 86) u100 100)⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z7249 u98 98),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R (R (R Z2077 u100 100) u102 102) u112 112),Z3467,(R (R Z5316 u86 86) u96 96)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z7566 u24 24) u88 88) u122 122),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R u49 Z2598 49),Z3761,(R Z5698 u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6527,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u92 (R u90 Z1316 90) 92),Z2897,(R (R Z4426 u91 91) u96 96)⟩,⟨⟨(R u15 Z317 15),(R (R (R Z6949 u24 24) u88 88) u98 98),(R u15 Z317 15),(R u15 Z317 15)⟩,(R u107 Z1808 107),(R u127 Z3257 127),(R (R (R Z5010 u76 76) u96 96) u124 124)⟩,⟨⟨(R u79 Z660 79),(R (R Z7317 u24 24) u88 88),(R u79 Z660 79),(R u79 Z660 79)⟩,(R u110 Z2330 110),Z3533,(R (R Z5365 u86 86) u96 96)⟩,⟨⟨(R u84 Z949 84),(R (R Z7747 u98 98) u122 122),(R u84 Z949 84),(R u84 Z949 84)⟩,(R (R Z2671 u20 20) u36 36),Z3817,(R (R Z5745 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z6734 u24 24) u74 74) u88 88),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1490,(R (R Z2961 u105 105) u122 122),(R (R (R Z4516 u36 36) u96 96) u100 100)⟩,⟨⟨Z380,(R (R (R Z7068 u24 24) u74 74) u88 88),Z380,Z380⟩,Z1931,Z3318,(R (R Z5092 u36 36) u100 100)⟩,⟨⟨(R u15 Z728 15),(R Z7451 u98 98),(R u15 Z728 15),(R u15 Z728 15)⟩,(R u49 Z2524 49),Z3613,(R (R Z5412 u86 86) u112 112)⟩,⟨Z1027,(R u113 Z2744 113),Z3864,(R (R Z5787 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R (R Z6805 u24 24) u88 88) u122 122),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1516,(R u127 Z3151 127),(R Z4718 u112 112)⟩,⟨⟨(R u1 Z415 1),(R Z7104 u74 74),(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z2027 u111 111),Z3412,(R Z5147 u96 96)⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R (R Z7524 u24 24) u88 88) u98 98),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,(R u49 Z2542 49),Z3649,(R (R (R (R Z5615 u36 36) u91 91) u100 100) u124 124)⟩,⟨Z1086,(R Z2801 u86 86),Z3978,Z5986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z6362 u24 24) u88 88) u98 98),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1179 u88 88),(R u127 Z2850 127),Z4186⟩,⟨⟨Z275,(R Z6883 u122 122),Z275,Z275⟩,(R u49 (R u1 Z1669 1) 49),(R u110 Z3223 110),(R (R Z4957 u76 76) u102 102)⟩,⟨⟨(R u15 Z620 15),Z7263,(R u15 Z620 15),(R u15 Z620 15)⟩,(R (R Z2104 u42 42) u43 43),Z3493,(R (R (R Z5343 u86 86) u91 91) u102 102)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z7591 u98 98) u105 105),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R u113 Z2621 113),Z3765,(R (R (R (R Z5708 u36 36) u96 96) u100 100) u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6710 u122 122),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1355,(R Z2907 u88 88),(R (R (R Z4432 u36 36) u91 91) u100 100)⟩,⟨⟨(R u79 Z331 79),(R (R Z6957 u24 24) u88 88),(R u79 Z331 79),(R u79 Z331 79)⟩,Z1879,(R u63 Z3265 63),(R (R (R Z5018 u36 36) u76 76) u100 100)⟩,⟨⟨Z683,Z7363,Z683,Z683⟩,(R u110 (R u106 Z2393 106) 110),Z3557,(R (R (R Z5371 u86 86) u96 96) u124 124)⟩,⟨⟨(R u84 Z999 84),(R (R Z7767 u98 98) u122 122),(R u84 Z999 84),(R u84 Z999 84)⟩,Z2700,Z3830,(R (R (R Z5753 u36 36) u100 100) u102 102)⟩⟩,⟨⟨⟨Z139,(R (R Z6779 u24 24) u88 88),Z139,Z139⟩,Z1496,(R (R Z2989 u26 26) u42 42),(R (R Z4560 u36 36) u100 100)⟩,⟨⟨Z392,(R Z7079 u74 74),Z392,Z392⟩,Z1940,Z3325,(R Z5129 u102 102)⟩,⟨⟨(R u15 Z736 15),(R (R (R Z7495 u24 24) u88 88) u105 105),(R u15 Z736 15),(R u15 Z736 15)⟩,(R u113 Z2528 113),Z3617,(R (R (R Z5433 u36 36) u91 91) u100 100)⟩,⟨Z1064,Z2761,Z3874,(R (R Z5811 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z6812 u105 105),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u90 Z1533 90),(R u127 Z3163 127),(R (R (R Z4849 u36 36) u96 96) u100 100)⟩,⟨⟨(R (R Z455 u74 74) u105 105),(R (R Z7188 u24 24) u88 88),(R (R Z455 u74 74) u105 105),(R (R Z455 u74 74) u105 105)⟩,Z2032,Z3420,(R (R (R Z5155 u36 36) u100 100) u124 124)⟩,⟨⟨(R u15 Z761 15),(R (R (R (R Z7530 u24 24) u88 88) u98 98) u122 122),(R u15 Z761 15),(R u15 Z761 15)⟩,(R u49 Z2546 49),Z3680,(R (R (R Z5653 u36 36) u96 96) u100 100)⟩,⟨Z1096,(R (R Z2805 u86 86) u102 102),(R (R Z4012 u36 36) u100 100),Z6043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z6394 u24 24) u88 88),(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1259 u26 26),Z2860,(R (R Z4270 u86 86) u96 96)⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z6907 u98 98),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,(R u113 (R u65 Z1701 65) 113),(R u63 Z3238 63),(R (R Z4991 u76 76) u96 96)⟩,⟨⟨(R u15 Z632 15),(R Z7292 u122 122),(R u15 Z632 15),(R u15 Z632 15)⟩,(R u108 (R u107 Z2224 107) 108),Z3505,(R (R (R Z5353 u36 36) u86 86) u100 100)⟩,⟨⟨(R Z889 u26 26),(R Z7620 u105 105),(R Z889 u26 26),(R Z889 u26 26)⟩,(R u113 Z2633 113),Z3793,(R (R (R (R Z5715 u36 36) u96 96) u100 100) u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6718,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1447,(R Z2911 u88 88),(R Z4466 u91 91)⟩,⟨⟨(R u79 Z341 79),(R (R Z6995 u98 98) u105 105),(R u79 Z341 79),(R u79 Z341 79)⟩,(R Z1918 u102 102),(R u63 Z3270 63),(R (R Z5075 u86 86) u91 91)⟩,⟨⟨Z705,(R (R Z7403 u24 24) u88 88),Z705,Z705⟩,(R u63 (R u15 Z2421 15) 63),Z3572,(R (R (R Z5379 u36 36) u86 86) u100 100)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R u49 Z2719 49),Z3845,(R (R (R Z5760 u36 36) u100 100) u102 102)⟩⟩,⟨⟨⟨(R u84 Z173 84),Z6785,(R u84 Z173 84),(R u84 Z173 84)⟩,Z1502,(R u63 Z3036 63),(R (R (R Z4584 u36 36) u100 100) u124 124)⟩,⟨⟨(R Z402 u88 88),(R (R (R Z7087 u24 24) u74 74) u88 88),(R Z402 u88 88),(R Z402 u88 88)⟩,Z2001,Z3357,(R Z5136 u124 124)⟩,⟨⟨(R u79 Z744 79),(R (R Z7513 u24 24) u88 88),(R u79 Z744 79),(R u79 Z744 79)⟩,(R u113 Z2532 113),Z3632,(R (R Z5477 u102 102) u112 112)⟩,⟨(R Z1072 u86 86),Z2773,Z3880,(R Z5835 u124 124)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z6829 u98 98),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1553,Z3177,(R (R (R Z4864 u36 36) u100 100) u112 112)⟩,⟨⟨Z512,(R (R (R Z7205 u24 24) u88 88) u98 98),Z512,Z512⟩,Z2039,Z3452,(R Z5164 u102 102)⟩,⟨⟨(R u15 Z766 15),(R (R Z7539 u24 24) u88 88),(R u15 Z766 15),(R u15 Z766 15)⟩,(R u49 Z2550 49),Z3703,(R Z5660 u96 96)⟩,⟨(R Z1102 u24 24),(R u63 Z2814 63),Z4038,(R Z6118 u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z6222,(R u1 Z12 1),(R u1 Z12 1)⟩,(R Z1150 u24 24),(R u127 Z2834 127),(R Z4118 u76 76)⟩,⟨⟨Z261,(R (R Z6842 u98 98) u105 105),Z261,Z261⟩,(R u127 (R u79 Z1595 79) 127),(R Z3201 u46 46),(R (R (R Z4911 u36 36) u76 76) u100 100)⟩,⟨⟨(R u107 (R u79 Z556 79) 107),(R (R Z7212 u24 24) u88 88),(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,Z2050,Z3462,(R Z5187 u112 112)⟩,⟨⟨Z811,(R (R (R Z7551 u24 24) u88 88) u122 122),Z811,Z811⟩,Z2594,Z3758,(R (R Z5671 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6446 u122 122),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1280,Z2888,(R Z4310 u86 86)⟩,⟨⟨(R u15 Z308 15),Z6933,(R u15 Z308 15),(R u15 Z308 15)⟩,(R Z1737 u42 42),(R u127 Z3252 127),(R (R Z5007 u76 76) u96 96)⟩,⟨⟨(R u79 Z656 79),(R (R (R Z7310 u24 24) u88 88) u98 98),(R u79 Z656 79),(R u79 Z656 79)⟩,(R Z2318 u46 46),Z3528,(R (R Z5361 u86 86) u124 124)⟩,⟨⟨Z937,(R Z7739 u98 98),Z937,Z937⟩,Z2647,Z3813,(R (R Z5722 u96 96) u102 102)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6729,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1478,(R u49 Z2932 49),Z4502⟩,⟨⟨Z366,(R Z7036 u122 122),Z366,Z366⟩,Z1927,(R u127 Z3292 127),(R (R Z5084 u86 86) u112 112)⟩,⟨⟨(R u110 Z717 110),(R Z7413 u98 98),(R u110 Z717 110),(R u110 Z717 110)⟩,(R Z2479 u44 44),Z3593,(R (R (R Z5388 u86 86) u102 102) u124 124)⟩,⟨Z1023,(R u113 Z2738 113),Z3858,(R (R (R Z5783 u36 36) u100 100) u112 112)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z6796 u24 24) u88 88) u98 98),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1510,(R u63 Z3127 63),Z4706⟩,⟨⟨(R u1 Z408 1),(R (R Z7097 u74 74) u98 98),(R u1 Z408 1),(R u1 Z408 1)⟩,Z2016,Z3395,(R (R Z5144 u96 96) u112 112)⟩,⟨⟨(R u79 Z751 79),(R (R (R Z7521 u24 24) u88 88) u122 122),(R u79 Z751 79),(R u79 Z751 79)⟩,(R u113 Z2538 113),Z3641,(R (R (R (R Z5608 u36 36) u91 91) u100 100) u102 102)⟩,⟨Z1083,Z2781,(R Z3922 u91 91),Z5970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6346 u122 122),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1168,(R u127 Z2846 127),Z4144⟩,⟨⟨Z266,(R Z6862 u122 122),Z266,Z266⟩,(R Z1630 u24 24),(R u110 Z3217 110),(R (R (R Z4943 u76 76) u86 86) u102 102)⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z7254 u98 98),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R (R (R Z2078 u100 100) u102 102) u112 112),Z3488,(R (R Z5323 u86 86) u112 112)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z7578 u98 98),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u49 Z2607 49),Z3762,(R Z5700 u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6558 u98 98),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u90 Z1319 90),Z2899,(R (R (R Z4429 u36 36) u91 91) u100 100)⟩,⟨⟨(R u15 Z318 15),(R (R Z6951 u24 24) u88 88),(R u15 Z318 15),(R u15 Z318 15)⟩,(R u107 Z1809 107),(R u127 Z3259 127),(R (R (R (R Z5012 u36 36) u76 76) u100 100) u102 102)⟩,⟨⟨Z669,(R (R Z7318 u24 24) u88 88),Z669,Z669⟩,(R (R Z2347 u105 105) u111 111),Z3536,(R (R Z5368 u86 86) u96 96)⟩,⟨⟨(R u84 Z950 84),(R Z7752 u98 98),(R u84 Z950 84),(R u84 Z950 84)⟩,(R u84 Z2680 84),Z3820,(R (R Z5747 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6735 u74 74),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1491,Z2966,(R (R Z4538 u96 96) u112 112)⟩,⟨⟨Z383,(R Z7069 u74 74),Z383,Z383⟩,Z1934,Z3320,(R Z5098 u112 112)⟩,⟨⟨(R u15 Z731 15),(R (R Z7490 u24 24) u88 88),(R u15 Z731 15),(R u15 Z731 15)⟩,(R u113 Z2525 113),Z3614,(R (R (R Z5413 u86 86) u112 112) u124 124)⟩,⟨Z1046,(R u113 Z2745 113),Z3866,(R (R (R Z5788 u36 36) u100 100) u124 124)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z6807,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1520,(R u127 Z3152 127),(R (R (R Z4741 u36 36) u76 76) u100 100)⟩,⟨⟨(R u1 Z426 1),(R (R Z7129 u74 74) u98 98),(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z2028 u111 111),Z3413,(R (R (R Z5148 u36 36) u100 100) u102 102)⟩,⟨⟨Z758,(R (R (R (R Z7525 u24 24) u88 88) u98 98) u105 105),Z758,Z758⟩,(R u49 Z2543 49),Z3651,(R (R (R Z5616 u36 36) u91 91) u100 100)⟩,⟨Z1093,(R (R Z2802 u86 86) u102 102),(R Z3986 u86 86),Z5987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z6370 u24 24) u88 88),(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1180 u88 88),(R u127 Z2852 127),(R (R Z4262 u86 86) u91 91)⟩,⟨⟨Z284,(R Z6884 u74 74),Z284,Z284⟩,(R u49 (R u1 Z1675 1) 49),(R Z3225 u122 122),(R Z4961 u76 76)⟩,⟨⟨(R u15 Z621 15),Z7270,(R u15 Z621 15),(R u15 Z621 15)⟩,(R (R Z2107 u42 42) u43 43),Z3495,(R (R (R Z5348 u86 86) u91 91) u112 112)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z7594 u98 98),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R u113 Z2622 113),Z3771,(R (R (R Z5709 u36 36) u96 96) u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6713 u74 74),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1356,(R Z2908 u88 88),(R (R Z4436 u91 91) u102 102)⟩,⟨⟨(R u79 Z334 79),(R (R (R Z6958 u24 24) u88 88) u122 122),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1887,(R u63 Z3267 63),(R (R (R Z5025 u76 76) u102 102) u112 112)⟩,⟨⟨Z688,(R (R Z7400 u24 24) u88 88),Z688,Z688⟩,(R (R u110 (R Z2398 u102 102) 110) u112 112),Z3559,(R (R (R (R Z5373 u36 36) u86 86) u100 100) u102 102)⟩,⟨⟨(R u84 Z1000 84),(R (R Z7768 u98 98) u122 122),(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u49 Z2701 49),Z3831,(R (R (R (R Z5757 u36 36) u100 100) u102 102) u112 112)⟩⟩,⟨⟨⟨Z141,Z6780,Z141,Z141⟩,Z1497,(R (R Z2990 u26 26) u42 42),(R (R Z4572 u36 36) u100 100)⟩,⟨⟨Z394,(R (R (R Z7082 u24 24) u74 74) u88 88),Z394,Z394⟩,Z1943,Z3327,Z5130⟩,⟨⟨(R u15 Z741 15),(R (R Z7498 u24 24) u88 88),(R u15 Z741 15),(R u15 Z741 15)⟩,(R u113 Z2529 113),Z3618,(R (R (R Z5454 u36 36) u96 96) u100 100)⟩,⟨Z1069,Z2767,Z3875,(R (R (R Z5812 u102 102) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6815,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1536,(R u127 Z3164 127),(R (R Z4855 u96 96) u112 112)⟩,⟨⟨(R Z480 u26 26),Z7195,(R Z480 u26 26),(R Z480 u26 26)⟩,Z2033,Z3434,(R (R Z5156 u36 36) u100 100)⟩,⟨⟨(R u15 Z762 15),(R (R Z7532 u24 24) u88 88),(R u15 Z762 15),(R u15 Z762 15)⟩,(R u49 Z2547 49),Z3682,(R (R Z5654 u96 96) u102 102)⟩,⟨(R Z1097 u24 24),Z2806,(R Z4014 u102 102),(R (R Z6046 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z6398 u24 24) u88 88) u122 122),(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z1260 u26 26),Z2871,(R (R Z4278 u86 86) u102 102)⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z6909,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,(R u113 (R u65 Z1704 65) 113),(R u63 Z3247 63),(R (R Z4998 u76 76) u112 112)⟩,⟨⟨(R u15 Z634 15),(R (R Z7293 u24 24) u88 88),(R u15 Z634 15),(R u15 Z634 15)⟩,(R u108 (R u107 Z2225 107) 108),Z3517,(R (R Z5354 u86 86) u102 102)⟩,⟨⟨(R u90 (R u84 Z904 84) 90),(R Z7621 u105 105),(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,(R u113 Z2634 113),Z3794,(R (R (R Z5716 u36 36) u96 96) u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6720,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1452,Z2912,(R Z4470 u96 96)⟩,⟨⟨(R u79 Z343 79),(R Z6998 u98 98),(R u79 Z343 79),(R u79 Z343 79)⟩,(R Z1919 u102 102),(R u63 Z3271 63),(R (R Z5077 u86 86) u96 96)⟩,⟨⟨(R u110 Z706 110),(R (R Z7404 u24 24) u88 88),(R u110 Z706 110),(R u110 Z706 110)⟩,(R (R Z2475 u44 44) u46 46),Z3575,(R (R (R (R Z5380 u36 36) u86 86) u100 100) u124 124)⟩,⟨(R u92 (R u84 Z1011 84) 92),(R u113 Z2727 113),Z3847,(R (R (R Z5764 u36 36) u100 100) u112 112)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z6791,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1503,(R u127 (R u107 Z3056 107) 127),(R (R Z4588 u36 36) u100 100)⟩,⟨⟨(R Z403 u88 88),(R (R (R Z7088 u24 24) u74 74) u88 88),(R Z403 u88 88),(R Z403 u88 88)⟩,Z2002,Z3359,Z5137⟩,⟨⟨(R u79 Z745 79),(R (R Z7514 u24 24) u88 88),(R u79 Z745 79),(R u79 Z745 79)⟩,(R u113 Z2533 113),Z3633,(R Z5503 u112 112)⟩,⟨(R Z1074 u86 86),Z2774,Z3881,(R Z5863 u112 112)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6831,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u63 (R u15 Z1563 15) 63),Z3182,(R (R Z4865 u36 36) u100 100)⟩,⟨⟨(R u15 Z513 15),(R (R Z7206 u24 24) u88 88),(R u15 Z513 15),(R u15 Z513 15)⟩,Z2040,Z3454,(R Z5170 u124 124)⟩,⟨⟨(R u15 Z767 15),(R (R Z7543 u24 24) u88 88),(R u15 Z767 15),(R u15 Z767 15)⟩,(R u49 Z2551 49),Z3733,(R (R Z5661 u96 96) u124 124)⟩,⟨Z1129,(R u63 Z2815 63),Z4046,(R Z6162 u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z6238 u24 24) u88 88),(R u1 Z14 1),(R u1 Z14 1)⟩,(R Z1151 u24 24),(R u127 Z2837 127),(R Z4126 u86 86)⟩,⟨⟨Z262,(R Z6846 u98 98),Z262,Z262⟩,(R u127 (R u79 Z1599 79) 127),(R u110 Z3211 110),(R (R Z4917 u76 76) u112 112)⟩,⟨⟨Z567,(R (R Z7213 u24 24) u88 88),Z567,Z567⟩,(R Z2053 u36 36),Z3463,(R (R Z5188 u112 112) u124 124)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z7564 u24 24) u88 88),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R u49 Z2595 49),Z3759,(R (R Z5676 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6511 u105 105),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1287 u91 91),Z2891,(R Z4320 u91 91)⟩,⟨⟨(R u15 Z309 15),(R Z6936 u98 98),(R u15 Z309 15),(R u15 Z309 15)⟩,(R Z1788 u36 36),(R u127 Z3253 127),(R (R (R Z5008 u76 76) u96 96) u112 112)⟩,⟨⟨(R u79 Z658 79),(R (R Z7311 u24 24) u88 88),(R u79 Z658 79),(R u79 Z658 79)⟩,(R Z2319 u46 46),Z3530,(R (R (R (R Z5363 u36 36) u86 86) u96 96) u100 100)⟩,⟨⟨(R Z940 u20 20),(R (R Z7742 u98 98) u105 105),(R Z940 u20 20),(R Z940 u20 20)⟩,Z2652,Z3814,(R (R (R Z5723 u96 96) u102 102) u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6730 u122 122),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1481,(R u113 Z2953 113),Z4510⟩,⟨⟨(R Z374 u24 24),(R (R (R Z7039 u24 24) u74 74) u88 88),(R Z374 u24 24),(R Z374 u24 24)⟩,Z1928,(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z5085 u86 86)⟩,⟨⟨(R Z718 u74 74),Z7420,(R Z718 u74 74),(R Z718 u74 74)⟩,(R u49 Z2515 49),Z3595,(R (R Z5389 u86 86) u102 102)⟩,⟨Z1025,(R u113 Z2739 113),Z3860,(R (R (R (R Z5784 u36 36) u100 100) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z6799 u24 24) u88 88),(R u1 Z201 1),(R u1 Z201 1)⟩,Z1514,(R u63 Z3128 63),(R Z4710 u112 112)⟩,⟨⟨(R u1 Z411 1),(R Z7099 u74 74),(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z2024 u111 111),Z3397,(R Z5145 u96 96)⟩,⟨⟨(R u79 Z752 79),(R (R (R Z7522 u24 24) u88 88) u98 98),(R u79 Z752 79),(R u79 Z752 79)⟩,(R u113 Z2540 113),Z3642,(R (R (R (R Z5613 u36 36) u91 91) u100 100) u112 112)⟩,⟨Z1084,Z2790,Z3971,Z5978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6350 u24 24) u88 88),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1176 u88 88),(R u127 Z2847 127),(R Z4146 u96 96)⟩,⟨⟨Z267,(R Z6872 u105 105),Z267,Z267⟩,(R (R Z1631 u24 24) u28 28),Z3218,(R (R (R Z4948 u76 76) u86 86) u112 112)⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z7255 u98 98),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R (R Z2080 u102 102) u112 112),Z3489,(R (R (R Z5341 u86 86) u91 91) u96 96)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z7582 u105 105),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,(R u49 Z2609 49),Z3763,(R Z5702 u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z6566 u98 98) u122 122),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u92 (R u90 Z1325 90) 92),Z2902,(R (R (R Z4430 u36 36) u91 91) u100 100)⟩,⟨⟨(R u15 Z320 15),(R (R Z6952 u24 24) u88 88),(R u15 Z320 15),(R u15 Z320 15)⟩,(R Z1814 u100 100),(R u127 Z3261 127),(R (R (R Z5013 u36 36) u76 76) u100 100)⟩,⟨⟨Z671,(R (R (R Z7319 u24 24) u88 88) u122 122),Z671,Z671⟩,(R u110 (R u106 Z2380 106) 110),Z3542,(R (R (R Z5369 u86 86) u96 96) u112 112)⟩,⟨⟨(R Z969 u91 91),(R (R Z7757 u98 98) u105 105),(R Z969 u91 91),(R Z969 u91 91)⟩,(R u84 Z2686 84),Z3823,(R (R (R Z5748 u96 96) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z6750 u24 24) u88 88),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1494,Z2976,(R Z4550 u96 96)⟩,⟨⟨Z386,(R (R Z7072 u74 74) u98 98),Z386,Z386⟩,Z1936,Z3323,(R Z5127 u96 96)⟩,⟨⟨(R u15 Z732 15),(R (R (R Z7491 u24 24) u88 88) u98 98),(R u15 Z732 15),(R u15 Z732 15)⟩,(R u113 Z2526 113),Z3615,(R (R Z5415 u86 86) u124 124)⟩,⟨Z1048,Z2750,Z3868,(R Z5793 u102 102)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6808 u98 98),(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1525 u26 26),(R u127 Z3154 127),(R (R Z4758 u36 36) u100 100)⟩,⟨⟨(R u65 Z446 65),(R Z7149 u74 74),(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z2029 u111 111),Z3417,(R (R Z5152 u36 36) u100 100)⟩,⟨⟨(R u15 Z759 15),(R (R (R Z7528 u24 24) u88 88) u98 98),(R u15 Z759 15),(R u15 Z759 15)⟩,(R u49 Z2544 49),Z3661,(R Z5629 u91 91)⟩,⟨Z1094,(R (R Z2803 u86 86) u102 102),Z4002,Z6018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6374 u24 24) u88 88),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1181,Z2855,(R (R Z4264 u86 86) u91 91)⟩,⟨⟨(R Z294 u86 86),(R (R (R Z6887 u24 24) u74 74) u88 88),(R Z294 u86 86),(R Z294 u86 86)⟩,(R u49 (R u1 Z1678 1) 49),(R u63 Z3232 63),(R (R Z4962 u76 76) u112 112)⟩,⟨⟨(R u15 Z622 15),Z7290,(R u15 Z622 15),(R u15 Z622 15)⟩,(R Z2108 u42 42),Z3496,(R (R Z5351 u86 86) u91 91)⟩,⟨⟨(R Z887 u20 20),(R Z7595 u98 98),(R Z887 u20 20),(R Z887 u20 20)⟩,(R u113 Z2623 113),Z3773,(R (R (R (R Z5713 u36 36) u96 96) u100 100) u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6714,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1364 u28 28),(R Z2909 u88 88),(R Z4452 u91 91)⟩,⟨⟨(R u79 Z335 79),(R Z6961 u98 98),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1894,(R u63 Z3268 63),(R (R Z5047 u76 76) u112 112)⟩,⟨⟨(R Z694 u46 46),(R (R (R Z7401 u24 24) u88 88) u98 98),(R Z694 u46 46),(R Z694 u46 46)⟩,(R u63 (R u15 Z2411 15) 63),Z3560,(R (R (R Z5374 u36 36) u86 86) u100 100)⟩,⟨⟨(R u92 (R u84 Z1004 84) 92),(R Z7817 u122 122),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,(R u49 Z2706 49),Z3832,(R (R (R Z5758 u36 36) u100 100) u102 102)⟩⟩,⟨⟨⟨Z146,Z6782,Z146,Z146⟩,Z1499,Z3018,(R (R (R Z4576 u36 36) u100 100) u112 112)⟩,⟨⟨Z397,(R (R (R Z7084 u24 24) u74 74) u88 88),Z397,Z397⟩,Z1977,Z3351,(R Z5134 u112 112)⟩,⟨⟨(R u79 Z742 79),(R (R (R Z7500 u24 24) u88 88) u122 122),(R u79 Z742 79),(R u79 Z742 79)⟩,(R u113 Z2530 113),Z3619,(R (R Z5455 u96 96) u102 102)⟩,⟨(R Z1070 u86 86),Z2768,Z3878,(R (R Z5814 u102 102) u124 124)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6816,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u90 Z1545 90),(R u127 Z3165 127),(R (R (R Z4859 u36 36) u100 100) u102 102)⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R (R Z7202 u24 24) u88 88),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,Z2034,Z3437,(R Z5162 u102 102)⟩,⟨⟨(R u15 Z764 15),(R (R Z7536 u24 24) u88 88),(R u15 Z764 15),(R u15 Z764 15)⟩,(R u49 Z2548 49),Z3696,(R Z5655 u96 96)⟩,⟨(R Z1098 u24 24),(R u63 Z2808 63),Z4018,(R Z6110 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z6426 u105 105),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u90 Z1267 90),(R Z2881 u24 24),(R (R Z4298 u86 86) u112 112)⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z6915,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,(R (R Z1733 u36 36) u42 42),(R u127 Z3248 127),(R (R (R (R Z5002 u36 36) u76 76) u96 96) u100 100)⟩,⟨⟨(R u79 Z645 79),Z7305,(R u79 Z645 79),(R u79 Z645 79)⟩,(R (R u107 (R Z2241 u105 105) 107) u111 111),Z3521,(R Z5355 u86 86)⟩,⟨⟨(R u90 (R u84 Z905 84) 90),Z7630,(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,(R u113 Z2635 113),Z3799,(R (R Z5717 u96 96) u102 102)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6721 u98 98),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1464,(R u49 Z2920 49),(R (R Z4474 u36 36) u100 100)⟩,⟨⟨(R u79 Z344 79),(R Z6999 u98 98),(R u79 Z344 79),(R u79 Z344 79)⟩,(R Z1920 u102 102),(R u63 Z3272 63),(R (R (R Z5078 u36 36) u86 86) u100 100)⟩,⟨⟨(R u110 Z707 110),(R (R Z7408 u24 24) u88 88),(R u110 Z707 110),(R u110 Z707 110)⟩,(R (R Z2476 u44 44) u46 46),Z3579,(R (R (R Z5381 u36 36) u86 86) u100 100)⟩,⟨(R u84 Z1012 84),(R u113 Z2731 113),Z3848,(R (R Z5765 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z6792 u122 122),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,Z1504,(R u127 (R u107 Z3061 107) 127),(R Z4618 u102 102)⟩,⟨⟨(R Z404 u88 88),(R (R (R Z7092 u24 24) u74 74) u88 88),(R Z404 u88 88),(R Z404 u88 88)⟩,Z2004,Z3376,(R (R (R Z5138 u36 36) u96 96) u100 100)⟩,⟨⟨(R u79 Z747 79),(R (R Z7515 u24 24) u88 88),(R u79 Z747 79),(R u79 Z747 79)⟩,(R u113 Z2534 113),Z3635,(R (R Z5504 u112 112) u124 124)⟩,⟨Z1075,Z2775,Z3882,(R (R Z5869 u112 112) u124 124)⟩⟩,⟨⟨⟨Z244,Z6837,Z244,Z244⟩,(R u63 (R u15 Z1569 15) 63),Z3188,(R (R (R Z4866 u36 36) u100 100) u124 124)⟩,⟨⟨(R u15 Z517 15),(R (R Z7207 u24 24) u88 88),(R u15 Z517 15),(R u15 Z517 15)⟩,Z2044,Z3456,Z5171⟩,⟨⟨(R u15 Z768 15),(R (R Z7544 u24 24) u88 88),(R u15 Z768 15),(R u15 Z768 15)⟩,(R u113 Z2568 113),Z3735,(R Z5662 u96 96)⟩,⟨Z1141,(R u63 Z2821 63),(R (R Z4058 u76 76) u86 86),(R (R Z6166 u74 74) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z6294 u24 24) u88 88),(R u1 Z18 1),(R u1 Z18 1)⟩,(R Z1153 u24 24),(R u127 Z2840 127),(R Z4140 u91 91)⟩,⟨⟨Z263,(R (R Z6847 u98 98) u122 122),Z263,Z263⟩,(R (R Z1627 u24 24) u28 28),Z3212,(R (R (R Z4941 u76 76) u86 86) u96 96)⟩,⟨⟨Z576,(R (R (R Z7214 u24 24) u88 88) u122 122),Z576,Z576⟩,Z2066,Z3465,(R Z5190 u124 124)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z7565 u24 24) u88 88) u122 122),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R u49 Z2597 49),Z3760,(R Z5679 u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6525,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u92 (R u90 Z1315 90) 92),Z2896,(R (R Z4330 u36 36) u100 100)⟩,⟨⟨(R u15 Z315 15),(R (R Z6948 u24 24) u88 88),(R u15 Z315 15),(R u15 Z315 15)⟩,(R (R Z1789 u36 36) u43 43),(R u127 Z3254 127),(R (R Z5009 u76 76) u96 96)⟩,⟨⟨(R u79 Z659 79),(R (R Z7313 u24 24) u88 88),(R u79 Z659 79),(R u79 Z659 79)⟩,(R u110 Z2329 110),Z3531,(R (R (R Z5364 u86 86) u96 96) u102 102)⟩,⟨⟨(R Z941 u20 20),(R Z7746 u98 98),(R Z941 u20 20),(R Z941 u20 20)⟩,(R (R Z2670 u20 20) u36 36),Z3816,(R (R Z5743 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6731 u74 74),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1482,(R u113 Z2956 113),(R (R (R Z4514 u36 36) u96 96) u100 100)⟩,⟨⟨(R Z377 u24 24),(R (R (R Z7054 u24 24) u74 74) u88 88),(R Z377 u24 24),(R Z377 u24 24)⟩,Z1930,Z3317,(R (R Z5086 u86 86) u124 124)⟩,⟨⟨(R u15 Z727 15),(R Z7445 u98 98),(R u15 Z727 15),(R u15 Z727 15)⟩,(R u49 Z2518 49),Z3598,(R (R Z5408 u86 86) u112 112)⟩,⟨Z1026,(R u113 Z2743 113),Z3861,(R (R (R Z5785 u36 36) u100 100) u112 112)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z6804 u24 24) u88 88),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1515,(R u63 Z3140 63),(R Z4711 u112 112)⟩,⟨⟨(R u1 Z414 1),(R (R Z7101 u74 74) u105 105),(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z2025 u111 111),Z3399,(R (R Z5146 u96 96) u124 124)⟩,⟨⟨(R u79 Z754 79),(R (R (R Z7523 u24 24) u88 88) u98 98),(R u79 Z754 79),(R u79 Z754 79)⟩,Z2541,Z3644,(R (R (R Z5614 u36 36) u91 91) u100 100)⟩,⟨Z1085,(R Z2800 u102 102),(R Z3976 u76 76),Z5985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6358 u24 24) u88 88),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1177 u88 88),(R u127 Z2849 127),(R (R Z4150 u36 36) u100 100)⟩,⟨⟨Z269,(R (R Z6873 u105 105) u122 122),Z269,Z269⟩,Z1659,(R u110 Z3219 110),(R (R Z4955 u76 76) u96 96)⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R (R Z7256 u98 98) u122 122),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R (R (R Z2082 u100 100) u102 102) u112 112),Z3491,(R (R (R (R Z5342 u36 36) u86 86) u91 91) u100 100)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z7590 u98 98),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R u49 Z2610 49),Z3764,(R (R Z5703 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6650 u122 122),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R u90 (R Z1339 u74 74) 90) u122 122),Z2906,(R (R (R Z4431 u36 36) u91 91) u100 100)⟩,⟨⟨(R u79 Z328 79),(R (R Z6956 u24 24) u88 88),(R u79 Z328 79),(R u79 Z328 79)⟩,Z1873,(R u127 (R Z3263 u111 111) 127),(R (R (R (R Z5017 u36 36) u76 76) u100 100) u112 112)⟩,⟨⟨Z676,(R Z7360 u98 98),Z676,Z676⟩,(R u110 (R u106 Z2381 106) 110),Z3553,(R (R Z5370 u86 86) u96 96)⟩,⟨⟨(R u92 (R u84 Z998 84) 92),(R Z7766 u98 98),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,(R (R Z2694 u100 100) u124 124),Z3829,(R (R Z5750 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6762,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1495,(R Z2987 u26 26),(R (R (R Z4556 u36 36) u100 100) u102 102)⟩,⟨⟨Z390,(R Z7074 u74 74),Z390,Z390⟩,Z1937,Z3324,(R (R Z5128 u36 36) u100 100)⟩,⟨⟨(R u15 Z735 15),(R (R Z7494 u24 24) u88 88),(R u15 Z735 15),(R u15 Z735 15)⟩,(R u113 Z2527 113),Z3616,(R (R Z5417 u86 86) u124 124)⟩,⟨Z1063,Z2753,Z3873,(R (R Z5807 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z6810,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u90 Z1532 90),(R u127 Z3162 127),(R (R (R Z4789 u36 36) u86 86) u100 100)⟩,⟨⟨(R u65 Z449 65),(R (R Z7174 u24 24) u88 88),(R u65 Z449 65),(R u65 Z449 65)⟩,Z2030,Z3418,(R (R (R Z5153 u36 36) u100 100) u112 112)⟩,⟨⟨(R u15 Z760 15),(R (R (R Z7529 u24 24) u88 88) u98 98),(R u15 Z760 15),(R u15 Z760 15)⟩,(R u49 Z2545 49),Z3663,(R (R Z5647 u91 91) u112 112)⟩,⟨Z1095,(R (R Z2804 u86 86) u102 102),(R Z4006 u96 96),(R Z6026 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z6390 u24 24) u88 88),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1235,Z2859,(R Z4266 u86 86)⟩,⟨⟨(R Z295 u102 102),(R (R Z6903 u24 24) u88 88),(R Z295 u102 102),(R Z295 u102 102)⟩,(R u49 (R u1 Z1679 1) 49),(R u63 Z3234 63),(R (R (R (R Z4981 u36 36) u76 76) u91 91) u100 100)⟩,⟨⟨(R u15 Z630 15),(R Z7291 u122 122),(R u15 Z630 15),(R u15 Z630 15)⟩,(R u108 (R u107 Z2223 107) 108),Z3498,(R (R Z5352 u86 86) u96 96)⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R Z7612 u105 105),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,(R u113 Z2632 113),Z3774,(R (R (R Z5714 u36 36) u96 96) u100 100)⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z6716,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,(R Z1366 u28 28),(R Z2910 u88 88),(R (R Z4454 u91 91) u112 112)⟩,⟨⟨(R u79 Z340 79),Z6968,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1913,(R u63 Z3269 63),(R (R Z5051 u76 76) u112 112)⟩,⟨⟨(R Z695 u46 46),(R (R Z7402 u24 24) u88 88),(R Z695 u46 46),(R Z695 u46 46)⟩,(R u63 (R u15 Z2417 15) 63),Z3561,(R (R (R (R Z5378 u36 36) u86 86) u100 100) u112 112)⟩,⟨⟨(R u92 (R u84 Z1005 84) 92),(R Z7852 u122 122),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,(R u49 Z2707 49),Z3842,(R (R (R (R Z5759 u36 36) u100 100) u102 102) u124 124)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z6783 u98 98),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,Z1500,(R u63 Z3025 63),(R (R Z4580 u36 36) u100 100)⟩,⟨⟨(R Z400 u88 88),(R (R (R (R Z7085 u24 24) u74 74) u88 88) u98 98),(R Z400 u88 88),(R Z400 u88 88)⟩,Z1978,Z3352,Z5135⟩,⟨⟨(R u79 Z743 79),(R (R (R Z7512 u24 24) u88 88) u98 98),(R u79 Z743 79),(R u79 Z743 79)⟩,(R u113 Z2531 113),Z3620,(R (R Z5460 u96 96) u112 112)⟩,⟨(R Z1071 u86 86),Z2769,Z3879,(R Z5815 u102 102)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z6817 u122 122),(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1550 u86 86) u96 96),(R u127 Z3166 127),(R (R Z4860 u36 36) u100 100)⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R Z7204 u24 24) u88 88),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,Z2038,Z3451,(R (R Z5163 u102 102) u124 124)⟩,⟨⟨(R u15 Z765 15),(R (R Z7537 u24 24) u88 88),(R u15 Z765 15),(R u15 Z765 15)⟩,(R u49 Z2549 49),Z3697,(R (R Z5659 u96 96) u112 112)⟩,⟨(R Z1100 u24 24),(R u63 Z2811 63),(R Z4034 u112 112),(R (R (R Z6114 u24 24) u74 74) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6438,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u90 Z1268 90),(R Z2883 u24 24),(R (R Z4300 u86 86) u112 112)⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z6917,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,(R Z1735 u36 36),(R u127 Z3249 127),(R (R (R Z5003 u76 76) u96 96) u102 102)⟩,⟨⟨(R u79 Z646 79),(R (R Z7307 u24 24) u88 88),(R u79 Z646 79),(R u79 Z646 79)⟩,Z2295,Z3525,(R (R Z5359 u86 86) u112 112)⟩,⟨⟨Z917,(R Z7695 u98 98),Z917,Z917⟩,(R u113 Z2636 113),Z3800,(R (R Z5720 u96 96) u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6723,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1465,(R u49 Z2921 49),Z4482⟩,⟨⟨(R u79 Z346 79),(R (R Z7000 u98 98) u122 122),(R u79 Z346 79),(R u79 Z346 79)⟩,(R Z1922 u102 102),(R u63 Z3273 63),(R (R Z5079 u86 86) u102 102)⟩,⟨⟨(R u110 Z712 110),(R (R Z7409 u24 24) u88 88),(R u110 Z712 110),(R u110 Z712 110)⟩,(R (R Z2477 u44 44) u46 46),Z3589,(R (R Z5382 u86 86) u102 102)⟩,⟨(R u92 (R u84 Z1016 84) 92),(R u113 Z2732 113),Z3849,(R (R Z5767 u36 36) u100 100)⟩⟩,⟨⟨⟨Z194,(R (R Z6793 u24 24) u88 88),Z194,Z194⟩,Z1508,(R (R Z3094 u28 28) u44 44),(R Z4634 u112 112)⟩,⟨⟨(R Z405 u88 88),(R (R (R Z7093 u24 24) u74 74) u88 88),(R Z405 u88 88),(R Z405 u88 88)⟩,Z2007,Z3380,(R (R Z5139 u96 96) u102 102)⟩,⟨⟨(R u79 Z748 79),(R (R Z7519 u24 24) u88 88),(R u79 Z748 79),(R u79 Z748 79)⟩,(R u113 Z2535 113),Z3637,(R (R (R (R Z5598 u36 36) u91 91) u96 96) u100 100)⟩,⟨Z1081,Z2776,Z3885,(R Z5883 u74 74)⟩⟩,⟨⟨⟨Z247,(R Z6838 u122 122),Z247,Z247⟩,(R u63 (R u15 Z1572 15) 63),Z3190,(R Z4906 u76 76)⟩,⟨⟨(R u15 Z518 15),(R (R Z7208 u24 24) u88 88),(R u15 Z518 15),(R u15 Z518 15)⟩,Z2045,Z3458,(R Z5183 u112 112)⟩,⟨⟨(R u79 Z786 79),(R (R Z7549 u24 24) u88 88),(R u79 Z786 79),(R u79 Z786 79)⟩,(R u113 Z2574 113),Z3739,(R (R Z5667 u36 36) u100 100)⟩,⟨Z1142,(R u63 Z2826 63),(R (R Z4060 u76 76) u86 86),(R (R Z6178 u24 24) u88 88)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15427 ok15427)
