import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s29077 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211591) (lf 57349) (lf 57349)) (node (lf 86441664369572614215221262) (lf 1135043456478969976) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 99739700883462732043010058) (lf 16643981364) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7852679219) (lf 7231952413996934955016) (lf 7852679219) (lf 7852679219))) (node (node (lf 110511187370119) (lf 3277173) (lf 110511187370119) (lf 110511187370119)) (node (lf 15906201741) (lf 8264843990133075312664) (lf 15906201741) (lf 15906201741)) (node (lf 16711950551) (lf 15033172032) (lf 16711950551) (lf 16711950551)) (node (lf 141303956283577) (lf 8560280119092047478796) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12013723795) (lf 1116982327987077144) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136309) (lf 85766202310684) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827031) (lf 138553095848026) (lf 1827031) (lf 1827031)) (node (lf 1007711) (lf 127555295051826) (lf 1007711) (lf 1007711))) (node (node (lf 1269787) (lf 109955995140131) (lf 1269787) (lf 1269787)) (node (lf 11806492703664705601568) (lf 123151745187886) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 9076870068535266164902) (lf 15838576735) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293461) (lf 7305793459875714990136) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1335431) (lf 3195219) (lf 1335431) (lf 1335431)) (node (lf 4362346525) (lf 1008892084880637968) (lf 4362346525) (lf 4362346525)) (node (lf 59928551710733) (lf 1008906378532094006) (lf 59928551710733) (lf 59928551710733)) (node (lf 66528306159669) (lf 8707908112678497615880) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 11476770955) (lf 3359103) (lf 11476770955) (lf 11476770955)) (node (lf 63225475784723) (lf 981868287690702872) (lf 63225475784723) (lf 63225475784723)) (node (lf 67626206978123) (lf 1008916274136842312) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599003) (lf 127553281785876) (lf 16980599003) (lf 16980599003))) (node (node (lf 86321931657349) (lf 963877533110681628) (lf 86321931657349) (lf 86321931657349)) (node (lf 33539064422427) (lf 7379517370382741323804) (lf 33539064422427) (lf 33539064422427)) (node (lf 942183) (lf 9127583752) (lf 942183) (lf 942183)) (node (lf 1958079) (lf 127555966140476) (lf 1958079) (lf 1958079))) (node (node (lf 1286173) (lf 13422362659) (lf 1286173) (lf 1286173)) (node (lf 125907571875973) (lf 14362001454) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315742795) (lf 1098983325056270396) (lf 7315742795) (lf 7315742795)) (node (lf 3211559) (lf 8560181066288524214332) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000343173) (lf 3375457) (lf 10000343173) (lf 10000343173)) (node (lf 1368227) (lf 12214255632) (lf 1368227) (lf 1368227)) (node (lf 8781650092016033906830) (lf 102259682181178) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023543) (lf 127552744914956) (lf 2023543) (lf 2023543))) (node (node (lf 9887797112474035109892) (lf 89620666875920) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 33538661834773) (lf 10201071640) (lf 33538661834773) (lf 33538661834773)) (node (lf 9224371956382669815962) (lf 1117002666804641864) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68726792364093) (lf 8707745989688981749780) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10268893319) (lf 102265520603188) (lf 10268893319) (lf 10268893319)) (node (lf 9224227824150620029082) (lf 1008892084880932892) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990819) (lf 747678908379611156) (lf 1990819) (lf 1990819)) (node (lf 141304157634784) (lf 127556905664586) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 103914386186389) (lf 981897979403911246) (lf 103914386186389) (lf 103914386186389)) (node (lf 113812943986823) (lf 102258876825652) (lf 113812943986823) (lf 113812943986823)) (node (lf 68726792478797) (lf 1044950569250971730) (lf 68726792478797) (lf 68726792478797)) (node (lf 3195187) (lf 9002920942854914785348) (lf 3195187) (lf 3195187)))) (node (node (node (lf 11208351879) (lf 3342697) (lf 11208351879) (lf 11208351879)) (node (lf 1515657) (lf 123151745384464) (lf 1515657) (lf 1515657)) (node (lf 1089990970954113218) (lf 13422362688) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9150697582724241866934) (lf 9002857861673805905932) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 18143082815497) (lf 123156241842192) (lf 18143082815497) (lf 18143082815497)) (node (lf 93696104730989123407757334) (lf 113259898847256) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12839492372788972978204) (lf 138546787516492) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 141304224522429) (lf 134151559610406) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10330428900450345598984) (lf 100066497396790) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16980091067) (lf 10469900316) (lf 16980091067) (lf 16980091067)) (node (lf 1892455) (lf 13154902084) (lf 1892455) (lf 1892455)) (node (lf 3211529) (lf 8707691958588081111082) (lf 3211529) (lf 3211529))) (node (node (lf 8117288054694580748428) (lf 16912769148) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1646791) (lf 1008916274136809524) (lf 1646791) (lf 1646791)) (node (lf 7449927727) (lf 7231790284410349322248) (lf 7449927727) (lf 7449927727)) (node (lf 3277117) (lf 8707908153360427843666) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 548869) (lf 3342663) (lf 548869) (lf 548869)) (node (lf 1564833) (lf 83567178874896) (lf 1564833) (lf 1564833)) (node (lf 129207314800843) (lf 1008926169741606964) (lf 129207314800843) (lf 129207314800843)) (node (lf 7718199347) (lf 7305757404690416893960) (lf 7718199347) (lf 7718199347))) (node (node (lf 13490004101) (lf 3424633) (lf 13490004101) (lf 13490004101)) (node (lf 15906349197) (lf 83567179055128) (lf 15906349197) (lf 15906349197)) (node (lf 16711868569) (lf 981902372551442496) (lf 16711868569) (lf 16711868569)) (node (lf 17249018041) (lf 9003056020057410568204) (lf 17249018041) (lf 17249018041))) (node (node (lf 14161436819) (lf 819744752848519196) (lf 14161436819) (lf 14161436819)) (node (lf 35737953542169) (lf 837755296490618908) (lf 35737953542169) (lf 35737953542169)) (node (lf 1585320401457348640) (lf 16643981424) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 115457138689183988937637950) (lf 107764488110136) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3959644179) (lf 113260637044800) (lf 3959644179) (lf 3959644179)) (node (lf 581699) (lf 102258876825646) (lf 581699) (lf 581699)) (node (lf 66528037642313) (lf 945847187588923430) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490073) (lf 8707746009480191049784) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597579) (lf 3342675) (lf 1597579) (lf 1597579)) (node (lf 6509830169) (lf 376848) (lf 6509830169) (lf 6509830169)) (node (lf 59929625468941) (lf 7896107283534492270646) (lf 59929625468941) (lf 59929625468941)) (node (lf 68727329300533) (lf 6936642381429482881036) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 11476885643) (lf 3539327) (lf 11476885643) (lf 11476885643)) (node (lf 102816619585683) (lf 1134990677303001112) (lf 102816619585683) (lf 102816619585683)) (node (lf 104576584825608357357895706) (lf 113263120072776) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250203) (lf 6789203541226405904404) (lf 16846250203) (lf 16846250203))) (node (node (lf 83572884127876) (lf 1008913529384468508) (lf 83572884127876) (lf 83572884127876)) (node (lf 94902964506261946789871642) (lf 9150404801462079504412) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1892581) (lf 945830694914506760) (lf 1892581) (lf 1892581)) (node (lf 8658067569) (lf 111063828348996) (lf 8658067569) (lf 8658067569))) (node (node (lf 18143888187405) (lf 1117002669690388552) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026930679425286276) (lf 16912449582) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16846266603) (lf 1062957271447494724) (lf 16846266603) (lf 16846266603)) (node (lf 3162411) (lf 9002920938456868274236) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221666949) (lf 3490145) (lf 13221666949) (lf 13221666949)) (node (lf 56628540203047) (lf 12482723856) (lf 56628540203047) (lf 56628540203047)) (node (lf 1835214) (lf 900822185156345914) (lf 1835214) (lf 1835214)) (node (lf 7986896951) (lf 9002776796880513089548) (lf 7986896951) (lf 7986896951))) (node (node (lf 1171471) (lf 13086654480) (lf 1171471) (lf 1171471)) (node (lf 64325524332597) (lf 1116976278525181976) (lf 64325524332597) (lf 64325524332597)) (node (lf 53332555816989) (lf 14630469708) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672121417788) (lf 8707773011286746021908) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14429642899) (lf 426019) (lf 14429642899) (lf 14429642899)) (node (lf 35738222026805) (lf 900805692481929244) (lf 35738222026805) (lf 35738222026805)) (node (lf 7852597349) (lf 945837291984273428) (lf 7852597349) (lf 7852597349)) (node (lf 3219847) (lf 129756465823826) (lf 3219847) (lf 3219847))) (node (node (lf 121508719730843) (lf 14362632278) (lf 121508719730843) (lf 121508719730843)) (node (lf 8486466157489772093634) (lf 102262098051124) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13429734148749317144652) (lf 1062970465587028060) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3375413) (lf 8707908145663846449220) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13356032135) (lf 3260781) (lf 13356032135) (lf 13356032135)) (node (lf 1400875) (lf 16643981328) (lf 1400875) (lf 1400875)) (node (lf 8929206034056095482002) (lf 1135017065582231616) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 70926621122665) (lf 8560172032700990390284) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1224996691971784712) (lf 878287699444989976) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 135802102669463) (lf 136349643374616) (lf 135802102669463) (lf 135802102669463)) (node (lf 139103322218653) (lf 136353267253326) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445872513900345131228) (lf 107763548586026) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10268893333) (lf 981884785264377910) (lf 10268893333) (lf 10268893333)) (node (lf 1564735) (lf 8265105201110486532124) (lf 1564735) (lf 1564735)) (node (lf 7986798663) (lf 13288333382) (lf 7986798663) (lf 7986798663)) (node (lf 3178765) (lf 7231952437086679138354) (lf 3178765) (lf 3178765))) (node (node (lf 8117414157133615890572) (lf 1117010366271782998) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1646789) (lf 622644) (lf 1646789) (lf 1646789)) (node (lf 131407344877774) (lf 93467615510536) (lf 131407344877774) (lf 131407344877774)) (lf 3440961)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293515) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1826971) (lf 1008889885857349648) (lf 1826971) (lf 1826971)) (node (lf 1053955576127045770) (lf 837769590544482358) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16443662515) (lf 8117450172732132589576) (lf 16443662515) (lf 16443662515))) (node (node (lf 1812045835) (lf 3187075) (lf 1812045835) (lf 1812045835)) (node (lf 11142112669538808283150) (lf 1008889885857529880) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16711753881) (lf 123152819290176) (lf 16711753881) (lf 16711753881)) (node (lf 8389615731) (lf 97866467393556) (lf 8389615731) (lf 8389615731))) (node (node (lf 29139004465171) (lf 900827138327379996) (lf 29139004465171) (lf 29139004465171)) (node (lf 11511308765289750364184) (lf 927827290380206108) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1843421) (lf 9298167939321234718810) (lf 1843421) (lf 1843421)) (node (lf 2105567) (lf 127555697705016) (lf 2105567) (lf 2105567))) (node (node (lf 10537361547) (lf 1597504) (lf 10537361547) (lf 10537361547)) (node (lf 1630403) (lf 524334) (lf 1630403) (lf 1630403)) (node (lf 16712016103) (lf 846770194809847850) (lf 16712016103) (lf 16712016103)) (node (lf 3490077) (lf 8707854095871248138296) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1089541) (lf 3359067) (lf 1089541) (lf 1089541)) (node (lf 10805813401) (lf 109955995041808) (lf 10805813401) (lf 10805813401)) (node (lf 13893198023) (lf 1008906378532192310) (lf 13893198023) (lf 13893198023)) (node (lf 139104933028083) (lf 97865930522636) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1155085) (lf 10939293760) (lf 1155085) (lf 1155085)) (node (lf 837769598262853778) (lf 100065759117336) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 138003407855819) (lf 123158724870216) (lf 138003407855819) (lf 138003407855819)) (node (lf 2072701) (lf 9002839851673342902292) (lf 2072701) (lf 2072701))) (node (node (lf 1677910035) (lf 13086654510) (lf 1677910035) (lf 1677910035)) (node (lf 103916399648939) (lf 8264979100320919928860) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876131) (lf 12818939916) (lf 1876131) (lf 1876131)) (node (lf 8658034785) (lf 134153572876356) (lf 8658034785) (lf 8658034785))) (node (node (lf 51131384569869) (lf 622659) (lf 51131384569869) (lf 51131384569869)) (node (lf 47833655336967) (lf 837769590141796404) (lf 47833655336967) (lf 47833655336967)) (node (lf 16040943787) (lf 1044943972181205062) (lf 16040943787) (lf 16040943787)) (node (lf 3309867) (lf 9003002003250161090620) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4764803079) (lf 3195235) (lf 4764803079) (lf 4764803079)) (node (lf 12282290311) (lf 524304) (lf 12282290311) (lf 12282290311)) (node (lf 63227757748243) (lf 1008908577555447866) (lf 63227757748243) (lf 63227757748243)) (node (lf 16712130791) (lf 7231952416195958210572) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301739535) (lf 10939269136) (lf 5301739535) (lf 5301739535)) (node (lf 1499191) (lf 7896107267041817853976) (lf 1499191) (lf 1499191)) (node (lf 68725987057741) (lf 16912449612) (lf 68725987057741) (lf 68725987057741)) (node (lf 139105067180253) (lf 97867675353126) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 7896026202252887867526) (lf 117658683621428) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 68723570860085) (lf 9298059818845317169180) (lf 68723570860085) (lf 68723570860085)) (node (lf 7852564549) (lf 12819152934) (lf 7852564549) (lf 7852564549)) (node (lf 3285391) (lf 134155183489116) (lf 3285391) (lf 3285391))) (node (node (lf 103914654638221) (lf 15033172035) (lf 103914654638221) (lf 103914654638221)) (node (lf 8486466157489704943750) (lf 524340) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980484331) (lf 6936606350433440595976) (lf 16980484331) (lf 16980484331)) (node (lf 3473719) (lf 8560280150977884684358) (lf 3473719) (lf 3473719)))) (node (node (node (lf 40133852209159) (lf 3375473) (lf 40133852209159) (lf 40133852209159)) (node (lf 10994736881380117200906) (lf 1135024762163740688) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12618104422856248573974) (lf 123151745384512) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872528070710259417144) (lf 8117459182130410602508) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5570207763) (lf 89620398735384) (lf 5570207763) (lf 5570207763)) (node (lf 7010591510958326464662) (lf 9150593950447406153752) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1135030266232520860) (lf 8265123242996786741326) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9335178535360133824700) (lf 134151828045866) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 101715631349909) (lf 102265520652346) (lf 101715631349909) (lf 101715631349909)) (node (lf 516143) (lf 9298275991627431346204) (lf 516143) (lf 516143)) (node (lf 16577798375) (lf 14093639762) (lf 16577798375) (lf 16577798375)) (node (lf 3326221) (lf 7231970454783723536440) (lf 3326221) (lf 3326221))) (node (node (lf 778273) (lf 1135026963804553306) (lf 778273) (lf 778273)) (node (lf 1908937) (lf 138546787221556) (lf 1908937) (lf 1908937)) (node (lf 13577380161132323242088) (lf 107761266884616) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3547567)))) (node (node (node (node (lf 1335429) (lf 3457359) (lf 1335429) (lf 1335429)) (node (lf 8191210140627507527822) (lf 837755296490422288) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 59928551710789) (lf 900819985864589366) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846315699) (lf 8707754990291166740488) (lf 16846315699) (lf 16846315699))) (node (node (lf 2885902347) (lf 3416479) (lf 2885902347) (lf 2885902347)) (node (lf 32439284441139) (lf 83567179104280) (lf 32439284441139) (lf 32439284441139)) (node (lf 136353804779672) (lf 138546787516480) (lf 136353804779672) (lf 136353804779672)) (node (lf 8255266875) (lf 108861583835156) (lf 8255266875) (lf 8255266875))) (node (node (lf 10182728842672787832836) (lf 10469269532) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16711622809) (lf 85769423585308) (lf 16711622809) (lf 16711622809)) (node (lf 843877) (lf 1135043453861691504) (lf 843877) (lf 843877)) (node (lf 2056383) (lf 108864268189756) (lf 2056383) (lf 2056383))) (node (node (lf 14698111123) (lf 123151745310784) (lf 14698111123) (lf 14698111123)) (node (lf 11953832472922519257092) (lf 13422362670) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15638241481) (lf 1044936275599810616) (lf 15638241481) (lf 15638241481)) (node (lf 3473695) (lf 8117450201319434911804) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1409392645) (lf 3244381) (lf 1409392645) (lf 1409392645)) (node (lf 1335331) (lf 123151745187856) (lf 1335331) (lf 1335331)) (node (lf 13893165199) (lf 138550679928886) (lf 13893165199) (lf 13893165199)) (node (lf 138555110105330) (lf 108861046964236) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 15944059559941) (lf 119857706909763) (lf 15944059559941) (lf 15944059559941)) (node (lf 8929061901273685835922) (lf 837753097870065688) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029675210) (lf 8043744296414825070664) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 70926889492573) (lf 7305793440084505690132) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 3691175955) (lf 1597486) (lf 3691175955) (lf 3691175955)) (node (lf 138001260109995) (lf 900805692213428252) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990891) (lf 990896930777956364) (lf 1990891) (lf 1990891)) (node (lf 8657838145) (lf 129755660517446) (lf 8657838145) (lf 8657838145))) (node (node (lf 85837127663781805736280076) (lf 123156241842252) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 98531217821732469624815622) (lf 12214255668) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9224444023324234301610) (lf 1044946171204460618) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3457327) (lf 9002902928456405270596) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9597689991) (lf 3342691) (lf 9597689991) (lf 9597689991)) (node (lf 1368201) (lf 13422362640) (lf 1368201) (lf 1368201)) (node (lf 12470512453668770955282) (lf 136351925076026) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577880247) (lf 7231970430594467725324) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892706443) (lf 1597456) (lf 13892706443) (lf 13892706443)) (node (lf 30239992635415) (lf 963853888912982040) (lf 30239992635415) (lf 30239992635415)) (node (lf 12839492374438441861196) (lf 1135026961187029068) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 141304224719069) (lf 108862791794726) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 84626873552489231146975240) (lf 10939662388) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 68723839311901) (lf 113260167282716) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443613413) (lf 12819251250) (lf 16443613413) (lf 16443613413)) (node (lf 3350935) (lf 6936804525309719674918) (lf 3350935) (lf 3350935))) (node (node (lf 121506572181645) (lf 917571) (lf 121506572181645) (lf 121506572181645)) (node (lf 57729259986953) (lf 136347495432244) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584211051) (lf 8559919828922833928200) (lf 7584211051) (lf 7584211051)) (node (lf 3359035) (lf 8560280153176907939914) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9740205138888510980100) (lf 3482023) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1548459) (lf 702645108243398680) (lf 1548459) (lf 1548459)) (node (lf 16577650887) (lf 13825065024) (lf 16577650887) (lf 16577650887)) (node (lf 16712130793) (lf 8560199054298754662412) (lf 16712130793) (lf 16712130793))) (node (node (lf 10134659219) (lf 981874339165716504) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 9298275989428408090648) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778327) (lf 136353804124246) (lf 778327) (lf 778327)) (node (lf 1056879) (lf 108863597101106) (lf 1056879) (lf 1056879))) (node (node (lf 10805780617) (lf 13087752250) (lf 10805780617) (lf 10805780617)) (node (lf 70922862567481) (lf 109955995041838) (lf 70922862567481) (lf 70922862567481)) (node (lf 16040911015) (lf 15570108511) (lf 16040911015) (lf 16040911015)) (node (lf 3490065) (lf 8117414170323392626744) (lf 3490065) (lf 3490065))) (node (node (lf 188431) (lf 1135030262339436640) (lf 188431) (lf 188431)) (node (lf 50033081294923) (lf 1135020364117164084) (lf 50033081294923) (lf 50033081294923)) (node (lf 1657395039200706664) (lf 127552476479496) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3260741))))) (node (node (node (node (node (lf 90117) (lf 3227975) (lf 90117) (lf 90117)) (node (lf 1319067) (lf 702645106632753168) (lf 1319067) (lf 1319067)) (node (lf 99740291179273090748661770) (lf 16912449588) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7986896979) (lf 7305739390291907379208) (lf 7986896979) (lf 7986896979))) (node (node (lf 13490004103) (lf 3309941) (lf 13490004103) (lf 13490004103)) (node (lf 1548429) (lf 702645112269930520) (lf 1548429) (lf 1548429)) (node (lf 15101255833) (lf 917568) (lf 15101255833) (lf 15101255833)) (node (lf 16712114409) (lf 8707854071681992327180) (lf 16712114409) (lf 16712114409))) (node (node (lf 14161207443) (lf 1134996726496591896) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558553) (lf 10469359644) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827023) (lf 15033303136) (lf 1827023) (lf 1827023)) (node (lf 974959) (lf 129754318340146) (lf 974959) (lf 974959))) (node (node (lf 1946378259) (lf 109955995164736) (lf 1946378259) (lf 1946378259)) (node (lf 11806492703664705568800) (lf 138546787024942) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1908841) (lf 16376127604) (lf 1908841) (lf 1908841)) (node (lf 3326229) (lf 7453367412465659838520) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597575) (lf 3227987) (lf 1597575) (lf 1597575)) (node (lf 6509830173) (lf 1116978477548142608) (lf 6509830173) (lf 6509830173)) (node (lf 59929625468997) (lf 100063074844726) (lf 59929625468997) (lf 59929625468997)) (node (lf 68727329415221) (lf 9003056017858387312648) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 13624254603) (lf 3383707) (lf 13624254603) (lf 13624254603)) (node (lf 92487031301390908245950482) (lf 1008889885857579032) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51133398212635) (lf 109958679593032) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980598971) (lf 129752305074196) (lf 16980598971) (lf 16980598971))) (node (node (lf 702645114753925252) (lf 981874339434151964) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 32439015923739) (lf 100066027552796) (lf 32439015923739) (lf 32439015923739)) (node (lf 942187) (lf 747672311309844488) (lf 942187) (lf 942187)) (node (lf 9445859000902036996286) (lf 129754989428796) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 15944730714125) (lf 13423108168) (lf 15944730714125) (lf 15944730714125)) (node (lf 125357748953282) (lf 15033172014) (lf 125357748953282) (lf 125357748953282)) (node (lf 7315742763) (lf 1098981670956818492) (lf 7315742763) (lf 7315742763)) (node (lf 3227943) (lf 9002902924058358759484) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221568645) (lf 3408225) (lf 13221568645) (lf 13221568645)) (node (lf 1400995) (lf 100063074762768) (lf 1400995) (lf 1400995)) (node (lf 15101190345) (lf 12482773050) (lf 15101190345) (lf 15101190345)) (node (lf 8121147479) (lf 129751768203276) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537246859) (lf 107212852920336) (lf 10537246859) (lf 10537246859)) (node (lf 64325524299827) (lf 981868287690801176) (lf 64325524299827) (lf 64325524299827)) (node (lf 1810525) (lf 13825065036) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419804) (lf 8117459186528457113620) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12282175639) (lf 10939269172) (lf 12282175639) (lf 12282175639)) (node (lf 9224227824150619963546) (lf 85769423683612) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8929278100447367282850) (lf 801722103908155412) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162371) (lf 129755928952906) (lf 3162371) (lf 3162371))) (node (node (lf 121506572230805) (lf 113260637323342) (lf 121506572230805) (lf 121506572230805)) (node (lf 127008023109831) (lf 900822184887795764) (lf 127008023109831) (lf 127008023109831)) (node (lf 68727060930661) (lf 1062964968028889170) (lf 68727060930661) (lf 68727060930661)) (node (lf 3227955) (lf 8117513256112264724548) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13355835527) (lf 3178861) (lf 13355835527) (lf 13355835527)) (node (lf 1908921) (lf 13825064976) (lf 1908921) (lf 1908921)) (node (lf 981902380672499858) (lf 1008916274136809536) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2039929) (lf 7305793435686459179020) (lf 2039929) (lf 2039929))) (node (node (lf 10035172900632860393480) (lf 10939662352) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 101717107957927) (lf 119856968712216) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103322218715) (lf 117661569302606) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104664527069) (lf 97867943788586) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10330428900450345582600) (lf 100066497495094) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 139100906021021) (lf 136349911810076) (lf 139100906021021) (lf 139100906021021)) (node (lf 7449944167) (lf 13154115652) (lf 7449944167) (lf 7449944167)) (node (lf 3227913) (lf 9002857878166480322602) (lf 3227913) (lf 3227913))) (node (node (lf 8117414157133615939732) (lf 16913031292) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15638012103) (lf 109958679560244) (lf 15638012103) (lf 15638012103)) (node (lf 7449731119) (lf 7305577260705321746440) (lf 7449731119) (lf 7449731119)) (node (lf 3350935) (lf 8707908158857985982556) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 90119) (lf 3162443) (lf 90119) (lf 90119)) (node (lf 1269911) (lf 900803493189845008) (lf 1269911) (lf 1269911)) (node (lf 120410416439435) (lf 123152819290164) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577896691) (lf 8117414143935113560072) (lf 16577896691) (lf 16577896691))) (node (node (lf 13490135177) (lf 3449251) (lf 13490135177) (lf 13490135177)) (node (lf 129754989936780) (lf 900803493190025240) (lf 129754989936780) (lf 129754989936780)) (node (lf 16711950537) (lf 1008923970718318656) (lf 16711950537) (lf 16711950537)) (node (lf 16712016057) (lf 9003074034455920082956) (lf 16712016057) (lf 16712016057))) (node (node (lf 7748434236364146507923) (lf 878301993364799516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023605) (lf 85766202359836) (lf 66524816023605) (lf 66524816023605)) (node (lf 12987084341976450695200) (lf 16912449648) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105595) (lf 108863999754296) (lf 2105595) (lf 2105595))) (node (node (lf 6107389979) (lf 524323) (lf 6107389979) (lf 6107389979)) (node (lf 614467) (lf 12482723886) (lf 614467) (lf 614467)) (node (lf 13282160193960349040712) (lf 990883183862710310) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3244315) (lf 8560181064089500958776) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335443) (lf 3359063) (lf 1335443) (lf 1335443)) (node (lf 4362346513) (lf 136347495284752) (lf 4362346513) (lf 4362346513)) (node (lf 1695823) (lf 9150485880549023481910) (lf 1695823) (lf 1695823)) (node (lf 13724936103172250681444) (lf 8117234002149041668108) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13624369291) (lf 107212852977692) (lf 13624369291) (lf 13624369291)) (node (lf 133603213631667) (lf 819738699360550936) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510733439179) (lf 7896134315027861192776) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250171) (lf 6936777493816350752788) (lf 16846250171) (lf 16846250171))) (node (node (lf 85771907383428) (lf 89620667564060) (lf 85771907383428) (lf 85771907383428)) (node (lf 94905178124558541550665770) (lf 837755296893321244) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1925349) (lf 990866691188293640) (lf 1925349) (lf 1925349)) (node (lf 8658067553) (lf 120959433146436) (lf 8658067553) (lf 8658067553))) (node (node (lf 33537050976269) (lf 113260637044812) (lf 33537050976269) (lf 33537050976269)) (node (lf 125357547602052) (lf 1117015860944044078) (lf 125357547602052) (lf 125357547602052)) (node (lf 15906726091) (lf 909835982755938374) (lf 15906726091) (lf 15906726091)) (node (lf 3195179) (lf 9002956967253887303740) (lf 3195179) (lf 3195179)))) (node (node (node (lf 882786900221427845) (lf 3514795) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 10846928735012479320070) (lf 1116994970222805008) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15034073288) (lf 109963645616186) (lf 15034073288) (lf 15034073288)) (node (lf 7986798679) (lf 6789203536828359393292) (lf 7986798679) (lf 7986798679))) (node (node (lf 1140973579) (lf 100066497314832) (lf 1140973579) (lf 1140973579)) (node (lf 64325255864341) (lf 1134990677303099416) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725718605901) (lf 15033172044) (lf 68725718605901) (lf 68725718605901)) (node (lf 139105067245805) (lf 8560280123490093989908) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12282159239) (lf 1335348) (lf 12282159239) (lf 12282159239)) (node (lf 35738222026781) (lf 109961632350236) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047258181) (lf 990873288258060308) (lf 7047258181) (lf 7047258181)) (node (lf 3227907) (lf 134154512400466) (lf 3227907) (lf 3227907))) (node (node (lf 88521223348365) (lf 14362894422) (lf 88521223348365) (lf 88521223348365)) (node (lf 7896134315035445444742) (lf 1135009369000722484) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13429788193594314408012) (lf 1062977062656868447) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3359031) (lf 9003056050843736145988) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7305658333200028598407) (lf 3309933) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 32438747488267) (lf 16912449552) (lf 32438747488267) (lf 32438747488267)) (node (lf 1761367) (lf 622656) (lf 1761367) (lf 1761367)) (node (lf 66528306077753) (lf 8707745985290935238668) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1224996691971768328) (lf 107212584632344) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 100617327796375) (lf 138548666662936) (lf 100617327796375) (lf 100617327796375)) (node (lf 138553499295962) (lf 138552290541646) (lf 138553499295962) (lf 138553499295962)) (node (lf 9445872513900345131196) (lf 108863060230186) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10268893321) (lf 100066497790006) (lf 10268893321) (lf 10268893321)) (node (lf 532543) (lf 1008892085954936860) (lf 532543) (lf 532543)) (node (lf 7986798631) (lf 13557555274) (lf 7986798631) (lf 7986798631)) (node (lf 3195149) (lf 8707691962986127622194) (lf 3195149) (lf 3195149))) (node (node (lf 270363) (lf 1135024764781297750) (lf 270363) (lf 270363)) (node (lf 15638012101) (lf 119852807847988) (lf 15638012101) (lf 15638012101)) (node (lf 62129856946281) (lf 97865662087176) (lf 62129856946281) (lf 62129856946281)) (lf 3473729)))) (node (node (node (node (lf 1106053) (lf 3342667) (lf 1106053) (lf 1106053)) (node (lf 1237135) (lf 1116976278524854288) (lf 1237135) (lf 1237135)) (node (lf 1053962173196812426) (lf 7379535399074901999670) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577880275) (lf 8707745983091911983112) (lf 16577880275) (lf 16577880275))) (node (node (lf 2885787659) (lf 3219847) (lf 2885787659) (lf 2885787659)) (node (lf 11142328850567594852366) (lf 1116976278525034520) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 136354475983048) (lf 1117015860944044096) (lf 136354475983048) (lf 136354475983048)) (node (lf 8389615707) (lf 101165002326036) (lf 8389615707) (lf 8389615707))) (node (node (lf 29139004497941) (lf 89620667269148) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416639129) (lf 10469408796) (lf 12416639129) (lf 12416639129)) (node (lf 15101304993) (lf 9298276025712291807322) (lf 15101304993) (lf 15101304993)) (node (lf 2105535) (lf 129754720993336) (lf 2105535) (lf 2105535))) (node (node (lf 12550643867) (lf 119857706909760) (lf 12550643867) (lf 12550643867)) (node (lf 1663171) (lf 123151745286190) (lf 1663171) (lf 1663171)) (node (lf 15638257865) (lf 860290894866645042) (lf 15638257865) (lf 15638257865)) (node (lf 3522845) (lf 8707908139066776682552) (lf 3522845) (lf 3522845)))) (node (node (node (lf 872488965) (lf 3391835) (lf 872488965) (lf 872488965)) (node (lf 15100813469) (lf 5100699664) (lf 15100813469) (lf 15100813469)) (node (lf 16040714443) (lf 123157516910646) (lf 16040714443) (lf 16040714443)) (node (lf 139104933028069) (lf 101164465455116) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 15944059559947) (lf 10939367491) (lf 15944059559947) (lf 15944059559947)) (node (lf 1089973376620322978) (lf 8264961083723387158552) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 120410684874907) (lf 13422690376) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727732084845) (lf 7231970434992514236436) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1677910023) (lf 107214597963822) (lf 1677910023) (lf 1677910023)) (node (lf 103916399648923) (lf 837755300114546716) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925351) (lf 9396019212) (lf 1925351) (lf 1925351)) (node (lf 8658034753) (lf 111063962566726) (lf 8658034753) (lf 8658034753))) (node (node (lf 85835946946058649289785356) (lf 1597516) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 98531217821735768226848834) (lf 100059853537332) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16846250187) (lf 1062958370959122502) (lf 16846250187) (lf 16846250187)) (node (lf 3326251) (lf 7453376426261984362564) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2617368583) (lf 3228003) (lf 2617368583) (lf 2617368583)) (node (lf 15503646887) (lf 123151745286160) (lf 15503646887) (lf 15503646887)) (node (lf 12470512453668972421186) (lf 1135009369000869946) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712130775) (lf 7453313345080875483148) (lf 16712130775) (lf 16712130775))) (node (node (lf 3154239499) (lf 10939367440) (lf 3154239499) (lf 3154239499)) (node (lf 31339772796967) (lf 900803495874592792) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555702301) (lf 981902372551442508) (lf 53332555702301) (lf 53332555702301)) (node (lf 139105067180221) (lf 101166210285606) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1253401) (lf 117660831105076) (lf 1253401) (lf 1253401)) (node (lf 68723570860061) (lf 10469605404) (lf 68723570860061) (lf 68723570860061)) (node (lf 15906709733) (lf 11140849702) (lf 15906709733) (lf 15906709733)) (node (lf 3293443) (lf 129757942218856) (lf 3293443) (lf 3293443))) (node (node (lf 121506840682637) (lf 15033983072) (lf 121506840682637) (lf 121506840682637)) (node (lf 1646665) (lf 119852807749684) (lf 1646665) (lf 1646665)) (node (lf 16980484325) (lf 7231754255613330292744) (lf 16980484325) (lf 16980484325)) (node (lf 3506487) (lf 8707908146763358076998) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13745036271621) (lf 3408241) (lf 13745036271621) (lf 13745036271621)) (node (lf 12550758539) (lf 1117015860944044048) (lf 12550758539) (lf 12550758539)) (node (lf 14430134471) (lf 7516815424) (lf 14430134471) (lf 14430134471)) (node (lf 136905775554793) (lf 8560181039900245147660) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3422773267) (lf 83567380529176) (lf 3422773267) (lf 3422773267)) (node (lf 9076653869361651925158) (lf 9298167903037351002136) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138553499295900) (lf 9150593980134220103758) (lf 138553499295900) (lf 138553499295900)) (node (lf 9445872510601273245884) (lf 101167015591986) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10805780629) (lf 102265520750650) (lf 10805780629) (lf 10805780629)) (node (lf 1564859) (lf 100059182432302) (lf 1564859) (lf 1564859)) (node (lf 15638257863) (lf 14765514844) (lf 15638257863) (lf 15638257863)) (node (lf 3375377) (lf 7305757431078695960632) (lf 3375377) (lf 3375377))) (node (node (lf 221207) (lf 123156241973344) (lf 221207) (lf 221207)) (node (lf 1646729) (lf 13825065012) (lf 1646729) (lf 1646729)) (node (lf 1657386792662171752) (lf 108860778528776) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3178821)))) (node (node (node (node (lf 1597573) (lf 3490127) (lf 1597573) (lf 1597573)) (node (lf 1318945) (lf 85766202163216) (lf 1318945) (lf 1318945)) (node (lf 42336231399437) (lf 100060658925622) (lf 42336231399437) (lf 42336231399437)) (node (lf 16309182643) (lf 9002902895471056437256) (lf 16309182643) (lf 16309182643))) (node (node (lf 5033517067) (lf 3441021) (lf 5033517067) (lf 5033517067)) (node (lf 30240126951443) (lf 900803493190074392) (lf 30240126951443) (lf 30240126951443)) (node (lf 136354475868312) (lf 1135043453861691456) (lf 136354475868312) (lf 136354475868312)) (node (lf 8255135803) (lf 111060607123476) (lf 8255135803) (lf 8255135803))) (node (node (lf 10182836929063844724740) (lf 10940022812) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 136351858475160) (lf 1134992876326256668) (lf 136351858475160) (lf 136351858475160)) (node (lf 876645) (lf 1564767) (lf 876645) (lf 876645)) (node (lf 2023663) (lf 111063291478076) (lf 2023663) (lf 2023663))) (node (node (lf 12550627467) (lf 10939662400) (lf 12550627467) (lf 12550627467)) (node (lf 97926681079912863791333380) (lf 622638) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16712016073) (lf 1098983324787834936) (lf 16712016073) (lf 16712016073)) (node (lf 3490079) (lf 8560172059089269456956) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630618117) (lf 3277149) (lf 4630618117) (lf 4630618117)) (node (lf 319523) (lf 7516618768) (lf 319523) (lf 319523)) (node (lf 16040714383) (lf 8265123229802647207990) (lf 16040714383) (lf 16040714383)) (node (lf 136355885498596) (lf 111060070252556) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 42332338626565) (lf 136350381572163) (lf 42332338626565) (lf 42332338626565)) (node (lf 33538930286643) (lf 837753098675372056) (lf 33538930286643) (lf 33538930286643)) (node (lf 8191345281055680184474) (lf 8265105225299742343240) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366109) (lf 7453367392674450538516) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5838659603) (lf 117660831105070) (lf 5838659603) (lf 5838659603)) (node (lf 138001260109979) (lf 85767007764508) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925315) (lf 1062954524816015372) (lf 1925315) (lf 1925315)) (node (lf 17249050873) (lf 134153707094086) (lf 17249050873) (lf 17249050873))) (node (node (lf 85837127663780156267462668) (lf 136350381572172) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 98531217821735768159698950) (lf 1008906378532012084) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941613) (lf 1062960575552520266) (lf 1941613) (lf 1941613)) (node (lf 3506479) (lf 8117477227315245695044) (lf 3506479) (lf 3506479)))) (node (node (node (lf 10134560903) (lf 3178857) (lf 10134560903) (lf 10134560903)) (node (lf 1908903) (lf 1008916274136809488) (lf 1908903) (lf 1908903)) (node (lf 102158438020456222074355730) (lf 138550948364346) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577781975) (lf 7453331359479384997900) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892706439) (lf 117658683621392) (lf 13892706439) (lf 13892706439)) (node (lf 65424633258023) (lf 1008889885857775640) (lf 65424633258023) (lf 65424633258023)) (node (lf 12839366271999406604316) (lf 123152819290188) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 141304224719037) (lf 120957419880486) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10330320810210796666888) (lf 138549404860468) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 68723570810909) (lf 8265069172313467502620) (lf 68723570810909) (lf 68723570810909)) (node (lf 15906676933) (lf 12819300408) (lf 15906676933) (lf 15906676933)) (node (lf 3482023) (lf 9002857875967457067046) (lf 3482023) (lf 3482023))) (node (node (lf 121508719730837) (lf 1597552) (lf 121508719730837) (lf 121508719730837)) (node (lf 57729259970569) (lf 138546787123252) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584211047) (lf 9002641686692668473352) (lf 7584211047) (lf 7584211047)) (node (lf 3391803) (lf 8707854105766852788298) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9740205143286557491204) (lf 3506545) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1400973) (lf 6715317487938654404632) (lf 1400973) (lf 1400973)) (node (lf 14430036119) (lf 1008919572671742016) (lf 14430036119) (lf 14430036119)) (node (lf 16712130745) (lf 8707773006888699510796) (lf 16712130745) (lf 16712130745))) (node (node (lf 10403094675) (lf 1008913529116033048) (lf 10403094675) (lf 10403094675)) (node (lf 1515577) (lf 85765397004316) (lf 1515577) (lf 1515577)) (node (lf 778319) (lf 123159932829786) (lf 778319) (lf 778319)) (node (lf 1056863) (lf 111062620389426) (lf 1056863) (lf 1056863))) (node (node (lf 12416458905) (lf 102265521045562) (lf 12416458905) (lf 12416458905)) (node (lf 11806208975238779568160) (lf 5100699694) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16577781959) (lf 15571083368) (lf 16577781959) (lf 16577781959)) (node (lf 3522833) (lf 8560136028093227171896) (lf 3522833) (lf 3522833))) (node (node (lf 778263) (lf 136350381572208) (lf 778263) (lf 778263)) (node (lf 58829979639883) (lf 14630469684) (lf 58829979639883) (lf 58829979639883)) (node (lf 1990771) (lf 129751499767816) (lf 1990771) (lf 1990771)) (lf 3293509))))) (node (node (node (node (node (lf 155653) (lf 3260743) (lf 155653) (lf 155653)) (node (lf 1319063) (lf 83566373568528) (lf 1319063) (lf 1319063)) (node (lf 99740291233316286277107722) (lf 1008923970718318644) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7986896947) (lf 8560117987306438590472) (lf 7986896947) (lf 7986896947))) (node (node (lf 10268778629) (lf 3342709) (lf 10268778629) (lf 10268778629)) (node (lf 1941693) (lf 9150287705672744402968) (lf 1941693) (lf 1941693)) (node (lf 16711868617) (lf 16643981376) (lf 16711868617) (lf 16711868617)) (node (lf 16712114361) (lf 9003001976861882023948) (lf 16712114361) (lf 16712114361))) (node (node (lf 12013756563) (lf 107212853067804) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023607) (lf 1134992876326207516) (lf 66524816023607) (lf 66524816023607)) (node (lf 1843297) (lf 136354475212896) (lf 1843297) (lf 1843297)) (node (lf 974943) (lf 134152364916786) (lf 974943) (lf 974943))) (node (node (lf 3959660571) (lf 10939367488) (lf 3959660571) (lf 3959660571)) (node (lf 1597507) (lf 100059853537326) (lf 1597507) (lf 1597507)) (node (lf 66528037642343) (lf 16375513183) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424537) (lf 8117450199120411656248) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1204363) (lf 3277139) (lf 1204363) (lf 1204363)) (node (lf 2214797329) (lf 1134992876326060048) (lf 2214797329) (lf 2214797329)) (node (lf 51132458639373) (lf 1116992771199598646) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727597867061) (lf 81373255860236) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11476787339) (lf 3473791) (lf 11476787339) (lf 11476787339)) (node (lf 92487031319405306755432466) (lf 83570400329752) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 67626072694811) (lf 1117002666804346952) (lf 67626072694811) (lf 67626072694811)) (node (lf 16846315739) (lf 134150351650836) (lf 16846315739) (lf 16846315739))) (node (node (lf 702645114753925252) (lf 1008892084880695324) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 67623924949035) (lf 8264961085922410414108) (lf 67623924949035) (lf 67623924949035)) (node (lf 876611) (lf 860290892048072712) (lf 876611) (lf 876611)) (node (lf 2105473) (lf 134153036005436) (lf 2105473) (lf 2105473))) (node (node (lf 33537051025429) (lf 13423370312) (lf 33537051025429) (lf 33537051025429)) (node (lf 109964384813188) (lf 917550) (lf 109964384813188) (lf 109964384813188)) (node (lf 7181262891) (lf 945863680263340100) (lf 7181262891) (lf 7181262891)) (node (lf 3309863) (lf 8117477222917199183932) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000375941) (lf 3440993) (lf 10000375941) (lf 10000375941)) (node (lf 1466531) (lf 1116992771199516688) (lf 1466531) (lf 1466531)) (node (lf 15034073288) (lf 1008908577555349562) (lf 15034073288) (lf 15034073288)) (node (lf 8121147447) (lf 134149814779916) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537246853) (lf 13086605328) (lf 10537246853) (lf 10537246853)) (node (lf 64324987412501) (lf 1008889885857677336) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332555817037) (lf 981897974504865868) (lf 53332555817037) (lf 53332555817037)) (node (lf 114852675792889672658419772) (lf 8560181044298291658772) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14429659287) (lf 109964249595956) (lf 14429659287) (lf 14429659287)) (node (lf 9224227823600260169882) (lf 1116978477548437532) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876069) (lf 891794096455729172) (lf 1876069) (lf 1876069)) (node (lf 3187075) (lf 134153975529546) (lf 3187075) (lf 3187075))) (node (node (lf 103914386186381) (lf 113262784806990) (lf 103914386186381) (lf 103914386186381)) (node (lf 118211393151111) (lf 12482723892) (lf 118211393151111) (lf 118211393151111)) (node (lf 62129722662989) (lf 1044956066809110620) (lf 62129722662989) (lf 62129722662989)) (node (lf 3309875) (lf 8560280149878373056580) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11208417415) (lf 3195245) (lf 11208417415) (lf 11208417415)) (node (lf 1908873) (lf 15033171984) (lf 1908873) (lf 1908873)) (node (lf 1089988771729391762) (lf 109958679560256) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528440393833) (lf 7453367388276404027404) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1224988445433233416) (lf 136350381572112) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 101717107957911) (lf 123155503644696) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709890977949) (lf 119860592590926) (lf 123709890977949) (lf 123709890977949)) (node (lf 139104664527037) (lf 101166478721066) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 84122774184073) (lf 12215148598) (lf 84122774184073) (lf 84122774184073)) (node (lf 16980091037) (lf 138548935098396) (lf 16980091037) (lf 16980091037)) (node (lf 7047274567) (lf 14966882372) (lf 7047274567) (lf 7047274567)) (node (lf 3293449) (lf 9002920928561263624234) (lf 3293449) (lf 3293449))) (node (node (lf 8117414157133615939724) (lf 981902377450422358) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 13490512009) (lf 1135017065582231604) (lf 13490512009) (lf 13490512009)) (node (lf 16040943823) (lf 8117233999950018412552) (lf 16040943823) (lf 16040943823)) (lf 3375425)))) (node (node (node (node (lf 155655) (lf 3244363) (lf 155655) (lf 155655)) (node (lf 1269903) (lf 83567984181264) (lf 1269903) (lf 1269903)) (node (lf 1053962173398212802) (lf 1135030259721961524) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846332147) (lf 8560136001704948105224) (lf 16846332147) (lf 16846332147))) (node (node (lf 900803497552822404) (lf 3506553) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 25841409253391) (lf 83567984361496) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101141145) (lf 1135024762163740736) (lf 15101141145) (lf 15101141145)) (node (lf 9445854497302812360888) (lf 91269397528596) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1220629) (lf 837759151358033948) (lf 1220629) (lf 1220629)) (node (lf 66524279119897) (lf 900805692213329948) (lf 66524279119897) (lf 66524279119897)) (node (lf 12987084341976450695200) (lf 138555109113976) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105591) (lf 111063023042616) (lf 2105591) (lf 2105591))) (node (node (lf 85232590957988797898440714) (lf 1335360) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 680003) (lf 109955995140142) (lf 680003) (lf 680003)) (node (lf 13282196222757368004680) (lf 1044926379995160614) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3391773) (lf 8117477220718175928376) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597587) (lf 3424599) (lf 1597587) (lf 1597587)) (node (lf 6509830161) (lf 100059182432272) (lf 6509830161) (lf 6509830161)) (node (lf 12322920488879339945998) (lf 12214435894) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13724918087124272316468) (lf 91268860657676) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 13624500363) (lf 89620667195420) (lf 13624500363) (lf 13624500363)) (node (lf 133602945163411) (lf 7379517368183718068248) (lf 133602945163411) (lf 133602945163411)) (node (lf 138003542139083) (lf 117661166649416) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846119099) (lf 6936804515414115024916) (lf 16846119099) (lf 16846119099))) (node (node (lf 85772108734596) (lf 1116982328255512604) (lf 85772108734596) (lf 85772108734596)) (node (lf 94905178124558541550665754) (lf 7379535384781250838556) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990885) (lf 1044909887320743944) (lf 1990885) (lf 1990885)) (node (lf 8658067521) (lf 127556503011396) (lf 8658067521) (lf 8658067521))) (node (node (lf 51129237020685) (lf 622627) (lf 51129237020685) (lf 51129237020685)) (node (lf 47834058006599) (lf 1135030259721961518) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906726059) (lf 945864779774967878) (lf 15906726059) (lf 15906726059)) (node (lf 3244331) (lf 8560280145480326545468) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1543577607) (lf 3539297) (lf 1543577607) (lf 1543577607)) (node (lf 10847144907794593103878) (lf 109955995140112) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1835208) (lf 9298059835337991585850) (lf 1835208) (lf 1835208)) (node (lf 7986667575) (lf 6936777489418304241676) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140973575) (lf 107214597963792) (lf 1140973575) (lf 1140973575)) (node (lf 64325524299797) (lf 900803493458673688) (lf 64325524299797) (lf 64325524299797)) (node (lf 51133398229021) (lf 917580) (lf 51133398229021) (lf 51133398229021)) (node (lf 139105067245789) (lf 8707854076080038838292) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14429642887) (lf 548916) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311931) (lf 8265042150715703230492) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852630117) (lf 1044916484390510612) (lf 7852630117) (lf 7852630117)) (node (lf 3252619) (lf 127558113624156) (lf 3252619) (lf 3252619))) (node (node (lf 103914654638229) (lf 14631329882) (lf 103914654638229) (lf 103914654638229)) (node (lf 8486430125394151096454) (lf 109955995140148) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13429788191944845590604) (lf 5460866824533992112136) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3408183) (lf 9003074065242245660740) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1122313) (lf 3342701) (lf 1122313) (lf 1122313)) (node (lf 58827831894059) (lf 981902372551442448) (lf 58827831894059) (lf 58827831894059)) (node (lf 12617996332616565440534) (lf 117653516156992) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 13872528070710259515496) (lf 9002893890470824935436) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1204243) (lf 107212584681496) (lf 1204243) (lf 1204243)) (node (lf 135801968418983) (lf 9298140881439586730008) (lf 135801968418983) (lf 135801968418983)) (node (lf 123160135155868) (lf 8043744299713359953998) (lf 123160135155868) (lf 123160135155868)) (node (lf 9445872513900345000124) (lf 120957688315946) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12416393367) (lf 1116992774085738550) (lf 12416393367) (lf 12416393367)) (node (lf 516155) (lf 9150593952646429409308) (lf 516155) (lf 516155)) (node (lf 6912794663) (lf 13556768842) (lf 6912794663) (lf 6912794663)) (node (lf 3244301) (lf 9002839868166017318962) (lf 3244301) (lf 3244301))) (node (node (lf 270359) (lf 119857707090010) (lf 270359) (lf 270359)) (node (lf 13490495625) (lf 123151745384500) (lf 13490495625) (lf 13490495625)) (node (lf 70926084186217) (lf 101164197019656) (lf 70926084186217) (lf 70926084186217)) (lf 3506497)))) (node (node (node (node (lf 1138821) (lf 3359055) (lf 1138821) (lf 1138821)) (node (lf 1564823) (lf 85765396856848) (lf 1564823) (lf 1564823)) (node (lf 8634058124478159274122) (lf 837769591349788726) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880243) (lf 9002893888271801679880) (lf 16577880243) (lf 16577880243))) (node (node (lf 5033271307) (lf 3375485) (lf 5033271307) (lf 5033271307)) (node (lf 11142328850567594819598) (lf 819738698689445912) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 123159665246360) (lf 1135030259721961536) (lf 123159665246360) (lf 123159665246360)) (node (lf 8389615675) (lf 103364025614356) (lf 8389615675) (lf 8389615675))) (node (node (lf 29139004465157) (lf 107212853313564) (lf 29139004465157) (lf 29139004465157)) (node (lf 16711622839) (lf 963856087936040988) (lf 16711622839) (lf 16711622839)) (node (lf 2105569) (lf 1117015860944175200) (lf 2105569) (lf 2105569)) (node (lf 2056439) (lf 134152767569976) (lf 2056439) (lf 2056439))) (node (node (lf 14698127515) (lf 123151745286179) (lf 14698127515) (lf 14698127515)) (node (lf 1728707) (lf 136347495432238) (lf 1728707) (lf 1728707)) (node (lf 136904835899593) (lf 1062947375842844722) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359007) (lf 7305793462074738245692) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409359877) (lf 3490139) (lf 1409359877) (lf 1409359877)) (node (lf 15100813465) (lf 426000) (lf 15100813465) (lf 15100813465)) (node (lf 13893197967) (lf 12214730806) (lf 13893197967) (lf 13893197967)) (node (lf 1135043461982863588) (lf 103363488743436) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 42332338626571) (lf 113260637044803) (lf 42332338626571) (lf 42332338626571)) (node (lf 1089971177395601554) (lf 819738702581776408) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 138003407855771) (lf 136352864600136) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727732019293) (lf 8560136008302017871892) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 3691192343) (lf 113262784528430) (lf 3691192343) (lf 3691192343)) (node (lf 138001394393267) (lf 9150422815860589019164) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990887) (lf 846753702135431180) (lf 1990887) (lf 1990887)) (node (lf 8657969249) (lf 120959567364166) (lf 8657969249) (lf 8657969249))) (node (node (lf 85837127537679366701088780) (lf 119857706909772) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 98530627489893313900199942) (lf 900819985864507444) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16846250155) (lf 945866978798223434) (lf 16846250155) (lf 16846250155)) (node (lf 3359023) (lf 8117459212916736180292) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617434119) (lf 3260771) (lf 2617434119) (lf 2617434119)) (node (lf 1035927981061849222) (lf 136347495432208) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12470404365078690807826) (lf 123157785346106) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712130743) (lf 8117396131735627300876) (lf 16712130743) (lf 16712130743))) (node (node (lf 3154239495) (lf 113260637044752) (lf 3154239495) (lf 3154239495)) (node (lf 31339772698647) (lf 9298059816646293913624) (lf 31339772698647) (lf 31339772698647)) (node (lf 68725987057693) (lf 1008923970718318668) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067049149) (lf 103365233573926) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 13745439023113) (lf 119857706909748) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738221977629) (lf 1008892084881031196) (lf 35738221977629) (lf 35738221977629)) (node (lf 16443580645) (lf 12819185706) (lf 16443580645) (lf 16443580645)) (node (lf 3318163) (lf 134155988795496) (lf 3318163) (lf 3318163))) (node (node (lf 121508719763613) (lf 917539) (lf 121508719763613) (lf 121508719763613)) (node (lf 57729259987013) (lf 123151745286196) (lf 57729259987013) (lf 57729259987013)) (node (lf 138554371817700) (lf 7305541231908302716936) (lf 138554371817700) (lf 138554371817700)) (node (lf 3178809) (lf 9003056051943247773766) (lf 3178809) (lf 3178809)))) (node (node (node (lf 40133315338245) (lf 3441009) (lf 40133315338245) (lf 40133315338245)) (node (lf 15772115115) (lf 1135030259721961488) (lf 15772115115) (lf 15772115115)) (node (lf 16577650899) (lf 136347495530560) (lf 16577650899) (lf 16577650899)) (node (lf 16712130805) (lf 9002902897670079692812) (lf 16712130805) (lf 16712130805))) (node (node (lf 5570256915) (lf 10939990040) (lf 5570256915) (lf 5570256915)) (node (lf 9076653869361651925142) (lf 1116976278525575192) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794719) (lf 123159664394326) (lf 794719) (lf 794719)) (node (lf 1056891) (lf 103366038880306) (lf 1056891) (lf 1056891))) (node (node (lf 10268876937) (lf 927843788759089210) (lf 10268876937) (lf 10268876937)) (node (lf 1564855) (lf 102258474123310) (lf 1564855) (lf 1564855)) (node (lf 15638257831) (lf 14764728412) (lf 15638257831) (lf 15638257831)) (node (lf 3440913) (lf 7453331383668640809016) (lf 3440913) (lf 3440913))) (node (node (lf 221199) (lf 123158389456992) (lf 221199) (lf 221199)) (node (lf 15638012041) (lf 1008919572671742004) (lf 15638012041) (lf 15638012041)) (node (lf 1657395039200723052) (lf 111059801817096) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3195205)))) (node (node (node (node (lf 1138823) (lf 3539279) (lf 1138823) (lf 1138823)) (node (lf 2214830105) (lf 900805692213133328) (lf 2214830105) (lf 2214830105)) (node (lf 59929625469003) (lf 12214337590) (lf 59929625469003) (lf 59929625469003)) (node (lf 9224480056519836713138) (lf 8707809033486695284744) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9597722763) (lf 3506557) (lf 9597722763) (lf 9597722763)) (node (lf 63225610018867) (lf 83567984410648) (lf 63225610018867) (lf 63225610018867)) (node (lf 1794139) (lf 13422395464) (lf 1794139) (lf 1794139)) (node (lf 16980599027) (lf 115458653700116) (lf 16980599027) (lf 16980599027))) (node (node (lf 10182836931262867980292) (lf 10469531676) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1531963) (lf 6863008536317934354460) (lf 1531963) (lf 1531963)) (node (lf 942181) (lf 666607518017028104) (lf 942181) (lf 942181)) (node (lf 2023615) (lf 115461338054716) (lf 2023615) (lf 2023615))) (node (node (lf 14698111115) (lf 136350381572160) (lf 14698111115) (lf 14698111115)) (node (lf 11953940559313576148996) (lf 136347495530542) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1117020816129425608) (lf 882808887433527356) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3522847) (lf 8707746011679214305340) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630683653) (lf 3342685) (lf 4630683653) (lf 4630683653)) (node (lf 352291) (lf 138546787024912) (lf 352291) (lf 352291)) (node (lf 131405532717199) (lf 1116992771199991862) (lf 131405532717199) (lf 131405532717199)) (node (lf 138554908754148) (lf 115458116829196) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 42333143965709) (lf 89620398407696) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339638579221) (lf 102264782405656) (lf 31339638579221) (lf 31339638579221)) (node (lf 9224371956933029675162) (lf 9150593976835685220424) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366077) (lf 8117450179329202356244) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5838921751) (lf 100066497314868) (lf 5838921751) (lf 5838921751)) (node (lf 7010609527555859234970) (lf 10469507100) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925283) (lf 12819005460) (lf 1925283) (lf 1925283)) (node (lf 17249050849) (lf 115462277578826) (lf 17249050849) (lf 17249050849))) (node (node (lf 85837127663781805736230924) (lf 138549404860492) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 118211393167559) (lf 100063074762804) (lf 118211393167559) (lf 118211393167559)) (node (lf 68727060930667) (lf 1062960569982378058) (lf 68727060930667) (lf 68727060930667)) (node (lf 3522863) (lf 8560199085085080240196) (lf 3522863) (lf 3522863)))) (node (node (node (lf 11208302727) (lf 3211625) (lf 11208302727) (lf 11208302727)) (node (lf 12416508041) (lf 622608) (lf 12416508041) (lf 12416508041)) (node (lf 133605092909203) (lf 9298167921729048674362) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577781943) (lf 8560136003903971360780) (lf 16577781943) (lf 16577781943))) (node (node (lf 113259295359110) (lf 117660831105040) (lf 113259295359110) (lf 113259295359110)) (node (lf 65424633159703) (lf 83570400526360) (lf 65424633159703) (lf 65424633159703)) (node (lf 12839492374438441861148) (lf 1117015860944044108) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224653533) (lf 127554489745446) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10330428900450345598996) (lf 837769597188259894) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11658900734477227950108) (lf 119857237147676) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 16443547845) (lf 12819333180) (lf 16443547845) (lf 16443547845)) (node (lf 3383707) (lf 6936804527508742930474) (lf 3383707) (lf 3383707))) (node (node (lf 121508719730829) (lf 16644333688) (lf 121508719730829) (lf 121508719730829)) (node (lf 13490512069) (lf 109956263641140) (lf 13490512069) (lf 13490512069)) (node (lf 7584211023) (lf 81372987424776) (lf 7584211023) (lf 7584211023)) (node (lf 3440955) (lf 9003074068540780544074) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9740205143287027277828) (lf 3539313) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1941675) (lf 702645109048705048) (lf 1941675) (lf 1941675)) (node (lf 9076798001593970114710) (lf 14362001472) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283625) (lf 9002920912068589207564) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12013707411) (lf 89620399128600) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558581) (lf 819740897712652316) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843423) (lf 14630649946) (lf 1843423) (lf 1843423)) (node (lf 1007735) (lf 115460666966066) (lf 1007735) (lf 1007735))) (node (node (lf 12416393353) (lf 1116994973108994106) (lf 12416393353) (lf 12416393353)) (node (lf 11806492703664705601592) (lf 113254932578350) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16577781927) (lf 15838576703) (lf 16577781927) (lf 16577781927)) (node (lf 3178773) (lf 8707709980683172020280) (lf 3178773) (lf 3178773))) (node (node (lf 516111) (lf 136352529055856) (lf 516111) (lf 516111)) (node (lf 50033081278475) (lf 15033172020) (lf 50033081278475) (lf 50033081278475)) (node (lf 7986913395) (lf 134149546344456) (lf 7986913395) (lf 7986913395)) (lf 3342661))))) (node (node (node (node (node (lf 286725) (lf 3293511) (lf 286725) (lf 286725)) (node (lf 1319055) (lf 819738698689216528) (lf 1319055) (lf 1319055)) (node (lf 99740291233317385788735498) (lf 1135024762163740724) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8255332403) (lf 7231970428395444469768) (lf 8255332403) (lf 8255332403))) (node (node (lf 110511187370117) (lf 3252619) (lf 110511187370117) (lf 110511187370117)) (node (lf 1941645) (lf 83566373748760) (lf 1941645) (lf 1941645)) (node (lf 14430052505) (lf 16912449600) (lf 14430052505) (lf 14430052505)) (node (lf 17249018089) (lf 8707908114877520871436) (lf 17249018089) (lf 17249018089))) (node (node (lf 14161240211) (lf 89620667072540) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136281) (lf 819740897712701468) (lf 66524279136281) (lf 66524279136281)) (node (lf 1585337444088922204) (lf 138553498501216) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 909407) (lf 103366441533496) (lf 909407) (lf 909407))) (node (node (lf 6107144219) (lf 13086851136) (lf 6107144219) (lf 6107144219)) (node (lf 565315) (lf 1116992771199516718) (lf 565315) (lf 565315)) (node (lf 66527500755017) (lf 909818390569893926) (lf 66527500755017) (lf 66527500755017)) (node (lf 3473689) (lf 8560172056890246201400) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1335435) (lf 3293523) (lf 1335435) (lf 1335435)) (node (lf 4362346521) (lf 100059182383120) (lf 4362346521) (lf 4362346521)) (node (lf 59928551661581) (lf 109963377180726) (lf 59928551661581) (lf 59928551661581)) (node (lf 66528306044981) (lf 6789068428839538032652) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 13624270987) (lf 3506559) (lf 13624270987) (lf 13624270987)) (node (lf 92487031319406406267060242) (lf 1116976278525083672) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 104576584825608357357961242) (lf 1135017065582264392) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315707) (lf 6936723450620822208532) (lf 16846315707) (lf 16846315707))) (node (node (lf 85772108734610) (lf 1008895937198424092) (lf 85772108734610) (lf 85772108734610)) (node (lf 67623924883483) (lf 819740901605031964) (lf 67623924883483) (lf 67623924883483)) (node (lf 106994141370981130044981282) (lf 909801897895477256) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067577) (lf 108864805060676) (lf 8658067577) (lf 8658067577))) (node (node (lf 51129237069837) (lf 109962102440008) (lf 51129237069837) (lf 51129237069837)) (node (lf 1026930679425286276) (lf 16643981358) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040960235) (lf 1044942872669577284) (lf 16040960235) (lf 16040960235)) (node (lf 3326247) (lf 8707773033276978577468) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221601413) (lf 3473761) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 900822184887795728) (lf 1368103) (lf 1368103)) (node (lf 1687752) (lf 102262098100282) (lf 1687752) (lf 1687752)) (node (lf 7986896983) (lf 6789167508031340363788) (lf 7986896983) (lf 7986896983))) (node (node (lf 85771370446980) (lf 10939170832) (lf 85771370446980) (lf 85771370446980)) (node (lf 33538930286613) (lf 83570400428056) (lf 33538930286613) (lf 33538930286613)) (node (lf 68725987057755) (lf 14362001484) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658288700) (lf 8117477200926966628372) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12282159251) (lf 113260637044788) (lf 12282159251) (lf 12282159251)) (node (lf 1548349) (lf 1134992876326354972) (lf 1548349) (lf 1548349)) (node (lf 7315726437) (lf 909808494965243924) (lf 7315726437) (lf 7315726437)) (node (lf 3195139) (lf 120960372670546) (lf 3195139) (lf 3195139))) (node (node (lf 121506572230797) (lf 1135020366734786638) (lf 121506572230797) (lf 121506572230797)) (node (lf 127007486173319) (lf 1008908577555300404) (lf 127007486173319) (lf 127007486173319)) (node (lf 68727060930637) (lf 1062970471157170268) (lf 68727060930637) (lf 68727060930637)) (node (lf 3326259) (lf 8707854102468317904964) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13355901063) (lf 3244397) (lf 13355901063) (lf 13355901063)) (node (lf 127555698213000) (lf 917520) (lf 127555698213000) (lf 127555698213000)) (node (lf 1089990970752647314) (lf 1117002666804314176) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528440295481) (lf 8117450174931155845132) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1224996691971784716) (lf 138549404860432) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 135802102669491) (lf 10201464856) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103053766813) (lf 123159127523406) (lf 139103053766813) (lf 139103053766813)) (node (lf 139104664395965) (lf 103365502009386) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 101715094462613) (lf 13087719478) (lf 101715094462613) (lf 101715094462613)) (node (lf 138551150198940) (lf 8043744272225569259548) (lf 138551150198940) (lf 138551150198940)) (node (lf 7047274535) (lf 13289119814) (lf 7047274535) (lf 7047274535)) (node (lf 3326217) (lf 6936804531906789441586) (lf 3326217) (lf 3326217))) (node (node (lf 8117414155484147122316) (lf 117658683834454) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15638012103) (lf 113254932774964) (lf 15638012103) (lf 15638012103)) (node (lf 16040911055) (lf 8559955857719852957704) (lf 16040911055) (lf 16040911055)) (lf 3408193)))) (node (node (node (node (lf 155659) (lf 3260747) (lf 155659) (lf 155659)) (node (lf 1564827) (lf 10200743952) (lf 1564827) (lf 1564827)) (node (lf 981897982089117834) (lf 138546787516468) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16443662547) (lf 9002857859474782650376) (lf 16443662547) (lf 16443662547))) (node (node (lf 1138699) (lf 3539321) (lf 1138699) (lf 1138699)) (node (lf 61026049810471) (lf 10200924184) (lf 61026049810471) (lf 61026049810471)) (node (lf 16711950489) (lf 1135026961187029056) (lf 16711950489) (lf 16711950489)) (node (lf 2056315) (lf 93468420816916) (lf 2056315) (lf 2056315))) (node (node (lf 29138736029715) (lf 89620667170844) (lf 29138736029715) (lf 29138736029715)) (node (lf 66524816023577) (lf 85767007666204) (lf 66524816023577) (lf 66524816023577)) (node (lf 1585337444088922144) (lf 8265123247394833252438) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2105583) (lf 120958627840056) (lf 2105583) (lf 2105583))) (node (node (lf 10537361555) (lf 548928) (lf 10537361555) (lf 10537361555)) (node (lf 1614019) (lf 5100797998) (lf 1614019) (lf 1614019)) (node (lf 136904835915977) (lf 1062940778773078054) (lf 136904835915977) (lf 136904835915977)) (node (lf 3473693) (lf 8707773031077955321912) (lf 3473693) (lf 3473693)))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6510092321) (lf 4295393296) (lf 6510092321) (lf 6510092321)) (node (lf 12322920488879339913230) (lf 963870381587398710) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13724936101522781798452) (lf 93467883945996) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 7453250302387237781643) (lf 107214597963811) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133603213598867) (lf 819738700165857304) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510733373595) (lf 119860189937736) (lf 121510733373595) (lf 121510733373595)) (node (lf 9298289549712696230074) (lf 8117396136133673811988) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1237015) (lf 1134996726765027356) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 102265050841116) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876163) (lf 1062924286098661384) (lf 1876163) (lf 1876163)) (node (lf 8658034801) (lf 129755526299716) (lf 8658034801) (lf 8658034801))) (node (node (lf 51131384569877) (lf 1335372) (lf 51131384569877) (lf 51131384569877)) (node (lf 56630687899719) (lf 1135043453861691438) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040943819) (lf 990900776048754758) (lf 16040943819) (lf 16040943819)) (node (lf 3260715) (lf 8707854098070271393852) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2617319431) (lf 3162467) (lf 2617319431) (lf 2617319431)) (node (lf 10847144912192639614982) (lf 5100797968) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1728595) (lf 12482871354) (lf 1728595) (lf 1728595)) (node (lf 16712130803) (lf 6936804511016068513804) (lf 16712130803) (lf 16712130803))) (node (node (lf 3154255887) (lf 102265520603152) (lf 3154255887) (lf 3154255887)) (node (lf 11363716799950966136882) (lf 109961363914776) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 68725718605853) (lf 16643981388) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245757) (lf 93469628776486) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14429905047) (lf 1597492) (lf 14429905047) (lf 14429905047)) (node (lf 33539064504349) (lf 9150485866255372320796) (lf 33539064504349) (lf 33539064504349)) (node (lf 7315693637) (lf 1062930883168428052) (lf 7315693637) (lf 7315693637)) (node (lf 3260675) (lf 129757136912476) (lf 3260675) (lf 3260675))) (node (node (lf 121506840682645) (lf 15033172003) (lf 121506840682645) (lf 121506840682645)) (node (lf 8486466154191170060422) (lf 5100798004) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13429788193594314358860) (lf 76974940848136) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3424567) (lf 8707809067571555745862) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13745036271623) (lf 3285391) (lf 13745036271623) (lf 13745036271623)) (node (lf 10994736874783047434250) (lf 1117010363385823248) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12618104422856248672278) (lf 119852807848000) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872528070710259515448) (lf 7453376395475658784780) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 3422724115) (lf 83567178965016) (lf 3422724115) (lf 3422724115)) (node (lf 135801968320663) (lf 1008889886931681304) (lf 135801968320663) (lf 135801968320663)) (node (lf 1135030266232520860) (lf 8265105228598277226574) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445872513899808129212) (lf 127554758180906) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 88520954912905) (lf 1135007172595253302) (lf 88520954912905) (lf 88520954912905)) (node (lf 516151) (lf 1134992876326748188) (lf 516151) (lf 516151)) (node (lf 16040927463) (lf 14094426194) (lf 16040927463) (lf 16040927463)) (node (lf 3293453) (lf 9002857882564526833714) (lf 3293453) (lf 3293453))) (node (node (lf 270351) (lf 1117012565295038554) (lf 270351) (lf 270351)) (node (lf 13490495625) (lf 7516815412) (lf 13490495625) (lf 13490495625)) (node (lf 13577380161132323242088) (lf 103363220307976) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3522881)))) (node (node (node (node (lf 1204357) (lf 3408207) (lf 1204357) (lf 1204357)) (node (lf 1564815) (lf 819740897712504848) (lf 1564815) (lf 1564815)) (node (lf 51132458688581) (lf 837769593765707830) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846315731) (lf 8117459179931387346952) (lf 16846315731) (lf 16846315731))) (node (node (lf 2885804043) (lf 3391869) (lf 2885804043) (lf 2885804043)) (node (lf 1466419) (lf 837753097467363352) (lf 1466419) (lf 1466419)) (node (lf 136354475983000) (lf 136347495825472) (lf 136354475983000) (lf 136354475983000)) (node (lf 8255332443) (lf 107762072190996) (lf 8255332443) (lf 8255332443))) (node (node (lf 83417800140907063963435012) (lf 927831143905607708) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 136901614297241) (lf 1008892084880834588) (lf 136901614297241) (lf 136901614297241)) (node (lf 1843361) (lf 1135030259722092640) (lf 1843361) (lf 1843361)) (node (lf 2056431) (lf 107764756545596) (lf 2056431) (lf 2056431))) (node (node (lf 12550627475) (lf 123156241842240) (lf 12550627475) (lf 12550627475)) (node (lf 1613893) (lf 109956263641134) (lf 1613893) (lf 1613893)) (node (lf 16712016101) (lf 860290895269298232) (lf 16712016101) (lf 16712016101)) (node (lf 3440927) (lf 7453367414664683094076) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630585349) (lf 3178845) (lf 4630585349) (lf 4630585349)) (node (lf 123156108116120) (lf 117653515960336) (lf 123156108116120) (lf 123156108116120)) (node (lf 16040714439) (lf 136351656640566) (lf 16040714439) (lf 16040714439)) (node (lf 1135043461982863588) (lf 107761535320076) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 42333143932939) (lf 1597475) (lf 42333143932939) (lf 42333143932939)) (node (lf 1089973376418857106) (lf 9150404799263056248856) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 138003407790235) (lf 138551887888456) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727732019261) (lf 9002857866071852417044) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 5838675991) (lf 1335342) (lf 5838675991) (lf 5838675991)) (node (lf 102816351084699) (lf 9297996768450533867548) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892515) (lf 909832137485139980) (lf 1892515) (lf 1892515)) (node (lf 8657969217) (lf 127556637229126) (lf 8657969217) (lf 8657969217))) (node (node (lf 85837127663781805736280084) (lf 119859854393420) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 98531217785703672605851654) (lf 100060658843700) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772246187) (lf 990902975072010314) (lf 15772246187) (lf 15772246187)) (node (lf 3440943) (lf 8707755023276515573828) (lf 3440943) (lf 3440943)))) (node (node (node (lf 4765048839) (lf 3309923) (lf 4765048839) (lf 4765048839)) (node (lf 1515687) (lf 138546787123216) (lf 1515687) (lf 1515687)) (node (lf 12470512451469747699730) (lf 12483166266) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577880279) (lf 8707691942095406694412) (lf 16577880279) (lf 16577880279))) (node (node (lf 5301985295) (lf 1335312) (lf 5301985295) (lf 5301985295)) (node (lf 65424767508519) (lf 10201169944) (lf 65424767508519) (lf 65424767508519)) (node (lf 68725718491165) (lf 1008926169741606988) (lf 68725718491165) (lf 68725718491165)) (node (lf 141304224719085) (lf 107763280150566) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 31337759285257) (lf 123158389325876) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723839311925) (lf 1134992876326453276) (lf 68723839311925) (lf 68723839311925)) (node (lf 15638241477) (lf 11409285162) (lf 15638241477) (lf 15638241477)) (node (lf 3326211) (lf 134156257230956) (lf 3326211) (lf 3326211))) (node (node (lf 103914386137229) (lf 1335408) (lf 103914386137229) (lf 103914386137229)) (node (lf 40136939708425) (lf 7516717108) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 8117197971152999383048) (lf 1957999) (lf 1957999)) (node (lf 3309881) (lf 8117513259410799607882) (lf 3309881) (lf 3309881)))) (node (node (node (lf 40133852274697) (lf 3457393) (lf 40133852274697) (lf 40133852274697)) (node (lf 1053944578863022218) (lf 136347495825424) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14430134423) (lf 138546787221568) (lf 14430134423) (lf 14430134423)) (node (lf 136905775554745) (lf 8117477196528920117260) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5570453523) (lf 13087473688) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651826838) (lf 1134990677303492632) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778331) (lf 14362214486) (lf 778331) (lf 778331)) (node (lf 1056887) (lf 107764085456946) (lf 1056887) (lf 1056887))) (node (node (lf 12416393365) (lf 12483584058) (lf 12416393365) (lf 12416393365)) (node (lf 35738222010401) (lf 4295393326) (lf 35738222010401) (lf 35738222010401)) (node (lf 16040911047) (lf 15570821224) (lf 16040911047) (lf 16040911047)) (node (lf 3457297) (lf 7748479288848530505784) (lf 3457297) (lf 3457297))) (node (node (lf 778267) (lf 1117015865977405536) (lf 778267) (lf 778267)) (node (lf 1663051) (lf 113257214492724) (lf 1663051) (lf 1663051)) (node (lf 1657395039200723048) (lf 120955406614536) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3227973)))) (node (node (node (node (lf 1204359) (lf 3162451) (lf 1204359) (lf 1204359)) (node (lf 2214830097) (lf 10469212176) (lf 2214830097) (lf 2214830097)) (node (lf 51132458688525) (lf 963870381587300406) (lf 51132458688525) (lf 51132458688525)) (node (lf 2007157) (lf 8560280116893024223240) (lf 2007157) (lf 2007157))) (node (node (lf 10403029131) (lf 3539325) (lf 10403029131) (lf 10403029131)) (node (lf 32439150206995) (lf 10200973336) (lf 32439150206995) (lf 32439150206995)) (node (lf 51133398278219) (lf 963880277192048712) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599019) (lf 120956211920916) (lf 16980599019) (lf 16980599019))) (node (node (lf 86321931657363) (lf 13087506460) (lf 86321931657363) (lf 86321931657363)) (node (lf 33539064487979) (lf 819740898383806492) (lf 33539064487979) (lf 33539064487979)) (node (lf 876647) (lf 12818907144) (lf 876647) (lf 876647)) (node (lf 1958111) (lf 120958896275516) (lf 1958111) (lf 1958111))) (node (node (lf 14698373275) (lf 138549404860480) (lf 14698373275) (lf 14698373275)) (node (lf 11953940561512599404548) (lf 13825065006) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1925227) (lf 1044940129527726140) (lf 1925227) (lf 1925227)) (node (lf 3162407) (lf 9002893916859104002108) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9463472261) (lf 3318163) (lf 9463472261) (lf 9463472261)) (node (lf 417827) (lf 100059853537296) (lf 417827) (lf 417827)) (node (lf 131405532684431) (lf 900822184887844922) (lf 131405532684431) (lf 131405532684431)) (node (lf 138555110105316) (lf 120955675049996) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 9887797105876965343236) (lf 107212584452112) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 64325255864371) (lf 83567984508952) (lf 64325255864371) (lf 64325255864371)) (node (lf 9224371956933029609626) (lf 9298167929425630068808) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329235005) (lf 8560172037099036901396) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10268893331) (lf 107214597963828) (lf 10268893331) (lf 10268893331)) (node (lf 9224227824150620029098) (lf 963856087936139292) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990851) (lf 9932890132) (lf 1990851) (lf 1990851)) (node (lf 17249018081) (lf 120959835799626) (lf 17249018081) (lf 17249018081))) (node (node (lf 86322065875085) (lf 13826023502) (lf 86322065875085) (lf 86322065875085)) (node (lf 127007486189767) (lf 1116992771199516724) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129722712141) (lf 990907373118521426) (lf 62129722712141) (lf 62129722712141)) (node (lf 3162419) (lf 8707773037675025088580) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13355786375) (lf 3309929) (lf 13355786375) (lf 13355786375)) (node (lf 15637733513) (lf 117653516156944) (lf 15637733513) (lf 15637733513)) (node (lf 133605361344659) (lf 109956263641152) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577650871) (lf 8707709956493916209164) (lf 16577650871) (lf 16577650871))) (node (node (lf 9346855575561) (lf 119857706909712) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104730989123407855638) (lf 1116976278525280280) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 105181121531399715726917660) (lf 1135030259721961548) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 141304224653501) (lf 129753513033766) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10330428896601853558792) (lf 878304194132918326) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12685107357) (lf 123155772080156) (lf 12685107357) (lf 12685107357)) (node (lf 1099008067021611204) (lf 12617244732) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3178761) (lf 7231952432688632627242) (lf 3178761) (lf 3178761))) (node (node (lf 6936696433977169445004) (lf 16644595832) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13490512069) (lf 13422362676) (lf 13490512069) (lf 13490512069)) (node (lf 7584210991) (lf 6936642379230459625480) (lf 7584210991) (lf 7584210991)) (node (lf 3506491) (lf 8707854110164899299410) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10268778631) (lf 3178869) (lf 10268778631) (lf 10268778631)) (node (lf 15906349227) (lf 85772107743256) (lf 15906349227) (lf 15906349227)) (node (lf 15101255881) (lf 14630469696) (lf 15101255881) (lf 15101255881)) (node (lf 17249018101) (lf 8117513225325939146764) (lf 17249018101) (lf 17249018101))) (node (node (lf 14161191059) (lf 107212585173016) (lf 14161191059) (lf 14161191059)) (node (lf 31339772813337) (lf 837755296490569756) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827035) (lf 136354072559706) (lf 1827035) (lf 1827035)) (node (lf 1007727) (lf 120958225186866) (lf 1007727) (lf 1007727))) (node (node (lf 6789122479188201341064) (lf 1135009371618508858) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 96718788228421268288241696) (lf 426030) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15503777959) (lf 15839256684) (lf 15503777959) (lf 15503777959)) (node (lf 3195157) (lf 9002857885863061717048) (lf 3195157) (lf 3195157))) (node (node (lf 778255) (lf 138549404860528) (lf 778255) (lf 778255)) (node (lf 99740291233317385855918146) (lf 917556) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7852679251) (lf 6789167505832317108232) (lf 7852679251) (lf 7852679251)) (lf 3162439))))))
set_option maxRecDepth 524288 in
private def p29077 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21621a1c373068539ee1b986a3068539de0c981e49cd713a42264e678a9616325dfc23d012609c2553caa7177e399c20c8e82977f2a9c5df84171cd539961ed854b07392f66049842120452efe20e8aa79cf639dc2118e64952b2adc54a8aa717660c3c5df4aa786060c1c5ec4a95956e2a9c54a83051531408e1c585a5204641ea7e3c41f08363f1a83fc03b073d41f61b9860d0c220cfa83dc23d013609c21cfc54f073d1d16213854f0b460e1c11e809300761d123fdc83f0ff51e0641f8780a0f31b9c31c48538ffa1e0e3f187828f5b14cc29a86ae8eef154c2ba905e827308b439a84f50bbe0dc4067831d1082211c45188790f2a1ed4450877710ee41dc14a80e701d217d42fb82690ace013c04980330b46151c13887b10f5a20fc443875310a61e8c0088527049e04e432482010e1206043478342a0ef177c1b880cf052541d639486930b8e132c36485f510e7225c44c8872a0e71cb41bf450d89ea1cd428640078186001c030802ea04315348105071a0be1cec39147bf91221efa837cf2f0a9a3cc2836c5430c62175216fc36f05bd41ae3b087f4a07b0dac81e5069806e0e6a156c02f1ffe0ab417a50678146103a832c7e520c7228c3da41b589ea14340da906190861e3644c878ca0bf1a7c34e8542a0bb028c208505b83ea039a82cc6a109ce1bba82bc187095141562ef85f6a097028c209504989ce41161b286f0a07f1fb4424c84b109140f61178382a0771a6c0c5832ca06f13fc1b986ad0e450e9e02483a6a063186c08482b483d3182c2a186510c75079e0f3820303d1405e29390170b99224e2b6805707711d864498760a05f00fc06350278d7610a42e650258ffe1fca810c6bd0b99406e297852907ca0f3280cc527202f218c448884ea0271aec3174fe9870e0e7a76bc5a30b9135ee1cd85cd1acb1fdc433c88710cd1ea635e862e8e8b09c43d487450fe60e7a545c65f029e0bd2446c09f1119202e40588910fe5223600e8015013a0234400c16f02ca08623e1c551007a0e7a3d3c6190d5a0ada3d0c0f102391e7e11182010a161e5445188408cfb030440588910ed119ce339867d0e451d5602383a68e931e24425888c825b1a8425e4127825a005c09345cf8cf21a1c39145cb87261d2228dc5cf0a36172a3a6c5a1083a17323a4c5b7015a1042379c5430bd2183439143ab81f603e410c4001800240f481f8037208900262c690490f3d0006067807500e60344064903f000240f401b80351d2e35846b28031206240ec3d587490f42200482590211dae3c9c1c880072085000601a80310002002480d8ea0801300041c7803100120eac1c780310aae40bc6bd8d771dba1d54003c1bf0396030c10c80f9000d0026018838f00121bcc1d3901907ba3cda379c557204a40ba378c6f10e161bca000c037206240ec3d587490f423cb43a680010f4d001e12080c7005e06fc7f44001806e001c0008009049a3c9c2b083e30b3a11342478a8a8e9b00dc818903b0f5a1d343e190131e5a405c81b90270f4d3fa60e58fe8a04f00dc81390309ff309147fc47a784b63b5a3acc7590f4d00260048007000215b412683b720a71e94403c83f100d0e961c783a4a0a31c242fb88a1209f228c438504d9122202a3ffc7450ffd412e00380010ace093281bc007000a0b0c81b50499122216a823c8910f5141161438f2ea087031c012812aa083156c1d5503f806600dc71b903d871e00c41d2c3e9074940a62d19028a077001c00185a304dd20960a282188ea31d4441250218012000442ec565076d20463a4885c8eab40840188009000e000c2ab855b1ea6168c13780c70f62028c3aa8f411022100c203841d093a3d3481cc51109d940de18f8601054940d63a48800a0670e3c1d2503184f63ba2817c27b1ddd40b61c783a88f831e8444987c0a0570e3c1d5502990c61732813c037006a001c00180010a5a14c481285570aa63bdc74b8f2f01fa168c13787ab0e921e8412582d10569409629780370062001c00180011e5a0a1c7a985a304de1eac3a487a1049a15b479b83dd0749408e201900f0f61408601b80330062402c71b90191c81407e2e6880b1122218a80ec8930f41406e2ab9019871e0fac1d350178aaa155c7985015871e15741d5501385063c5a808c0fd0255403e3aa8810a01b1e8444987aaa01738dc2ab8e40a01322443cf5007910e1eb2802c0ff0255400e423900190f21dda0a6c149029a00ba7ffc14b028e00ba7fec141027e00ba7fdc6a1032a12f23aec0cf01d107f60fe81f50d2a0cbc36487d9114622521c0c36b07011d6e2ef873509ee033c116850d1082211c3ae875b10621ddc43b84a901ce10842fa4c25814a09da31fc0fd056918e631f852d0c712ade55b8c25061a0c045554c25956e309417f8ac8956f0c2c17e8309156d3fe607e861105693fde102820b03c93fd67fa8f8508363e327fac41f084a3e0a7f9c191032a104a7f8cff11f1e109c7c14ff18842106c7c44fef884e3e5a388c7130e22070c0e782189fdb081c10681e49f63090429a82ab04a93eae7d88fef1f563c927d8cfed05920aec7824fab857e3bd24dbc39507260e3c7cf8fa91f563ec420b849f136d3fbe7838fed9e2a0b0c7794feb80c23fa6032821887330e1c1cc4fe79fce3fa40198e249fd337747f3c0350072373a7f2c22f06fd) (ReplayFast.packedGroup 6 0x7d487c5113a006143a888c0e720ee443e8318772a21b084c0bf510b8d360fe4254510986fe1e240b051079ffe0bda882c0d7085d440e7e380e6a2031ab42604183830606da87fc14305e9434e2ee90d2a1fb034421783d90bed43ee06790f98702436c07350f7a1be43d686785f4a1c7171c39484d7030e1a4c1fc86c921c612a23c7c1b90f1e039a879c14305ed420e841850aa0b7416c0dc50f18ab60e8a877c72d070143b60ca84bea1d7177421650e98afe0f3a873c187099e439634984a8a1c71f8c44e50e190f617da2fcc19f0d5a12fa2f9c5f90df217ca86fc22121bb1cdc1c050db8ef21fb286cc7390701435e42487baa1ab40fc28550d381a210b2868c8770bed41860dc90610a15433e3f7887ca19b432428747898f121fb2865c50b2193212443d50c79f8e03a2862c5e305291e3e800878ea1871d443fc50c18d26129a841c6c9210321bc421507fa17a41ce80180e8a0db1ecc3cd506990a2210282bc7571081409e02c805b0431408e3a98798a027080442a4fe581ce17d47e3c77b10f9399606880e89af7042430d82b69153004c00f812a914f1b1c2a686c882730dcc09c4007808a001a156c375055922962ac906c8f3f13d43cf48a3870e35ea3adc4c50eb5228611d9080836b088c0da48998a9a404a44bc54d204d22462108fc69117109c83f4887806e3992440c09b204521e61b890828eef09043bb485d86d641ca1cfc387073d212e1c39068907f13dc82b4835871221721c1c36b07050a4e1b8829284e308f4138426f847a09ba203c38b080d1d76115875c87670e241d943b987120ee2170c36f05c1093e11d824e849b08ec126424b8476092a14ac37105290a461b8829088070e2c201432b86da0caa153c23f054d0a9611f82a48fe30dac7f2437f86d60dfa1bec36b06f90dee1b5837a87370e1c1cd4457871a115a1dac38907690ede1c483b687770e241dd4453871a114a22dc38d08b511561c68454895313dc254442d89f610b23cac7f10f291fbe3f887ee8f7b1fc43de477b8fe21dea100c84b04011e4642587909037212c40d47e3909620d23bcc84b0ef11e26425878880231f8c00847718fc61dc23b3c7e30ecd1f1e3f187c68ea720fc3a9476f907e1dba413c83f104d21de43c8876903321e440c47b990f21ee2416c88b105921be44c88969067226441947db91321f6a428c8a310a11d5e45187569063228c418482b914620aa40ac8a310291f6645187d88f97228c3e5485990de220241dc86f10751f8643787e0831b221c0c64839910e20e2406c88710191db6443876c8f3b22443ce474391221d0a40fc891103d1c26452870890af22a43844855914e1c22428c8a10e11149e42a8526909f2144293479d909e149a3cdc8590a4d1e6642b852684031e6c10047978f3208023cac79d04011e2e3cb82008eaf1e54100418d8f160632008c75700211d4e3a980108e9f1d3c008474b8e9600423a3c74700211d0e3a18010a17f0124815432986da0ca2196c36d06590cbe1b6832e894f13dc253446f89f211ba236c4f908d911c627c8470885f13ec217440187161002202c38b08090ffe1c583fe88b30e3422c450b89ea142a283c4f50a0d142627a8508a0830e3c82050a989fe42a2852c22f214942761b9909c87530e3c1d4412d89fe04b2848c2432121421e1b99086a11f0e5484750bd845a143281ec739207941ee2d2907aa0cf0e4c833504b8726412a3e1c3870f85406e02f901a8f4f09143d3503b86da40ea82ec39320b9224e1c48892874f0e3c1d34755871e1d5285dc04720553fee2738ffaa17301241d244418a06110225cc4ff09710e8e1c783a2882b0e4c20a440f8726103a206c393081918fe122863e85e70dd417942f786ea0bda17cc37505f111861ca8460868b0dcc1a2433f86e60cfa19ec373067909561208254984b090c61242b1848a0ac215ac245056911a61ca846888c70e5423143cf87220f3a23ec50108f90bc61ba82f085eb0dd417a42b9848a0ae2159c24505650ade12282b684ef090c13b43cd87220f321e4c39107910f2e1c883ca88230e4c20844138726104a233c39508cd130627f84c0897b13fc25e44bb89fe12ea25fc4ff097d3fce1c98ff287a30e441e850a7862e429a818c24520612a2e1ba8a8aa16f012480a50b583b6049a859c15d108a1e164458784a163070410c50af807a0e72417c84b105d1f3e44587cea15b064c0ef50ab81de425a2bec57d0aea1a32854c19d02590f46034857f07a10e761c3839ca14f0dd432a814305e9429627a87390a15428e35084e70dd911961ca8464a14308841a58185036d1e4e111884d036e1fc43c9509f845e424a84ec6a3067d143e27a850e8753010c1d44ddf86ea050c1784dd7908a222644588889b9b377c6eb81af036237326ebcde50356375a6efcddf1ba206b47054e7d8832109c73e509b8f7e1fca84cc70d0e2a1ba284bc387007a046c429839c88cb186c23250958322030c0ef446582121192849c4f50e72142c81f8380a1230e4c2db854286830dcc1a042038406082c0bf47b38fc61eca847c0ff08cd42362be85790e450a8e11f82a2a11708c40bf4c5996c631641a58c84a1130e5407f8464a10f1a8c1a05085872a11923b2c83f0ec9413e2fb87b5a09e1ed2841c0cf052942062b5860505b63a0e293824f0eb2)) (q (ReplayFast.packedGroup 6 0xdcc1ba8153215634f49088d5b0c7618e429a85390dca09546ae801d04fe09dc6aa5263a47e359c6bb83d524ae35641ba8d8324c630043358d5b0636054c0bb90ab1a79498e389871d04ae1a32930c05100f5497e3358c0084ff0dcc1ba831f17822ec45e18305060630042488a9684bb358492b923f06ea35dc6b38d5907aa49846ad825d1a3e00dc02892631b06180416282c31a7a357413f86b1073a1ff43fc876710b201ec315920b82a6482a13fc37306ce06840ed81d704fe35cc6988d55084a497a931d23f1ace495c6ac8d7707aa49846ad92111a7a0b041428d5ca4c30dcc15f82bd0576360c69e8d5d0dca0d9c0d081db03ae09fc6b98d311aaa109401d925f8736460490a525d8026007c09452598dca18f2417c82f24b1496e028815700f549666ac925786e60dd492ac2b3056214d4929c01f04a920be4178d768143028413b45618a66158482e842b076d02fe04980be906b1444226482f905e096468f482fa47e359c1b48d611a3635fc41a882f1ad520d601b856507b201441c4823f083216841cd87f30ffa1fd43ff879d0ece20d2417c0371a3615941ec8051071208fc1b492511aaa168c929885f0f32162c2c685fb0c12181c302872f0bd635bc42a882f24aa0e6c3f987fd0ffe1d9c1dc846f00f549561ba8423084e35cc69884ab0146119c209801f0a660952929c03707b21fec1ce525186e6493e2db80ad04ed20d6408883507721824303860500f6162c2c685dd08de1cbc4178854a49b0fa46a8923106ea492e2948255002640ca924c5a30f39491e009902ca48b1e0408e52438a661042920c4fb01ae080291fc375247b15fc0348254a47716ac8255239811a48de00e80c6a46b15941d952338956412a918c3e9074548be02f83cea45b026c2d28404a457025406052298a221252913c017004a031a912c51109e542ee2ae90baa447017c04643eb87d60e8a910c60f0c69487e2ab83a2a43b0dcc1ba81090c360ae290dc5ab0ba9215e288849a8f7b1ef442b52198c220aca90bc34b1795485604980c0a427168c5df521186ea05dc342831aa41f1b8c31c520d8c1e1b8c31e4b0996162c241a68b1aa417198c18d520987b2159402883b8a40f0f542b28e66a40b11cc84452038ae60f3a1f7c0ff02510ea62ae83ef075148061ba8bb515360c0c5e651ff8c1e423a8fec5df0be947ee1ab885ca3f30db434a8850a3ef47dc5e6834d178547de1a88357187d47d63e587e4a3e71cdc87cc22b21f1117629a83cd08ba11f28a1c619228547c634a86c8a3df144422241b9817a087c0dc51ed8aba1d528c9c6430cd9451e06b9146a25f131c349872b044644bc1ad9192a3d7013c01b807b20d60e628f4c22902ba1e14422850ea3cf067c35684bca32b1cac8ca51e5a1b60e0a8f1c18523c31a5419651df86c239ea8eec72b098e142a8edc73923ad47661169168a3af08b4287446f826e190c23751d58f9e1f7260bc5dd0be9304e6098589182d474e18381350c8a0b828e8c14f08f9420e3499082a39f190c3374fdb831e077a7ddcaa711223eec2138fda8207041c081821887db0fb48bb51cd89a2134c5b24c2f826a04dc61751cb844e0d5c396830906fd472639686930996449a8e3c373032608628e2c1930685470e246902ca2c301dc8b0518d827a46328e0d1971f5546fe0248128a37b1f6c3f3515786c6455a86cc22f21b1421e0c99086a3770bf452251b98c2245528dbc6110c7546d627491b3846639da8d8c22b20ee1cdc83187e5070546be10f8729017a459a8adc85122b5416e10f87790f22416a8d6c0bd043e44bc8d5d00301cd1f4e09e864d04021f4c16f515da2ba039a8acc21f022601dc8ac8162a0af13d409b90570a1d467e8cf8199056146a6027824ea34f01dc0b0519fa062467c15951a5822608740db51a3844644ba8d0c6930d9146168c281b6a33f186425e47a78e2a1e9c17a519d8082023240cc819108d466e14c903aa3330a64196519781fa0ac28cac50b2327420436350838e56420a8c8c395072612ea8c7c19303c5463632682de834f40040d380e2a317007c0915189833208628c3c06d01d146163c887de8f171e143c5518382ee049a89dc42f085a159489d8404a3031dc43fe517f8ea61ec20c1c111030545f640887f4a2f71c643775041808e41028a2c373228945e60209027005d45de0219032a2eb1e143f48382a2e7065427281e4a2cb14ac29c863a84e709cc8b251718aaa18ea8b7c833108545b61c081b922d71e443f6516981a2039a8b3c5c722654596154802ea2c7063c0c8802ea2c304d40b0515f8c1e42228aed0010f2d205e4198816a2b721c42fa5159a22e03a28abc1931cf545562ae863a8eb7062c34d875aa2a71c3438a86ee90db1dc4436515184ee0a2a8a7c73d0d461bba8a6c3f9102a10b28a5c6570e4545261fc91478bc610b28a2c6a70682450e30a8722a283178c149513f9fe6110289ec7ed1092143a89dd00f0f3144e601d80c0a26f16d413b46ab8d560d0a89ac6a109c61bba899c0cf0bbe3f92877c35921dd44c606780e6a25f1354896c72b0a1544ae1349076904b140441251298e5a449e1c086c9224b21bc3f351238242047c017512180ee03a288fc22f068e424a866d0cd0be944762ef90f6a23720444325119808e40ca87bc73721ed445e3c28774a22b) (ReplayFast.packedGroup 6 0x1ea415182a50f7e220c317862d0e4e1a5433186650efe20a43c187a1023606ac0d481a3035a0554364889b113a1f3c10081fd012e19ac17047bf8bfe03c43c088270f42046c22b81ad02a611ac9148f4e8f5317fc3e287bf104e21fc31686630efd1d6616687a90356220c3c087a0802314a42a285ff01e214b4295838d00220b3416582b5056e1d64404882910c2115c22c846b093a0f3c20988850aca0f6402883b70b16268464e83f90f3616fc7a14885863a3c2c78c8f391e660b8c19884211db23bac4d685670b491d6618e82d10f661d64741888505c63c4c783921306623b92442c31d1dbe484c76a83311d9d01c622b845908d612741e790391e690046078838d00e2220c4428781002101c629485450bfe03c4295838d0c5a198c3bf88290f0600463d0811b1cde01c45f48949016e0042737cc9d017a29623bfc5ff01e2115c22c846b093a0f3c20984990926054c08d877f0ec239bc9368f389cdf226473783d90a223cd2737cc9d24c210847994e3988420f6464e4e2f9cde0e342ff8e2f254217fc078882908ae11ac1e78e3907b22f7a950c38d0bfe38bc07887830eb2046c0ab8e33056a0b441718e2d1d07159c8d44e2f859a0b2c15a82b71c8638d471982d105c60cc47168e2f0476159c02785a31d0539be7378e71858a38c2737c5ff01e239bc08d877d0efe207c3b0845708d60f3c9368e389cdf054c2ff80f117be0f64950845708b211ac24e83cf092a104c2888e6f093e39c2950c81f10fe18bc3168e430d76198c42b8e3e9027204c7224bd98aca0f642c648139eae37f4078852d0a5614a40188017002a004c1c68813084210a47a28f510826104494e8511093a10ac79d856507b201441db89a1101220143c180110ea202dc22a811908d6054c24a481381e20e3464e89ad07b23cec1e683cf086210ac2358f45012a16842018813101e1e0c0088751009e01c422b8ee102361824782842b056a0adc171831d1e2a0b1c79283311de22f642188f44a01710842014edd8b8e32ca1d7cea11eaa00c400b801500263d4c296852b0a8a14a480580f1071a37e41d782c5059a0b2c7808f211e220ad415b82e3063a0cc476e8eef0476013c2d1809322fe2efa1d7cdf90bfe03c41d784571052207c3c1887f0f4218bc44c81a10d6248947a643af8bfe03c41c6846b079e3cdc02892a5193a26b41d792a108b212742098f41012a168481152a19052207c3c1887f023618b40a992a0a54b03c421084291e823d342098511093a125422c815310524a8e3c1811aa543198c24c529f884e0e6a8e8c65f23a14a76295852908620f3494dc01d0821407e04a85a10842407c20151b586c646d2944c37303b64a2294cc60f0956423a94bc73306fe07743375295883234ea949c22122d94a3e3fc8fe8a5131b9c1b3520d8dc6156431e5097883216842e64b758ab24832447c6850c750a26342863883bb1fbc44740a183ba356469882891ab64a249478d3d1aba0b040778d61070e09741b983750142355418f8b7517620924131826124c635dc68f83db110e425c3fa815310220c6c948c6630b1902866ae82c101de0282947c1dd1a624a246ae8d5906ea4a3c948829906923072948cd5d0e320dcc3898c4306aa0d5c5978c5b03b20a1c377528f9a6207749448d5d1ab20dcc13d8d55063e2f12946c85910d1488e01f92228f8f0a943e3879aa50f1ccc33785ad911e1fbc1c1459f8e660e0a050d2510b5a02846b58d7f0b3e10642a79286a517108c1cf5289850634c204bc23b012e014c00842899ab234c494482bb05114a2612e82d306ea2ee2942c7590ff9077694281dd1a614a1e01e83731fd21ff43fb878310ce04742e68359248b0d4c621521d8e861df25e5c431088d0a261418d5c83bb48746b78d6106e60dd41589197056603b40128d3d0a6a17ec29c852d0c2209dc6c18d5517964a1c1b381dd051249146b986bb1afd4a1e6c18d6f1ac234f43589245851235fc2d19245070e097411d88830f3218ac2b685670cc6359c6bb83e30b39491641387fb08b21f0c24e8419209635aa5e5cd831ade358469e8d5d248a2f2c1438d7ea48b1c6438982870dd52f2e01e8373059a1af43d48bcb17b6220c1a59244a50b4a142a88d60a50b0dcc1ba92191b054a0e29a852d0b3948e601f9238a5033fa46b285c8a4ff154c2ce527d86e60dd490c47a98bfe1ea293dc37306ea465a050c37301413f962e38fe4a4f309741238266a4ef017c9005275848e01b41335273802e007c04652718a220fcc22645ad86e616b4050526f8b46225a936c3d924c149ae2b2858a8e9b0304436874ca4d3017490052678f621dbc90a4d518c1e421212ecd5104b60972932c53904ed4936341859ca0db03bc0788d59243a35ba2d2c5a520da41ea12ed24d04ba498e6bb854b1ac109766a8924d04b9495e29985d4a47f03dc3a1427f8ab209fa903c37306ea03f415c5201808205d41f9808ca15704dc8e787498e920572417d1fd0f6a21e213fc6350a72175212ec82f04ba48fc6b08d771ace0f54931827f215612445ef50ab905e09746b0926304fe1a14417825d1ac2498c13f8663247e359c6bb83d51ab6480424582591ace35846bb83d50aca347c028920710b61ffc1db842b089109fe1ba827f152a0c6c6ad427f84ba156491f8d671ac235dc1ea92571ab2))) (q (q (ReplayFast.packedGroup 6 0x57a96bca3f060228ba96acd0919060c1461a52d3958e0c3464b5109844e4422968c2c51d1d4b3e79d8e99058a3be2966c04301193d0e7978e4308363d0a965c19f068941ae95b8f431e5e105c7a7407da0d601f28e9c4231c6d0ebe1d78dfc9c47122c246831a9c371ccc11391d29c2b1894685474b9c36388c1ea8e14831b06343a552c980ce11ec1e752c786660ada961cf09258637b2768c2c51da1224e3498850900f1e944038892a58b108421652bb845e4aea7e6c0151f9947d66fe83d71e75474e8e991f506fd4b0e1eb8f0aa58300d46f852bf875a11c27dbc3d907b63eda95ed0a5207e1fc295dc739227a1fc295cc68509354ade95b8f2b083a3ca295bc41908463cfa95ac03700f24ace835884a9baf375c28752b18c4a0c2c7bf525b8592497a72dce5b083239627eecfdd1e52108471b4fdd884e106471d4e5f8836397a7e6c01d01193a2e7e68fdd08363a2a1d8c43320b90a8e1d8839a81df03bc1515247831e042a003c241000d1f1e1c687c68b4b0e2c2d247d389f21f4a82bc22920ad0ab629f82ac9147153c451522584564892315c54d0c55420e2639082905f177c4175161844a458287dc22b21f549062b7925aa31304148c45127845a449a409c03b1025214e2a58852866300e419847c580761f1284bc54f212d45261b89240a217035c8a4418b8316442a898c22b2261424e1169092a3c7052c92344038286100a8b9c35323c543be11090ee9ff708cc8b9488b870e222a443c387110d1fc639c87f089ff13fc7fd4d7d8a9635f2957c4ab08254ab61d5812aa55701040ba8128a55315bc2b88722a54f191416f48198a16206421752a5804a005c0e980c6a547065425e52a1859637f2940c067079549b6105820503c1117600f814908b9496e2d385530a8549662bb83cca493018c10c524784a20bda912c37b2357419443c51898422083c8c0d143056d45f6113815c9f4b09041c8857f20bd280e110822b044e280a7cbcf97084610647d24f979f3210747cb516d967a2f440898ac0962f0d241a58b16a28316dc05684e7082543f62ee80d10fda1fac3bc881b10ee43f407445e58bca150a893c0cf235642f288ac0d10bba10ba874c0ab095e104a868c70f0e2e1ba281cc4ff2311403e2ee87588c031cc48e742a38c020a8a429c3d5215d149e2938b5e823b214c08e500b8a5a005c8164f398116124a799c03524b53bae07e804502513b7e2ac9258849b105c1264e9b847a151c9244e6f8612399e0ae878906fd1f1e07b86090f8d38e68be8e668c571aec31547db870e1f6c9374e2f804a048a6fac7fd0ee202fa6f5c0fd0245209e4138fe89afb0f6c4254aeb845e1ce41c1903f21492686413839a91371b9c31e489987920f2c2949246910b206c2164503a22603a227ec4fd0a061122441d0c90be921fe308885981fa0ada414d21523020e7a1dbc0570ada0eda3a7c7510e9d19f633e8404904f1ff43b880c09047156c85f481388363fa2234c53908d11fee95187fc8fb721ac3fd888a8fa3184415b47cd8d6213ba3e2c4251fd11efe07e81288f532b942638aea8f43184431e479f81ae45023ccc36503c9046642981188f071db43b1477f86ca1bba3bec62d07051d6639a90bd0ccb43242fb462f8e6e0df2316d0d10fd5170611787390d26131c1ab91fb224a1b1a2c5c0ff08c5161e2d5840c8ac7135c05e821f0e520d6488a916c8a4f2d942638b5c893f1ab40cf834288d71cb4349912688b3153c940445780d243a2201c31305ed0ec68be858a875f37ac1628ddc87430c749094331859a06ac3d042a58d4212e2126c49f199107f62d58410834716dc2094011808e010c02483970aba156c1d085570021046e0bd816d04310356275819509e5034e27584f3016f065426040978936194c24a4011802a004c1d780111bba3894751852b0a8a14a41c68ea50bfe025c74c83cd079e4a74215846b1d3616842108071193a26b4407900f10b21d443cc84530b0e127424f862b199e3a7c358848109d5025e2ff838d0aca0f644d08c9d084210a474d8e9f0826104424e842b02aa201481a88590ea2213c22985c108d618ac65b866309c6124a038c0950b42402a008c52d0a5615142948031002e005400980f1102617fc0088dfb1b9e1d646f780711052207c3c187b310fe025c1628deb056e0c7419892131bd1025e6fd85ff0f4218bc44c81a10d6248946fb4071871a115c22c846b093a0f3c2098df31bea159404a85a1084232744d683b120450046296852b0a8a14a471780110bfe03c429585450a520e3404b80d5047e0b140698781104e1e840d081ad00e20f640288c9d016e1d4a06ac52b0a5203544108823206a203408d84211df61044218842b1df205562b283d900a20eda08dc529193a0f6477c83cd253a10ac77d80950b42100a06ac45708b211ac24e83cf08263be471c8efa81a7220c2ff862d0cc6034c3be881f0efd034e44185ff0c5a19943358663012e18bc35986b111321d64078838d0f42046c0d081a302a6055406a875101a6489477f40d38f8a08fc15180d30549035622b846b0931034e18e836f0e4e1e9406a8567009e0934293874f01a6168c2e082770f3e3bb40d4c511199503563d882e10f9a1f443ed87b9065e168c049852704de1d3c2b180d50529025e2ff80f1071a36046be8f03058a) (ReplayFast.packedGroup 6 0x1302414c42710514f562ab902ca7a715ec39153d1a55216729a6c52b0a724d32626d1f718994d3634f934ca763095c9d853cf845637629e6c5df27014f2e1a8835718854f261158380989b31a41a48c4ca1fb08ac39b90fd07014f1e2ef82950f6a4e029e2c5df0bea1ed414a53818e5e4e029d6c5e3228e4eb414a47bd89f60dc42f187bd05294f0e8f280e6a783050c0bf53bf84ca098c0bf53bd8c1e11829ddc5350b394ee62ee8dd8a1eb177487a53b781a247ca9dac04920654ece2d9840c954f1fa43f287cf0fb22a9c16f53838e5e4e0a9d8c25902fd4ebe12b82f8a75b206c3dd50f58e6e43d41be53ab83ea10b22b7c56f24994ea621985caa73f1cd43958c988b6316c49cf53758b764dd29aac73126a94dae112936aa6971cbc9a5530f8cbe4c3a882c5e32209117632b845ca1db1a848764fd38cbe3f4a1d8c5af0761421e1b19086a7134e249725259886e49626facdf507354e9e6408b3d099231fa9d2c16127471e241bd483990721fda9d0c4cd09a633ea9cbcb8b17220d2c58152e3a72e38d2884c7372211220e39a888325c5432e39a90cb0be9433e867937ea73f15e42f4539d80664e6e21388a2a73315dc21b85e8a16708a48594dd9a19e43726eacdd507aa37627eac3db07ae3f52867d0cf26ed4e5e78b841b1e354e5685481fca43b024c11e921ca727015c81153918aa23d5276cc04f00a23b629c7c54f0a963d4a9c6c49b0926051423e531b86964c6a03ec84b006e01f2084c61b02114dd62a7906ea2d74dd48b5538b861e2b6a9c4c7350cc918b639b862d21bd4e1e1f88266a70b1324664531b830a4a4a953c307263529ee53d92a6a693089c187937ea2d74d248b544638206118a53dc30f14f54e0e97285890cc94e062c485f6a6ff1cdc1c150c9a5c617ce86485f2a27b44f481e4e7387ae39ca866c73521994df6117937b8e72143c81f90d8a6f3433c86e53778e6e17d29bad349044e088454052a796520c0c542506186ca41626ebc7311bae18027dfc5af086610327ddd2a7154f07cc1964891845a41820ddcaa71f76224421484251f7d062e0dd818a98830d446204885910a1fb2830c0bd09a641829b9ca5706b628ba9b8cd7b23a14dbe02b824ea6db01dc0af4b47869e0d445a34a1986aa0d2450c53558e664d520dec11303794cfe26b84cd1a0147ee98e933f0c75473e312872704560c2c8fd81dd83ba473a9b5c227043a286a9b4c5a70ba94d9e117850ea6cb064c1af8340a6c7174c2a1536190de1b0a071c0e30a1504260848466a6bf138c374535da6ba284e5098a55061a2822509c3090616284a9aecc01145e0c3c50252d786160c145b94b8785fa2e1a8ddd1bb25ae29528ddd1bb06160c1451651bba376300296dc05725b54d6e01f808ca6b31cac40c4a25944a0d5c1ac8a14944b28941aa8a3c87830f040355237802648da9abc5a311454c8e9918bb8a6031c5c38d930094f729f41828a7aa6ab1c9c64a4e79882e109473c5353869e30fa3bfc7170e1e13a43bf53518e660dfa9a7c0ff02494d3631d86e89e073a8c1628f02a653184415a4c47a6522f5c623834f16854d2e398873319214d261178223045229f298ac4f926294d1e1ad8c9aa68b16c413b52d3a5a62f5a9a1c57707914cfe294933ea683008400e801304a23ffc0354f6d85823db27bfcf7f1d5a0b147b352eda5da2ba2614c137026a30a2990d1e305592cde1a4835506ae2cda8b5cac5043a2d02733c1371ccd30ae1858c2a99831ccc39b8cc0837b0d54990916b03794cfe29585e8a67b135c2678cd6a5630d5c958533b84420d54990916b03652dc61aa835716e14ce61aa834916392cd61aa834916694cde57d835917052bfe1aa834915fd4ca65998b1906962f22599c35506922cca582c35506ae2c125b7c35506ae2dba38fc7210e2e1c7c3879328a66b16bc2084fd19fa20f5c7e25333813e027410c53318026005406e532f820a0ccc158532d85324632995c60f09714ca68468254a64f18945895325848609144c992cb12e12fae26884c717d54c8e0898b228bdf21c42f7532184420d541bf531f893e13b298ec5350a7217a298dc1350c8a1d2298cc30918014c5e1f0847ca62b190c8fc47c7847e1f1a989c241048a0bca44ad1f90d2a0d4c44a86c6a30b45cc1a98185230917962f385e4a61f053c98791d09cbf3e9c72f8f9ca6230c24733c2271ccd4c3e30d82f89ccf044c1aa8e66a61b01140924f379e6e0f5c796530b8c1e18ea984c19503c14c1e06e8218a60b088c50d5303a10a1302980c4c1041611f297fc625153d4bc6444886f0c4a4bc297ec7cf05bd435639c822709a243548e550ed89ce43b23a4c7490cdd4bee398850ea5f3009400f80dca16742cc28452f7829e0be297ad2ef259e0f641d752f396c2044c5ff47938f26142a977cea125de3d52978c6c50dfa19ba977c2c51e014bb60898b62a5d713541ac92bca5d3082c17c47478ec21d1a973c4bf0972066484252e58e6a143a971c7350a0d3c9e1ed83d91e4d4b861d58150a5bf0cdc10c478b8f16057296ecff11cae394420c8e528d671acc42852db8ada0eea96cc419073d4b1e0cf819708cd3f4e0a782f69c4338847e483d71fa520ce38b870f06c61bba071d00301c507b608292c6837720cc3f34159822605620b1c1bb03d606f20afc16303da)) (q (ReplayFast.packedGroup 6 0x26de29f852f050218f48c8802d00362a9c4e9823303c604a424793f1136d2a9e14089e3232227342638f1e850314fc2978aa70c761bc48de86a3050247128dec52f0a7e2a9c31d802d056e46f411881e302ee3eaa8dec52f0a7e2a9c31d89df005a006c47b8129061a078c10d8233257a264446c89d327ce4d42553d191139a14fc016801b290e259c15a908712f21a6c14c8aa711ee04a417f81e3046626444e983490fe246f481d4aa7853212244c8848f13960bf41a489d30c9a2a9c3f854878e7614fc0169487056e1a8c8e286ef05030a04016801b1cee079c1188128a90f00b400d90a70252078c1028315288d3f7e3e88d7b020a04b27e1cfc321e23f7aa42c61708c1520e2e390ca9fbb08c48e34f439fba3d0a90bc35916112cde5848b37242d4c261189308a57b4af475282c31d214af616082cd1e092f265e48bd7181e0d3495e54818e4612c494e547f8dba1b44391547d86be42b2a3dc22309921e4a8f8c34d23e151e626284d316b936ee213841b1b7551de2bd8653245d4fde9fb8f308b4f169c2d48722a60f4ccc98352df85d64b7aa39cb611906340c9758d0a956b2ad4a39830305fe2f5a9c7d38f1e5e151c79654758c6218cc2a1435195960d4455c5473954a0bf45634ab5977a2ad41848c2289e312ac2784f019d420b047805471807a0e6a151c54b0ace0a8aa37ce41035a3a8208ec03d084a04741cd546d8dc650a2008d03300220e8a97dc2230992142a439c22d25f517c636188730be14bde32f92f69c730f6c71c8d7ca4cf499c90951d586a20a648cd91d5231951ae08184ab08c6518423b853928d51146028838d0ffe1d0c2289208a8d743a410c54698b6612b42095467886237e2a31d24f04f20d0294ec61308cd490e0538435081d0e9621383a51ded40b625781c309d93bf694e8431205a004c00a924307993bee21883cc874b3bec00b83a49df7518c21084291df60fa477e83a2a8cb157431e4efd87d240cc0088efc9df73beca308efea8c714b491854618956119a8f2c65523c9436e86d80e4a267087c05e9132a09f177c8279076a6e30d2c86f4b478606433a595d3711515155e29585390c790fae2ab83ea96132c2459b8b471655517e307863ca807154c2ea53eb86e60d9a968c2991ecd452e27e93ea8a0314048a54fe58e523f92858c52d0ba90ca60c2832883df0eac094812b02d242c2075c0412805039607281ef01d519c639787e90fd6222443b92d10ce11e561b781350f294a4e3968187099e4a4a8b7c4c507f212a6285916f0951517637e832ca8b70f8422054598a5214d431e45f38be642f2167c351059d515e0ca84e720b20a1c0f246658bbe1cd43328600930f04248e84985930e26140174adfa8ae4c6456f545786160c3c54e5175844e45d2a2ac38f2896510aa29c5ab0825514655f8c1b05fe2f3aa27c5910b2e150a970d2e10431513629b85310b394e462a59390a89714ec29785d4a89314cc295859ca88f195417a5445a2c6077aa21c5110375510621883e123dd00e601c81ab018120061d58041255a04a40e18800a87f089c1158a10a7cf1cc49f3543da6c61baaa1dc5a30b994e4e5a98cd109aa332a978c86d24293eee11e80930e85217611d93928f931cb4185885d0fd24bc43f342cf86020a6434a86251f761f241674fbb8f961f647dd503f8c0240fc9bf5439832a08cc27281e2a84b421c0c98e771dd6078a0cec19d2849504601f9410913f227c362543787be509aa1ac11317f950ce306860f254550ae0cf910108ca50aaa18c367285f13cc8f3542d833e50ae3568340913f227c3f78380837b0c240de54298ab21752a13c55d07453b7665b8edd193950960cc802ea847084c23e54218d421302a0fc57308f944060cf9100a83b13dc27a8cfaa1871a9435485429c5f15448614ce589f613dc6724657802a38ba2b8c5710cae150aa0dc4fb09ea339aa0cc2871a65505e39e86eca82b00ec200880b0735504e2398db4880313ec27b8400a1870e7486185ff89ee13e42ff845289b313dc27a84d8a823028c017439f89ee13e42ff9411073d136635d84d8a823430c229540f8ffe0ed21ffc4fb09ee16841ff523589f613e491a4401812a1002a06c03d0732502e8619406a81306b426d540789ee13e40788454a80b10048268836a80703fc017540180a20ed20c4d047013209c40c48742a7ff007c12882b0a7fb16842024079806601e29d6c0d727594fee31886330bc93fae1ba86550e45068e05681a29bf301a46fc4f378ca61a32793cfeb04a937ce6f98f271e6d4fe60be817725e937e62bf83cc9be737e46f883d51be54fde74b82c51ded4fd68a182b2a7e732dc5ef862519694fc64f189df0c4a253a764cecd1d82105c76446138c2e184c39153ef99a24fb65f48625199d4fae306860b0e450776115873303ba0e0a9f4c6a30689431606b90c4a27b1ce489e53e78fda21248eb53e58e6e44f6117913c8c9f19443278542a7c71cdc3ae8fc720a94f861c181f90fd21e143c4516184560c0c8ba9160a7bf177c43c53638ba24d8a8d3c22b234d479618b90f2a34f47940744789844a469a2cac78926fd163e2c785948c031cd48eb45ad8e620c2c2d68600a7bb102c22045958b2a417a9edc73b0dd14b4638185f69ce339c47124ee3a5a23b8a9ecc1e127af02c4050445f88be) (ReplayFast.packedGroup 6 0x38a1c9c4d50d910e1626084bb0d4213ca140c28106ae0d545b2428198060d64589415d8e6e1df2014c0291c0e0f647cd402987ae0f54706401b93b6264439b839302ba006c1c2802912ae25144648931091e033c47681a780ee469a0aec3930052122c00d8956805b089c2ca917c804715441ce401b8052008c00d88af0916123c04688af0052123c288848b005a26944ed838511ee26dc14088d9068e01dc8848990805b006c014802d091e04a4288891f117e23dc0148481070a5154089853f139626dc46c84f902ba01dc55387871bca069c3c548bf8052122c4d248af8726274a455c73722c10e4e1c989908d370f647c04393870a44f21c8ce0307aa38121c7c3d707b63e2a1c2c9db13221cdc474822f25ca211c43b838f0d360e142fb438f91d222fc4c8822f25ca211c43b90010e6e22ac014838f07220e4c1c285f70bae177c4628441019203a403688af1266479412d8df2915f2644474822f25ca211c43b8737070a17dc2ef82fd12610e161c288bf0b060e3c1c882591be50e1601488ab23ca23a44c8822f26f60d1c972838511d624cc46688af127e04e41a4895e91d723a445f8991045e4b944239001108a20b401488ab09120bf4498895311921d7409e864d293d23a601488ab091e274a455c8ab11ed22fe4d28029092222ac45f8991115623a447d88ff0c02211c43b90011082418c39a822d26f60d1c47591fd20ee44c42dd890b84d22416058828a91d3122c01447278bbe1c9a281c0d10a0523763ae910f10f1230e38b86ec916f400c3ae48ab93220c244a74727848e0a52337c65505ed17be01b92b2805300a44d9453f86e224e229dc645060a19ba297cff51ca90e5638a86ec809b3f14734841f1f7900a64ef89db0e5e01344f1802912f20e5449c8363034217bc27489d30986141c45b8e1711b10e5602689e3072a0e4c0148979220227341c7891f099a0d8429789d309da088c29d9217037514ee4ed85bb04fa432c4df91de8a5f01344f1873d005225e4351853f0a5e144431d86ec809b0e541c9802912f244044e688dd13be1c9ca4c89db0d2613dc49c8371115500a602689b329320134014853b11ba277c393891f22de273427b869506da24e44ed88ab8bbe456a3cad1f121024292398ce8b1cfa3f042108e6c8a77277c02687270d2a0db446e89d309ea14ea34dd495138a24d229dc93911b2276c30085df20d10a961a58380809b01344f14029805226cc152804d26c10a960d0921682773e5c7d38f9d082e3eba014c04d034214bc014853b0036031c2ea804d034213cc9a8404d8d360a94261942103020e5427f93f106da277c49d892911861cc4116850b109a241409d804d0e8f0f4c226413b89ea0e441ca90570f2a242a026c93b072a1a6c27f8911118624149f88929045a277c39882a50986142c42390011082245427a88ab284206041b6838511d2121c490875701d2039c02680b5017604ec3a3807a92771a6ca10818127e2277c4e989b311b21cc4448834b13211a6e4d9869b127600a400d81a1018e277c1c78393288616ec46c893913b6259e397913292771a6c48f84e906ca17ba46ec9df07220e54321864512cd23162ef88c48d3726cc4ed89cd13a61a6c27b89f506da277c26285071092237442a85df12712376321864512761d6c46e4e17870a04e2708ce111c2e0f5470f549f87b211c22d6c22f0b5924160678904836b224405e82c70369515610e822511851fc61ab830b0fe14eae1169072a1cb206c3f183f9275643929b0c39328a923761c8839511b924ee1c883951266474449d52fda6c2210a3eed2fd0fb9527639691a6a9371cdc2fb4fa99c6a3e7c20d8fa8a933171c4ed5497817a449aa4ac5dd13b527162ef89c48423084439154938caa0bcaa48c1930679116e27c84f708b5485e014801b018d2cde90b8b36a91f0954133548d8aca38e24dfc20d137d17262a785c91aca212a959d2b300f54dbe2b6936ea9171a34a44c7150dd550861c983952841521e067944b845a039a9f8c4e3054927f624a809708f927de11690ca91bb23348e888dc93eb27d44fb873513f927d6397873113e9242e48591d1124120fe7a88eff057e3c3a152c393072a0a9240bd0eb102e20fa8b7c4e522dd4f9e105820503c546463419170a2df06548c8515d9f8a38447dac3d91f6917be48f8281a2de274c8ae9351050206544e684f7032625e434d836d041a276c4df93e727e223dc4ed85bb0906123c4e589df091a1cbc32189a510a216242f753f1844a23629f3c8d922de274c1408181032625e41b68195139a13dc8ae820d13b626fc9f3873d26a216ec29f852f07220e4c55393f1136e23dc247848d0c76111c376871708814fc6100887b26ee26429f3d44b26a145be8b78990937f0e441c985d70bba11044df516f8502083446c915d26a206544e6819312f21a6c0c0916ea6a30e3c1c981bb136545be2dd8739045a0e441c989b313b613148b789bf0882175c865515d850206544e6819312f245744e988d91272276c3ad89b2a37b4764887879ea2bb0a04058819312f223644c8915d136e23dc24789df0e6646f41a4894ea37b2a9c87c515d830208ac0c9897906da2a9c0ca89cd09ee02c48ae4aa7819e24e24dbc391072a04d409b896685030a044a7496792ce47444e542818502278c4db83571321)))) (q (q (q (ReplayFast.packedGroup 6 0x6c2a1489d8b12464a361c4cb0bba171c394869321ca227436145958fd21f943e787d90b2925667388e448c5749bc946862a92a309141208ed08c6f0914120863712c1251611393a48423083c10847958e5a1e524a0c72922cd24fe1158382923f1cb448f493d8bbe526a49cc2290a1d23ee12e914a91e3106ca0a48e5845e40fa2b7c5550add1f0639987c08b4b15042d242ad8a820ab2471c73926cd236e2a887c488bf08bca1f41998332117a467c739273d1f4e1ee8efc8f27088c3c947c1861e399a0dec2270379169632c9320878308f42d242d786de1f4a156c65905590b5606d83c0854f0c0c70d40f391ae26344eb822b05ae26340798349129503ce4c68245048603cc84e8937119e25ec4a0822b0bbe0b549bf830b05fa0a9a381c30f2279190639e913485af437416b89368c6f377c478456ba1b2419414a453d819e47ca286c971030a243a16dc5df1bb10b66111850c83d71fb41bd40f3926e07ac17d80f3133e27fc47385df0e6e08ac16d40f383d6263407982210456089c46088bd11ee0c4c18c88cf1196231c16788e481e7263439681eb05f60914121838301e61a3c37f8695067e25ec16a88ce81e7263439681eb05f60e0c3f2893706e2150429880f306260c6429e863705b21c0c32088c70ad62392381c9370482090c2ef89fb12b218947b1828f1eb519063f2872d126e0dc416a89fb12b215ae32286251b46214216cc7e50e5a24dc16c896b05af177c16a40f3931a1cb40f582fb07061f9449b80f305b20b5c2ef82fb05b70b541c142d785ae25aa16cc937048a090447188cb0bbe4bdc4a2895711b6233c98a88e481e7263439681eb05f60e0c07987ed05b20b6c45e87ed0f22263429e88c712ea233c21788f711be2304170c4cf23490b6e1c182d5126e033c1c187ed06e223f409a8201229213d44e189f3234e110c03b89a685b324dc1b887070bbe238c47e80cf026a0802079c7e90f9e26340f582fb126e091412181f303020cf407987030bbe25ec471834d05ae25ac170828f1dcd0b5e122824125ee255c4f389fb239e2562079c1f703ea1f94831898d0e5a07ac130893706e20a5414988510ad60b5c16c864d0c8e14f407942a792ba255c4be40f3848a37bc77a91a90f820c8c07982a685b3236c16a89e685af1f9483181f5126e0a4c122824303020cf416b88cf069a0c8c77a42d7848a090497b87e520c607d449b829506e21cb40fb88510486060419e82d512d625ec16d834d1de90b563f588770fda1de449b824326ee24fc89841eb8a82091429881eb13650a3634786930d2a4c920f5c2d903d624dc122824104861cb429e828d118e25444ac822b279213e42ef87ed0fca418c16a818105ae0cf4179864112810b5649b88c7019e0dc4122824105aa24e4100428d8a82091429889a483d70914120824325ee26dc47d828d03020cf40f5895b12de25fc1a4895e83d7091412092f7136e23ec14681eb0a8214c4396853d07021f944d282d7a0c609141218181067a24dc1b888c7127a25644a090770bbe1a54191885110f20b5c7b348fb85b214f46af42d9848a256c47d8faa851b26dc122824125ee24dc1b8824305b2256c4ff88e712de177c39b822b05fa4dfc3f687e513220a3442883490d1e0cfc4bf42d9936e091412092f70a8214c429e89bf044243bc3f687e520c6269416a428d926e0dc4122824104860bf47b38f591eba0b64146820085ab24dc1b88245118e24f44ac80cf0bbe080414a82d905aa3d9a4dfc9b70a7a1cb4122824125ee24dc47d8fab118e24f44ac89072792177c47b87e5132247e44a0453d86ae14f24dbc541048a14c44d9c943134b18f47d549918fca418c3f68371019e08ac43c82dd040124ee196893b065d25e6341808d04cd25d612282991de9257e17e92d08a7b14f447b835706b2241a4abc24504820c54a4949538fda206c8a3494f807648524a2c2450482090c19f833d0e2a4ba249fc5bb120924ee13688a0927304bc17846418c8247e249ac5f700da160c1334933864a0b6416d9012926308ac0ae492184564dfa37cd2f7093114f64a1895b069a2502216c24305160d1c29e8027082224c447189c3133624ac068822b017a039c87c87730df21cb440a89ff085a24841fc89ec9263090c14583470a7a009c208818b1242221446a88e7118223442ee85c721ed22164428917125e243c2e3892984564ee2442c0bd043e22142ee80d1276e3f944cf4885938e158c4c4418b868e062c1b08931110a02f410f8929138e270494989889263235447388df21c623020c5c93111aa237c46088d1119e133429f818b21b924c644280bd043e24a44e0898912ea133439b931a9253177406893b701ce264c8a68772910b245c491890f0bba03441fc822b110a4372490c5310032138c81581ba923f0d349e449158d2a44a2488c24504860d8484e48ff8d421bb247dc5410a6218f247bc24504860d7ca4848ed89a6427a2cad45d05bd10be0cf8594875b0eb440a882b085e1c0c95f48b7916e476a475c47308ad23a633a867f0e4523661b181e2823300f408c48cd8ca21602464c03d01e2046608c839c918b32bc6258cb7195a475461348bf9f8639fc2108fd6915f0d5c5ab477d8b4600dc45146c98446088410f8a528b2b091412186ad068914fe110821f11a1038e11184d3017a) (ReplayFast.packedGroup 6 0x27ac4ff890304561cdc09b8e6e85c303cc17082831c650b861be86270c4a03cc17082851e250b861228ef3058a3a4c1208ed305c2009c215901f1e1a0fec43190472012484c14c936f08623c2a1fdc5a30a62173421390bf1e110df60108f1485c3090c772424f830e0b8208ad2f70635008629885410c761504298863d004203cc1a38365135e2634476891a804300844dc802113e623840798347126e04541be8997017a14f208ac9370bbe03cc1a389f90b8e4f3c4cb40e9819e368a010c021048200642458685091e25e202bc9e10c4a2772013c0f3068e275c013811501364df402b409b902a2104300405793ae015c08a8989004e08b449b85df21a6445404d910b219a24dc07483fb07fa0e2c0678239049e42f46d19127201e210401980510a8e159441885cd202e218c34b818908a2129a127c93701d208b426484a10946093c8ec9001108e4b92127c38b045a24dc067873509ea177c079834706e2199497285030a8e2104019805120c61f64428926712760a52074c3fd045a033c39a85df20ee46f43dd906310921de4438850b25f603a48fe85f70066151c3a6409b822a275c02b898921a6009c49b87350bbe093c3dd887b20ee47f42fb8547013610742109126851b134ca4b424f9092180208ac8d100ae239c46a8027126e275c2ef80f3068e427c86c822f1bb21fb43f287eb1036418c43b91470f3e24f420e8547120e2304264809ba45a4134814405791ae275c01389370bbe08b412790cd131224dc067805709aa368c2ef91a31082418c14a804f0fb208b439a88490342170c27a80f3068e0dc440c8389051a215408a81851275015e49b85df045a27d40678735131210b48708937019e177c11689f5085a1eec14a90770b7a170c39a84f500ae20743bd80e901ce013c458846a80af24dc06785df045a27d421687bb052a41dc2de85c30e6a13d41b8823921a644541c5809b00ae14dc1ec846b23b2449c3b984c70d6a214489d86490c8e201a29bc22d0e6a140a235c7df01e60d1c49b8371047200cc93392150d2a1da442a8189127510b62de822d10921de440d91dd01d2039c01990d3012a19f2127c02701e6060e1a3937c804f093c0c189d7004e03cc1a3842d110a244a216c24f13ae060c01380f306be11ac216898c88d724dc06785df01e60d1c4e3899f137a1cdc9e791f3279210844a9442d8e5224dc06785df01e60d1c1b88239279e47cc9e485c70b8616f43f687e512e626ac45987791036418c3ec869509f61d748699077052a2144019804f012a030449d81890ed1093e01380f3049e0d9448b437d81e60d94493424f926e060c06789d7004e177c0798347120e243c39b93cf23e64f243f6881b21a610844894183804e275c07988c103060d94473418391a21ca449b85df118e060c3f5887726ee171c469418381e60d1c122824106fa472c17d82fd117a377c465402791ae24dc06789d70bbe03cc1a382450042090429b81830d62009c3168737279e47cc9e485830a8e02f405c87ed0fca1de4831875d20ee0a54036804f0b4650ec2b3826710c621ac432904720121d944088bbf049e0b441e083d321fa0f641e6894705323be21e0c58d241601ea013c0f305060a140d0802b0042009c00c8997085a26120c1c18303420d9c079418b826a04dc4034183830624444f041838306231c0c186b1034217f44a3418393ae1ca4217831d034224dc2ef80f3068e0dc429f818b0306235446f88d109f6035c0c38693099e11ac1c088170b861fb43f287e31036418c42890c1220a1e7c2b483c0830710bc0c184cf1369060e18e818313190f0630183c0830724dc06787290bbe03cc1a38239279e47cc9e485bd016602e43f687e50f221de440d906303061d7483b8295009e2efc3d887530712445445a4115845a13d449b80cf01e60d1c1b888b1131225c42f1842f1222264c4cf85fd030e13248d1872b051a04548414223885e24444f84115a6b244bc420822328f6168442886290c4625441fe8115022215a442e49438c4a16b2483c36501e517f649b85e309f6241c10f895b01e60d1c1b8836712860c74217872d21de25543f687e50fce1a4c267846b0fc6206c831885110de1b1c2a690e7220a1e7c2b485fd07813a2e107820927b139fe2aa863c9cfb019c9244e71817a416a733c7290c4a0c2c36291250c5d387e0cf86ad23ce11941a04931861624c270dc9c303c123660c988d89c2f48ec20985b30ddd3836118820303bd381e15b8faa9c0b13f48464e039e4a0b1477a44a981b600ba0a6c0c501860532111c187044612a26d1c22d20fd312e35086ea984f1ca42e391a096af1a4c2638851108244b2553c71b0e1e1a323c1c0e901ce0144019809500f61e0c06049f589a2520a4f6c22500ee431c9c049e386ca079a403c80726dd15de2bb93d28037006ca3a49df80364d8a075c01b01d5276e00d944e93a7006ca0849cd803650f24e5c01b218515c600d8570833b006c0ce49c5803651124e1c01b22c5163e00d858e8c9f006c32749c18036441a4dfc01b27f509ce00d8272936f006c9a045e5803617924d9c01b2481269e00d9122934b006c8bc40078036001a3bbc01b0eed25ee00d9070914b006c45241e9803607a24bac01b20bd1bce00d86f292bf006c7ff495d80363ff20a6c01b029900be00d802e8a87)) (q (ReplayFast.packedGroup 6 0x19ec3448450921f30641808c6691af397446b8e58921b08c40ef49099ac234941ed8d9e920f38847db8e1307aa3862481c64f0d19237e0b48173043100a601488df1f292406376871511fb16044ba48f9815607f2077ce291cb2398472680ef2136008a47bc6550d1922e645c8e5c91eb1cec37548eb8d763c92474c20d040e078a473c7150e161a32470c1d3038e08622b7c7170ade1bb246fcfa107b63822412c2311049235e1ed8dd0855f0abc2a148d58c9e128a469c6d7229523468a085111197110422448c788f60f2a460cf2107b637ba45ec16b02f2086245dc2cb1e4922e63358e60916b270c10c48b381fa00ba458c55d28bd22b65078a350226287a449c19303c122364ba86e8910b0c1460044bd833a12f219bc333066e0a2a440c50d056912d625a821090d7114437493ea903338cc78781ad1d25066e0cd8197005d05be022816502de161440c80c7037e129a432c0ab08252176103910c90ab0dd40a18218909f036422548319c063a5240ec3df11d520660108585008a269c063481787c223aa032c06500c20862400c551215d1fee01281288fc714f43d8c1bf04311dee8af860f090a18ea3a6c0a904310566110830902b11c8e208840f0b6612f2379d3bb0c6913f627e8e7c8aef13f42bb46b589fa23a234bc4fd27e919f627e93068b4f13f42d3467389fa5202334c4fd2539192627e8fdc8c8f13f4a3f463789fa4b7a313c4fd25c107be27e81ee8b9f13f42e7411b89fa046a310c4fd28d5184e27e880088c713f4231460389fa46022fec4fd27a1161627e93328ad313f4309454189fa3c9a29fc4fd1fd514f627e92ac8a6f13f4954450d89fa450a281c4fd238d040e27e8102899313f44d244c789fa4512253c4fd204d001e27e8006894713f44bd44a189fa19ca235c4fd111911a627e86f2875713f41d5445189fa1c8a10cc4fd043110be29a863a885b1af445143fd8026462a1fdd04724250f0617f8c2082470104091411d835a04721bec46908290d162a5803d1fd10b863e1803d0ff50b7e423900128950b761818c3085432b7c63a8abf061a2f3a14ecc6f098e31da136c26d19950a6e09b91e884db33442638cc884d7132426a8cd884934e145a942398ab648c2111c4670c1e1a7437641f7a0660e8c0098529079906f639684d7017a06f20aac68f06890086010894a821f177c4fa402b848a09041898dde804f134484f402193ae008439b898c80432634079893702aa00ac1a3862f0fd621dc013810f004225bc03a8962804303cc01088d700560d1c31787eb10ee0a644d780f3068e24dc12291fd074a43ea087c0f306ca246a013c8d703ee26ba010c0f300420d844bb4021926e00840aa802b11ae033c079834706e2009c4cf896f12fe08ac31788f704461fb449784f7030e080409a813d120612244f54027926e00ac46b80f3068e1ca4013897106ce18bc0d087eb10ee08e403ac7290b8e47f2013c1550056235c013842b085e23dc08780750492264c0c3890e8493092449181f71369092639489370bbe03cc1a3818720ea08e649b91b10bbe033c079834721f64f3c8d3803324cd043e0798347126e25844b489090c5e46c40fb87ed11021f8c873407591ee10bc010802b11ae263449b85df01e60d1c31780750e0a264203ac0f3068e18bc3f487cf126e177c91282490fca1fb48d88729019e08e403a81fb09ee0b7c49188b921f64f3c31691a70b86043a03ac22b0e5224dc2ef80cf06e208044288135027a1a4c4f2848911f100860aa802b0042235c0798347126e0dc44fd896d0bbe01d4135897d085e27bc27b899d12221cdc3178a010fca2644449426b80ea0554010896d13f600ac46b8299126e177c0798347133a1cdc31792250fca16540fd82dd23f228041b2892d137607de39b80f3068e24dc05e90fa80eb24dc01089fb0bbe05544b688bb0056235c06780f3068e07cc0fb818104d6267439b862f236248943f487e50fd609243e78877053627a4136897d0532061416f892d0c920d942438a011352415487d93cf234e3a6c2e380750ed2485214dc93706e20914121864d10a24cb4347834512f909ae4b6831b04d625f4136c42f11ee27bc0c3892c84d7091414c8ef282ab00844ab89dc80570084122824105f600aca498ddf12020c244ce402b8056263449b85df05f6235c0798347048208ac39b90dd0fda1fac3bc8877126a1d72015c99b05fa25aa010c02105f60c2c180830d0c6d008646b80210055043e02780330126168c0878e8305360a74811410f8f4a40743a982a1109d015e4088e8305a20f02015c0f3068e0914120802b13361ccc9e481dd0fd2279c44492f70a7625aa015c72f01e60d1c1228241131a18bc0ee87e91392222497b853b12c9008607982e10506098c130866311ae0084013842b048a1894313802b075e4bbc7f3805713ae16244c689370bbe054c0798347048a14c400c88e5244a013c03d875f0ece1ffc3fe8155073a4b3c9fb83df238632c202bc6690c4e188433180f3048a090418d92f700ae0d841b2810f133623f44f387c11255043e2c289c911ea01bc1128937019e0dc427c8137021e143448781130f15043e11280f3068e24dc11c9311236239bc456890d04d609b4087902280af198c02b402b81e60d1c122802b04820064086817702460c6c1b292f7133e) (ReplayFast.packedGroup 6 0x10942138f909caf395c2118e549feb471424f93b29f0731c49c58cdc9d530b0c1668ea895e330045ea830f15452b2e1858af0882f2b2c1868c9a8687105c7c1842306853e3e38a8580882f3e247c884171f1d245e92889169f0b031406189c09f073e1420e8f829fdf16140634feb9f123e142148e508ad32d4c635834b189d11862b484609def3bdc15f8f309fbb09d42a14fd780260f3a357c737226518362e389068943183425045b58b6a1aba7dbcdf91f6d3f0e08082b49f83012429e4fbd8d9e25be4b78450896b12d410c4fb79fa60f24940857b05ed3ebe32983ce9f4f1aac2a14fa188a215dc3304f938a96153c7c94f9d82020ae27cdc04927a93e5e7d284509cff159c71c460d8c1a1b3473f4f958bbe43327c6c101056d3e2e9bf838326963452620cc4118ed314e1a4835718a534961408d2517a12d465a88c6906b62ce259bc3571a0d2c2659b8b09248a321a5a8c35706aa2d427adcf5b079d3e06932828a9efb1ab413c942c98bb0d241ab8aeb18b931368fb8c4d17c93dee6308cb706b22d2a7b9c5a728053d9e86888fc9ec74e845af4b0f9a0e33ec2678b5e915f22bc5e78b0f06b22fc259dc2e506660862418d2bd106122be4578c7706b62cea457c355115d3d767aa86bb1e993d6e3d68576984f1b5c365896a83ab082c61341c983aa072410c4f59833a13020e8c1d1038a08624c2c71b13093cfe4c3849698970adc98e8602820304046254ef1875604a2452c6cb13e22292771c73f0e7a18e2739c71d0e261a32729cee31de114be7fa852f1ce6105c7294f2992361032793c61b23a119a6957853928c112d625a866885d3041408082e905653bfe48d84129dfb1cec3464ef9959e2f7c0898b4a9dcf4c748a5491b8b5e246a769c11302bd3b465fe8aeb17a13b162ab94289d7f0c3c98c4eb98c66128a73ec52924ad39ce7fa8e509207174c4814e6f8e761bb24b5c37512d5398e39f84489cbb2c8c59e8a7f16c22d1c5814e5b89ce079a72cc193015139360d1942d249d38ee38d87170c3a1792714ca5115d62992710c20903bd38665cd8ccd18d630b45a38ad69c273dcc7bd83d51ee138263d689f09c0b14e48584e039dee3a5c1608f169bcf379c7018f2b083e38da701c417083638fa6f3ce3b1e52109479f4c27840a077a2e4c4270b912d1e1138b46938b03cc4e2426b89a609aa500c4cb184d14ee399853a913b1cbc44e4829807620a2352c6191401066635281989bc712ac2958413004a14b423340898112020c010802e93e3091c4f84de18e5217c20dac4d3036917262d185c8968f177c5a34189847a06226eac2271cdd374e1b1942487271cac1c9463786ea18da139c24504e5308656f8c2116bd0abe0cb82ae9ba30b0c77f4dc785ea4c4c4af4d9f81e6269c486499f933e09041784d3ba68e2d1269cc2811a4b321c1ad8b3c8c37186c9638d7a99b3422426049c1a6262702637c30d190930ae185830915d1243e48782fd1855306e185830118352ace66e8bed061631c21e0c3c118de2a8c17e8ab298df0c0c1848bba85bb0b7456d434388323e32157c0f3055e0d0a633c7bd0431312e0828218988b311421184251a7531166e384271a712c5e6258b1717aa0d3c6224b17962e0d545e34c4b96822c5c5984c2189ae341a22ec2b108ba0aca60ccd0718aa0d3464042af84ea0abc1a040a9815209da56fc505239a4e4a334c1030cd129c639592fd0a1528de2688c868a0314042284a2d844e1f261ab87c894030cd4159440f8156103a4ffc3350c0525fe0ca897e93f7452c8b849f98e2e1bba4bfc20f0422064c4bf49f3802a514a4f8c25d1c0925ce2bb89728d8b1cb43629125239527be07981e503ce01044e149eb833a12ea4f4c20b015e257a4f3c343032e220419f49e586ea257c0178219020a0be24f0d4770d191ef60ce886481af035c3de47a98f522b8a092c3ab02492776635937d1995275e6658249a8f2092232dc65b0b010ba61b9821882a30ba40a849c99fa612624e3cbed15d62f3a4dec9bd1cb5231e27e88c7043126f62108fee937713b462584f2936b3df472784271ee126ae03589c29353332c5758c6a934b317c89e8ca0933f248c17a499d924643fa3c9c1850f25266e51b862514e1265e2a893751ead264e2aa86cf0bf926465a28b0b06022c7a4c2c7151309263645e8fcc931315f4346865504a926162dc89228d5b1ab4965497f8b4e1aba4bec9690a7d25ee2b4908492f32f543128c9292ef4bcc573497389fa0f3a4b8c02501b925be8a5863b0a521982391c723037525b692982b4925f1b54497496b924611424b4c715066a0bd24b2cf151de60b14749495b92b637541ed8e7292c71cec29f4961828201aa4adce631cd20f646e943c197aa0f0456246a794a2283c1818a408b5316a435385428a03140432d854281c707d40714957945e28141818a2c92ab287c5288a6525d629aa4a9ca6b146a29a452082cf149125461148a08929714cc3404947892a1cec79b4937834606ea49ac56902064212497c6e108a124b611881e0925715dc1e64927924e3afc6f383d71d89249e49383db07aa378a493cde107b23ae2491c65d0cb2150a48dc5b308a1245e28090908d0314e433046778cee1a0422849139e123c441ea8f0a8dbf4fdc1d783db25dd0b5e0c382d68da71b4c36f84509223))) (q (q (ReplayFast.packedGroup 6 0xbec17c8663062a1a2433d848b0756524446b48fd81e6174c4ba86ec91af16ec1f083310c5e374462d8e351e2e10946f78f211cfe3b52317ca3517a22ffc472833c8757465c31f83918c32471219ecbd517762e045518b4718150cc607985d312bd0be60f381771fda3fdc17d831b06ea0a041198e7707560dd42dd84430a2a312c17c87150dda0cc46e88c5b1c6a33ac4f484251f3d0cc66018bd1178a0d3487a4281892e4bdc857833c833b03cc39e86ed07c21c5447e40ef84c6095c130827d050a0a1c2dd82fb230606740778663062a0c641988281106234e48528f991c16235c1c88b231b9a06b499f8b1f1d6a159c753433184fa0a1414385bb09163d8c4aa9473215e42941988d391e3e0e444728b0e81df06748c1826304c20a142dd80ef02f60c4c3178281106234e473380291212381422384391f8518be0778313033a460c12b826104fa0a1414385bb05f612347b1895528e642bc85283311a723c7c31788e5274d0cc6873833081df0674131825704c209f414285bb06360dd4077849b0932053c32f92f7215e47441408d391e42399c28b85150b4e4e642868451067610e46758f9f07b6383a19dc21906763e32733d3f31e4903be18d82d1033a0a1c1309183050a09f42dd83d301de399c8388d391e3e135c4f44ceb99d618946428d0914d224a467444d7888633ac26b909196c22cf450f892916b13d8e418828196262f445bf8bff05024472733c497067b0f848e840ef9fce0cf48578b0910623c7c0778b13035a3a524f4d3ef1e4906768c1826304ae098414280f304fa0a1c17d85d30ba206744f4831902f60c4c733844d0e7a1bb422387150e2e1c644ba86a321ee1604418843118022f7c5f48bff220a16247ec4e67893e1a848cf86ed10621cf486149e9a306012c17d89e9062a1a2473787170e321a8c34b8831153e28d45ef8077212127a6079849b13d20c6c24c873d23a21bb47338974833b17442e9918304c6095c130827d050a0a1c2dd82fb21520674246831320ea430441890a51c5209261248f629c533c7c7148b37227a320c59e8c8512ce2e42854d183062a122c73790750d3a1a8c1598830833b460c02580f313d20c6c491819d01e60cc488290a9106144165898be9099a2fea854c3e11e7e1cf44afc6ed11fb1c5c47e419d8d4242a409684b912be067416a81fca203311c58b8883227a43f62ef8b769ddb1a84a4249e9a15e03cc18d837512460be497b8205042627a424b84630962505a198c3311e3d2c8e5b08a7f16062d1c59143319fce3a7c76d8df71c7e3bb47a88f2b1e8e03c4198804f070e4872675cc871a1633ac4948a6aa1b7436c64a90cd1931436e89e90daa1eb2f445ff90f517e543de15886970566040421d931c9f5b122c24083ca9f333c7c65b8b4b099e32ba705ce0b1f320f6c7d64e6787c212641e1844697d72fac6014c5ba796321c1a48c5a8c5f0bec6408d031a0e2d7c31784cf0fca33ec3ec849f18aa1a548b98e670532341418b8c32a1cf2ff458984d317d1275e1248f6313ad43966688c6b069a313a86cc23121612cde64090d90692455c62a4617966e320219fd0a304450cf624f8109067e0cf430b92c6a1c7177c8674fd99f8a3a0420d8fd8a1c3065425d50dba19e345a860d0c1199530866109392a1b332041aa8b5e9ccf32047338d06a18f1a8c34b50c397a244f45fe50c1999a31ac4728a5ca0eb41d45f450afa15e0422858c1e71cee2162857c49f1af537466e88f1ea14b127c8cf509b817a03927f2c5dd1fc942465e88be9146a2ffc5898921017a436a846cea1059a3d52841c2b3263a1a5a829d05326dd42062d590e89e8b106c7a24dd19ba23d4283fc7150e361c7428048658b562192174c2e905693f567ea8d0698cf16ac21a8c66a0eb2dfc5898bff17fa0a3451a5073a06203cc27686d1093e067434b8433098141c66018b7f16262ffc51a91af17d141a678f8e95035a38d27eacc3319ea31548ea8cfa9f97435c8624d139e7e2a2a2d9c5b320b9323e26884c5191e0c3c689467d934e422a0e9cb77172a0c3454441c783a6071c33e4fb9857635625dacbb51c191d2e3a58fd51f720f647e5505f93961302652cca51d6e0c2c17e8c36a0af44f46655055a39e33d2652ceb7183a0c046424a1b98be32941858bdc86ef1b241bb822d143532f665e830b18c53e9e20489229edf28e4529830b14e53ade6008bd1060a2ee2755ceb705960afc7554eb79d6e0af47b744c7898e3f747d3503f814a237a813c40909d9408e11a93c0a02f25d4375500f924643ca7ffc22b0f913ff61828bb6976b0314061895d2115243e4878bb4983731d460d8bce8e9b02943a64bb598022ed41828bcc9f4f131c7d34feb81fa180a574cae915820c2c54f4faf84564722199c33305e13ca6483895b0852109c8ae469b86e6479c79443c987920f2c299929a87232cf463f84cf190d0e3e34d838f07213e4600f80dd02013e1e3288fae9d6710d410c41c9839213ca49cc1a325b9227e03b822d20e624e216ec2dd18e116d6396889e86730ce42da4b1f9d6638e475a4a7b9236412a512ca2526e6286a183ca7b163e29f41838b4494e313445384e01996a2b3c1878c608d373e1c34d8e0088b3168c22c4af1814e086220bc41717b52b2e5788f9115962b127c8c30d0612324a72bcfeb1cae) (ReplayFast.packedGroup 6 0x2cd464446478b76130c32385d706ee220c9be8c9696db2c5c5d58b6d1a2a44746494ea78b764d2c18590711d4e322478f8c6b09a62cf2753c5bb0986191c2eb83771e4a19ac790437786ee3a9a4b3cf451f5603f409580151152208c13e90af050e0dd401088df1f4603742e88e7b124641cc096945313ae3c3c78f82c912ce15a2839c4ed0c8e10f41c2507199222e4c4178a529f87349478f4fa39c0a1d049b484c710b13e7e1858c808a0f4da428343ab866241d2124c3311e8a16ec1d58a9504fa3c1c124849f09da135e4eb8f0e87570cc47a2808b0756080c2dd827d194a3c1c69291df184d0eae454808b06623d141d58fab238218fc7d8938686630cc47bf85bb0a22349426b8f1e9eff22bc4f44eab9d563dfa157c2b5055e0aca7b1d2e31ec60b244b34f9984b63f4a206c59304a6099a198c5d30ba2008420689230e7a0fc4288833104a623f27b1cc010cb61cbc5b891331a23074c1878a8696e32c2c1878a788cb72f5c1878aa4881b12342e8873d0b760fa428884430dda0a1c350840d0cb52d1e08082b095ef4cf46884a779d6a43c40774a55953a2edc5e78b7b168e2fba515cb711801288e5118a771456447452a4a8395ee2a0c1ac8ac69e8b3ad42264ee7832202ba75ac3e901dd3ace8e2931e9d4f311c8658b169cff07b40f04b2d80420f7459684489ccf07340e084a68a9314543a044b5a7223cc42a48f2c88eb11dc23a84b49cbb0dcc1584b07960e2c62309c61303bd274e010922713a52c1e57d8b0b14f22d1c5834e0f9f3e3e8c1eb8e0e93cb26dc4f24d1199be13346884e298d961b5c2fe4e199e7e0452283d21b17910b7e16f850698a331441678cde8beb1cbc2fa4b4b995e13345a54971915214f44b8812a9c0708cc054c1e51cee02a207dc12901f60792198c73d0a220f841984dcd806e00f46ee4d9f9f2a2f5a69dc0d51b3e13ca68bcbef14662f3c4728bec99d7030c062802e979b1b5c773863a97872f0c5e6834b16192e2e5bf8349171532265e88c43069e2cf262ecbd125762ff2613cb1f162e4e5c116913d1f2a320a5e9c1770f7d045608a84969793516c2244bbba50a3a0a5d6c20d040e077a0fec0a703f92e261b98b0896e32dc469d496792ce3cc2596c4a908812c8e1ba92f7261e10dc286475b9062524417c8bd716ee28bc5e08bd30eb62f524f9d0db175a177c68b49c5a6aa1cac39a8d18919f33ac22844a981b212a2461c5a72732114237cc3491659065e84e91df032e4ca2124d16b04911b46155909c8d5f1c3c461446993e6319a1cacc5f06aa2d2214dc4c519120a6c56142f9a27a302c8718b808493311c58b913d219a177c5bb8b89069e2c0208cc70d072903be077868501de1564142827d236e18e484e826304ae483c13082870b760bec12483d3050205dc0f3895502322304701424981de156412b920f236e0a1414385bb04920a040bb81e70d5d0a0637c831a849303bc2ac863b0c1e0a1413e91b70c7242743658257241e098407982870b760bec140848d02f605b40bb844905aa012c0f382f9218204647148d5d0492319c25c428187c2156431d860b0a6a18e436b85d1050a03cc18d828106ea110c234465b9bce386230ed3950b0d0a062ac91b7050a03cc18d8281092d15e61e1865a86a327c44ef42818ab24bdc8e8860f2442277c2e88579184d085e8748eb281df03bc6e6418b8b76255208cd397188e177c59140ef81de098c12b83d30502130c130827d050a0a1c17d851107c2112408c831b090a271430e820f0412085c39081df088204343fd85ab0826139c8618d5d04ba0dcc60c8c5d06a2233c8f4818b1acd1876142827d01de0a044e2831b0cf6144426185bb05f6187410d81cf177613ac702849f056620c419e86d115d643f45e44bbb898616ec17d86470bae1b445dd8d0319022cdc6ec4bbb95d6433464146d1867a2bac8668bd68c3b0a0418d867b0d1203bc288844904fa0a1414382fb0c3a13ac70280d5093e077c3fd90890da251a486190c118b64b8a4e2c31b0cf61a2428884c30b760bec8c184f309da08dc24f89c513522eec72e49c5898616ec87b86471062175c19e888315d62f5a08cc51108920f841e984c301e60bec0a9817702f605b402582d5138a13b473382170e4235849318441081600bc4d48bbb01da046469e4e6781e614440bd8177138a13b424f84f30dba05b422484c30b760bec63390731062271c88092e29c17059c10c46d1922210cc05b461d850a03cc13e85d30da2139c32391570876179487b84630c3937460e781c304310a061408dcd906a03ba591cb1f16460d541a78c4285030c54077827d050a095c18982808ff700543fd42818a220a0269cd2f7215e4742675c9f10bd12eee6ae80a1017a0dcc58f4b2396c22cf411590ce963f294450f834b14911abe5a58c61196632745cc86af14b12c3e73e921b20bd259e7a28e4492bf17942c04955946a2f445bf8bff0456438a484ca9f17a21c0c5fe48d79c0a121484443ab8b7630045898a3516fe2ffc4b38be885f3439c76840ef84ae0a1414380ef03ce05dc17c83ab062a1a2433d8285050e113411981e5041e169c14385bb1c323fcc6f343ab83ce05dc7fb831b093612641198ffb0cbe4bdc0f28e77021211f485885390a2a4e648c442f9850a0a1c07781e702ee098c12b826104fa)) (q (ReplayFast.packedGroup 6 0xcc401084c08d8b0204143821b03ce3fdc2ac80210662091c12e877b098246dc31c863b0ba21b5c5e684ff11f6267c2218fbf194a14bc86044c1848e097433f86750b4e229476240818102124424584c104361b14093833d21cd1b162cd88e71cde3f0a354c4c509a23402260c2870102124410d81e70ff6166c4738fed1cde2a9c24588d717924a8ca29421b850e00843f184850916086c33f86750dc6156490d946d09e613ac73e80d51c0a1aa42d393030d8a08247ed421b80421f8c2cd84c10916086c27944c18ba21b7210dc3310fc6122c224859b154e239c143821b1792083406d8bad13121cec27588d70981086e3f1859b004216ac10d86dd8dba240a10dc7e30916420413e859b11ce3acc14385bb1c0a122c24884c3043621647d5882314722a8c11288828437077c19e821b1046220e6068bd5178e306448a482398062f143ca8bd08fc7483c040478fa3820cf23add23713a509ae1358af68e07172c7fa45e79f72356a2adc70b0ab515e62f385788dfb14144e246f3848a22ca368c6fd12750db61b689328d8b272c66c467d843e1e3a32dc4f716ad18be36d89928c2b0f847db456f8e1e15ba2f9c0450fc516a62aa86f28b27028c70b458781e627322adc71713fd141e1ab86c485b304e416c446997d62ff2206c33d1bd63eaa205c33d0c7e3eaa0d7c2ad036206bc713433187e64e1a156cead1ef206b4727429d990a44f46824105856a0acc0828e7a85371cf427188fe833b21945789452815f0c4c9e0408990b218fc0a18648810f3fb47fb89ab03c9020653b8089091a0202003c24704ba001a040c287015e02240438e05033a02044118231053a0a6c0f2819510ca14bc68b429d850e02bc04480871c0a067404081210462008414d90d903ca270c75b82511bbd0a6e08f81210462070c2758e050042022c2439085161e154c1338169048e09740c58218810300841438080833b08c40108fab067a216407e863f0242064c42a818b89521122044c089033a062a044c0871c0a0cc47d58859015e09f48e281930e2a127c14392070c7e03f40ce85bb053608cc85887fb02521034044429b821a13ac7fb8f0f03ca0bdc10d824707c20ab46899355053627cc9588625191642ac562429ba27a0a6c14e42ad88160ab42348f9514e511a615685df105e1ca486d440b975e2e545498bab21aa2e72156cd15227a325a0cec331010e02bc156828704fa300470285bb152a4d7432d819d0e5e08cc20b882f23fa091c43e87ef08d23fdc858840a88d3196c39781c30ff602245e8830f27922aa41a68a968113524415486ab0112500c13344179a2230020cecc010542067456584d1082e1c0c55442ad815e021c70283311f5621640c992070c7e03f473e802104fa0a1c8e2849f0d5616a4a01855b055a08cc0f287fb02520224133840d85d637442219330855b0a8456584eb055a3c7c2688c8f098a2bb2198c0af050e075419e80871c0a16ec198823328fa3f6c15b89550817300454a935d0cb60bc43978247105e3442198c0af050e079c261833d1802021c2dd83310aa606749aa83f304ce091c17c845f16ee2f5c4178a2e85f30be45bb8d9f17a90cf619e83ab11763a521d5c2c9058e3a9219ecf071e2a0b347494331815e021c1438bad0a0d06766008acb26ba196c150822d0be627dc33586ff0bbe29c45c1408794ee0672040c231176a42547ed8087010200ba14dd13d05350926386907e833b0fa405785d30b76092411983f1091a1cf42748dd30886067485188fd0b0e0a1c12989e3152a47042978a5484930cc4057827d22ae0a1c2e985d10b760084124833d0756267475b89548757047c090823110b2465c2d283750322079442a86dd01b2312a19ec3310b760cf424b8a8b152a18ba19ec249015e09f48ab8d7b232e13fc2c94249866202bc13e9157050e174c2e885bb03ce396c0ea84c30dba0924118808b02fd0926010849720fe092417a8a9514aa0cf4575875b045a28ba198c4491f5602bc13e915700420cc442c86152382478c1ba80fd1af613fc14383f307c20fc413382eb075608c4090867d08d212a477343ab84fa455c8e08fab1af613fc79f433184fa455c7d58d7b09fe0a1c0ea824987e60f841f8908b1e7e495413341b598b22d8c6428d0511da333a057c0af07560cc47a282491f561124205840d036a3c1c584827d093e164e1f08f3e881b020c128814b05a9102e1988f45075611247d58021049216ec2e885d31246478c20582ab110606d61f481b48817248c2a185e50b26094c1df8580836b0cc47a283ab036a11247d580af046e008412483750b760a849ae828707e20fcc133804b05d6319c7b142ad85923d4479884251c8906d609380af866202bc2e984f31a4a308478f40af86623d140da808b0406217413e85bb0a0e39ec44183311e8a0eac0da84490116080c42e8249081a3eac143827d0042174473d89df201e4ffc1f4804b055a02bc20584ed13ae3c7c644830b18b106d613e83ab06623d147d58287104603f40958015036a14b42e9885909e63dfc24f94531bcd06d613e83ab06623d14124808b081a00842dd8967041a141c4ef81b50da2220e6138f068c8f08b498241b5830209f47a283750b7600842e889df1246403c368824704b63a9c5b6864711fa1c94441937d14462d140da8c749107) (q (ReplayFast.packedGroup 6 0x20e607d84e920891e662219118849309241b283e901f600b427481e723da1bc2124c447091611fc39e848d01f600b428b84e91ba60924123825d20c20d944f1877f018a030c207846103c6462412b8798883b3b244818ebd083a3aea3ccc0fb09d2454c28b8dd31b8e2a5412683430adf31ac627834917d1092607d84e904920d948a94249888e0fc41f982670492111a19fc4f909ee334a124c02109160f8424683f3005a145c274831b06ca278c06280c303c608344f2416f8dd22dc468b413d805a13a47454119914a111a07dc02d09d20d9414381e6805b00b407d85ab1fe6145c27482870f3103ee01683650a2e1cf42749457137a1bbc8a98a7b0d3e3fcc0f2408790723fa2016c087050e021c06181bf008a00b469b83650a2e1cf4274877f137a1bc43779153085e27ec8a586a310b2371c07d854104cd03ee1b284e9137a021c95583f302de49ca043c02d06ca145c27491b503ca06446cf836509d2145c0f2818f03223fb40168d3701e642e404080fb024205d44d38447010e288c22086af0ade0d4408c8ca50a5d04666f98c9c810f0d9404084470906174c2e884e90a2e079410780f30e7a403c04383c7086e23f44ba896e81f70d9404090ed09d2145c0f2818f067e00b469b80fb24ba3fdc4f784990ae2099a07dc3650102174c2e890ed09d2145c0f2818f067e083c7fb802d01e61cf407d80130932092423e92591f2d03ee1b284e90a2e03ea043c0f3010d00b6274873d06ca36ec377869f159a18cc08c89bd01e61dfc251848f0a2e374c34190b70ff6497424584811a6e382c7d2825304ee0a2c086935b20d604f46248c15153a2fbc61c8c2f00593126a28838f18bd30561a48c1518920bf41c7413d805204f2705c48f24ba48041334dbb891e145c2748acd0c621a0c92e83651a6e03cc39e86cb13be27c414389ef04cd2b362748365023234dc079873d0de21bb434685d1159934de1b284e91a6e1a1437890b901dd34de0bb83650a2e13a46dd81e5008a42e4077915302521efc07c8d369b7705dc1b284e9032206fc0c9818f237e03bc6cfc6f11acb45948a84d37a75e0c6a08cc6750231345e47386e896e31a7c566c69d13b504f65ee8ca3027a2b345b88c5e867f1cf427491ff067d345641d8031251d344e90a886d2875103e833840f03c1323e2ee8c8e9a231c4c38c86ec9a0340c48f3919e849b3dd47bb8f79049a3dc2677c48f089927b61f2844c8f133e3415b802517d50906123825d04823ae21fcc3f90ee6205486946718ce22482252c1370f1111be1138643061e4a1a193cfbd0c71063606785df13d901ce187872f0c86177c067822506e204dc27c934923621fa43f687e50f0a20b4100885102c211bc04c84a501ea0c9c03780730319305e39485c7182d336611280770e660c3c9f091a6875b034473283ad0ee5323e0688225061e4d24638d0cf0fda1de440d92c501cd31662d18270934300ec4d0494586122512629d379127931066388adb06122fb261ecdbb252a34da2b8d44d2892154c93f8571283d30e61818309176d27e638789f892cf480c4b34c2988a20b9c34b42438242047c121802f138640fa613c68307e216a25f5c05901b92a8e24d9317092d08a61148aa3044e2f525e6c6251a09132e265933f16b92f0e39d8af7218e23d25d7c5290a5a25b2114c229045e2a625b8c7371ba92b467a683d91e690ce6286833908a12ab637490991ecd04f66148ad1027a2ab24c2cfa713092db63418af096af07047054b3597fe300c2e38be8961f2f945f185c717b92bde38787170dd527365e186f9939a0d5437c4af1a50645c2576d24f037501367ec8e79009912de22080ab096e084254bc6a311e90e561ca8bdc8f87168c3e14987930e2a2a538c3e9223128e66438c39060a343251bcc2d199e0c146354a2f9e063d5a4cbc99720dd288e1208069005d0e9e2ae83a6940702ac20849ff848e09749e082030a8112de25b841293ef3f4c8f28492885f14a421749f39e4e2a2a4e9cbd7213e302a4e6d353167126f6389917a8f8715342e68d650f8526ae17e830b187922164428bbc897f10cc25f499d9e023c824c9c4af081d26264de8e5e86fb0df47348e8708463a021bec37d1f9210947f1437d8852109c7e24107820e02ac259837c92ff14d4296859d291d259e22b82668c9319244b381e3041e3e324b3c1c510aa0aca4aacbd715d6302a338c5890ce1254638c86ea8d6717ac35948fb88be23ea491c45f12460894529493b83223fcc4a58efe8217084c08584a89267314c620492388be23ec56249158dd63e3c80b49038846106476348ff990228dc63548fb845a2542440ce5d1101235e68384cb19f523565178aeb1471234e528913d14c92326330897e87130e1c1c48fb29177280c53e48b389ea13e427d8cee914b0a1404040e381c622421a8c6d70d9617442ac899d201e18441a8488393e20952293c4910c7109ae1358526904711442c089ca8fc72dc4600477b82ae232236ec11f000d1b165fe8be909a2300a32bc5d111a913067878f1f05923d4225cc78f08163eac1b9850c81033ad404043778cae4d3c096945281030fa4040421b84fe50a433f86750b4d020613e821b01021b142608331048e09742ac85bb0c7218ec3658bcd0c1e41f446984430bae10cc25c89d71e1e3c7c1bb8b168983) (ReplayFast.packedGroup 6 0x3649ee455b9246141447d438b8e32156a1c4c38b0711191e0e587650f610db6117864686470c8c1b649e7966e185a263c0f3098d196e1b989e68c331cac32d433b8c320cea47ec8fd0de112862509078876f414c1db4a938d424d7a1cac0cf017a061433e421d843a087c1108a08855b3ec42a18253056906be0d782ad1caa06ac75742f9914a0e5462f8ca305f22d242dd911d172d0e5662f8ca30b760e540168ca1045e3e545cb4a91a0c60a420acc22706aa4e8c0ac496f845a444c4b749ef93de1cdc3968ce093df31cc3948c7692e725cc63948e18b5e31aa081d233095614e49218467254a040a151c04f006e153c6be83db0ace1fcc15192b50bde38e480485ed044a4a9c74140a38146008401f875b13da257447040b7a60202dc2208715284527b69ad923900b2016c47049e3a8de3d323fac20d040e0782178c1772572049c0168288847f08fc91f414b82960bc202bc7f30ffa1fd4804876700ad276e0ec86f0938f454c4fc84a2937b0fc4223485f8e1a1c5438d82488ecb02c485c80a08007216c42f90470eca09c4001807a936b0764821400980123a0a4d4cbdb06ca2c2a4d2c54312bf094c80748278076209a4aac5591c5124566688cc9189e30b48ea8cc691ab08c4010835f28fa4254062895c91a3299484f8a509197329c62f835717b91f462488cee8afb51642be477d8952112a353c297214d184e2d190191dad16fe3e8833c8b631b9c77e45af8b12033c9f19275278d15ce4ed88e68adf05cc0b48fee879b10bc1e644ff8ae6155492642e185960b82270c04102ea4d3a03cc05107ae01e223bc6551df902ae055898c855f168c2d08f64829b1ebc3f0835c81531e642748365003e0abc054814d1cad092622886b522ca07a2054c477055e007c27480a91e12108c78740a989d2007c78484e901520abc3cc801f09ce1b3412480b10762412c4af916488ef1e6400f8f12855f007c3cc82af1e250be6016844c855f007c2748f09003e0abc17c84770d6209ec1f98ee50efa37b223bc01f005a269217cc02d0e8d0abe3cc83650516007c01689a9003e20e43cc8f93015213a41b2802d0986454c4fc89bd1fee079c15791ff03462a8c12686b50d4615ba157c6b10342127427f84e11a2a0fba0a6c8cb25b902a601683650f3220e43bf8efd092e126c3788af701e60f840548aa304260534468828a81530d9400f82af2062421c2d780a91d560b7e7548f6d1d6102a6054802d06ca20e400f879915ee1bc43bf8efd0e4a1c4c24d8497055e0f8423b9031210e16bc1f983d3098608a417c80b111c2032446a895501ce0b7c8008bd50fd64dfa17cd087098613a41b2802d0d622eb446889c712aa26d44f182f90b7e27bc18f8bc115d62f1a2d7c79920920d9437887fb03b23e0484742af805a20e41b287990efe3bf424d849720920f844c340a9805a0d943cc8839015213a4079855f202e094c15740a9907213a43cc801f06ca2bdc375869f005a02a4351877f1dfa1bc4261878f045230044aa88d50e5e16bc7f88417019225bc16f900117aa1fac7c545afa0920d94378914120960a2a157caf701e624544f6826681531bac35186f109861e3c4e3401f8f3220e41b2801f152a1ceca45801f152a1cec01683c10f320d943198631015214cc34f86ef055e130c84385b1003e0d9454a86310c6602a434f8799005a13a430985af0d4e02c44afc0a10d691a9e054802d06ca13a43cc801f152a18cc318869f0e761bbc46586139e8603cc13d85b90bca11222d8d4511872427c54e83491575105e5e4844c815300b400f83c111f62a5420b86a30d9a1c5c1b28799156a1cd439d9061089a0f84224850f108e02a480080b120961104064896f0d4d105e00f8a9510720d9431980f303d218c42a1873b005a27c422683e112be11220e9c41703a60c2c1848a92803f284441c836501e61cec32a868d0c66007c366897504a6071e32a8f851fee19ba00fc8390e76195434686310c661e641ba836501e61bbc22885e50c2616c48ab8a91288e1f4400f81c705152a46175828b018a030c6e346138caa0dd47c2866f04160814109861304cd288e86b907694232ba45088c2b18dd2846600830f17a127be7b08e471bfe4e747af49e39ed23dac2138e4a9197450414544e98472232c4f1855d09d1278e465836513c6079c145855d205600540798bad284e45044f7802d089127be2ae83dd088217949a28611210d278e85b88ca92a3184404487be91970d940168af70de229c4145914113c642fc9da852b07ba232c024802d184a421c07e8b2c8e231bc46e8871112a127965088ac5152246c457749e386ca2bdc538828b175a1bc48a0802d11960d9437883dd1cd52676079873b0b22165c80b483986ca1e6441c86f107e239aa4b9c9ab17dd25be073944b124520e61f8883888bf047c923438388be0e0a41ccaf10e761e641b2855501e616444ba8e6b0ddd1e661b2802d010211323bfc70d291119261078e2089d3031481542499e1a106478940a983ce0a2c054827704621fea07dce7f03cd00b601684e901f6278a09ec3a3206614a47eb40fb8492008422180fb005a145c39e84e90f3220e409e906106ca1dfc06293e703c61bbc2c9914b041a270c34f8441078e0f1400d897509321554324906b17d2267464e8ccf0b123332481c47912e5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13f22bbc0390aed173e01c86b48b9300e434b45a78072169a2d9c0390ce516a601c862683df00e40f745858072173a08dc0390235150601c862088c700e4231453d8072180a29bc0390bf9143601c8584899300e48a544a780721502251c0392071128601c853c88b300e429b445180721432216c03909910ff601c84a6879300e425143b18072114210cc03904310dd601c893486e701442f743698072312c0128f9086a700e43a68276866708948904105820a4272192c9bf08950c7e01c897d1fd50c4610393b0860f08ac2ee80d118e22482170c03924ba037477842c385820b0c75242db99ba30c46288bec85a7087c1108a4e85772a7417e8aae857330e4a28428f807208c445a402f83be00ba12ec1a1024e092c9f786391d49092e56b811317d108fe00b82a91b8d084601c83e1076210c411d84450b66231c23c8515042108ee21883c884534cdc5bb421da02243643df421b807227ea107c0390d0625542d4420985760b1c74841df80fe05fa08ecaa906b229e208bc36b06e22e4205fc20b066502864d98aa6810731ac64385c7190500262b3800880f300e4371821a8073020c01c4047a2ea45f201cc04700f240cc01c408d88522d4a023c08d007201e4878801506e60e8c29582770a221c8438980390092011c38c8209041e1c740f0886b0515023603c844c810701e4a13803880f30fa401c4055843a4dac45d405380fe0214017403980f235dc01c82610106347a01ccd5b00720a14050808d045200e413c808b02a609746b0854b070e0dcc1ba803b0476077c0ba8d1b1afe355469e85ed0bd6024c2d1906d05c2360c93e8d5905a60af402983110b12199c60989a1023a22544514053812609742b383690faa1f5c8238e9b1f761e043b78c590c0a181c0298055022e02fc0c2821f202508ee6b084271afd077e01d8d7f08b23552046c07904ba091c1338d6100720dd454a80a1016209e4142808d07e6077c41a8c4483bf077c11d80931aa908ee2a5882683bf0dcc38e81a106ce16c46b981ad1a79023692e9200810702846b0807924c600e46bb806d045209741ed8567009e0dd41428d7f084e38e490585ee807300e404180ef1ab5020e03c8d7705f600e40468229010608ec050817501620bec104820f06ea077c452824b121e0a3c2c4823f18010a3e1b98c471ab9092e104820f0162077c17d837306ea229490c890f0f1e30046ae8589188d08ee04687d101070bec11480390b760824107837504760284058808303be08fc58380bd14a908fe2f38d5c810748040588209041e0ff40f28083106908ee17d822900f20dd454a837306ea39cc30882b9042b0fcc939408d811a01e417d837523760dcc1ba92191ce5023601c80a101620bec046822902ea08546ae422980f249e210ac3730412083c0ef8b1e811b16ec12e8375011a364c1698a07148628fc513822705b5023617d83750bce255a01cc0791aee085403c825d048e099c6b0808d042a028405883730516493c61e92111a3e35f43fe8d5d1a7a35ac3b88095007108566ae8d6100f2023493180a106e602c4145924f042a30f43244215816230f46bf8d5d04c20dcc43f85e71ab235dc12e856700760e1c11d8d6b012a168410a839b114626843f98353209a1e743e393fd0bf635bc24e908e842b0f5493b8d66811b028403c8373120a493c0468d7f1ac202c461e803b1aee35ac6ae8d831a3e0f6c2d0842c811b24146bf826100f235dc1ba83730f1e01e473980b10e261c64375808d042a30046cb866b1b4102360208175011a357210ac3730412083c0ef8b08811b0dd403c8e73011a1af454a8d9a811b35840588373249e30f401d808d114616846b5408d9ac20f4c1ea808d00be359a03cc22904c6356c050807927ae0fc441a92831aba097410a83730412083c1ba81e51ae606c418393bf240e35641698b21164e2c7450b8afd16520c7c83b87b5279908a61318d5b00f235749eb858306e6082410783750fa22ad43418d830f1e08a40f28d11171108a638c871306ea130c28883c1045243249c485bb0d7a177c3758b8280f309945b8927b1ab235849eb8d31047e00ec68d83470b060e1c12e87211a3e01e402780e104f20a146aa8d7f04c6024c2a785a31ab622841698761057e360c2508d73064a0a3c125826e864b17241e98b6c851f0974147823b06e60da41ba8c5318220c9414f90510e861ae4814476186ea2dcc5d98c53177908fe21382851afd01e613c803b1aaa01e405f85510ee21ff47f44079807609741b98d1f1aaa360c0278093017e21fc3b4876b1ab21d8411f80791ade359c307920496e3028413282631ac2097469e8d1f20da356c0278157050a35fc2a784270bde0b841e983d71b0613fc6b34649868e19242b44b498a222cde1f0844c965b144424987d109292c2e36686d913e12bde2398d5095d3024c413486d8842168404a902110da00e22cfc2210b3d0a562ef8294959b0c5435289109577150c4ba85a70ddd226e308889a8cd3378c8158015002e19a2381c0fd202204a442c81db0e0612a404449239e8210644918f2c9527139c084424ba01a092a491cf41084229c472048fb87d220d23b2c487089917ce0ab8a78871b1d942f9423f871a08fa19dc7190675128694484a088d71d9423547b18e7a2a4a22fc13f08bd007e17d801e81b3) (ReplayFast.packedGroup 6 0xfc44648dca87670fa41d943e3885213621d9cd630f3a0f8c6c2854d07a613dc27a803b0da2109c23088f10ff220ec1d98dab0e9e13642218daf0956335a1d9c3d3007611843fb88670fe61ffc6c2854d11e2109c368879d07ea13ec27c83b507660ffc005851f1a4e2684451889703421ac4695874f088613c23cecd850a9a0f4c27d84f709f213d44978da700761b441f0842708c223c46d887f30fee36e43ff88670766147c44b8dc509561e743a7492f9192358a334cd6d1aea19a46b848db8d721182464c3e10da20f4c6c2803b09ba23240118db291931544478803b084e11843f987f90ffe20ec91a8dab102613646d7481389ee13d4255851119ad1e762218cd68e9f13ec66146d187a6361401d8e2f09ba370c23087f30ffe1b441f08dac8da30f4c91a83ff1b820fd469446bf89f213d471794131975100627b84f5083e50220eec41b03ba1002011c3d500461ae6812923489bb1374340c8a51069137645282871b0a43c46ba828504fa13746af81b12831137626e8d9d1a6a36442a8842515d1137627b84f50d7e137441d87f91a66236c6b1462f884a06c4413452f87aa48d2078d40701e21d3a25dc03b08c3153c94f43ff89f613e402883d70769093620c83fe83bb41343f988128157029c05541d18e2a0cec17a41c580ee0ccc88b815a8313177c06785bd0b8613d48938da3217a00cc42090630fb241dc14a9267242a013c8fc876903121b420a5c8a504ea0a2a09fc5030ce5042e78484271e2501ae8fa8f30809b08c409f8511091a01ac0268a7124da09341d183ed02fe0bec0f383470a5a487ca138483091e00b407d897b27f20772035c04d00d6042c1899023028614442308970821701ac1188511009a07841068313028601344b8902280d708c42418515049a1444026848f00d607843ce8ca50296510c077852e80d726cc1188483091a145412683c70a22013401080c501862574035810b11d225c2085c0c503a207141af8719021501ae141804d01860314010813f12ba144411881e311d2270c9d8806a88c7412c299904b0d021b4a0eed3f303b90d3662d8bd1178a0d346014461850623a21e3c46308c210ec22341dd83ba32b2126c511009a4c240e1c283287104fe288848d090608c409f820d087224d209fc48d090608ec28a804d005a08c40e182190c5e13f40f1813f086e19dc25d835f0d71070e026820b0462123428a8483005a064c0ca86b900be05fc17d823b02961234009903301de06ec1898483091a004c81982fb091e00b40e88953122a04ec4978c4d18b630043388bfe829712342478956809b1234241848f046200840bb8121276a271c10681951386118c0268457038206540c981bf038600b428a823b088e10dc1e386eb029623240dd90e5146e0932464ce05119101360bb89c70382048401089c3032a064c0df81c3041a12349da817502d2123c016806b13d214544db8e09009926de4e38195091e120c0ba8515024200844e1820d136e1e72026c639037614bc4f6927f0e96013492d802893db18e49f98c4d1f5127a631c93ef193a439470749c78042047c0908607095226ce2468446931b08ac9e1497d931227a24bdcbd117d2300c5fd8a35166a3eba0b2c0210242059414749718042021403f828e92af32746358ccf199a19c452e4955804210e402f828e9277068c145492f925e2f4249ac4fd079524be6438c7d18fe310c8ea8c1c894b24ec54784a517220c245bf416180ee089442288470f0a40040b081f9066512965c88a2912762a3c112892f12aa0dec3f4878512ae24d45cc84a509022e8249ac93512af2e8c9be8955927624bc1a38b7f17160d541ab8b0317521e6435180a90d0a23d249acba508862e7c49a8a2892771f444974935860e2e6a497cb91174a28a4497893511ca2e8a49ac92f174a2e44514893517360c1c49d492f972224bc5d3493b88862e7a49acba5172228a45cc8ba70ce224be1858b7e8bf30fdc2fc492b95ca50d45af491b92362ac417e8a9e92370c241818bb8922b24545f442a7953e30041538bb892232ffc70a8d08921f145c31748cf8d3e1b3c8a84581a2a6160446741dd98c229640ee8cb491572f4451a8bff153e22ac5dc4905a0760cb40c28b5c920728d45ff8bd1276e2fca46fc61f0de100e601c8acc919f00e455d41038072040a463c0391f39217e01c885e918700e477841258072049245ec0391319028e01c80a2917700e44e348b580722552450c03913d915be01c856e912b00e473340ab807202aa3a6c0390e990c9e01c8326849300e4124486b8072240a3c4c0390f11209601c8bc2904700e461447d780722cea121c03904851f5601c8b568f8f00e47e0433980720ce23dac039168d1e7601c893a8f0300e4841476f8072208a32bc0390cad067601c819c88eb00e423a476b8072233a0e4c03903911d8601c8dd08e4300e44b8471d8072319a38cc03921ed1c4e01c88c2842f00e410b46eb80723faa230c03908c11b4e01c8a7a8d7300e47ad46b580723dca34bc0391f4119de01c897a8ce700e47c6466b80723bfa080c0390201074601c81d08ccf00e448d464980721b4a280c0390a0118be01c88c68c4f00e44974621807218ba303c03911bd181601c88bc8c0700e449545fd807219da2f5c0391221179e01c882480cb00e403244fd8072)) (q (ReplayFast.packedGroup 6 0x229422240b780f2011c0fe81e9004634cc22d841b084e36f437180d509e607ec1b181db01e615645ba905f078602da105c5e7024212a20fec07909b907eea0e807980f207f40fd804708b634cc011841b084e07a46de84e31c0a48320fdc079009a34cc24184de83d3116c699841b084a36da06cc45b1a66106c21388a51b7901e6023845b1a6601e420d84250a2236da03cc07903d2011c011812721c250cc06c908883d3139409340d9a1da120431c407989ee3322023c07903d2186c02380d9088607f4086802303e207ec0ff84f9041600b431c8481193e2b640e28a5e841701e40f4861b008e049c0fec4f90906331a06cc04709f613e406c81270906338a06cc023008e052406c845b072e13ec27c802d009a18e4240848b184e32ac8ce8df2829322a4026925c81b303647d6863881b300b4093848f091a0f32023c4fb09ea339c03c81e90c3607f4023802309ee13d42198435086203640a491ff23a230ea0a4c1fd021a008c30f870503e207ec37d84f51862474454584b10966173c30382fb19ba1d2456d40d9886a10cc03c81e90c36008c06c91ff096212cc08680230c3e07c437d84f50b9e181c66e92a715b50366218843300f207a430d81fd021a008c30f81f10df613d4a0e80d9029211f43298cdd254e1d9456d414980f207a430d84f5137204340fe82d108b60e5c011861f03e21bec1058205028a0524216812d15b6309c9538cdd090a1a1465082dd071d07f627c84f519a907a601185ab043a156403c81e90c1e42248ff8609096212cc079850108664cd40fe9369002a181c3cc837683d3008c2d581e9043b156436b85d483d3008c03c821d086607a41b185ab0ab2100437286cb01e6140210ec5ab0ab218742ea41e98b56008c2ac942900421cf436581e9076101e6288902d067e10d4219821d021a181c2568079082912b6011861f09ee07c437d84f519ae2b6c61884ad254e173c66e441580460cfc2189299008e116c69984271b66370c6ca80f7104240d41ff84f11a5e09646c7433f8a22506a10ec0232532087419f944123a10cfe27d84f919c50876011833f04390d8e27c84f519e90cfe1e99299086219a210ec21d00464a6421891d109f213d42218cf4808f008c27c84f5048a3fe4308887f067e011c94c8703002a08741b184310886474467a4363932610442e5852b11361aaa10ed1ef00464a6427b84f909ea10d421891d1197232ec257851309ca2154093404780463fe443f833f09ee13e410e8015008e0d8c8f384150da232e21b1c5b30045011e0118ff910fe087400a861106c6422432f80470e9e506c023c0231ff2184443f821d002a0d8c844810d03f61bec27a8443090e12144528acb0c362b6c0238c6a8c37116c6998427084a37221b1c4f709f213d48f384150862110c30d433f867e008c22d83970d7e21fc3088ff9043a004c00a804106c619543a8863d0d461cec4b18667086610423a8c0230ab215546e583db1a5d0d8e1e98611236e45c421785591df6241a10ec87f0c22404410e87bf06c61f4431c433f87a6008c22d86bf1a66109c19f461ba3a2343a20ac02309f613dc27c84f5082a33c4676848122c90cfe011887f1ff20cfc2d9c5b3002a029c4a890108b67184407e8ff92112186c32f814f0ea210cc21a85b3043214540b9867f09351d46222874f88223b8c333433f89f613dc8f3833f198a1b4621891d08d7f3fe494c8b4907a619a68e88b2c8c13183c76f45ff8016503a2a8cd3308b600ec1ea88da879735d41e58d6c8a3f10c40fe88f9121e111226fc4f709f22d9c19f80bd14d9137627a8cca89b313940ca81e18466078222dcd63089f0fa4a138022883f13dc27a81b10d82137a043d235010e34b207bc60901ee116a200c0230ab2486a03cc07900450f8e2d588b528050ece1f88b6c873f0fa4a1341a987aa01c635c8852804701c46998a710045021e27d84f92801008e0d480231ac600dc26e8d85010e35d20d4cd63004635d426e8d85035200f4043c0871b0106a626e8d851b0234fc69081a9240249a441b805f1aa61ffc2788d68810f154404341a988461362043c423010e1362011cd630352008c02289b4804706a40119271073e0ecc1eb8d20876751046b4439fa4e210046b683b303b9008e938851109ba361427c84f5076638bc01183e307c251046508cbb0d7e11cc20c8dc2804736141d98e2f0a22008c1cf81031a910e7e400839f083e1fca011c3b30a22008a20fc7ff07fe34a2011c4dd1b0a13d40118cb119960fc44918dca87c7144426e8dad1b660e7c0ee8daa876700dc01e8d1c814722843ad80a3009a10d4222439f89ee13d42558cfa83bb093440592d8835334cc038cd8509ea10042a680710076109c1cf8fe90ff220ec1f181dd035236fa0eec0711b0a100421383b3102615340ee8d6c876700ec2a684271fd21fe441d83e31ae901c60388d63076635b42278669080213746c284f50d7610a41f1883b10d249bc6ab81a319a21ec466543b380e235b46b1807108020ecc6c287d30a3e13e490f91770022370420f8d288a3f20143a8883b0bfe0f8c33440719b0a100421084fb00e2203c41d84d909ea06a46ba44f189f613e496d441fa41236b2200c4dd1b010f2e04a84fb09ee107ca028400820f11cc21883cb1166041c28b84fc876713741d983e91b52) (ReplayFast.packedGroup 6 0x1e2421a81bb193a12946668ccf11c229720d3c517046d063e30386050095051e2098fbf0a560922052c361243102263088361056e005c80a4087950a29f41858a78807f0d9401f80a9007e021c017861105660b9c15b8d7b005a051c551403f8c22021c15982b7028e063c43f802f04622154188802d062600fc7e98f38810f455c0c9808701120c4c7fc81a68147015c1ce4089811200bc043831b0552184423380a305ce40dc01682fb22ae1c942ad8269014a12945328d0323623202052d13d0a1e21048318b91190641dc5284089810e00bc18d82e705ca00b455140878326455c0438555015218441228231034e03f40448121014a1bcc216806104cd069e13d890c813f400c3004087805e46da031c0cf12dd00be3cc8365005e1a8c079802d034e1f44054402f810e00bc031809f01522eb44b88e0c80c719d404380a9046200bc145873b02d21d349a288cf076100be04380f30c6218cc39d802f03b206fc4fc88390152030c36e8607134e018c2c0402f805e0964043803e805f021c017803f81e62ed4054402f810e1cec82c80f3007e02a4061823123ca12244ae9219277a117c017408784ae03cc01680870d9a069e2fe89bf0891021e3188633005a021c2244005800a1aca0b7c0050645041e002878a820700148fc40f7800a1e5a078c005040103b6002875681d7001438440d9800a2142063c6db0d9e0ec2051ca93106635ea04fc1d50dce49b2043c73b10720d94010802d13f2160422683bf117501e63798dc680e31cec0b74057809e159c02b405f82420a3a011c143051d003e0eb89da801b059c0b8838c801715542648542800b001404383e709fe008a002c0051ad22d241f0800d00be003c00584fb09ee13e46bc8d7107b601c469f80451952268c6568caf078a10c44f5400d801a003c036881704cd003602f8d7900460f841788685001e01e46b88071001901e61f0800b004611cc57b84930932005c012804d018d003e69080051ad2002c1f98079001d01c6a058886801f008400783e5007e01c2043c0051ad101c64ae902f009a2554222405f9ac6002c011855d07ba1d52007c3e52445003601184f709f2221c3f99009103e115407b80ed1a864ca416882e30019001601180050c1e46442278d63001e0f546bc4005801e0f4c22780050016008c6d283d507ae3704694805f04be370c6c484f1100620341268db5010e1d6a007c0051ae2113c6b180230016003c01f83f300f2031c03880879072309a03cc09d013e22f2038c0711af1003e038800f0046183c005863b0d0a1a0c6cc80871a5a202401b876724c23ccc0a98d4d008a0fba038c00f0046183c2a585650a5e1ffc42d92910c75003e01185450a62155400780710a5e35e2038c00b09ea1ffc3f9884b28e2348469f83f308d6138407581bf194208cc1fe400f804615646c08419084635b400581031ae9001600580052176008a002c0051ac500367418d40800b00143f987ff103e501c03c4005804613ec27b84f900e2501c22a8453001e001400680ed0a46147429085fb073a0eec1e983d507ae200c40684070146464469640a380164aac6a68d4700be028c6a7928b1a9501c6410903500e201e629784f100f209946a692691b1901e61ff8d2080e3208481a84f107fe008c0d480711a5a348c2aa83f10d0615d42ce4071807a06a441090351af20fcc278800b04be017c6c781dd2516361c05181e880bf083c011400b80e2144400540478606069a005c0791a66116c01d802309ee13d46ba84250016011c0d684db106e20ec40f87f9280e222c1a2839907a6017c28f8db10d060f8a02fc0791b66041c6e1404780f2011c22d80230c3e35141f094670a3e017c6a08d4f1a3a0a8c27f8d4c801734cc22d842500f2011c01180d9001635341f8868307c6353c44580f10fe5002e699845b084a13ec27b84f909ea06b426d8837107a20ec3ff87710ff21f1428c83bb001644e202fc3f300e2145403c80230862017c92c901b1f5a180c2648ce50d4218d20f4c3ff09e234ac12f8d8a81e31ffc1ff84f11a3a097c6a040d988b6152c699803b07aa1ae41cd40799a6601e402383cb1a7d01e6288807189ee13d467d84dd1a6601c405e84f514c901c603c84f5144234cc22d84f500f22d5421384fb16b6249427c8b6903d2011c01d8387016a113406c83d3114a0ef42558d4f1b8636cc078807100a2372c1fa8d2e83d301e40238d3308b600ec38384f909ea113422483d3114a186c66a8b5519b631ac1de81e908c21fe441d81fb1a96351420f81f083f734cc38381ad035636bc0f8c5510c5907a60238d331a9e06b46e44079808e008c30f870509ee07c40ff86fb09f213d403c81e7068e07a430d8cd719aa4c2456d8a6118d60e043f68779066632842428cdd1f064a5a0f4c04700f20a140f3407980f202de452844c80f3113427b84f519f6506c1e984c30342116c69980230c3e1c1c38084f909ea139c03c80d919aa336c66f83bd016e36f46f0854b11e102de699845b007613ec27c854f08c223c43f989a10bfe36aa03cc4e728360f4c26181a1008e34cc22d803b09f613e421884ab00f2153c21384610fe61ffc4d0800b076a3514a068dac80f3011c22d80230c3e1c1c38086fb09ea353c6d980711a0617c4683404788b634cc023807903fa106c2138dbd016e))) (q (q (ReplayFast.packedGroup 6 0x744660818904420e043f6879102c6428405e8a4683a3144479441b5821e0d1c2888f2916723ca461f8b8d072a2932087c4c31e52043c6304189961a0c2c5a7410f97be0c2c65a40d5821a03540da8f9f17f9035606a81b52696043c0c488ed0f26310a0c4d09f1679043e269937d16790356635841b199d00c6652801f85f601040098031003e099c12a810f01aa1cfc2be410f8026010413382550ca214cc38f8045002a1cec77e8245018e220c351915081ab004c01882fb0082007c13382550a52035429a863d0c7e239c0c4834703a20d9c21181a10ab60f049be810e83a30d7c20f41898026010413382550a6a18fc29485330baa1c7c0228015051645447268341041a105a06ac0130082099c12a85350a6614a4022801501aa175427584f303b618fc7be915081ab19445858efc803f166c22686790d0e165c2c880310092011400c8015091e26f40ea801e81a7133c664401f824e0ae400f86b5288500c6018825b0b22165c2cd82fb1fa6479424a86870b0619540248045021a006400a89bd0a220754093801f038e1ad41a3944314ba0624102822b066a314c1848adc8063195417d804100920114086801304ce091c06a868d01a6122c2478481006207a42eb81270802007ca14876b0a2210cc1549443051627bc0c48347040a29748d593c88063004c02082fb01a6122c24089670caa0354346826704a6091c024804500621c5c12085110caa0bec3468ec5271e1a3c240848f0916187c0868127080206840e889ef03120814154828b068e297487d93c9019e1f948318295052233845f78add0492141a154c2791c05081655f8a4f18da317c11280cf026e07120e8c4470a2e144417d9443086a074409782051e522e346328a4d18d2171c394882e840b129410283091be62b4c56a87370b8e20bc50542058552081454d824d120d0aa65188a3b0c1a28f2102c227019e07145f18b0f0e6e20ba069c65505f60354346861f0082099c12982470092011400c8017002a004c3e8844d114a12146a880d3048207a43478401040a0aa481b84eb0cd606ea154c045002a45441a384a50ab60aa43dd906310921f94438831f11fe142464a807519210c7e9be90dd1a050aa62ad82a926fa340c14a85df019e37642e38a74855323fc154919514a64f7c64842a994ae4f7c64c420593de1f442ad844d0caa0bec62081890a1e21048318205082e19ac81b90e513b9081606482130522511c18f826903e1034e3e8855b0892175c38b89bf0866034c0dd8c4113de143c4209063031221e45278a0d061228ca0c4cb7b171e0c2454640d585f60104133873f089a121473188a50fa2156c39d867f0e1e1c2c39282fb0092011400a812703420354844858b08ca14e4a238f7d040a084c8a884170a820d1c087937d18820624362830905522bca0c4c3bb17f9043e1a388ff077627744e98b771352043c5ea40d5824e11340c490b501a603540e781f1086a493c31b94628313049c0d0844d07c2229412392a3085a23fc2228417071206ec0648fed188231dc6398a4f171e4f141a38188888b10d40d1839d05d60eec5e8442d824e1134452855b085a10d40d1839d05160bac1a3937d070231043f3886f088a11a418487a8888b0eec4e98c0914023032216c41703763fb4620826d223d0aee110822b14290ae6a2882b9057510ae54283091689108e0908366883f1f44093441b86162fa220cc73f11ed105615f8e30880f1c544b486eb05e9075621981d4806f00dc6f880331c6d1006093802f0aad0ffe1308265154d0ff632a89c087eb06148cc43e78b9616dc10b43e59d2a3c1c15e8ef487c72eec44342458d9609121eec59b08ed0f360938ef91d250f2e093916d1d250efe1b686c916810eee17d883e876b04e430043ad8e1a1c5438d91c50a790e76323828b072307040e68218871b0c2c5ff403d807a4b021c3ce5720ce0d0a1bbca9506363a4a1b1d2f3024e3a521a2c0bd23e50cfe399872d1a310cd65f78bcf18a62dea191c7d70ce50c46344874085c70ac41c882b485bb0ec419a853c83ef3f3c7f083d91c3907261668ea2827b0f7c878813d03923d241ef8010827b0f7c239813c83930b74a1b83df223200440fb842b074614a48198013079e11cc7a584792592151471e87d3087210dc79e81c91e8e1aec80f41c98a22189c0e442dd87be0e8c294903300260f3c23993b500224464a1b8e3d1e963a7478e87d310da3cf2154c4d115c9093655285c7155109269788ed6848b1b5c1d8421d804214a4299895e842b460c4184037807600dc6e7420f9bda4a846ee41af835e2d4a069c51101a501c6010807084031b3436c83b083ff04dc1128077075907f62328fd32061063e025818f024d0496303812483f722ac5ef41f1914a0a2a0f6c62700e107a629f85eb1106099a04ec09d001a1fea0eec5c119a104ee48a834d027507561d889cb0cd506a6062804a834f10d45f54179808a03f40038dea828f044c1aa8e94820300941548276814b49cc1334089886e4d0a005c2790dca18441b082b70dce3f7c01f80a50db61b3c1228089034e04049218215028e031c41185b905da19740058266828f10ec1b440898dca18441b082b7004a1b9c7ef887f01120a0c05281ed0db61b3c1a38245062605e48118147037627720bcc7d106260fcc302817904ca) (ReplayFast.packedGroup 6 0xe31c8379009a054c0018bfd197a2f342dd8e751d12376c028854707d239b439885ee80070de40268153138a000c0a2ca3514d20c2c52840038c7208b425280030d7a1aec285884d0fde4f24642862517a1000e1578e751d12376c02885470006134436085ef21f639b41f48c60800701447248e85224e076c9358e61069a0c7400140c1a08e40243b68c591d0603040b783a480bf05941bc805f090e05121c4c4270545017e1be805f024208c40a1857f004201a44e184a686fb05941be405f823e0484010806900be0f42105c16506f20f4c105814584ce115c0a2838884170f4c9da816506f20f4c08f804d00420e3c2498ca513e6082a1c4c11f024200840348df900bf12a402f4165809a022c010807f134e213c0b24061823e0484026802100c2022c03f877d02c90df61bc826680c301841ba420b8416112a030c37904ce1b740b48231114a0d940f8824300c2019438891651cb10de61f88375809a11321a7d1bb02c620bc96a43418802459219fc34f07e9093e1ad824e857b0c541ee41df8282077a015c02b05790ae638a82b885bf0eac16f43358e6e0cfa01fc799007d08fe012823e863f157498543018d5e2402169c23d0c250afe10684b6800b17b400242bd862626920acc30902b10ae6386886a855b1cec68b429f8ba6195a125c47506e90926022856e848b05c43ea4241857e0b2c748421d9d4a3c1415e896484370a1419e42059c66105472241f580ea250443880b120c644ac14541e989962d92069cb5301a633420ead0f901ca07d406680cb00020cbc8f0826f053e45fa0c4cb53024e06220dac7bd0c09067683293c88313092c749414b9d7e2be41858aa8821f0b2c751410584823bf206ac0cf0cca18042c180d510810376067822b0e6e4f2462987e50b060356831872704cd007e2ef87730ef2418c43d801f052902fe573830917fd01069698ebf154a0c2c57a401f848e099c2c185f68033007c00c8121142100c62ef80cf1282039c3bc887b127a17dc3978c9a80330064014825b05f6049c01890f31bbe196442c40198052096c00f80410092011400c828506c2049c65282fb002a004c7e980bf01aa0f4c901818f0926037431c843528864fbc03540d5802a004c0c780dd01aa123450d84352885035617d833113ed0066014825b003e0bec024804500320354093810f020a09f413a89890346172c7268435033e07f48f38ca521e6403c42a870d0aaa08d44dd4105851607c40a58e7d25060874082410f81aa00a412d801f05f6011408790f3043a1c3438a871b0cb2086c2c38d2482970a2c0f8927e821f160c8dd8163021e09a414581f124fe39f49418104821f043c0a5821f1321058e0b192d7170e30020b1cb8516ee0c045ca414b819e043c4c880bd2222308c5eb8301192d043e1bc904f1356221206ac02904b6007c17d804500322d4c093819d05a6035450d81f102961664134900f183625cc8dd873720ee418c3f2838106aa3ff460040d596a6007c014825b024e0b4c0ce858305f60104024801900260f4ca248af101aa043c7e9900f21e6480c2a98e0f0efe4fba087cc1b18a625ca06ac3d304b603543868403146d03569418af1115e1a8c22c85868053007c17d80410092006400982670062094c0b1810f01aa06d4090848d0906062450d89670e7a14440148205229e15a20dac10f003e0a8206ac10f003e0a84087816300620bec0208267003e01240228019002e004c0908143036a1e9c0ea84f30d020a2c06a82751efa0ab4176855f0db21dac122844c83ab06d40878163003e113415c80d5824215a406a41b5803e043c0ce8ab302c60bec226812113ae13b41b6804104ce091c0248045114a07c413481a3036a1bc4457897c836b18e44fc8509082e21040648a90833b2e745c7830b16f5043e0b181e90242043c0da84ed033906d617d801f0062058c0f4810f036a010413381d5114a112412482450573121c70f4249808a00548a8853922ca21643bf90fe848b01140f888a50092006400b801304ea3df417682ad090e157ca1586d9086640da0eac10f089906d60a1804104ce094c0248045002e00540098d3b0c721d040ce87a7089a22940f881d50376157c9d489171c3d06760248045089a229449b81f0821f00c40f481430242058c17d804104ce094c00f8049008a005c009848d046a120c4b38245021e18e413e8e05036a127c0ce82491a4a00a2124c6391ef64fcc7d441b585f62c24703802918022c340da8a30848b012402280190e7a081414586410346510a102c68106a223f20f4c01f142106760ce893a83ab229457681f0836b02f445c416382c60d1c17d804104ce00c4129801f036a1d040ea82a11566048456f909f18d5075614280490c72157c13c82fb008a006400a81e9024213cc0dd837d08920754176898504d63d4441f925e83d3049c85a81bb089210d40ea82ef073906d60b1828500620bec020801f009201140098189021e049c85a823303820d7c0dd81b5086218520dac1bb05f600540098b2b1e52380422180dd266a1c8c2a48374821f18e417d804100920114009848d0906259c08781d127e614447a841898c720bec15093ef091a120c4b3874b1435058e1428347003e0bec0208049008a004c1b08365024e0354246848312ce058c6f98a1a82c70d1c086810f036a)) (q (ReplayFast.packedGroup 6 0xe4c36388a70c460b4a082c48f23ca094c32a8021020a11dc248832482b3320c01082fb156a013404e8d0300da22da0aad3cd094905369f98ea481ef00b48c140f58992223a035c2fb041e01ac1658e9907ae3a5a04cc0f514ee026207ac02f004239ac07883651cdd03c634f869d0ae50266735809881771cec4ce948a813300bc822406f824e22b474940098e6e03c418180090fd64f2409b822b06d6033c07b832100dd0026067873720021ee443b83330eba0a548fe893d0b8a0022037c0f10612053404c882b0eea01ba04cc0f10e6e1e14416806f20021de43f5887b02aa4f22037c36b0456033c09b8309029a03b404c9063052a205411e8303066644c43ae80bb00de05648d487a50f46401c138907b0a4a434c3a983b701ea11b20acc64b0ada11c20aac36b0456033c09b80f106120534076809920c60a54181873723fa01d449e8c590f5e1eac3f0901d06ba3a0c0d2815a829b1cdc3b987e510e244c49e491fd00ea02f40a6921281e3033c39b85df0456248486791b1131a469c0ae87e90fca171403b87cf20c60a542b380090b1a463442d816f07f501ce0eb82fb18d60dac52e822b199a129439b8921019e177c8d887e90fda1f9413487cf17d201cc18c831515ae30b409a80f103020564326918d265a036414b8155189d0566663807302b2121464e407397d2297425280cf199a075c17d8c6b12421f9483182950fda206c0ac8c9d135a26c466781db185a0c4c56b88e5199601cc403844303b101ce3e0807283b7075c168831b03ae0bec52e8c6b199a056464e88e5091a332a0ecd1151985075e0eb8ad718d607640ed87ed109207746658a5d0c0233320eec159091a32720edca5d0456437466641d982b232740eb8ad7011631ac4d78347013a2d4c1aa8be883af31ac0eb830917d1075e82b8159193a054c0eb8ccf061e11fc663846f031202a49f741d782b2122c64e415982b23334667858914ba31ac5f489310bbe12920acc747091e333452e8c6b0e6e2b5c03b81d716a6076417d91a717d207e40ac41d995ae075c6358be9061206220ebc747005a334452e807718d62fa40e5c30900be52720dfc20d227d041e09a810683470c3c63c401f8e6e033c00f9486833b1fb406e8779230d00c610f80bd00610646831890b0525062e80880030f7d059e29c82ab04ed05960b88236824749cc8ce88950245051630b8bfc82774cfc0f4412b890e1192090c0fd237e000c095411f8e7600bc851411784c63e62081c96504820872079c2df1d5503be12583c70e2e12fa075ce250596391206bc0030462078a061d42721e21ec204ec003176901860268c8080bf033c252404580be072c001804500c2126424b809d0006110c1704061808a072c00188c300c2023e1f08439088d018600181bf03b2075c02f80610d0a1a2c00780c3008a0fbc0e588c304ae04a418a8a710abe19ec3448bd301e60bec97c8e3b0ede233433584c70275018682080ee80bf000c030805f011e120412b8280811f1134030c04517a6121423f800304ae045202fc0031dd5008e077828a801b0b0c1628e9480070034090811f0006059c02687610042062a006c00314ee008c001816706260c6408f8121009a08c4010805f0316003202fc2fb1cee3fb40f2828b0322017c6b2871080bf06540d1819104ee14ac85f81bb05b64fbc5f48c6b03ba3322011c003023e048412280210952076a001c7d100c2082c1be800300be008c06b819d17a244f40269355048e047c0908021060a03ac2548145094a023c5f940eb82d2048402682310042181c1478503032a09445d884690f29035e011804d00c2017c9aa816906fa091c08f8121004230345ed80d7095244f414782511471008e0308023190e0134030805f00460c2c68340238046082c0ce402380be0134030820b000603ac24382af009a018402f935506fa082c08f81210042059408b84a518fa29446528643045a094401189c3134e090c25480a718f221cc2f1884101b21864081868f18fe310c9818fb10d5903ae1a680eb055e31821a6cc69197e0c2e185913c855f08bc3e440eb98c63ffc52d405f841632d44528231180205a41be80610c72047c090802101d6076c254805e83b7013422440eb8dba0484026823100420d1c0ed81c103de01944d380a707d206ec66e937d18e9000e075820b000606760268cb117fa34146408a65090e4152001c0eb0006082c89e816594a22f446428c61045a18942438dd718f903ae0308c8700c2013468380032279017e147850304a21e3a001c0610006017a06bcbf9147a023c5c1405f980634341858c8680070df46528061009a000c4e2805f180232141ab937c80bf008408f812104a2008c254805f18f2091c2528a51011f3f2c8eb405f86162fcc0a2824723ae210483190c50949000e010811f024232941be8251004612a4123820b00c201347b7800318022f845fa8bd517024d5424385e3218a0dac60290630f72190c3f280eb0d6e4f22001c04d069a3dbc03081650416017c1be8247194a1b7412882430042269c047811f0242008c25480a70006032431c8cbd090e035c6798c93175643141ab872d0339035e9aa830b133226545c98c7b1916190c06b85c31921035e15785e310f2035c9d687b70f761a4c34884211112206c89d866c869b25e45fe830b1a09) (ReplayFast.packedGroup 6 0x8412040b9804202e20dac02103690446010811080a7008402940f1804203c20f6c02103d90c060108cea85c30084556409d80420272147c021051d028601080a0833700840cd42df8042217a16dc02106010b4e010888c859b00841a842c580423d62161c02109790b06010876e853f008414f42af80421c72155c02112d50a960108500853300843de42958042386a00dc02100350a4e01089de852300842c742718042193a137c021137d093e01085e4849b00841e4424b804225d2122c0210a85068e67481a315c1090e35488d6812b025491581a10b421fcc3fb904d10ce101484b849d0f99090604e80a8847b0a5c9b2419f824e067a11bc3b304cd041e1b781068453251c24d421d92362b0460e82ff17a1083639f89e0841710840394209885201ca0f9c2571da902360468a711c6902361f490b904723c8c41a80b11e3e079c834808c83d716fc0de41e99102040a090c0490241079605e916883bf0884152419d8456033c0ce4087817a021a0dac0850369076e7088fd107b63ed20ecc53504a618fa0eaca7704cd072e53b82851f5506f61f282091d260b04779419d833a4f220d9c6e90d4a1bc20b2c00302ca1c820d2c03b1be9067e77c8e94832b0cdc10c419186ce2c2474a4167960a08a20aec361152d056666d913d18e504ee11d81ba82673d3c71f84271e5504c672184251e5d047ea2c868c81a704ec069411182ce3f7415b410b8d76344a082c3150b5103be7848f0f084a38ca076c24d15ad03966ee82cd1bf9021e3f18087061a10aa06bc10b1c650336067893f131a06443f240cb843e440a05fce7103d502ce2ee80b2807b00f474b40b58bbe02ce39785f680eb0d848a7400197fa02cc62a80b519f6000403a8099005e009c6408a6504560d2486e87e50fb2466c15e8c32816b01d439d8001005e02640598c5514ca32041158027023e139c35083470dd2437415e859b17fa29dc3f48c331e6e1f3c17e932d19e901d63e88ae517fa320453280b318aa341c60c89cf13a2009c039891f0fd621dc3f287d90fda1de434a87370456171c03a85b51bb218a431185d90bb607543cd80b50f6609bc197832b03e60b146ea400196be299401380b318aa2c5c0ee8bfd19024dc43f687910fd21f3c0c28a65045606cc0898ae5000230cc17e932d091233d2000d3710fca1f645fe87ed0f22061411581b302262b940888779139e27448538297065a0ca434c8000817326fc06340018e6e47cc87d80e501960334137800122fd02ce5fe802714ca320439b80b302a60c241c187e520c6129483b826913ce1fb43c880b916be049c0898e931d2a0d84683824f19f61ab418a8b5f004e320439b815317fa0c241c187ed0f22341c1278cfb024e044c74a9031286102e60138a6519021cdc059815317fa0c241c187e520c6129483b82690fd621dc8ab8d0700ea01ca059c7d115c9017e45481de804f320c01381d914ce2ffc17e80bf1869009e0598d0901ae1fb442481e500be009c5b08bff06aa076a059c02716c22ffc1aa80b32576340a059c48f00bf009c5b08a6715ce017c6848159020a2ffc0ae8d0a80bf2b9c02f8cf7004e2d843e08bfe80bf03bc0ca805f0d62009c4888639024e25dc752405f832a342406b87e90f0a1f9439980ef15ce0dac533802716c2087c4ea89d91a16056453b8bff024e25dc1aa936d00be0d8c659836118ae061499d80ed017a02cc05c813102661d0c3f988630732146c1f48ec0832b03bc01381951a1604d4082cae7004e2d8418a8bff024e25dc61a8355020a3a541b08c56832b2b9c0138b6114ce2ffc0aec1bd00e50566013813481df1224077412d89a601ca077cd0901ae1fb4424873301de120c68140efa3ae299a06bc0270b3e2d82013c0d715ce01346818a67190608ac0778d0b0e5a009c261850b109a1fbc09684a5279224fc1a38158825b299c641822b01de342c39680d715ce013468180270986142c4239001000608c4057805f230d035e5ff8c8301ae32cc533807701de072c68540ef81ae00b404c8d03190634241c6913c81af035c573823100060134681812d1a16320c9be834701de315c8ab827b215904b664180d715ce04b42488d08825b299c06b8ae7009a340c116802709861cac285884d0fde1fc45ff40d794ce035c681802d1a16320c5ff812d1a1211fc8e78cf6825b035c2458d0281af320c5ff83092279009e6418a67009a340c116800304621ce4039802719fa1314285884d0fde035c6858a670e724f241ab8bfe81af299c46c8c5701de4f22013c073009a340c0018231032a078c0138d0b01ae43b2013c347004d03be1a48bfe81af01cc06b8195033e2d8462b81e90416340c0ed8c8281af01cc09680d71a0608d4246873d0906111c21a80ee81af06945b0815d01ad0696533822d017a134c64181a50a16211c80091310949082e533818503d2224439c8c8283d30d2c64141e591c6340a0edca67009a2d840ed81dd817a01ca0edca67034a43ec25241d9871a34220d2c7390e66340c2478d0882bb0d1c9be8c82826b049c4bb8e92820b0614184822106aa04d414c859506fe1bd437b87dd067d02fe05f82fb13b2050c8f284a5048e096412d80cf091e340c39c81051a1605bc5b090ef06b246b45ff87e50fce15ac831886f0dfe17840ae829082df000c845415d89aa)))) (q (q (q (ReplayFast.packedGroup 6 0xd1c0dc40a181322cf40508183001d028604c80a10176003c1a38b4d168228840748099001e0d1c07887cb0fca43745b540f1813202ec01780f105f60bf459289f704b611da078c09909122da40078361166202ec017932d164a195418b89f704b63bf2074ca8100ee0c241bd87e90f0a24ac0af40bb81761132066c02f0e761ba414882ac8177124401782bd0176087476840bb816e003c1a3802f098601c417d8c5c801f00bc05d82fb14ee0c5437884c3019a388c76880bb01d200bc18a8a7711ea1a7c3518825063220c400787fb22a103a601780bb14ee033418a8e230de2130c41282fb03da3b42066c0bb005e29dc04c8315104a07b405d802f14ee0c6447a86a301320c0c18a88aa817700bc39d80bb01e21a04376409b8e6e0332031cac7158a282454488ef11e62ae439a8138805f051c2e786310c66093c031848f01d2294463c8ac1005e31840ff848118f900be3188633004e03a4528824f18f200bc59e809b098604643b9881521a60fdc0a3848500e64b9c2668c7e823329440f2807281d300bc031848f04e203a450783090d0a01ba074c09b098618cc318824f0232051c39d86ef068e009c25280cf01d20d1403940e98c6618c41278119028e1cec04d84c30dde0d1c013802f16b2424410493b6813718c43198027094a093c2eb802f0cc61ac413a820b03020284000909f11a2026c14680e90eb2432c63c90d3222a151c2d08bd9223617320c0c20b04ea18c43198027094a093c0c08a5118f2087c06781b701ce19f43b98185030e20546218c7f21a6138c2fc41b7830229440ee820a8303082c13a86310c66009c252824f005e088486f87ed0fca1e4483182a914c61e7c134848f024e22b474a81b72142002c0c093e914910aa61058275004e437c3f681dd20b5082e13a86310c66009c127802f143e2cf45ac909104561cdc1c093b70fda206c10590d284eb18c43198027094a093c138802f068e09d450f8919123a2cf45ac822b055e1cdc09c8b5f00e60c1c184848f14fd04e609c850a84eb0d1c3188633004e1294127811904e200bc1aa898b1912263c5288c7904ea0b64000427594a21904039827518fd09c60a386310c6600bc39d8b13146a2f44154834706962f14138824f02322fcc01386ef09860b34320807317f609d61fc81e484e314fc1d8865b04ea09c2166cbfd129a252451a84a505b2009a154cbd1005e2c4c15482cd17f90aa60178b1303bf01cc5e8802721be1fb43bc848f153e28d405e909b120601dc2218bde828f00bc35186a1028e2c4c51a8bc517a2009c39b81df0fda1e44882834b037306140dc8072828f1a8c017814704970abc6444147805e092c05081470fb21f943ef88490d42009c00090dd14a24e9c85e424b828e1f643f286a30d9e00bc247805505e6009c15790dc828f1a8435186cf0d1e00bc1258147091e049c17982af1d2a0c9448282970d0a123c09381bc84971a8c367802f0552092c179c1270615092e01782a90c66092c35086a30d9e1a3c38a82af0d0a049c74a8325120a0c34179932315610c9655e8113165d0bce14b825305e50aa635086a30d1e00bc1548c89188631fc186903b0d4e30720a3cc8119f6315458b8b5f233640ec6198297214e049c0a38ae4861b0cfc8cd8b5c8553238c42687ef1082418c017873926fa44f415481de859b23b403942af86920d5459742a985f6286417e93390caa43cc57f824727be2cca0efcb1303be2f120e5c0c7039509b6460811c83cb087c0f24243848609b20dac70b036909fe452857084fb29dc166402186ca0082006c61f0019069e05381a6801f1e64007426f80062352124c003049108e63cc9048843722945e541c5844a071210ac6cb119d07ee13d82a883db08547d541cb8c9207b20dac717080d06ae52c8cb111ca318204fc09f28950286364836d061a0efa02fc8a5005302dc0fd80a11cfa49fc702827f0a2e144453b805f1c0206ac0e58287043600a414290b10819017e53b8517009a017c0fd8119014232940a182390b5610d41578855036a006410142398a2208e453b81d7050e379a0fdc0a11cfa49fc11c827f0a2212d453b828704fa0a147848f0f1dca38cc78380930c5d028605b873f064a38141378a7708320284247873f050a07ea194c28514ee1cfc247825b154e10640fdc4b903f50c9633f86750b4e50a2190d35d00dd09be33c86b48357300453b81d326ba01042d7818d153106469d5860082c33cc41658e9682af4df4528411d811a3c5a05cc55b27ca4b9446981611581006e245801b09e619d4245820100c709bc224401b914a122c24883f107c20fcc1f4867f0cea049c3318157023a006c03186ef0d42275a031c663091612441f883e107e60fa433f8157023a19d405c844880370f4c03188a50035018e2ad88ad125645b425285090e72211c9be913d00c6400416381ab0be61d7200dc6631d863af46f28ecb1d9a01442b2854b0b1a38e442d841d084e1ffc3338e2b0ac2006a08ec1270c7a047430784c9032250bc1358ec31d7a379476585651c723b147df841c82af1244093848b0c66047474f86330916308208ec8ad125645b425288e3108e4df489e9001058e1d740ab811c861f3dec0cf430d84562882066c5df019900f66e6803c861745b46448e94860727340cf4241946628ec2c489228043) (ReplayFast.packedGroup 6 0x182c30880710e26014c24c89870039014e13e801d94ee003c143801d035e06f40b191bb25aa2f442d78c008057002c04084470ba61a8414d802b08664cac127402b8e7a002c007829b01021a840e890f10ba6174453b802d07620aac26482a50cc215ec70f8287003a00ac005800f194900ae07785691c25007653b811905f1002e142800b04ae0074017873d005a002c07b87b10916120401793db1dda1a2c34f90d10506098401c8073005604ec029402b80e60e5c09e80112066005420988bf16964bd4882401d8e7a002c015848d07d20f841f8847f0a2e110c0298283269a47ec063801d01c5014e2af82e0805700ac0058447063601d424c873d25ee2c8c28b8d7b064610e48e8402b888e1cf4241802b0dd23bb48689099001605b411a934d068e0a0c0299033002e0e2c039813d07d600443d8817d0e7a00b415f811b086a05445a593f903ee30045e88b7f08521ccc87d824080a7051c039402b8e7a002c0be8483046a03dc1d9802b0506509c02e804b00a5017621b80af064d014e39e817d269a03dc01680bb193a06ec21a811b12c20a62015c00b09060c4c8fd81da801700ac02e80531bbe43cc005909880a700b4050805d046a1cf40b581df091a111c0378483091e038c21a80ab026e128c02940a180ba1234223806f091e056c05080c3086632941a1807281871cf4241848d02b6123c19340a180ba12340ad806f091e1ec403980a1194a0d0a050c48d02b61cf4241848f08c63294050406f891a1cf4241848f07da4ed41cf813d2066030c223815b10ba434400a8137088101760788a11005600b4039805d088603341f9806f07d6099a037c02d02be1ec41c3405d868e04d403783cb00aa0dec3f58877024e3a4c1e68097094a4f340c4402b80ba03342468443005600b407383e9152a057a073c73d005606cc02e80cd091a00b409382470206049c1a38377054e45b202ec07104b60172038c02d00d3032c093405d8056017439e86e90d461a7403480e70afe0acc038810318020d1c0168bd10e66050c12c82830175050e0138b79033a28c2034d24b07450176a13802b005e18840a7873d0d9e27c40168143036a0174034838f079a08d44ff41b580561cf4367888283134bb4600414f8e7a1b3c4f8802d115209520a1c02b005e3292015c02b029e050c0c480f10931062601583f107d2033422182ef04a6039c8fd80c681cf1cf42af82d28057091c1a3873d005a039c17a800b0dd206d401581890916009c25285df0642284491283ca8313039c17a800b03121cf412982d304b6157a0c4c73d00164344819801705b900ae39e86e90d3a1a7c11a848d02fe097c01591770abd057e8b281890686417407740e78caa091c01681ff02be0c8402a81d3010f010406785df10f21eec3bc80e7010e01ca0afc15f046a4ec20ffc34703fe057e016815e83db07b41cd8f0883ff1954016825920460c8409a83cb01ba12920fcc1330852474a0f6c7f710ce3b94a1d8f1283bf143481741af81de06ba0eecea105963d520edc6db064d075e001892c8387070c26c41d18aaa14da0d2d0270891038625d87f710ce1ff43b887f3208e109c2a687db034a484c90a943b01c24612089c1131341072e119918e838b30342e38c0a837310d497c41b784f23a3a087c10f1ead06b632f833925ed05461f48397090614448198011002e19dc45f40a786ca003a012cad11bed00762088a03003a009405381510431061e835807282b708d40ad418589b2103a043c08726b9060678483ed1bd9057e074812682bb46c4252415b8286032c0bf40e9891a032e0bb8483046a0134223848f02d24ed4124851100e603bc065815b00be03a20adc511276a03bc22381470ba6174400c8ca50316267a0a3c5110a2a4d34a21909921a208ec21a8146819714449da824900e603bc2478447046a013431c80cb01d3510c21a80e8819709f465240bd804e2c4c2528a35019e4f3405e80ca828f0afc10c41378cd6252c2094119994a03ba071c1bb00e502fe0688fe481770744493895b0a222d4c0d681da814303bc0eb4097812e0c6404b8a7701760f4c04c800f005e02843d8834715822b5c02a82fb14fe02fc2668ae281430f4c05d80e3012e0bec007834725762b9204bc3d3012e123c071800f068e4df400040978176025c2c1867907a60264007834714fe2b04013862d0bae072a04bc0970a221cec017868d0ca22a9c14f9098812f02ec1e9800f068e00bc05080e3012e08a42c181190986189c2eb81370c5a2bba09bc3d301c6447c0074119816e03c6017807081d3006425040bb87a602649b580bb090203a40788b3f026e054c8b681c5019e2c02078c07707a60264007834701e21fb43bc83330eba07e44a28afa81e30dec86e8309163103a605d800f068e077c05d851107a6120403b800f068e00bc08980e901e20bec17f8119038a04bc09b8c1f0cde0ca4038411981324dac0fc80cf02b61e1c800909b171d03c603b8ed30f0e400484d807281d301dc4a2830903f2456205dc07707a602649b5800f068e028405d80e306124e8c76940e399020284007834701d2009c39a80e300e503a603b8027017602dc0078347005e1cec30088410fb203a437480710d461a8418a831915862aac8cd8ab881d302dc01780e902ba310a074c4c30c02210c3c680a1001e)) (q (ReplayFast.packedGroup 6 0x30e22481a5042d02ce9c781ec807700ec42540a784ee44dc9a28585289102562478481014d00ee3fe877100760252053c0a709161cfc005814924060f3c7c3811e814f029c288848b0186145c04480b30bd5030e02281268167002c09381491cee3fec3d683ce814f049c0a4823303823eb421c81048013013400580b5001209b40028a2b211a16245b78b4306b63262018c0b30539005e05383d3284e0e8c819801f0a5a005c18982b50061029e1e980cb07a63e6c0018049074e029c0b8818b02ca00143e3843927f1029e1e98049074e062c05340bf804e002c002810f012e28bc05f848b18c232dc567822706ae433c79185d7007102fe0058005017a32dc5678cb5145a318205ec5110a2a145c0058005145e11fc221846506d2479c7a780d303960a0c449401187d240cc05e90b9002e120424783e9073e00441d183eb0a5a421405f82b5062a106205fc00525ea3be474e40bda17212041f485110a2e0014538800b28fa078493687f509b2111c1cf83a307d614ac29681bf027e2a9c17d831525ea231205dca230c01018e2ad89e5227a018a05ac2630766007a059c589004d02b6005844c81573bdc78440a79f560012050c0090935025e0878f128103002c245863880e3002c247863880df06f4002405d82060012023c233052900c64188004803f0cf40024009801618e2002cbd1000a009c51a80310012007c490848b1d7d00163f68779146a0014004801f0016011c58d8bf103ca01ba023c009003e1fac43b8027000a011c5a98c1700b9011e0138a350ac601ca018c01f001600c46008047091e2aa2023c047006230040028a3500e229e42b18ad680e3123c00f4047806230043e88aa4806300140048a35003e002c0188c0f1632110c8778bf70fda1de40f28bee8063002400f800b006212345544031808e00c202ec4431621011e004848d003d00c6331801f0016001451a8a790ac60972002c009003e110c00f804d00160014554804717f100165f9805d18021cb401881a100120f4c51a822b06d603440138929276e4f242e387ed0fca1fac3bc881b10ee39948759115016600cc0288783245615943b487ff0772190c002846e80bb007c24580088063007c0268009001600c45fb8bf917ce171c2458a3517ee08ac0d190cf0bbe2df2018c01f009a002c0188aa9008f2fc400f800b181e00240238a3480630d1c0184047991e122c6004031803e00242458a35004e00c41838072806328d4600801f009a08ac75f82a125fe02fc36180b11ff62a82004c01f00623004013800b008e123c0048b82808f00c46008027003e002c51a805d008e28d45bd856315f501760188c01004e007c02684a5001328d4004801e8063198c51a8027003e002c02e8cb719b21624554804d163601c40b3803117e101c600f800b00ba009c51a8cb70b1208ac6298b8280bb009c39b8a3500ba4f243f5887702aa2f7a02ec663146a009c115801f00160d6402e8b0d009a380458790e316f101761ac8663146a009c00f800b19b2162402e804d02ce02d443a888909062c54993889c80bb28d4013805d150d007e51a8bfd045a009c25285df003e300c4fa8072803f009c25285df17a22ff41168071180224249c18bdf0116007c589802105f6239200fc0711802242401384a50bbe2ff4116938317be25244a68bd10e6a02049be834b178a007c0d88138803f022c0678735131a0bec00f408197fa060c5e8407197a22ff400780a7068e2c4c038909280eb130c46f4071825a2ff2037c44317f1011e5e8873719de033c2ef80710012011c587889f038a2fb2023cbd1044a011c9e78be117ba0d1c4fa800f196d00260388225019e177c005805f17a200240238be500de2f72023c3331f8e4dda004cbd10e6e002c0388663019e177c58780770666011c8d388dd0ee6400417d824720c61fac240907727920d1c00488af176e48a40e340098b8e0024603407195362b5c2ef8bd1012e08ac02f8aa901da01be03893ce80bb1134005805f0bbe3004397806f0bea21f43f78bd1127e4d249e4805d0542052c038c34703e901be076818d161d017615d822b009a2812029c43b0bd100b6134815c805725dc456916d01361292005c511001500767a1807280170074005873d0dde00ac00786f10d3a18ec2ae864122a61b4c0c3402b80160074378800f0e7a1bbc34e863b0aba453c10a828b015a038a00ec73d0056002c2e8801d082600544328081088e10d42c990f114ee003c0168517015604940d780530932408c652405380560074005821b14ee003c2418987152900762e9800b0102111c00e824f005643c453b800f0e7a00b4029871500de110402e82130eee099417b8071093209fc11180ff244e2a540d7407181d22172037c6a30d961c540058081088e00741498a77001e00b421c83c300de145c24c88c701d203cc6008073017a2f7a037c00b0102111c00e8293078615fc53b800f21e6126202ec0530d96174c0058081088e007412782930e7a0b6c220820704a61cf412386a30d96002c040800f005a01c404090f114ee16ec38c80f317a23004399834f050e06ba029c5d300160204223801d049e0a4c87885d114ee003c39e802d0dda07444f885770556110406d828703aa480465281ae803b00ac005808121e229dc007873d005a14d434e928311fa) (ReplayFast.packedGroup 6 0x256003852706ce256418e8094815f3c8402b8dee815737bc0518ed4814f0654339409fa7ee28bc729842726ad026e6fb8edb026647ac7954095a7ee28bc3a28e5281233d4c4f18f5d16c9023e0138a1d01362ce2045c0ad007700ec013408181aa055a03dc68527324e3203cd465005e455203ac2b120160aca034c16d265e05ec10c86a507be0ae427e849300d20c441b0843908b901a6301843f0761019e0c48977115a45b43388ef880c30224008405f827a4742027c02701720002019c4a50196009a011c3b300a5008624b83bd08123cfa006c31f005e22c2001c4a50bbe022c1b8804d000608c424380af004200148dd8a510e6e00345398a6f148a40f432687e90fca1f3c06c932d231a1a3c11e8a4a801b022c1188003015e29040458231000602bc8dd8487009a29940028003207a1fa4444800d0046266c29d402386ca017a006d03d0fd21f3c4a185ad231a00341b28a6a8043022c24383d3094a01a403080050042008c17d8066804708b406785df0c02027c33280bb03223e5442288410a8e00cc3e7906310f2159c027807b0ebe1d9c823900910c2484c741858d059e4cb46464021819e13a40108365013e02ec0588269004501a625288a500ce0bec0348365013501a6252806705f646c4134823100060134034819306be078c24f84ea80d312942ef873700ce0bec49f87e520c621e43f68849236208ac06788a50136019c31c804d0e82001413182fb011608c400180af090e068445283d3050601a415985c9265e1e043da82b1087a075c0cc84c30a163f52034cfe7145e0ebc977804f00f625643af876301260302033c08b0462000c057802102de217431c826f0f6a0172032c655062a478c11f830080c7001c749405f845e141405b8645060a4a1c03a8aea80a7001c00f404982c2109c075403b8b8e32da01bc00f0e760d842e440198b36096c13281170cde019c4b34013a6aa0cd437e8c92800f001c2888012800f2cdc0034013800e2cdc00383e100d2000c28b85150016001c04a863900be00140a4849924b211ec23c84730762111c04784310c8e0e4419d90e105163eac12b81ad0635001e01d8127217200ec003836500320a2412b82630342004c14290b504f20a0c0868df3006e01246e78dfb1bee37f46f887db1bd101260248051826607e40984049932e0bec0248ed900a20e6c95a85ef0ffa1dc40298e2d00ae3902029c2251342253c06f80911dde3b3c08383e280a33ba47958f2f021638da024cee11e623d541518f568033001c1af81c1039a0d9401d8013216a0a0c0288237076618e4a2c887f00ca1fec331867504aa371c00c80491bda03bc0594051a172001c1af81a10076004c14290b504f20a0c002810d132e00dc02880ef1e2a014c14b88590bf63c3c772806300f23e2472886251a2501e60318f890c563942031cded006e3c4c96180e11c65014e07782050156209c0498ee480a300ec00c818b025203e410e94471421005606a8aca80270fcc0914007800a020403c8fab01fa4aac040800500f23eac07e803b021a0144003825b00a6004c3fd818b0032031400a928309323f4c2054015800a3eac02f825b002a029c18e81fd04d2130c28889fd025e018c8598000818b096c19840138102001403c8fab01fa00ec028805f000e096c02980150982004c0628d010485031607e805f04b60054009803b022e071c24b401585160b8c1d68f84802708cc13d81fb0a7242c2003c081000a01e47d5826703b2048407e803b00be157c003840d261a004c14540078102001403c8fab0242017c2af826703b203f4003828b0316004e00980150222095203cc08100760ecc1a081270ff64974054863928b2017c3318675240208dc12a80c500f20bac090817900320a2c6f680b301de4b740e783e6818b371c062801900920a2c8a88ded1efa24e4059cf111e16523478440818076095c02980b305120bc4342808101a300fc08a40b380a6095c01d80b30016003c11c8e19063502ce0298045016629dc145826905f6009c25285110197234c04d80bb190102ce53b82fb0165030e62691b318c502ce002828b04d2009c25280b318b639dc11981450176234a059c0271e3e3c8c79286bb190e026c53540538076049a028c021024d00a605b800b005100ee01d80c702ee0cc201dc25b018e092401d827902ee05cc06880030922123445283d302ea014402980e3089210d425080191e2a032c07793ec80a705d406380d1049200ec13c817702e6000c454848d114a0f4c0b480c309e602cc3588052816713cc00c84ed0daa40141624053806e02cc06192dc80a3054c0bb817501a2031c1e98249007609e445281730a4e1ac437380cb0d9e121c8af938f000622a42468449003207bc161843513ae06ec6fb8f2b06e63cd201dc17702e6031c0688003091a05d40b4815304b6014c452938f05160f4c00280d301b60f9c7a1803b1e6201446fe403b859204746f78f1b1e4600ec71a40d3a71e0f4c6f680e707ce3d0c0698e3281cf001406dc4c10de23082029c0c7000622a4452817702e60a2c2488487091a05a42939165085e457c1a9825501b6062c19b863705da4cc421a805304020e1400c84d681b722947be90ff09da454a069cf091e2600ec78640d187d2031a028c5ef00a23cea065c03701de02ca063c0cb0899))) (q (q (ReplayFast.packedGroup 6 0x1bc3088005090a01e42ab945908ca4e3c4b68251002a06840d4801b001a0a2c0328c5a801b0034037401b9e0e37bc74a811d0ef63c7200ac0010006006c00f4013802a229400180130152000400bc63900a500561f988a5000a004c02a800304ce12941238015010e284a00ac8a500060004009812700563a4a009c00300020fcc04e8267000a001c004805310ba080c0de852722ca10bc308896d04a2004c13d8e7b244e0ada009c005000e06f41f981f1031e0036080827303d50026003800500a646e40de400187e600040018007001203342d8802f0e36195401b805c8013000c00086b1050609e40038fe7001a002c2528009002900361e98f131dca38cc2d183e927363c22004c15300120fa49c78153094a001c002800b068e0f4c00686e7012900360b0820f012e0124013807d01aa0374640400987d20022000c003001a129424583470001003613c8283000a0d1c1e98003001a0fa49c784a50026005477280631c66002406b8f090126044a00ac041002a4d72009d38f000e004c1e981530a4e0024107809700920584013807d033a0354640400d8506000c24683e91422035c0394001800202040134009a71e0f4c06b83e11bda3c2c1b98f088007098400180050012005c006844d0a2208cc005826d000e079c0e588e914e237cc108906b12650076003851103cd0036001802705f606ac0018005002e003400480210a22001c342800b196e007478f88eb017d00860058017000618e49f98f571e4a00ec465401d801632dc2828357189a030c02281ca802f00340048003000a0bec00b8021000e1a1400e8df30dbe013c34480070466120428880890506114407d401d802e00140108009001a0bec0278a710d0a001c00e851103c20c549974021805a005c2408005000e0024001828306be136404c82fb062a231200bc003089a000c004800d000e08cc005825706360a0c1af84d90502126408482e705ca11f409e81a90a92215c1b483c5008d003600183750013003400b800f001234941364009801a005c007800900060c3a00bc003015a00140018009001a001c00b826d14560a2451280e5211a01dc2c48a82802f0bec013819f16a21be400584a5011e0d54526898113060ed4631400d8012049c00482fb001a005c0278005001a005c0018685090200846f986df011200e2010c4810d0a00740308038803b04f497a40178012000c00b800b0935005e004831b05a2095c00182fb05060d9c18e80671bba3a8c7508e8d1c4a06dc74185a3201a2efa006c009000600343318ef91d463a840568ef9004e151c1418367196e389418e81b70b7a2efc3d5881104ae16342b38e8c801b000c004831b04ae0b4477c8ddd1d463a847468e830a8e1e8c433808b001a1ac4a1d81b6801b18e40a64009800e00340018017089a0c640044017800611340028003001a005c0058f7b1d2a0034001800b1ef637bc01a8cb7004e4e3c08e8f230b8e0e6c05781f2802f0bec00b808d003a009c538828b04d212940478355149a02ec631400d8006031c18c802100060014189800d089a37cc24180710a2a022436f84510d4a1a5a006c0210626000c0028033004a0d8403a8031001a157436d916501ea0b7c03d4025862600f427980691a0209ac012403d8c7200c617d803125dd00ce01083130006001400582830c7200cc997813d27f100ce241800b0c720bec08d80c9006623ec01382970c7234040488589190a29a467f8cf916c630dc11582d680674fe421c889880430084016c00308990086001800b0fa218e49f98edd1ead007600580171ef5000e130802d003a095c0018685051200fc0594003800629c4002801d04ae001c01683d30042012c01e938f05f60a0c0078001006644f4041809a80970f8418d8497050609ec69c4021800e08cc2888443038602f4039840f256d0076016849100ad000e1f48003005a095c1f08007003a012c224843300421a1406882888043157c01086890cf6233412682c109d60256028807280430c6c08a849700424c3c2bc8244809708cc28884430309000e0b68491005a001c17d83e90096095c026815308920b5414784351e86000c0ac405782a6000c013402d805a095c02b8283000e29c401e938f07a60bec04a809f1bba3a3475080a31d2d0256003803d07a6002c692803280af00b4538800704ae0f4c141805705120c4c002803d271e09ec0cb824b0065015e002802d091a0a0c0038a71007a4e3c12b83d30066092c69286a30de209ec75940339e4202ac08e402d812a001c12b83d305f60fa402b803312ee45b4456802d0515015e9c78fe71bba3a347518ea11c4a3a5c02b84ba8067025417d848d051609a4019409b83923d5a04ac3d304ae001c04a829704f20fa405b809b05f602c404f40b79fce37747468ea31d42389474b8e8f01c20e22058c00b08fe144428a8e2308860d9c23282e700e61a6c7a1409b812a04ac0bd83e904ae0c4c997811b01360d8438c82b10dc206e4071409b891a054c1e98367285e09ac277809a813f24ac456897711ca45b204ac00504ae0fa404a8279000e3f9c1e9809f0d0a02c4059c00b022902c60038fe70512027e4ac93f7145e394c04f84bb0d621fcc1b39047074102561898491090e0fa400280071fce0f4c13c80950d62027c0ed91fb0866007204fc09f12b1) (ReplayFast.packedGroup 4 0x3f3402192cd0302016402d8ab70b4a145c0534019800a00341f580118042005400180010e7e120400c826708ae004200cc00724e609647e6804307520ffc1fe81e8802f207422b805f2479003600080290042000c003800d005e005c0068007000200a4010801500060a0c13c802700320ecc150802c80330a8400f4017801a001400380010052008400a8003090200ac1d98023004a0a0c13c8019004e0874016400d8042002c001800d002e003412c8001002a01b4002800700520084001828304f200c40c08e331dca3c4c2888819105100c64e48ab6801b00041328005000e008400184810062244c019800d058e3a8474b83d51d3100ce010800100520a0c01380728063002c1069459245d00be05a82671be61444a338186805b3c247498ee51e263c543e1800f8a22003a006c11d001a3c82015c26708ae37ca013c51100a1007e6f68f1107b63c2200ac7d100020054001807f010a009c010800b009a01c400f828306ce066c3029177005214440d380e2804f05d400ac0070029009603592c2802b0054010c00108990056001885d000201c411a902300ba05fc174814112fd004e7888ded07b23c2a007cf131e2a1aec787400d87aa3c62001ca7704c6000a000c001018a098c000c3f3000e229400182670026000400783d3003e)) (q (ReplayFast.packedGroup 2 0x4d6c0328c4d0035001600080290042002c0048cb7002a000c00286391c02003a002c03307d600440024009801a000c00c8009001a0fac00180150042001400c801f04ce002c31c8007000212941a38025002e004a012c20f0082284c0ee858901ba01dc564401f800e002c31c810314e20004014839700da) (q (ReplayFast.packedGroup 1 0x1402980a1000200a400180050046014c003806f0c2201e49c780090042002c00a84810cea11943d0830f003a00349948baf014900360d0800123c6) (ReplayFast.packedGroup 0 0x80150006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29077 : (runProg 6 (evenMask 217) (s29077,get4 s29077 0) p29077).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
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
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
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
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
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
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h18 h42 h82 h84 h86 h88 h90 h102 h104 h106 h108
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29077 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3644,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z741 15),Z4730,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1893,(R (R (R Z5570 u42 42) u90 90) u106 106),Z1893,Z1893⟩,⟨(R u49 Z2921 49),Z6819,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z176,Z3847,Z176,Z176⟩,⟨(R u86 Z1112 86),Z4917,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u108 Z2274 108),(R (R (R Z5734 u42 42) u96 96) u106 106),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3110,Z7031,Z3110,Z3110⟩⟩,⟨⟨(R u65 Z446 65),Z4114,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1398,(R (R Z5091 u87 87) u96 96),Z1398,Z1398⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5846 u42 42) u106 106),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3239 63),(R (R Z7224 u18 18) u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z618,(R Z4513 u96 96),Z618,Z618⟩,⟨(R Z1630 u24 24),(R (R Z5427 u87 87) u90 90),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2645,(R (R Z6227 u18 18) u82 82),Z2645,Z2645⟩,⟨Z3418,Z7643,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3699,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u15 Z761 15),(R Z4764 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1934,(R Z5604 u96 96),Z1934,Z1934⟩,⟨Z2969,Z6881,Z2969,Z2969⟩⟩,⟨⟨(R u65 Z226 65),Z3880,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1245,(R Z4974 u90 90),Z1245,Z1245⟩,⟨Z2303,(R Z5757 u102 102),Z2303,Z2303⟩,⟨(R u127 Z3153 127),(R (R Z7050 u18 18) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z496,Z4168,Z496,Z496⟩,⟨Z1455,Z5117,Z1455,Z1455⟩,⟨(R u49 Z2515 49),(R (R Z5963 u18 18) u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3261 127),(R (R Z7245 u18 18) u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z671,(R (R Z4561 u42 42) u106 106),Z671,Z671⟩,⟨Z1754,(R (R (R Z5488 u42 42) u87 87) u106 106),Z1754,Z1754⟩,⟨(R u49 Z2706 49),Z6530,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3500,Z7702,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4831 u42 42) u72 72) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2029,(R (R Z5654 u96 96) u102 102),Z2029,Z2029⟩,⟨Z3018,(R (R Z6914 u18 18) u82 82),Z3018,Z3018⟩⟩,⟨⟨(R Z272 u22 22),(R Z3978 u72 72),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1294,(R (R (R Z5005 u42 42) u96 96) u106 106),Z1294,Z1294⟩,⟨Z2347,(R Z5786 u120 120),Z2347,Z2347⟩,⟨Z3197,Z7135,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z543 79),(R Z4374 u90 90),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1496,(R Z5144 u96 96),Z1496,Z1496⟩,⟨(R u113 Z2538 113),Z6107,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R (R Z3316 u96 96) u120 120),(R (R Z7269 u18 18) u82 82),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z703,Z4630,Z703,Z703⟩,⟨Z1798,(R (R Z5521 u90 90) u96 96),Z1798,Z1798⟩,⟨Z2761,Z6663,Z2761,Z2761⟩,⟨Z3555,Z7747,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3800,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R (R Z4872 u72 72) u102 102),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R Z2130 u106 106),(R (R (R Z5710 u42 42) u96 96) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3068,Z6991,Z3068,Z3068⟩⟩,⟨⟨Z364,(R Z4034 u72 72),Z364,Z364⟩,⟨Z1366,(R (R Z5029 u42 42) u106 106),Z1366,Z1366⟩,⟨(R Z2373 u42 42),(R (R Z5815 u102 102) u120 120),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3219,(R (R Z7187 u18 18) u82 82),Z3219,Z3219⟩⟩,⟨⟨(R Z590 u44 44),(R Z4426 u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u86 Z1535 86),(R (R (R Z5175 u42 42) u106 106) u120 120),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2594,(R (R Z6194 u18 18) u82 82),Z2594,Z2594⟩,⟨Z3352,Z7432,Z3352,Z3352⟩⟩,⟨⟨Z719,(R (R Z4670 u42 42) u106 106),Z719,Z719⟩,⟨(R u108 (R u104 Z1849 104) 108),(R Z5547 u90 90),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u63 Z2824 63),Z6738,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3602,Z7840,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3651,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z745 79),(R (R Z4740 u72 72) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1911,(R Z5577 u90 90),Z1911,Z1911⟩,⟨(R u49 Z2932 49),Z6830,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3860,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u86 Z1122 86),(R (R Z4955 u87 87) u96 96),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u108 Z2278 108),(R Z5738 u96 96),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u108 Z3116 108),Z7035,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u65 Z452 65),Z4138,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1406,(R Z5103 u90 90),Z1406,Z1406⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R (R Z5850 u42 42) u106 106) u120 120),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3247 63),(R (R Z7228 u18 18) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4522 u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5443 u87 87) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2664,Z6271,Z2664,Z2664⟩,⟨Z3437,Z7650,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3706,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u15 Z765 15),(R (R (R (R Z4806 u42 42) u72 72) u87 87) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1944,Z5611,Z1944,Z1944⟩,⟨Z2983,Z6890,Z2983,Z2983⟩⟩,⟨⟨(R u65 Z237 65),Z3886,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1273,(R Z4978 u90 90),Z1273,Z1273⟩,⟨Z2319,(R (R Z5761 u42 42) u106 106),Z2319,Z2319⟩,⟨(R u127 Z3164 127),Z7095,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4176,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1468,Z5125,Z1468,Z1468⟩,⟨(R u113 Z2525 113),Z6007,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3266 63),(R (R Z7249 u18 18) u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z682,Z4582,Z682,Z682⟩,⟨(R Z1762 u106 106),(R (R (R Z5493 u42 42) u87 87) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2731 113),Z6563,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3517,Z7711,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3762,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z935,(R (R (R Z4842 u42 42) u72 72) u106 106),Z935,Z935⟩,⟨(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120),(R Z5663 u102 102),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120)⟩,⟨(R u63 Z3031 63),Z6945,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z300,(R (R Z3996 u72 72) u90 90),Z300,Z300⟩,⟨Z1301,(R Z5010 u96 96),Z1301,Z1301⟩,⟨Z2352,(R (R (R Z5797 u42 42) u102 102) u106 106),Z2352,Z2352⟩,⟨Z3201,Z7150,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4393 u42 42) u90 90) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1501,(R Z5148 u102 102),Z1501,Z1501⟩,⟨(R u49 Z2543 49),Z6147,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3320,(R (R Z7281 u18 18) u82 82),Z3320,Z3320⟩⟩,⟨⟨Z707,(R (R Z4650 u42 42) u106 106),Z707,Z707⟩,⟨Z1812,(R (R Z5529 u90 90) u120 120),Z1812,Z1812⟩,⟨(R Z2776 u22 22),Z6695,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3563,Z7766,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3814,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1023,(R (R (R Z4887 u42 42) u72 72) u106 106),Z1023,Z1023⟩,⟨Z2135,(R Z5716 u96 96),Z2135,Z2135⟩,⟨Z3082,Z6998,Z3082,Z3082⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4052,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1377,(R (R Z5040 u42 42) u106 106),Z1377,Z1377⟩,⟨Z2390,(R (R Z5821 u42 42) u106 106),Z2390,Z2390⟩,⟨Z3224,(R (R Z7192 u18 18) u82 82),Z3224,Z3224⟩⟩,⟨⟨(R u108 Z595 108),Z4450,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1553,Z5179,Z1553,Z1553⟩,⟨(R u49 Z2608 49),(R (R Z6199 u18 18) u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3372,Z7568,Z3372,Z3372⟩⟩,⟨⟨Z723,Z4686,Z723,Z723⟩,⟨(R u108 (R u104 Z1855 104) 108),(R (R (R (R Z5552 u42 42) u90 90) u102 102) u106 106),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R (R Z2855 u87 87) u120 120),(R (R Z6749 u18 18) u82 82),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3668,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z750 79),(R Z4747 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1920 u102 102),(R Z5587 u96 96),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2947 113),Z6844,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3866,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1150 u24 24),(R Z4962 u87 87),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u108 Z2288 108),(R (R Z5747 u96 96) u120 120),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u63 Z3125 63),(R (R Z7040 u18 18) u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z465,Z4152,Z465,Z465⟩,⟨(R Z1418 u20 20),(R Z5107 u90 90),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u108 (R u104 Z2491 104) 108),Z5865,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨(R u127 Z3251 127),(R (R Z7235 u18 18) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4528 u42 42) u96 96) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R (R Z5457 u42 42) u87 87) u96 96) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u84 Z2682 84),Z6307,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3456,Z7683,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z35,Z3733,Z35,Z35⟩,⟨(R u79 Z785 79),(R (R Z4816 u72 72) u90 90),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 Z2004 104),(R Z5621 u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2992,(R (R Z6904 u18 18) u82 82),Z2992,Z2992⟩⟩,⟨⟨Z247,(R Z3931 u96 96),Z247,Z247⟩,⟨(R Z1282 u90 90),(R (R Z4984 u42 42) u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2338,(R (R Z5770 u42 42) u106 106),Z2338,Z2338⟩,⟨Z3177,Z7117,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4316 u87 87) u90 90),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1478,Z5134,Z1478,Z1478⟩,⟨(R u113 Z2529 113),(R (R Z6034 u18 18) u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3270 63),(R (R Z7256 u18 18) u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z691,(R (R (R Z4595 u42 42) u102 102) u106 106),Z691,Z691⟩,⟨Z1774,(R Z5509 u90 90),Z1774,Z1774⟩,⟨(R u113 Z2739 113),Z6591,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3524,Z7729,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3767,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z951 84),(R (R (R (R Z4852 u42 42) u72 72) u96 96) u106 106),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2099,(R Z5676 u102 102),Z2099,Z2099⟩,⟨(R u127 Z3049 127),Z6972,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4006 u72 72) u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1341,Z5015,Z1341,Z1341⟩,⟨Z2362,(R (R (R Z5801 u42 42) u102 102) u106 106),Z2362,Z2362⟩,⟨Z3211,(R (R Z7175 u18 18) u82 82),Z3211,Z3211⟩⟩,⟨⟨Z562,(R Z4398 u90 90),Z562,Z562⟩,⟨Z1507,Z5156,Z1507,Z1507⟩,⟨(R u49 Z2549 49),(R (R Z6170 u18 18) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3324,(R (R Z7289 u18 18) u82 82),Z3324,Z3324⟩⟩,⟨⟨Z711,(R (R Z4659 u42 42) u106 106),Z711,Z711⟩,⟨Z1817,(R (R (R (R Z5535 u42 42) u90 90) u96 96) u106 106),Z1817,Z1817⟩,⟨(R u86 Z2788 86),Z6720,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3577,Z7791,Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z150,Z3826,Z150,Z150⟩,⟨(R Z1048 u22 22),(R Z4893 u72 72),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2214 u44 44),(R (R Z5721 u96 96) u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3096 u44 44),Z7005,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4078 u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1388,Z5052,Z1388,Z1388⟩,⟨(R Z2398 u102 102),Z5828,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3228,(R (R Z7201 u18 18) u82 82),Z3228,Z3228⟩⟩,⟨⟨Z603,(R Z4470 u96 96),Z603,Z603⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5192,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2622 113),(R (R Z6211 u18 18) u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3380,Z7633,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z730 15),Z4706,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u108 (R u104 Z1861 104) 108),(R (R Z5558 u90 90) u102 102),(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨(R Z2881 u24 24),(R (R Z6754 u18 18) u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3684,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z757 79),(R Z4756 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1930,(R Z5598 u96 96),Z1930,Z1930⟩,⟨(R u113 Z2956 113),Z6854,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3875,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1236,(R (R Z4968 u90 90) u96 96),Z1236,Z1236⟩,⟨(R u108 (R Z2292 u106 106) 108),(R (R Z5751 u96 96) u120 120),(R u108 (R Z2292 u106 106) 108),(R u108 (R Z2292 u106 106) 108)⟩,⟨(R u63 Z3139 63),(R (R Z7044 u18 18) u82 82),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4161 u42 42) u106 106),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u84 Z1440 84),(R (R Z5112 u90 90) u120 120),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2509 49),(R Z5872 u120 120),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3256 127),(R (R Z7239 u18 18) u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4539 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1734 u42 42),(R (R (R Z5466 u42 42) u87 87) u106 106),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u84 Z2689 84),Z6483,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3464,Z7693,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3745,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z811,(R (R Z4822 u72 72) u90 90),Z811,Z811⟩,⟨(R u104 Z2010 104),(R (R Z5637 u42 42) u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R (R Z3014 u90 90) u106 106),(R (R Z6908 u18 18) u82 82),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z258,Z3955,Z258,Z258⟩,⟨Z1287,(R Z4991 u96 96),Z1287,Z1287⟩,⟨Z2342,Z5774,Z2342,Z2342⟩,⟨Z3191,Z7128,Z3191,Z3191⟩⟩,⟨⟨(R u15 Z524 15),(R (R (R Z4344 u42 42) u87 87) u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1491,(R Z5138 u96 96),Z1491,Z1491⟩,⟨(R u113 Z2534 113),Z6086,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3274 63),(R (R Z7263 u18 18) u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z695,(R Z4606 u102 102),Z695,Z695⟩,⟨Z1789,(R (R (R Z5514 u42 42) u90 90) u106 106),Z1789,Z1789⟩,⟨Z2750,Z6619,Z2750,Z2750⟩,⟨Z3540,Z7740,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3774,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R (R Z4861 u42 42) u72 72) u106 106),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z2108 u42 42),(R (R Z5691 u42 42) u106 106),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3057 127),Z6982,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4024 u42 42) u72 72) u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1355,(R Z5023 u102 102),Z1355,Z1355⟩,⟨(R Z2369 u42 42),(R Z5810 u102 102),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3215,(R (R Z7179 u18 18) u82 82),Z3215,Z3215⟩⟩,⟨⟨Z586,(R (R Z4410 u90 90) u120 120),Z586,Z586⟩,⟨Z1516,(R (R Z5165 u42 42) u106 106),Z1516,Z1516⟩,⟨(R u113 Z2572 113),(R (R Z6182 u18 18) u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3328,Z7332,Z3328,Z3328⟩⟩,⟨⟨Z715,(R (R (R Z4663 u42 42) u106 106) u120 120),Z715,Z715⟩,⟨Z1828,(R (R Z5540 u90 90) u96 96),Z1828,Z1828⟩,⟨(R u63 Z2808 63),Z6728,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3589,Z7812,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3830,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z4907 u90 90),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u108 Z2223 108),(R (R (R Z5725 u42 42) u96 96) u106 106),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3105 108),Z7013,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u65 Z434 65),Z4102,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1393,Z5056,Z1393,Z1393⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5841 u42 42) u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3234 63),(R (R Z7218 u18 18) u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u108 Z609 108),(R (R Z4488 u42 42) u106 106),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1619,(R (R Z5421 u87 87) u90 90),Z1619,Z1619⟩,⟨(R u113 Z2633 113),(R (R Z6223 u18 18) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3397,Z7639,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z735 15),Z4718,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1873,(R Z5565 u90 90),Z1873,Z1873⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6761 u18 18) u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3645,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z742 79),(R Z4733 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1894,(R (R (R Z5571 u42 42) u90 90) u106 106),Z1894,Z1894⟩,⟨(R u49 Z2926 49),Z6820,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3848,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z4918 u120 120),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u108 Z2275 108),(R (R (R (R Z5735 u42 42) u96 96) u106 106) u120 120),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u108 Z3111 108),Z7032,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u65 Z447 65),Z4118,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1400,(R (R (R Z5095 u42 42) u87 87) u106 106),Z1400,Z1400⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z5847 u42 42) u106 106) u120 120),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3241 63),(R (R Z7225 u18 18) u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4515 u96 96),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1631 u24 24),(R (R Z5430 u87 87) u90 90),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2647,(R (R Z6230 u18 18) u82 82),Z2647,Z2647⟩,⟨Z3420,Z7644,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3701,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u15 Z762 15),(R Z4766 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1941,(R (R Z5605 u96 96) u120 120),Z1941,Z1941⟩,⟨Z2972,Z6882,Z2972,Z2972⟩⟩,⟨⟨(R u65 Z227 65),Z3881,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1259,(R Z4975 u90 90),Z1259,Z1259⟩,⟨Z2304,(R (R Z5758 u102 102) u120 120),Z2304,Z2304⟩,⟨(R u127 Z3154 127),(R (R Z7051 u18 18) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z506 u90 90),Z4170,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1464,(R (R Z5120 u42 42) u106 106),Z1464,Z1464⟩,⟨(R u49 Z2518 49),Z5967,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3263 127),(R (R Z7246 u18 18) u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z676,(R (R Z4562 u42 42) u106 106),Z676,Z676⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R (R Z5490 u42 42) u87 87) u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u49 Z2707 49),Z6531,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3501,Z7704,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4835 u72 72) u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2061 104),(R (R (R Z5656 u42 42) u96 96) u106 106),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u63 Z3024 63),(R (R Z6915 u18 18) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u86 Z281 86),(R Z3980 u72 72),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1295,(R Z5007 u96 96),Z1295,Z1295⟩,⟨Z2348,(R (R (R Z5789 u42 42) u102 102) u106 106),Z2348,Z2348⟩,⟨Z3198,Z7141,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4378 u90 90) u96 96),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1497,(R (R Z5145 u96 96) u120 120),Z1497,Z1497⟩,⟨(R u113 Z2540 113),Z6119,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3317,(R (R Z7270 u18 18) u82 82),Z3317,Z3317⟩⟩,⟨⟨Z704,(R Z4638 u120 120),Z704,Z704⟩,⟨Z1808,(R Z5522 u90 90),Z1808,Z1808⟩,⟨Z2764,Z6667,Z2764,Z2764⟩,⟨Z3557,Z7755,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3810,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R (R Z4876 u42 42) u72 72) u106 106),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R Z2131 u106 106),(R Z5713 u96 96),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3071,Z6992,Z3071,Z3071⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4038 u72 72) u120 120),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1369,(R (R Z5037 u42 42) u106 106),Z1369,Z1369⟩,⟨Z2377,(R (R Z5817 u42 42) u106 106),Z2377,Z2377⟩,⟨Z3220,(R (R Z7189 u18 18) u82 82),Z3220,Z3220⟩⟩,⟨⟨(R Z591 u44 44),(R Z4434 u102 102),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1536,(R (R Z5176 u42 42) u106 106),Z1536,Z1536⟩,⟨(R u49 Z2595 49),(R (R Z6195 u18 18) u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3353,Z7443,Z3353,Z3353⟩⟩,⟨⟨Z720,(R (R Z4672 u42 42) u106 106),Z720,Z720⟩,⟨(R u104 Z1850 104),(R (R Z5548 u90 90) u120 120),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u63 Z2826 63),Z6739,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3613,Z7849,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3661,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z747 79),(R Z4741 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1912,(R (R Z5581 u90 90) u120 120),Z1912,Z1912⟩,⟨(R u113 Z2940 113),Z6835,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3861,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z4956 u87 87),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u108 Z2285 108),(R Z5739 u96 96),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u108 Z3117 108),Z7036,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z455,Z4140,Z455,Z455⟩,⟨Z1407,(R (R Z5104 u90 90) u96 96),Z1407,Z1407⟩,⟨(R Z2477 u44 44),(R (R (R Z5851 u42 42) u106 106) u120 120),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3248 127),(R (R Z7229 u18 18) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4525 u42 42) u96 96) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5447 u42 42) u87 87) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2670 u20 20),Z6279,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3445,Z7657,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3716,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u15 Z766 15),(R (R Z4811 u72 72) u87 87),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1977,Z5615,Z1977,Z1977⟩,⟨(R Z2986 u42 42),Z6897,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z238 65),Z3902,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1274,(R Z4980 u96 96),Z1274,Z1274⟩,⟨Z2326,Z5762,Z2326,Z2326⟩,⟨(R u127 Z3165 127),Z7096,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4178 u120 120),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1469,(R Z5127 u96 96),Z1469,Z1469⟩,⟨(R u113 Z2526 113),Z6015,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3267 63),(R (R Z7253 u18 18) u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z688,(R Z4590 u102 102),Z688,Z688⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5504 u87 87),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2732 113),Z6571,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3519,Z7722,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3763,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z938 u20 20),(R Z4847 u72 72),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R Z5665 u42 42) u106 106),(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120)⟩,⟨(R u63 Z3035 63),Z6959,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z302 15),(R Z3998 u72 72),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1304,(R Z5011 u96 96),Z1304,Z1304⟩,⟨Z2356,(R (R (R Z5798 u42 42) u102 102) u106 106),Z2356,Z2356⟩,⟨Z3208,Z7167,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4394 u42 42) u90 90) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1503,(R (R Z5150 u42 42) u106 106),Z1503,Z1503⟩,⟨(R u49 Z2544 49),Z6155,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3321,(R (R Z7282 u18 18) u82 82),Z3321,Z3321⟩⟩,⟨⟨Z708,(R (R Z4652 u42 42) u106 106),Z708,Z708⟩,⟨Z1813,(R Z5531 u90 90),Z1813,Z1813⟩,⟨(R Z2777 u22 22),Z6703,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3572,Z7767,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z139,Z3816,Z139,Z139⟩,⟨Z1037,(R (R (R Z4888 u42 42) u72 72) u106 106),Z1037,Z1037⟩,⟨Z2189,(R (R (R (R Z5718 u42 42) u96 96) u102 102) u106 106),Z2189,Z2189⟩,⟨Z3086,Z6999,Z3086,Z3086⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4064 u87 87),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1381,(R (R Z5041 u42 42) u106 106),Z1381,Z1381⟩,⟨(R (R Z2395 u102 102) u106 106),(R (R Z5822 u42 42) u106 106),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3225,(R (R Z7193 u18 18) u82 82),Z3225,Z3225⟩⟩,⟨⟨(R u108 Z600 108),(R Z4458 u120 120),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5187 u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2609 49),(R (R Z6202 u18 18) u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3373,Z7576,Z3373,Z3373⟩⟩,⟨⟨(R u15 Z726 15),Z4690,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 Z1856 104),(R (R Z5554 u90 90) u102 102),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2860,(R (R Z6751 u18 18) u82 82),Z2860,Z2860⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3670,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z751 79),(R Z4749 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1922 u102 102),Z5588,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2952 113),Z6846,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3868,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1153 u24 24),(R Z4964 u87 87),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 (R Z2289 u106 106) 108),(R Z5748 u96 96),(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,⟨(R u63 Z3127 63),(R (R Z7041 u18 18) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z471,(R Z4154 u102 102),Z471,Z471⟩,⟨(R u84 Z1428 84),(R (R (R Z5108 u42 42) u90 90) u106 106),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u104 Z2495 104),Z5868,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3252 127),(R (R Z7236 u18 18) u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4534 u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5460 u87 87) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u84 Z2683 84),Z6406,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3458,Z7685,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z788 79),(R (R (R Z4817 u72 72) u90 90) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z2006 104),(R (R Z5634 u42 42) u106 106),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z3002,(R (R Z6905 u18 18) u82 82),Z3002,Z3002⟩⟩,⟨⟨Z249,(R Z3939 u102 102),Z249,Z249⟩,⟨(R Z1283 u90 90),Z4987,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2339,(R (R (R Z5771 u42 42) u106 106) u120 120),Z2339,Z2339⟩,⟨Z3182,Z7118,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z517 15),(R Z4320 u87 87),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1479,(R Z5135 u120 120),Z1479,Z1479⟩,⟨(R u113 Z2530 113),(R (R Z6035 u18 18) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3271 63),(R (R Z7257 u18 18) u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z692,(R (R (R Z4596 u42 42) u102 102) u106 106),Z692,Z692⟩,⟨Z1786,(R (R Z5510 u90 90) u96 96),Z1786,Z1786⟩,⟨(R u113 Z2743 113),Z6595,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3525,Z7733,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3769,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z952 84),(R (R Z4855 u72 72) u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2104 u42 42),(R Z5679 u102 102),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3050 127),Z6974,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4014 u72 72) u102 102),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1343,(R Z5018 u120 120),Z1343,Z1343⟩,⟨Z2363,(R Z5802 u102 102),Z2363,Z2363⟩,⟨Z3212,(R (R Z7176 u18 18) u82 82),Z3212,Z3212⟩⟩,⟨⟨Z565,(R Z4400 u90 90),Z565,Z565⟩,⟨Z1510,(R (R (R Z5158 u42 42) u102 102) u106 106),Z1510,Z1510⟩,⟨(R u113 Z2568 113),(R (R Z6171 u18 18) u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3325,(R (R Z7290 u18 18) u82 82),Z3325,Z3325⟩⟩,⟨⟨Z712,(R (R Z4660 u42 42) u106 106),Z712,Z712⟩,⟨Z1818,(R (R Z5537 u90 90) u96 96),Z1818,Z1818⟩,⟨(R u86 Z2797 86),Z6721,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3578,Z7794,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z152,Z3827,Z152,Z152⟩,⟨(R u86 Z1057 86),(R Z4899 u72 72),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u108 Z2217 108),(R (R (R Z5722 u96 96) u102 102) u120 120),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3099,Z7006,Z3099,Z3099⟩⟩,⟨⟨(R u1 Z423 1),(R Z4079 u96 96),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1389,Z5053,Z1389,Z1389⟩,⟨(R (R Z2400 u102 102) u106 106),Z5833,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3229,(R (R Z7215 u18 18) u82 82),Z3229,Z3229⟩⟩,⟨⟨(R u108 Z604 108),(R Z4478 u102 102),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5418 u87 87) u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2623 113),(R (R Z6218 u18 18) u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3392,Z7634,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z731 15),(R Z4710 u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u108 (R u104 Z1862 104) 108),(R (R (R Z5559 u42 42) u90 90) u106 106),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6755 u18 18) u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3686,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z758,(R (R Z4757 u72 72) u96 96),Z758,Z758⟩,⟨Z1931,(R (R Z5599 u96 96) u102 102),Z1931,Z1931⟩,⟨(R u113 Z2958 113),Z6855,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3876,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1238,(R Z4969 u90 90),Z1238,Z1238⟩,⟨(R u108 (R Z2294 u106 106) 108),(R Z5752 u96 96),(R u108 (R Z2294 u106 106) 108),(R u108 (R Z2294 u106 106) 108)⟩,⟨(R u63 Z3140 63),(R (R Z7045 u18 18) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4162 u42 42) u106 106),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5114 u90 90),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u49 Z2510 49),(R (R Z5887 u18 18) u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3257 127),(R (R Z7240 u18 18) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4542 u96 96) u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1735,(R (R (R (R Z5474 u42 42) u87 87) u102 102) u106 106),Z1735,Z1735⟩,⟨(R u84 Z2693 84),Z6490,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3465,Z7694,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3746,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4823 u72 72) u90 90) u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2013 104),Z5643,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R (R Z3015 u90 90) u106 106),(R (R Z6909 u18 18) u82 82),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z260,Z3967,Z260,Z260⟩,⟨Z1289,(R Z4993 u102 102),Z1289,Z1289⟩,⟨Z2343,Z5775,Z2343,Z2343⟩,⟨Z3194,Z7129,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z525 15),(R Z4348 u87 87),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1492,(R (R Z5139 u96 96) u102 102),Z1492,Z1492⟩,⟨(R u113 Z2535 113),Z6094,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3291 127),(R (R Z7264 u18 18) u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z696,(R Z4614 u102 102),Z696,Z696⟩,⟨Z1791,(R Z5517 u90 90),Z1791,Z1791⟩,⟨Z2753,Z6622,Z2753,Z2753⟩,⟨Z3542,Z7744,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3793,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4864 u72 72),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2109,(R (R Z5692 u42 42) u106 106),Z2109,Z2109⟩,⟨(R u127 Z3061 127),Z6984,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4026 u72 72),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1356,(R Z5025 u102 102),Z1356,Z1356⟩,⟨(R Z2370 u42 42),(R (R Z5811 u102 102) u120 120),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3216,(R (R Z7184 u18 18) u82 82),Z3216,Z3216⟩⟩,⟨⟨(R Z587 u44 44),(R Z4418 u90 90),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1519,Z5168,Z1519,Z1519⟩,⟨(R u113 Z2573 113),(R (R Z6186 u18 18) u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3335,Z7352,Z3335,Z3335⟩⟩,⟨⟨Z716,(R (R (R Z4664 u42 42) u106 106) u120 120),Z716,Z716⟩,⟨Z1834,(R (R Z5541 u90 90) u96 96),Z1834,Z1834⟩,⟨(R u63 Z2811 63),Z6730,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3591,Z7813,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3831,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4908,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u108 Z2224 108),(R Z5728 u96 96),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3107 108),Z7014,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z437 65),Z4108,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1394,(R (R Z5088 u87 87) u90 90),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5843 u42 42) u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3235 63),(R (R Z7219 u18 18) u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4502 u120 120),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1627 u24 24),(R (R (R Z5422 u87 87) u90 90) u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2634 113),(R (R Z6224 u18 18) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3399,Z7640,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z737 15),(R Z4722 u120 120),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1885,(R (R (R Z5567 u42 42) u90 90) u106 106),Z1885,Z1885⟩,⟨Z2912,(R (R Z6762 u18 18) u82 82),Z2912,Z2912⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z743 79),(R (R Z4737 u72 72) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1896,(R Z5573 u90 90),Z1896,Z1896⟩,⟨(R u49 Z2927 49),Z6826,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3849,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u88 (R u86 Z1117 86) 88),Z4919,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u108 Z2276 108),(R (R (R Z5736 u42 42) u96 96) u106 106),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u108 Z3113 108),Z7033,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4132 u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1401,(R Z5101 u87 87),Z1401,Z1401⟩,⟨Z2454,(R (R Z5848 u42 42) u106 106),Z2454,Z2454⟩,⟨(R u63 Z3242 63),(R (R Z7226 u18 18) u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4518 u96 96) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1659,(R (R Z5432 u87 87) u96 96),Z1659,Z1659⟩,⟨Z2652,(R (R Z6231 u18 18) u82 82),Z2652,Z2652⟩,⟨Z3434,Z7648,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3703,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z763 15),(R Z4767 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1942,(R Z5606 u96 96),Z1942,Z1942⟩,⟨Z2978,(R (R Z6884 u18 18) u82 82),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z232 65),Z3884,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1260,(R (R Z4976 u90 90) u120 120),Z1260,Z1260⟩,⟨Z2314,(R Z5759 u102 102),Z2314,Z2314⟩,⟨(R u127 Z3162 127),(R (R Z7052 u18 18) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z507 u106 106),Z4173,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1465,Z5123,Z1465,Z1465⟩,⟨(R u49 Z2519 49),Z5986,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3264,(R (R Z7247 u18 18) u82 82),Z3264,Z3264⟩⟩,⟨⟨Z677,(R (R Z4564 u42 42) u106 106),Z677,Z677⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R (R (R Z5491 u42 42) u87 87) u106 106) u120 120),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u49 Z2719 49),Z6547,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3505,Z7708,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3760,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4836 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R (R Z2078 u72 72) u102 102) 104),(R Z5659 u96 96),(R u104 (R (R Z2078 u72 72) u102 102) 104),(R u104 (R (R Z2078 u72 72) u102 102) 104)⟩,⟨(R u63 Z3025 63),(R (R Z6916 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z3992 u72 72) u87 87),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1298,(R Z5008 u96 96),Z1298,Z1298⟩,⟨Z2350,(R Z5791 u102 102),Z2350,Z2350⟩,⟨Z3199,Z7142,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z545 79),(R Z4384 u90 90),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1499,(R Z5146 u96 96),Z1499,Z1499⟩,⟨Z2541,Z6135,Z2541,Z2541⟩,⟨Z3318,(R (R Z7271 u18 18) u82 82),Z3318,Z3318⟩⟩,⟨⟨Z705,(R Z4640 u120 120),Z705,Z705⟩,⟨Z1809,(R (R (R Z5525 u42 42) u90 90) u106 106),Z1809,Z1809⟩,⟨Z2765,Z6691,Z2765,Z2765⟩,⟨Z3560,Z7763,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3811,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R (R Z4885 u42 42) u72 72) u106 106),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R Z2133 u106 106),(R (R Z5714 u96 96) u120 120),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3073,Z6993,Z3073,Z3073⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4042 u72 72),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1370,(R (R Z5038 u42 42) u106 106),Z1370,Z1370⟩,⟨Z2378,(R (R Z5818 u42 42) u106 106),Z2378,Z2378⟩,⟨Z3221,(R (R Z7190 u18 18) u82 82),Z3221,Z3221⟩⟩,⟨⟨Z593,(R (R Z4442 u42 42) u106 106),Z593,Z593⟩,⟨(R u86 Z1546 86),(R (R Z5177 u42 42) u106 106),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2597 49),(R (R Z6196 u18 18) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3357,Z7467,Z3357,Z3357⟩⟩,⟨⟨Z721,Z4674,Z721,Z721⟩,⟨(R u104 Z1851 104),(R Z5550 u90 90),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u127 Z2846 127),Z6744,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3665,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z748 79),(R (R Z4742 u72 72) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1918 u102 102),(R Z5583 u90 90),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2943 113),Z6836,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3863,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1141,(R (R Z4957 u87 87) u102 102),Z1141,Z1141⟩,⟨(R u108 Z2286 108),(R Z5742 u96 96),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3119,(R (R Z7037 u18 18) u82 82),Z3119,Z3119⟩⟩,⟨⟨Z459,Z4142,Z459,Z459⟩,⟨Z1410,(R Z5105 u90 90),Z1410,Z1410⟩,⟨(R Z2478 u40 40),(R (R Z5852 u42 42) u106 106),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3249 127),(R (R Z7230 u18 18) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z643,(R (R (R Z4526 u42 42) u96 96) u106 106),Z643,Z643⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5454 u87 87) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2671 u20 20),Z6283,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3452,Z7663,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u15 Z767 15),(R (R Z4813 u72 72) u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2001 u40 40),(R (R (R Z5618 u42 42) u102 102) u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2989 u42 42),(R (R Z6901 u18 18) u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z239 65),Z3903,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1277,Z4981,Z1277,Z1277⟩,⟨Z2329,(R (R Z5768 u42 42) u106 106),Z2329,Z2329⟩,⟨(R u127 Z3166 127),Z7107,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4182,(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1470,Z5128,Z1470,Z1470⟩,⟨(R u113 Z2527 113),Z6019,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3268 63),(R (R Z7254 u18 18) u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z689,(R (R (R Z4593 u42 42) u102 102) u106 106),Z689,Z689⟩,⟨Z1770,(R Z5505 u87 87),Z1770,Z1770⟩,⟨(R u113 Z2733 113),Z6579,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3521,Z7727,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3764,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z940 u20 20),(R (R Z4849 u72 72) u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),Z5671,(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120)⟩,⟨(R u63 Z3037 63),Z6960,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4000 u72 72),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1307,(R Z5012 u102 102),Z1307,Z1307⟩,⟨Z2357,(R (R (R (R Z5799 u42 42) u102 102) u106 106) u120 120),Z2357,Z2357⟩,⟨Z3209,Z7168,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4395 u42 42) u90 90) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1504,Z5153,Z1504,Z1504⟩,⟨(R u49 Z2546 49),Z6159,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3322,(R (R Z7287 u18 18) u82 82),Z3322,Z3322⟩⟩,⟨⟨Z709,(R (R Z4656 u42 42) u106 106),Z709,Z709⟩,⟨Z1814,(R (R Z5532 u90 90) u96 96),Z1814,Z1814⟩,⟨(R Z2778 u22 22),Z6713,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3574,Z7768,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z141,Z3817,Z141,Z141⟩,⟨Z1038,(R Z4889 u72 72),Z1038,Z1038⟩,⟨(R Z2211 u44 44),(R (R Z5719 u96 96) u102 102),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3092 u44 44),Z7000,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z406,(R Z4068 u90 90),Z406,Z406⟩,⟨Z1382,Z5050,Z1382,Z1382⟩,⟨(R (R Z2396 u102 102) u106 106),Z5823,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3226,(R (R Z7198 u18 18) u82 82),Z3226,Z3226⟩⟩,⟨⟨(R u108 Z601 108),Z4462,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5188,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2610 49),(R (R Z6203 u18 18) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3375,Z7577,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z727 15),(R Z4698 u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 Z1857 104),(R (R Z5555 u90 90) u102 102),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2870,(R (R Z6752 u18 18) u82 82),Z2870,Z2870⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3680,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z752 79),(R (R Z4754 u72 72) u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1923,(R Z5589 u102 102),Z1923,Z1923⟩,⟨(R u113 Z2953 113),Z6847,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3873,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1154 u24 24),(R Z4966 u90 90),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 (R Z2290 u106 106) 108),(R Z5749 u96 96),(R u108 (R Z2290 u106 106) 108),(R u108 (R Z2290 u106 106) 108)⟩,⟨(R u63 Z3128 63),(R (R Z7042 u18 18) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z476,(R Z4156 u102 102),Z476,Z476⟩,⟨(R u84 Z1429 84),(R Z5109 u90 90),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u108 (R u104 Z2497 104) 108),(R Z5869 u120 120),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨(R u127 Z3253 127),(R (R Z7237 u18 18) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4537 u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5462 u87 87) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2687,Z6443,Z2687,Z2687⟩,⟨Z3460,Z7688,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3739,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z791 79),(R (R (R (R Z4819 u42 42) u72 72) u90 90) u106 106),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u104 Z2007 104),(R (R (R Z5635 u42 42) u106 106) u120 120),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z3012 u106 106),(R (R Z6906 u18 18) u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z251,Z3943,Z251,Z251⟩,⟨(R Z1285 u90 90),(R Z4988 u120 120),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2340,(R (R Z5772 u42 42) u106 106),Z2340,Z2340⟩,⟨Z3185,Z7125,Z3185,Z3185⟩⟩,⟨⟨(R u15 Z518 15),(R Z4340 u87 87),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1480,Z5136,Z1480,Z1480⟩,⟨(R u113 Z2531 113),Z6059,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3272 63),(R (R Z7261 u18 18) u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z693,(R Z4602 u102 102),Z693,Z693⟩,⟨Z1787,(R Z5511 u90 90),Z1787,Z1787⟩,⟨(R u113 Z2744 113),Z6607,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3536,Z7737,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3771,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z969 u87 87),(R (R Z4857 u72 72) u96 96),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z2105 u42 42),(R (R Z5689 u42 42) u106 106),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3051 127),Z6978,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4018 u72 72),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1349,Z5020,Z1349,Z1349⟩,⟨Z2364,(R Z5803 u102 102),Z2364,Z2364⟩,⟨Z3213,(R (R Z7177 u18 18) u82 82),Z3213,Z3213⟩⟩,⟨⟨Z567,(R Z4402 u90 90),Z567,Z567⟩,⟨Z1512,(R Z5161 u102 102),Z1512,Z1512⟩,⟨(R u113 Z2569 113),(R (R Z6174 u18 18) u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3326,(R (R Z7291 u18 18) u82 82),Z3326,Z3326⟩⟩,⟨⟨Z713,(R (R (R Z4661 u42 42) u106 106) u120 120),Z713,Z713⟩,⟨Z1821,(R (R Z5538 u90 90) u96 96),Z1821,Z1821⟩,⟨(R (R Z2800 u102 102) u120 120),Z6722,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3581,Z7795,Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z154,Z3828,Z154,Z154⟩,⟨(R u86 Z1058 86),(R Z4900 u72 72),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u108 Z2218 108),(R (R Z5723 u96 96) u102 102),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3100 108),Z7008,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4094 u42 42) u106 106),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1390,(R Z5054 u120 120),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5839 u42 42) u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3232 63),(R (R Z7216 u18 18) u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u108 Z606 108),Z4482,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5419 u87 87) u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2624 113),(R (R Z6219 u18 18) u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3394,Z7635,Z3394,Z3394⟩⟩,⟨⟨(R u15 Z732 15),(R Z4712 u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z1863 104),(R Z5562 u90 90),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6756 u18 18) u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3688,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z759 15),(R Z4758 u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1932,(R (R (R Z5601 u42 42) u96 96) u106 106),Z1932,Z1932⟩,⟨Z2961,Z6872,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z221 65),Z3878,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1239,(R (R Z4970 u90 90) u102 102),Z1239,Z1239⟩,⟨Z2295,(R (R (R Z5754 u42 42) u102 102) u106 106),Z2295,Z2295⟩,⟨(R u127 Z3151 127),(R (R Z7047 u18 18) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4163 u42 42) u106 106),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1447,Z5115,Z1447,Z1447⟩,⟨(R u49 Z2511 49),Z5959,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3259 127),(R (R Z7242 u18 18) u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4546 u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1736 u42 42),(R (R Z5479 u87 87) u102 102),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2694 u120 120),Z6495,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3467,Z7695,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3749,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4825 u72 72) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2019,(R Z5650 u120 120),Z2019,Z2019⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z6911 u18 18) u82 82),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z262,(R Z3974 u72 72),Z262,Z262⟩,⟨Z1291,(R (R Z4995 u42 42) u106 106),Z1291,Z1291⟩,⟨Z2344,Z5784,Z2344,Z2344⟩,⟨Z3195,Z7133,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z531 15),(R Z4370 u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1494,(R (R (R Z5141 u42 42) u96 96) u106 106),Z1494,Z1494⟩,⟨(R u113 Z2536 113),(R (R Z6102 u18 18) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3293 127),(R (R Z7266 u18 18) u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z697,(R Z4618 u102 102),Z697,Z697⟩,⟨Z1796,(R (R Z5518 u90 90) u120 120),Z1796,Z1796⟩,⟨Z2755,Z6623,Z2755,Z2755⟩,⟨Z3543,Z7745,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3794,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1004 84),(R (R (R (R Z4869 u42 42) u72 72) u102 102) u106 106),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2125,Z5704,Z2125,Z2125⟩,⟨(R u127 Z3062 127),Z6989,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4028 u72 72),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1361,(R (R Z5026 u102 102) u120 120),Z1361,Z1361⟩,⟨(R Z2371 u42 42),(R Z5812 u102 102),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3217,(R (R Z7185 u18 18) u82 82),Z3217,Z3217⟩⟩,⟨⟨(R Z588 u44 44),Z4422,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1525 u22 22),(R (R Z5173 u42 42) u106 106),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2575 113),(R (R Z6190 u18 18) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3341,Z7423,Z3341,Z3341⟩⟩,⟨⟨Z717,(R (R Z4666 u42 42) u106 106),Z717,Z717⟩,⟨(R u104 Z1845 104),(R (R Z5542 u90 90) u102 102),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u63 Z2814 63),(R (R Z6731 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3593,Z7817,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3832,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4910 u96 96),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2241,(R (R (R Z5732 u42 42) u96 96) u106 106),Z2241,Z2241⟩,⟨Z3108,Z7015,Z3108,Z3108⟩⟩,⟨⟨(R u65 Z440 65),(R Z4110 u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1395,(R Z5089 u87 87),Z1395,Z1395⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z5844 u42 42) u106 106) u120 120),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3237 63),(R (R Z7221 u18 18) u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u108 Z611 108),Z4506,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1628 u24 24),(R (R Z5423 u87 87) u90 90),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2635 113),(R (R Z6225 u18 18) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3412,Z7641,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z738 15),(R Z4724 u120 120),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1886,(R (R (R Z5568 u42 42) u90 90) u106 106),Z1886,Z1886⟩,⟨(R u49 Z2914 49),(R (R Z6763 u18 18) u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3649,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z744 79),(R Z4738 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1897,(R Z5576 u90 90),Z1897,Z1897⟩,⟨(R u49 Z2930 49),Z6829,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z182,Z3854,Z182,Z182⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z4952 u87 87) u90 90),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u108 Z2277 108),(R (R (R Z5737 u42 42) u96 96) u106 106),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u108 Z3114 108),Z7034,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4134 u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1404,(R Z5102 u90 90),Z1404,Z1404⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z5849 u42 42) u106 106),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3244 63),(R (R Z7227 u18 18) u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4520 u96 96) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5441 u87 87),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2655,Z6263,Z2655,Z2655⟩,⟨Z3436,Z7649,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3704,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u15 Z764 15),(R (R Z4800 u72 72) u87 87),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1943,(R (R Z5610 u42 42) u106 106),Z1943,Z1943⟩,⟨Z2980,Z6889,Z2980,Z2980⟩⟩,⟨⟨(R u65 Z233 65),Z3885,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1261,(R Z4977 u90 90),Z1261,Z1261⟩,⟨Z2318,(R Z5760 u102 102),Z2318,Z2318⟩,⟨(R u127 Z3163 127),Z7057,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4174,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1467,(R Z5124 u120 120),Z1467,Z1467⟩,⟨(R u49 Z2524 49),Z5999,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3265 63),(R (R Z7248 u18 18) u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z680,(R Z4578 u120 120),Z680,Z680⟩,⟨(R Z1761 u102 102),(R (R (R Z5492 u42 42) u87 87) u106 106),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2727 113),Z6559,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3506,Z7710,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3761,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z917,(R Z4839 u72 72),Z917,Z917⟩,⟨(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120),(R (R Z5660 u96 96) u120 120),(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120)⟩,⟨(R u63 Z3030 63),Z6934,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z3994 u72 72) u90 90),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1300,(R (R Z5009 u96 96) u120 120),Z1300,Z1300⟩,⟨Z2351,(R (R (R Z5796 u42 42) u102 102) u106 106),Z2351,Z2351⟩,⟨Z3200,Z7148,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z550 79),(R Z4390 u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1500,(R Z5147 u96 96),Z1500,Z1500⟩,⟨(R u49 Z2542 49),Z6139,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3319,(R (R Z7279 u18 18) u82 82),Z3319,Z3319⟩⟩,⟨⟨Z706,Z4646,Z706,Z706⟩,⟨Z1810,(R Z5528 u90 90),Z1810,Z1810⟩,⟨Z2767,Z6694,Z2767,Z2767⟩,⟨Z3561,Z7764,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3813,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R (R (R (R Z4886 u42 42) u72 72) u106 106) u120 120),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R Z2134 u106 106),(R Z5715 u96 96),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3080,Z6997,Z3080,Z3080⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4046 u72 72),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1371,(R (R (R Z5039 u42 42) u106 106) u120 120),Z1371,Z1371⟩,⟨Z2384,(R (R Z5819 u42 42) u106 106),Z2384,Z2384⟩,⟨Z3222,(R (R Z7191 u18 18) u82 82),Z3222,Z3222⟩⟩,⟨⟨Z594,(R (R Z4444 u42 42) u106 106),Z594,Z594⟩,⟨(R (R Z1549 u90 90) u96 96),Z5178,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2598 49),(R (R Z6198 u18 18) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3359,Z7567,Z3359,Z3359⟩⟩,⟨⟨Z722,(R Z4682 u120 120),Z722,Z722⟩,⟨(R u108 Z1852 108),(R (R Z5551 u90 90) u102 102),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u127 Z2849 127),Z6745,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3666,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z749 79),(R (R (R Z4744 u42 42) u72 72) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1919 u102 102),(R (R Z5585 u90 90) u120 120),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2946 113),Z6838,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z194,Z3864,Z194,Z194⟩,⟨Z1142,(R (R (R Z4959 u42 42) u87 87) u106 106),Z1142,Z1142⟩,⟨(R u108 Z2287 108),(R Z5746 u96 96),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3124,(R (R Z7038 u18 18) u82 82),Z3124,Z3124⟩⟩,⟨⟨Z462,(R Z4146 u96 96),Z462,Z462⟩,⟨Z1413,(R (R Z5106 u90 90) u102 102),Z1413,Z1413⟩,⟨(R (R Z2479 u40 40) u44 44),Z5853,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3250 127),(R (R Z7234 u18 18) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4527 u42 42) u96 96) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5455 u87 87) u96 96) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2681,Z6287,Z2681,Z2681⟩,⟨Z3455,Z7665,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u15 Z768 15),(R (R (R Z4815 u72 72) u90 90) u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2002 u40 40),(R Z5619 u102 102),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2990 u42 42),(R (R Z6902 u18 18) u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z244,Z3922,Z244,Z244⟩,⟨Z1280,(R Z4982 u102 102),Z1280,Z1280⟩,⟨Z2330,(R (R Z5769 u42 42) u106 106),Z2330,Z2330⟩,⟨Z3175,Z7114,Z3175,Z3175⟩⟩,⟨⟨Z512,Z4186,Z512,Z512⟩,⟨Z1471,(R (R Z5131 u42 42) u106 106),Z1471,Z1471⟩,⟨(R u113 Z2528 113),Z6023,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3269 63),(R (R Z7255 u18 18) u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z690,(R (R (R Z4594 u42 42) u102 102) u106 106),Z690,Z690⟩,⟨Z1773,(R Z5508 u87 87),Z1773,Z1773⟩,⟨(R u113 Z2738 113),Z6587,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3522,Z7728,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3765,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z941 u20 20),(R (R (R Z4850 u72 72) u96 96) u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2083,(R (R (R Z5673 u42 42) u102 102) u106 106),Z2083,Z2083⟩,⟨(R u127 Z3045 127),Z6971,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4002 u72 72),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1310 u18 18),(R (R Z5014 u42 42) u106 106),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2358,(R (R (R Z5800 u42 42) u102 102) u106 106),Z2358,Z2358⟩,⟨Z3210,(R (R Z7173 u18 18) u82 82),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4396 u42 42) u90 90) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1506,Z5155,Z1506,Z1506⟩,⟨(R u49 Z2547 49),Z6163,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3323,(R (R Z7288 u18 18) u82 82),Z3323,Z3323⟩⟩,⟨⟨Z710,(R (R Z4657 u42 42) u106 106),Z710,Z710⟩,⟨Z1815,(R (R (R Z5533 u90 90) u96 96) u102 102),Z1815,Z1815⟩,⟨(R Z2779 u22 22),(R (R Z6714 u18 18) u82 82),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3575,Z7785,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z146,Z3823,Z146,Z146⟩,⟨(R Z1046 u22 22),(R Z4892 u72 72),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2212 u44 44),(R (R Z5720 u96 96) u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3094 u44 44),Z7001,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4077 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1387,(R Z5051 u120 120),Z1387,Z1387⟩,⟨(R Z2397 u106 106),Z5824,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3227,(R (R Z7199 u18 18) u82 82),Z3227,Z3227⟩⟩,⟨⟨Z602,Z4466,Z602,Z602⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5191 u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2621 113),(R (R Z6210 u18 18) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3378,Z7587,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z728 15),Z4702,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u108 Z1859 108),(R (R (R Z5556 u90 90) u102 102) u120 120),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2880 u40 40),(R (R Z6753 u18 18) u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3682,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z754 79),(R Z4755 u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1929,(R Z5595 u120 120),Z1929,Z1929⟩,⟨(R u113 Z2955 113),Z6852,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3874,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1235,(R Z4967 u90 90),Z1235,Z1235⟩,⟨(R u108 (R Z2291 u106 106) 108),(R (R Z5750 u96 96) u120 120),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R u63 Z3136 63),(R (R Z7043 u18 18) u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z480,Z4158,Z480,Z480⟩,⟨Z1430,(R Z5111 u90 90),Z1430,Z1430⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z5870 u120 120),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨(R u127 Z3254 127),(R (R Z7238 u18 18) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4538 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1712,(R (R Z5464 u87 87) u102 102),Z1712,Z1712⟩,⟨(R u84 Z2688 84),Z6450,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3463,Z7689,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3742,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z810 u72 72) u96 96),(R (R Z4820 u72 72) u90 90),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R u104 Z2009 104),(R (R Z5636 u42 42) u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z3013 u90 90),(R (R Z6907 u18 18) u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z256,(R (R Z3946 u42 42) u106 106),Z256,Z256⟩,⟨(R Z1286 u90 90),Z4989,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2341,(R (R Z5773 u42 42) u106 106),Z2341,Z2341⟩,⟨Z3186,Z7127,Z3186,Z3186⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4342 u42 42) u87 87) u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1490,Z5137,Z1490,Z1490⟩,⟨(R u113 Z2533 113),Z6070,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3273 63),(R (R Z7262 u18 18) u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z694,(R Z4604 u102 102),Z694,Z694⟩,⟨Z1788,(R (R Z5512 u90 90) u102 102),Z1788,Z1788⟩,⟨(R u113 Z2745 113),Z6615,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3539,Z7739,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3773,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z4858 u72 72) u96 96),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z2107 u42 42),(R (R (R Z5690 u42 42) u106 106) u120 120),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3056 127),Z6980,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4022 u42 42) u72 72) u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1350,(R (R (R Z5022 u42 42) u102 102) u106 106),Z1350,Z1350⟩,⟨Z2368,(R Z5807 u102 102),Z2368,Z2368⟩,⟨Z3214,(R (R Z7178 u18 18) u82 82),Z3214,Z3214⟩⟩,⟨⟨Z579,(R Z4408 u90 90),Z579,Z579⟩,⟨Z1513,(R Z5164 u102 102),Z1513,Z1513⟩,⟨(R u113 Z2570 113),(R (R Z6175 u18 18) u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3327,(R (R Z7292 u18 18) u82 82),Z3327,Z3327⟩⟩,⟨⟨Z714,(R (R (R Z4662 u42 42) u106 106) u120 120),Z714,Z714⟩,⟨Z1822,(R (R (R Z5539 u90 90) u96 96) u120 120),Z1822,Z1822⟩,⟨Z2806,Z6727,Z2806,Z2806⟩,⟨Z3586,Z7804,Z3586,Z3586⟩⟩⟩,⟨⟨⟨Z159,Z3829,Z159,Z159⟩,⟨(R Z1075 u87 87),(R (R Z4901 u72 72) u120 120),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u108 Z2219 108),(R (R Z5724 u96 96) u102 102),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3101,Z7012,Z3101,Z3101⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4096 u42 42) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1392,(R Z5055 u120 120),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z5840 u42 42) u106 106) u120 120),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3233 63),(R (R Z7217 u18 18) u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4486 u42 42) u106 106),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1618,(R (R (R Z5420 u87 87) u90 90) u96 96),Z1618,Z1618⟩,⟨(R u113 Z2632 113),(R (R Z6222 u18 18) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3395,Z7637,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z734 15),Z4716,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1871,(R (R Z5563 u90 90) u120 120),Z1871,Z1871⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6760 u18 18) u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3697,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z760 15),(R (R (R Z4761 u42 42) u72 72) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1933,(R Z5602 u96 96),Z1933,Z1933⟩,⟨Z2965,Z6878,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z225 65),Z3879,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1241,(R (R (R Z4972 u42 42) u90 90) u106 106),Z1241,Z1241⟩,⟨Z2300,(R Z5755 u102 102),Z2300,Z2300⟩,⟨(R u127 Z3152 127),(R (R Z7049 u18 18) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z486,(R (R Z4164 u42 42) u106 106),Z486,Z486⟩,⟨Z1452,(R Z5116 u96 96),Z1452,Z1452⟩,⟨(R u49 Z2514 49),(R (R Z5962 u18 18) u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3260 127),(R (R Z7244 u18 18) u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4550 u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1737 u42 42),(R (R (R Z5481 u42 42) u87 87) u106 106),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2700,Z6522,Z2700,Z2700⟩,⟨Z3498,Z7696,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4827 u72 72) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2022,(R Z5653 u96 96),Z2022,Z2022⟩,⟨(R (R Z3017 u90 90) u106 106),(R (R Z6913 u18 18) u82 82),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R Z270 u22 22),(R Z3976 u72 72),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1292,(R (R Z5003 u96 96) u102 102),Z1292,Z1292⟩,⟨Z2345,Z5785,Z2345,Z2345⟩,⟨Z3196,Z7134,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z539 79),(R Z4372 u90 90),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1495,(R Z5142 u96 96),Z1495,Z1495⟩,⟨(R u113 Z2537 113),(R (R Z6103 u18 18) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3296 127),(R (R Z7268 u18 18) u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z702,(R (R Z4624 u42 42) u106 106),Z702,Z702⟩,⟨Z1797,(R Z5519 u90 90),Z1797,Z1797⟩,⟨Z2756,Z6659,Z2756,Z2756⟩,⟨Z3553,Z7746,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3799,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1006 84),(R (R Z4870 u72 72) u102 102),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2128,(R (R Z5708 u96 96) u102 102),Z2128,Z2128⟩,⟨(R u127 Z3063 127),Z6990,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z354,(R Z4030 u72 72),Z354,Z354⟩,⟨Z1364,(R Z5027 u102 102),Z1364,Z1364⟩,⟨Z2372,(R Z5813 u102 102),Z2372,Z2372⟩,⟨Z3218,(R (R Z7186 u18 18) u82 82),Z3218,Z3218⟩⟩,⟨⟨(R Z589 u44 44),Z4424,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u86 Z1534 86),(R (R Z5174 u42 42) u106 106),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R Z2593 u82 82),(R (R Z6191 u18 18) u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3351,Z7424,Z3351,Z3351⟩⟩,⟨⟨Z718,(R (R Z4668 u42 42) u106 106),Z718,Z718⟩,⟨(R u108 Z1846 108),(R (R (R Z5544 u42 42) u90 90) u106 106),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u63 Z2815 63),Z6737,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3595,Z7838,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3842,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u86 Z1111 86),(R (R Z4914 u42 42) u106 106),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u108 Z2273 108),(R (R (R Z5733 u42 42) u96 96) u106 106),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u108 Z3109 108),Z7023,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4112 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1397,(R Z5090 u87 87),Z1397,Z1397⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5845 u42 42) u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3238 63),(R (R Z7223 u18 18) u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z612,Z4510,Z612,Z612⟩,⟨Z1629,(R (R (R (R Z5424 u42 42) u87 87) u90 90) u106 106),Z1629,Z1629⟩,⟨(R u113 Z2636 113),(R (R Z6226 u18 18) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3413,Z7642,Z3413,Z3413⟩⟩,⟨⟨(R u15 Z739 15),(R Z4726 u120 120),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1892,(R (R (R (R Z5569 u42 42) u90 90) u106 106) u120 120),Z1892,Z1892⟩,⟨(R u49 Z2920 49),Z6781,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3642⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29077 ok29077)
