import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s29309 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539279) (lf 8707809066472044118084) (lf 57349)) (node (lf 8633913991695816810658) (lf 10469998620) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1712209) (lf 765702102982148132) (lf 1712209) (lf 1712209)) (node (lf 16040943823) (lf 11006312484) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476787339) (lf 3391869) (lf 11476787339) (lf 11476787339)) (node (lf 64324987412501) (lf 102266124582956) (lf 64324987412501) (lf 64324987412501)) (node (lf 48934106587207) (lf 891817741525762098) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147479) (lf 127554489745446) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237015) (lf 1335348) (lf 1237015) (lf 1237015)) (node (lf 35738221977645) (lf 981897974504865844) (lf 35738221977645) (lf 35738221977645)) (node (lf 17181671632) (lf 1044956066809110620) (lf 17181671632) (lf 17181671632)) (node (lf 909375) (lf 14093533240) (lf 909375) (lf 909375))) (node (node (lf 1564815) (lf 94561490010128) (lf 1564815) (lf 1564815)) (node (lf 98531217821735768159698950) (lf 9150666034429723279432) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642313) (lf 93468420816916) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326245) (lf 9002893911361545863218) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1335435) (lf 3359067) (lf 1044946171204403274) (lf 1335435)) (node (lf 95119232770189) (lf 900812289283096616) (lf 95119232770189) (lf 95119232770189)) (node (lf 102158438002440724053245970) (lf 1044940127917113380) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507192074449) (lf 7674647265562168016932) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 85771370446980) (lf 105564055535632) (lf 85771370446980) (lf 85771370446980)) (node (lf 93696104730989123407855638) (lf 11543740460) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108003719927611542) (lf 936852082962071612) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 66528440295513) (lf 8560235097389424853030) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 6107144219) (lf 1080963977066709046) (lf 6107144219) (lf 6107144219)) (node (lf 105565801365660) (lf 9150485880549023481910) (lf 105565801365660) (lf 105565801365660)) (node (lf 1892515) (lf 8707601870102859120652) (lf 1892515) (lf 1892515)) (node (lf 8658067521) (lf 111063828348996) (lf 8658067521) (lf 8658067521))) (node (node (lf 88255274414891845003001860) (lf 14630469648) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729796874311) (lf 14362312790) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835899561) (lf 801722101290909716) (lf 136904835899561) (lf 136904835899561)) (node (lf 3309875) (lf 990899676335603768) (lf 3309875) (lf 3309875)))) (node (node (node (lf 10000375941) (lf 3228009) (lf 10000375941) (lf 10000375941)) (node (lf 25841409253391) (lf 7600959370658021179432) (lf 25841409253391) (lf 25841409253391)) (node (lf 48933972369429) (lf 945860936517435434) (lf 48933972369429) (lf 48933972369429)) (node (lf 16846332147) (lf 8707709969688055742500) (lf 16846332147) (lf 16846332147))) (node (node (lf 44531361898509) (lf 10469531676) (lf 44531361898509) (lf 44531361898509)) (node (lf 66524279119913) (lf 9150485876150976970798) (lf 66524279119913) (lf 66524279119913)) (node (lf 138003542139091) (lf 909835982755938374) (lf 138003542139091) (lf 138003542139091)) (node (lf 140754200477928) (lf 945849385739550762) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 51129237020685) (lf 954873083104755784) (lf 51129237020685) (lf 51129237020685)) (node (lf 11806492703664705601568) (lf 1116994970491748410) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7852564549) (lf 129751768203276) (lf 7852564549) (lf 7852564549)) (node (lf 3318163) (lf 115462680232016) (lf 3318163) (lf 3318163))) (node (node (lf 100616656707719) (lf 783712100559470620) (lf 100616656707719) (lf 100616656707719)) (node (lf 1044949476249747652) (lf 12818939916) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906726091) (lf 9002857866071852417044) (lf 15906726091) (lf 15906726091)) (node (lf 3350935) (lf 1062964968028782648) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355901063) (lf 3539315) (lf 13355901063) (lf 13355901063)) (node (lf 133603213631667) (lf 95669054717996) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510330785989) (lf 13959422032) (lf 121510330785989) (lf 121510330785989)) (node (lf 112434676557187077582389332) (lf 9002956954059747770404) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14161240211) (lf 837764099630121004) (lf 14161240211) (lf 14161240211)) (node (lf 102816351084699) (lf 12885426228) (lf 102816351084699) (lf 102816351084699)) (node (lf 1567320846287716436) (lf 114355585351760) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 70926889558109) (lf 8707908131370195288106) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 990895282651873420) (lf 1597564) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11953940559313576148996) (lf 1116998269026631744) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7986815079) (lf 1044912086343942156) (lf 7986815079) (lf 7986815079)) (node (lf 3293461) (lf 129757942218856) (lf 3293461) (lf 3293461))) (node (node (lf 15637749927) (lf 7084387479601361141788) (lf 15637749927) (lf 15637749927)) (node (lf 61028197556295) (lf 860277698713649172) (lf 61028197556295) (lf 61028197556295)) (node (lf 131957302051044) (lf 1044916484390453268) (lf 131957302051044) (lf 131957302051044)) (node (lf 3227975) (lf 8560181066288524214332) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 155659) (lf 3195219) (lf 1098986069003272260) (lf 155659)) (node (lf 1417261) (lf 6862963506918730334248) (lf 1417261) (lf 1417261)) (node (lf 62127843385361) (lf 105014366765092) (lf 62127843385361) (lf 62127843385361)) (node (lf 16040714415) (lf 111061680865316) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624500363) (lf 3539325) (lf 13624500363) (lf 13624500363)) (node (lf 31339638464533) (lf 864785694777147436) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426781003847) (lf 1044940128856637490) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130803) (lf 846767993437749286) (lf 16712130803) (lf 16712130803))) (node (node (lf 1499287) (lf 113260637044788) (lf 1499287) (lf 1499287)) (node (lf 68723839311917) (lf 116556554731572) (lf 68723839311917) (lf 68723839311917)) (node (lf 876647) (lf 1099008064269221996) (lf 876647) (lf 876647)) (node (lf 2105583) (lf 15838576696) (lf 2105583) (lf 2105583))) (node (node (lf 4362346513) (lf 109955995041808) (lf 4362346513) (lf 4362346513)) (node (lf 127008023109831) (lf 119860592590926) (lf 127008023109831) (lf 127008023109831)) (node (lf 108807751488355205487820840) (lf 9932570644) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3375401) (lf 1044932977064869938) (lf 3375401) (lf 3375401)))) (node (node (node (lf 7158066364012550996100) (lf 3178845) (lf 9003056057440805912656) (lf 7158066364012550996100)) (node (lf 130303739125901) (lf 92367298658344) (lf 130303739125901) (lf 130303739125901)) (node (lf 133605092925651) (lf 12819152934) (lf 133605092925651) (lf 133605092925651)) (node (lf 1153054011731837160) (lf 9002812838871671652388) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 94568470126724) (lf 116561319460880) (lf 94568470126724) (lf 94568470126724)) (node (lf 855784546461073558) (lf 9150548925446248644652) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 66526426865737) (lf 1098983325056270396) (lf 66526426865737) (lf 66526426865737)) (node (lf 70926621024345) (lf 103365502009386) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10537361555) (lf 13087752250) (lf 10537361555) (lf 10537361555)) (node (lf 532543) (lf 9150548930943806783542) (lf 532543) (lf 532543)) (node (lf 1990851) (lf 765688906225369100) (lf 1990851) (lf 1990851)) (node (lf 17249018097) (lf 127556503011396) (lf 17249018097) (lf 17249018097))) (node (node (lf 1026915284316102818) (lf 1117005965339246608) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 57730333745221) (lf 136355548954736) (lf 57730333745221) (lf 57730333745221)) (node (lf 9150666052579048063176) (lf 7674647256766074994708) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3359031) (lf 1044943972181000248) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221666949) (lf 3195245) (lf 13221666949) (lf 13221666949)) (node (lf 131403384971407) (lf 9150485872852442087464) (lf 131403384971407) (lf 131403384971407)) (node (lf 46734814781461) (lf 12819251250) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880243) (lf 882795692824231972) (lf 16577880243) (lf 16577880243))) (node (node (lf 1225023081257508876) (lf 774711505823563816) (lf 1225023081257508876) (lf 1225023081257508876)) (node (lf 1531963) (lf 864791188308672564) (lf 1531963) (lf 1531963)) (node (lf 138003542139035) (lf 990900776048754758) (lf 138003542139035) (lf 138003542139035)) (node (lf 8389615723) (lf 1062942977796014122) (lf 8389615723) (lf 8389615723))) (node (node (lf 85837127663781805736280076) (lf 13826023502) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1597507) (lf 9150485886046581620800) (lf 1597507) (lf 1597507)) (node (lf 16443580645) (lf 945832893065134092) (lf 16443580645) (lf 16443580645)) (node (lf 3244301) (lf 129756331606096) (lf 3244301) (lf 3244301))) (node (node (lf 8486322024707362447522) (lf 837755296490618908) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12175328513094792527882) (lf 846753702135431180) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846250187) (lf 8560172037099036901396) (lf 16846250187) (lf 16846250187)) (node (lf 3473729) (lf 1062970465587003448) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1384581) (lf 3309941) (lf 1384581) (lf 1384581)) (node (lf 1089971177395601554) (lf 864785690750517292) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 117112149942421) (lf 1564760) (lf 117112149942421) (lf 117112149942421)) (node (lf 112434676543674628493180980) (lf 9003056033251550101540) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 46732801187861) (lf 11544059948) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224227824150620029082) (lf 927851479636181044) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853205) (lf 115461539430482) (lf 14832853205) (lf 14832853205)) (node (lf 114852675792889672658419772) (lf 108863597101106) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 778273) (lf 1117009268907638868) (lf 778273) (lf 778273)) (node (lf 125908377182341) (lf 119860189937736) (lf 125908377182341) (lf 125908377182341)) (node (lf 6912794663) (lf 738671706507608084) (lf 6912794663) (lf 6912794663)) (node (lf 3473693) (lf 891810587452309554) (lf 3473693) (lf 3473693))) (node (node (lf 32438747504683) (lf 7379562406379015110684) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912858300615) (lf 9932890132) (lf 114912858300615) (lf 114912858300615)) (node (lf 130307833233580) (lf 9003074038853966594068) (lf 130307833233580) (lf 130307833233580)) (node (lf 3424585) (lf 945859281747066940) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1204357) (lf 3342675) (lf 9003074065242245660740) (lf 1204357)) (node (lf 33538124898317) (lf 7822194198753371848744) (lf 33538124898317) (lf 33538124898317)) (node (lf 132505178595529) (lf 891817740586237988) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856946257) (lf 120957285662756) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 24740152582155) (lf 3473791) (lf 24740152582155) (lf 24740152582155)) (node (lf 64325524299813) (lf 8855337969871575646252) (lf 64325524299813) (lf 64325524299813)) (node (lf 135804116164807) (lf 107764957872184) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880279) (lf 7305757421183091310630) (lf 16577880279) (lf 16577880279))) (node (node (lf 12282159239) (lf 10939760692) (lf 12282159239) (lf 12282159239)) (node (lf 68723570810909) (lf 105565330604086) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892581) (lf 7748299120674179547148) (lf 1892581) (lf 1892581)) (node (lf 2056383) (lf 114361826410556) (lf 2056383) (lf 2056383))) (node (node (lf 417827) (lf 900825483422728208) (lf 417827) (lf 417827)) (node (lf 8486430125394151096454) (lf 117661971955796) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751488355205353373736) (lf 111060607123476) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3162411) (lf 891816085010481208) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630618117) (lf 3342685) (lf 1098993765584666706) (lf 4630618117)) (node (lf 130304812884109) (lf 7822239234749645635624) (lf 130304812884109) (lf 130304812884109)) (node (lf 8043744303020015894674) (lf 1062940778773078054) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153054011597586640) (lf 936838887815708708) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 5301739535) (lf 756694358065217564) (lf 5301739535) (lf 5301739535)) (node (lf 35737953558581) (lf 11677368366) (lf 35737953558581) (lf 35737953558581)) (node (lf 12691900403601495457864) (lf 945863680263340100) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 113643749955258445950812216) (lf 114360618450986) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12550627475) (lf 900827140743299136) (lf 12550627475) (lf 12550627475)) (node (lf 1581247) (lf 9150449853951027707962) (lf 1581247) (lf 1581247)) (node (lf 1876069) (lf 9395699724) (lf 1876069) (lf 1876069)) (node (lf 17248952513) (lf 13288276038) (lf 17248952513) (lf 17248952513))) (node (node (lf 1368103) (lf 7084306414808068325404) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 1117009264142909524) (lf 13490512069) (lf 13490512069)) (node (lf 9150666052579047833768) (lf 9002812830075578630164) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3522871) (lf 1044946171204288568) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9666409167489918418951) (lf 3285391) (lf 9666409167489918418951) (lf 9666409167489918418951)) (node (lf 1071961176664227982) (lf 119858042454056) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51133264076821) (lf 12617244732) (lf 51133264076821) (lf 51133264076821)) (node (lf 9224480056519836713138) (lf 891802892078989348) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570453523) (lf 11275624488) (lf 5570453523) (lf 5570453523)) (node (lf 94905178124558541550665754) (lf 954863182198259764) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1126020867820241050) (lf 1098987173548294214) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 16846315739) (lf 7674728333653995716650) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506572230797) (lf 14362632278) (lf 121506572230797) (lf 121506572230797)) (node (lf 680003) (lf 117660629778496) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 8560136003903971360780) (lf 15906676933) (lf 15906676933)) (node (lf 3408145) (lf 129756465823826) (lf 3408145) (lf 3408145))) (node (node (lf 1384489) (lf 927827290380206108) (lf 1384489) (lf 1384489)) (node (lf 120410416439435) (lf 909804096918732812) (lf 120410416439435) (lf 120410416439435)) (node (lf 1941613) (lf 891794095985967124) (lf 1941613) (lf 1941613)) (node (lf 3178821) (lf 7305793462074738245692) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1138699) (lf 3408249) (lf 1138699) (lf 1138699)) (node (lf 31339638579237) (lf 954857684640104492) (lf 31339638579237) (lf 31339638579237)) (node (lf 134705007206549) (lf 15570108511) (lf 134705007206549) (lf 134705007206549)) (node (lf 1117027414004498644) (lf 97867675353126) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 83418980840616371454885892) (lf 1116987276527599660) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35738222026805) (lf 14227767348) (lf 35738222026805) (lf 35738222026805)) (node (lf 121510666338460) (lf 1062964968028889170) (lf 121510666338460) (lf 121510666338460)) (node (lf 114852675792886373586534460) (lf 127555295051826) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 188431) (lf 117660831416406) (lf 188431) (lf 188431)) (node (lf 8412670170696942895236) (lf 7822347338732888768584) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257831) (lf 7674584206371291693076) (lf 15638257831) (lf 15638257831)) (node (lf 3408159) (lf 1062947375842525234) (lf 3408159) (lf 3408159))) (node (node (lf 96218878664843) (lf 109961632350236) (lf 96218878664843) (lf 96218878664843)) (node (lf 114912858267791) (lf 909808494965243924) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584211047) (lf 747687704002871332) (lf 7584211047) (lf 7584211047)) (node (lf 3260747) (lf 1062952873400926268) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1204359) (lf 3178841) (lf 1044943972181147718) (lf 1204359)) (node (lf 59927477723173) (lf 95668786282536) (lf 59927477723173) (lf 59927477723173)) (node (lf 1728595) (lf 945846088077295652) (lf 1728595) (lf 1728595)) (node (lf 13577380161132323242064) (lf 801730897383931940) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 9887652997285959254020) (lf 94568939094032) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 93091568025198314593337364) (lf 117659287601196) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135254360342726) (lf 127556167467064) (lf 135254360342726) (lf 135254360342726)) (node (lf 16577650871) (lf 8560172046994641551398) (lf 16577650871) (lf 16577650871))) (node (node (lf 1228948) (lf 900819991971561526) (lf 1228948) (lf 1228948)) (node (lf 103916399599773) (lf 109963377180726) (lf 103916399599773) (lf 103916399599773)) (node (lf 1876131) (lf 738667308461096972) (lf 1876131) (lf 1876131)) (node (lf 1153058960071049406) (lf 127555966140476) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 1466531) (lf 1117002666804314128) (lf 1466531) (lf 1466531)) (node (lf 44535120453701) (lf 14228095060) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835915945) (lf 120956211920916) (lf 136904835915945) (lf 136904835915945)) (node (lf 3440943) (lf 1098981670956531768) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1155205) (lf 3309923) (lf 1062977062656868440) (lf 1155205)) (node (lf 1062952877763674252) (lf 7822284270745919422504) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1744981) (lf 860290894329774122) (lf 1744981) (lf 1744981)) (node (lf 7986896979) (lf 1098968476816965668) (lf 7986896979) (lf 7986896979))) (node (node (lf 11745222791) (lf 864780749122306076) (lf 11745222791) (lf 11745222791)) (node (lf 66524816023607) (lf 7379562416274619760686) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398278219) (lf 1044942872669577284) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058410315284712) (lf 134151828045866) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14698373275) (lf 1116998271643877440) (lf 14698373275) (lf 14698373275)) (node (lf 1581121) (lf 900822188377571386) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 114358605185036) (lf 7047258149) (lf 7047258149)) (node (lf 3195139) (lf 114362765934666) (lf 3195139) (lf 3195139))) (node (node (lf 88859811120682653817520134) (lf 6862963500321660567580) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107132035269) (lf 860277698176778252) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742763) (lf 7231970434992514236436) (lf 7315742763) (lf 7315742763)) (node (lf 3391803) (lf 1062963868517138488) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1630343) (lf 3457393) (lf 1630343) (lf 1630343)) (node (lf 63225610018867) (lf 9150512894450206359592) (lf 63225610018867) (lf 63225610018867)) (node (lf 64327672045637) (lf 13288333382) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727597867093) (lf 8707800041680603316260) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161191059) (lf 981877088682983464) (lf 14161191059) (lf 14161191059)) (node (lf 138001394393267) (lf 12482723892) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725718605909) (lf 990902975072010314) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846119099) (lf 9002902914162754109482) (lf 16846119099) (lf 16846119099))) (node (node (lf 121508719730829) (lf 16107462768) (lf 121508719730829) (lf 121508719730829)) (node (lf 1728707) (lf 12885917760) (lf 1728707) (lf 1728707)) (node (lf 15369543845) (lf 9002902897670079692812) (lf 15369543845) (lf 15369543845)) (node (lf 3522833) (lf 15838576728) (lf 3522833) (lf 3522833))) (node (node (lf 57728185999397) (lf 85770228891676) (lf 57728185999397) (lf 57728185999397)) (node (lf 1053955576127045770) (lf 990868890211549196) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13429734148749317144620) (lf 9002947938064399990804) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3293509) (lf 9002893916859104002108) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9597722763) (lf 3539321) (lf 9597722763) (lf 9597722763)) (node (lf 33538661834773) (lf 6863008545114027376684) (lf 33538661834773) (lf 33538661834773)) (node (lf 1098999269653364884) (lf 16375513183) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 134706416615636) (lf 114360350015526) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10537312389) (lf 102265520603188) (lf 10537312389) (lf 10537312389)) (node (lf 33539064504349) (lf 16643981364) (lf 33539064504349) (lf 33539064504349)) (node (lf 17248788689) (lf 127550328922200) (lf 17248788689) (lf 17248788689)) (node (lf 1007727) (lf 13153894456) (lf 1007727) (lf 1007727))) (node (node (lf 1269911) (lf 756690501989793808) (lf 1269911) (lf 1269911)) (node (lf 98531217821735768226848834) (lf 8043735289215570313288) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16577781927) (lf 9002749779680795328532) (lf 16577781927) (lf 16577781927)) (node (lf 3195173) (lf 7748479285549995622450) (lf 3195173) (lf 3195173))) (node (node (lf 129204227498123) (lf 117658213859356) (lf 129204227498123) (lf 129204227498123)) (node (lf 936862535504150670) (lf 990873288258060308) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16175194347) (lf 6936741473815424745508) (lf 16175194347) (lf 16175194347)) (node (lf 3408207) (lf 891820484265033796) (lf 3408207) (lf 3408207)))))) (node (node (node (node (node (lf 90117) (lf 3211601) (lf 9002956971651933814852) (lf 90117)) (node (lf 8633859947400709554314) (lf 1116978477817331740) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62127843434569) (lf 12819136548) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040943791) (lf 103365099356196) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624270987) (lf 3416479) (lf 13624270987) (lf 13624270987)) (node (lf 33538930286629) (lf 105564659515436) (lf 33538930286629) (lf 33538930286629)) (node (lf 65426915254355) (lf 909832140035276850) (lf 65426915254355) (lf 65426915254355)) (node (lf 8121147447) (lf 129753513033766) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838921751) (lf 548916) (lf 5838921751) (lf 5838921751)) (node (lf 35738221977629) (lf 113258019799092) (lf 35738221977629) (lf 35738221977629)) (node (lf 2097360) (lf 1062970465587028060) (lf 2097360) (lf 2097360)) (node (lf 115457138689183988937637950) (lf 720952) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 104463940632718) (lf 11543085072) (lf 104463940632718) (lf 104463940632718)) (node (lf 118211393167559) (lf 1117002667073142856) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642281) (lf 7305676346494193844244) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162407) (lf 9002902918560800620594) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597579) (lf 3391835) (lf 1098989367538155594) (lf 1597579)) (node (lf 130303739125925) (lf 11274715176) (lf 130303739125925) (lf 130303739125925)) (node (lf 102158438020455122562727954) (lf 1044925280483532836) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 132507057856721) (lf 7748434241857140441124) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 94567463469188) (lf 1335312) (lf 94567463469188) (lf 94567463469188)) (node (lf 93696104730989123407757334) (lf 7896161321232462676012) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106603593) (lf 103360469073980) (lf 48934106603593) (lf 48934106603593)) (node (lf 66528306077785) (lf 1044926379995103270) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3959644179) (lf 100066497888310) (lf 3959644179) (lf 3959644179)) (node (lf 864795044787617948) (lf 116560447045686) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1990891) (lf 6272640659568023879692) (lf 1990891) (lf 1990891)) (node (lf 8658034801) (lf 114362363281476) (lf 8658034801) (lf 8658034801))) (node (node (lf 88255274414894044026257412) (lf 16107044880) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57730333745223) (lf 131956025983066) (lf 57730333745223) (lf 57730333745223)) (node (lf 136905372803273) (lf 6936777493816350752788) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326259) (lf 1044942872669356088) (lf 3326259) (lf 3326259)))) (node (node (node (lf 11074117765) (lf 3260777) (lf 11074117765) (lf 11074117765)) (node (lf 61026049810471) (lf 7822320299542938452008) (lf 61026049810471) (lf 61026049810471)) (node (lf 51132995625029) (lf 93464864423978) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443662547) (lf 9002857874867945439268) (lf 16443662547) (lf 16443662547))) (node (node (lf 1224996691971784716) (lf 13087506460) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 66524816023593) (lf 116559910174766) (lf 66524816023593) (lf 66524816023593)) (node (lf 121510733439131) (lf 936857580520210502) (lf 121510733439131) (lf 121510733439131)) (node (lf 140754200461544) (lf 93464394399786) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 51131384569877) (lf 954873085252239432) (lf 51131384569877) (lf 51131384569877)) (node (lf 11806492703664705568800) (lf 109964048269376) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852564517) (lf 134149814779916) (lf 7852564517) (lf 7852564517)) (node (lf 3350935) (lf 13959364688) (lf 3350935) (lf 3350935))) (node (node (lf 127005875314855) (lf 95667980976156) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663051) (lf 9396019212) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 7305793440084505690132) (lf 15906726059) (lf 15906726059)) (node (lf 3375425) (lf 1098993765584617528) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13356032135) (lf 3178869) (lf 13356032135) (lf 13356032135)) (node (lf 133603213598867) (lf 7822203208151649861676) (lf 133603213598867) (lf 133603213598867)) (node (lf 134705007206611) (lf 14094426194) (lf 134705007206611) (lf 134705007206611)) (node (lf 112434676557187077582389300) (lf 1044925280483475492) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14161436819) (lf 864785697394393132) (lf 14161436819) (lf 14161436819)) (node (lf 138001260109979) (lf 954868679756480564) (lf 138001260109979) (lf 138001260109979)) (node (lf 1567303803656110108) (lf 990906273606893648) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 68727329366109) (lf 11945836594) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 990895282651824268) (lf 954876383787122766) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 97926681115941660810297348) (lf 113263120072776) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274567) (lf 1098955282677694476) (lf 7047274567) (lf 7047274567)) (node (lf 3326229) (lf 134155988795496) (lf 3326229) (lf 3326229))) (node (node (lf 15637749925) (lf 102265050841116) (lf 15637749925) (lf 15637749925)) (node (lf 43435743043599) (lf 738671709124853780) (lf 43435743043599) (lf 43435743043599)) (node (lf 1080994218402152620) (lf 1062930883168370708) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3260743) (lf 8707755018878469062716) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227987) (lf 9003002007648207601732) (lf 77978150488493595035746308)) (node (lf 33538124898341) (lf 7084324435803647606824) (lf 33538124898341) (lf 33538124898341)) (node (lf 1513271052884099144) (lf 860290893927120932) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 8855513644349823500462) (lf 114360215797796) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7453250302387237781643) (lf 3359103) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325255864357) (lf 109962706092076) (lf 64325255864357) (lf 64325255864357)) (node (lf 47834326425623) (lf 1062947375842844722) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130791) (lf 882796790993584166) (lf 16712130791) (lf 16712130791))) (node (node (lf 1761431) (lf 113254932701236) (lf 1761431) (lf 1761431)) (node (lf 68723839311901) (lf 117656066375732) (lf 68723839311901) (lf 68723839311901)) (node (lf 942183) (lf 81373255860236) (lf 942183) (lf 942183)) (node (lf 2105535) (lf 16375513144) (lf 2105535) (lf 2105535))) (node (node (lf 303139) (lf 426000) (lf 303139) (lf 303139)) (node (lf 127007486173319) (lf 131955220676686) (lf 127007486173319) (lf 127007486173319)) (node (lf 108807456308923179341512744) (lf 103364025614356) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3424553) (lf 1098976173398622258) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1089541) (lf 3244381) (lf 990907372917162066) (lf 1089541)) (node (lf 103915460010125) (lf 7084369471799921393704) (lf 103915460010125) (lf 103915460010125)) (node (lf 118211795902611) (lf 882796792805621798) (lf 118211795902611) (lf 118211795902611)) (node (lf 1085498367919587536) (lf 846766893926121508) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1171471) (lf 119857706909712) (lf 1171471) (lf 1171471)) (node (lf 1107989974220161174) (lf 9150666019036560490540) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12691900403601495457864) (lf 891820484734795844) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 66527500640313) (lf 107763548586026) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10537361547) (lf 102265521143866) (lf 10537361547) (lf 10537361547)) (node (lf 516155) (lf 1116992771468492854) (lf 516155) (lf 516155)) (node (lf 1990819) (lf 6936741460621285212172) (lf 1990819) (lf 1990819)) (node (lf 2105593) (lf 129755526299716) (lf 2105593) (lf 2105593))) (node (node (lf 8412490009117514285188) (lf 1117009263874179088) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57730333810761) (lf 16107143280) (lf 57730333810761) (lf 57730333810761)) (node (lf 9150666052579048063144) (lf 7748434233061047418900) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3408183) (lf 1062958370958917688) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221798021) (lf 3244397) (lf 13221798021) (lf 13221798021)) (node (lf 855780147877691534) (lf 113260972589096) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135158293) (lf 1564728) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315731) (lf 8560172045895129923620) (lf 16846315731) (lf 16846315731))) (node (node (lf 1204243) (lf 819747502097350696) (lf 1204243) (lf 1204243)) (node (lf 33539064487979) (lf 900819985864507444) (lf 33539064487979) (lf 33539064487979)) (node (lf 120410684874907) (lf 1044943972181205062) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615707) (lf 8707709972986590625834) (lf 8389615707) (lf 8389615707))) (node (node (lf 86322065875085) (lf 14227767331) (lf 86322065875085) (lf 86322065875085)) (node (lf 565315) (lf 900825486912454720) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 1062926485121597452) (lf 15638241477) (lf 15638241477)) (node (lf 3293453) (lf 134154378182736) (lf 3293453) (lf 3293453))) (node (node (lf 8486285992611741450374) (lf 864776894657495068) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12175328519691862294538) (lf 882810539720867852) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846250155) (lf 8707745989688981749780) (lf 16846250155) (lf 16846250155)) (node (lf 3506497) (lf 1062977062656868408) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1646725) (lf 3342709) (lf 1646725) (lf 1646725)) (node (lf 1089973376418857106) (lf 900814488306352172) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 134704470319253) (lf 778328) (lf 134704470319253) (lf 134704470319253)) (node (lf 112434676557187076642734132) (lf 9003074047650059616292) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10182981046450943836164) (lf 963864889196724268) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9224227824150619963546) (lf 954873077803057204) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832853149) (lf 115455096979538) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792889672658288700) (lf 114361155321906) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 221207) (lf 116561319788628) (lf 221207) (lf 221207)) (node (lf 1026937276696404162) (lf 131954818023496) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16040927463) (lf 6936714443421567451156) (lf 16040927463) (lf 16040927463)) (node (lf 3490077) (lf 936846584397103154) (lf 3490077) (lf 3490077))) (node (node (lf 90068884478223274941366282) (lf 105563585773596) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131405666967755) (lf 801722103908155412) (lf 131405666967755) (lf 131405666967755)) (node (lf 131957302001836) (lf 6272640672762163413028) (lf 131957302001836) (lf 131957302001836)) (node (lf 3162443) (lf 8560235109484052758588) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 7674755370644922777670) (lf 1335429)) (node (lf 59927477723179) (lf 8855211866882985787432) (lf 59927477723179) (lf 59927477723179)) (node (lf 16174948559) (lf 891802892548751396) (lf 16174948559) (lf 16174948559)) (node (lf 62129722695761) (lf 127554355527716) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 15944059559941) (lf 3506559) (lf 15944059559941) (lf 15944059559941)) (node (lf 64325524299797) (lf 9150485875051465343020) (lf 64325524299797) (lf 64325524299797)) (node (lf 118211661586583) (lf 108864469516344) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880247) (lf 7748479278952925855782) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429642887) (lf 8322048052) (lf 14429642887) (lf 14429642887)) (node (lf 68723570745373) (lf 7822284278442500816950) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925349) (lf 6125057699778824273932) (lf 1925349) (lf 1925349)) (node (lf 2023663) (lf 115461338054716) (lf 2023663) (lf 2023663))) (node (node (lf 1351843) (lf 12885426192) (lf 1351843) (lf 1351843)) (node (lf 8486466154191170060422) (lf 119860995244116) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803303) (lf 114359142055956) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309867) (lf 103359999082552) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 9003002015344788996178) (lf 2483200005)) (node (lf 846771849111306380) (lf 9150404808059149271080) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8929188018558074372242) (lf 12819185706) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1990771) (lf 945846087204667428) (lf 1990771) (lf 1990771))) (node (node (lf 5301985295) (lf 774708756574732316) (lf 5301985295) (lf 5301985295)) (node (lf 31339772813353) (lf 927837185984856110) (lf 31339772813353) (lf 31339772813353)) (node (lf 1549304248486510664) (lf 107758515585092) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 113643749955258445145505848) (lf 11409227818) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14698111123) (lf 12886237248) (lf 14698111123) (lf 14698111123)) (node (lf 1564859) (lf 864793391358541882) (lf 1564859) (lf 1564859)) (node (lf 7315726437) (lf 103363488743436) (lf 7315726437) (lf 7315726437)) (node (lf 2105537) (lf 120959567364166) (lf 2105537) (lf 2105537))) (node (node (lf 30239724216359) (lf 92369446043676) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107132035271) (lf 12818571352) (lf 128107132035271) (lf 128107132035271)) (node (lf 9150666052578913616040) (lf 846758097833099284) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3277113) (lf 1062960569982206008) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1171591) (lf 3375473) (lf 1171591) (lf 1171591)) (node (lf 8781505959233624260750) (lf 131952670539816) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327403610181) (lf 13154902084) (lf 64327403610181) (lf 64327403610181)) (node (lf 2007157) (lf 8560181053094384680996) (lf 2007157) (lf 2007157))) (node (node (lf 10134659219) (lf 11274838056) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550600218) (lf 100063880069172) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1126020867820175514) (lf 936859779543466058) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 16846315707) (lf 7674737340853250474026) (lf 16846315707) (lf 16846315707))) (node (node (lf 103914386137229) (lf 14362894422) (lf 103914386137229) (lf 103914386137229)) (node (lf 1614019) (lf 119859653066816) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 8707709956493916209164) (lf 15906676901) (lf 15906676901)) (node (lf 3440913) (lf 134154512400466) (lf 3440913) (lf 3440913))) (node (node (lf 31338833174565) (lf 954848888547082268) (lf 31338833174565) (lf 31338833174565)) (node (lf 129206509461643) (lf 936825694683004940) (lf 129206509461643) (lf 129206509461643)) (node (lf 68727060930667) (lf 8560181044298291658772) (lf 68727060930667) (lf 68727060930667)) (node (lf 3195205) (lf 7748515319844572790844) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2885787659) (lf 3424633) (lf 2885787659) (lf 2885787659)) (node (lf 31339638579221) (lf 963864884029063212) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704470204565) (lf 15839256684) (lf 134704470204565) (lf 134704470204565)) (node (lf 136355885498596) (lf 11140530214) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 10182981059645553156100) (lf 94568939749420) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 35738222026797) (lf 14362001460) (lf 35738222026797) (lf 35738222026797)) (node (lf 778331) (lf 1098993770618060882) (lf 778331) (lf 778331)) (node (lf 1056891) (lf 129754318340146) (lf 1056891) (lf 1056891))) (node (node (lf 778263) (lf 1117012567442522202) (lf 778263) (lf 778263)) (node (lf 1026937276495052932) (lf 7896134315027861192776) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911047) (lf 7748371182666264117268) (lf 16040911047) (lf 16040911047)) (node (lf 3490079) (lf 1098976173398360114) (lf 3490079) (lf 3490079))) (node (node (lf 129204361732267) (lf 900805695703154716) (lf 129204361732267) (lf 129204361732267)) (node (lf 131405666967695) (lf 936830092729516052) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584211023) (lf 8707610890496253411364) (lf 7584211023) (lf 7584211023)) (node (lf 3293515) (lf 1098981670956761148) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1335431) (lf 3211609) (lf 1098987168514900038) (lf 1335431)) (node (lf 59926403915789) (lf 819747494782468136) (lf 59926403915789) (lf 59926403915789)) (node (lf 50033618231379) (lf 105014367027236) (lf 50033618231379) (lf 50033618231379)) (node (lf 13577380161132323209296) (lf 6936777502612443775012) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 95118293049483) (lf 10939170832) (lf 95118293049483) (lf 95118293049483)) (node (lf 1499191) (lf 119858310889516) (lf 1499191) (lf 1499191)) (node (lf 118211594469526) (lf 129755190755384) (lf 118211594469526) (lf 118211594469526)) (node (lf 9150697582724241866934) (lf 7674737338654227218470) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1269787) (lf 900827140072210486) (lf 1269787) (lf 1269787)) (node (lf 106115557073053) (lf 7822320307239519846454) (lf 106115557073053) (lf 106115557073053)) (node (lf 1925351) (lf 6936714439023520940044) (lf 1925351) (lf 1925351)) (node (lf 2105473) (lf 129754989428796) (lf 2105473) (lf 2105473))) (node (node (lf 1351717) (lf 13825064976) (lf 1351717) (lf 1351717)) (node (lf 48933166964805) (lf 119861129461846) (lf 48933166964805) (lf 48933166964805)) (node (lf 136905372803301) (lf 127553281785876) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522863) (lf 891820483057057848) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1220741) (lf 3342691) (lf 1099005860212703320) (lf 1220741)) (node (lf 8707709974640019669132) (lf 9150449844055423057960) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 51133264076883) (lf 882810541734133802) (lf 51133264076883) (lf 51133264076883)) (node (lf 7718199347) (lf 7674692301558441803812) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892706439) (lf 900827138327379996) (lf 13892706439) (lf 13892706439)) (node (lf 66524279136297) (lf 105564793733166) (lf 66524279136297) (lf 66524279136297)) (node (lf 104576584825608357357961242) (lf 1062957277017636932) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153058410315284712) (lf 801734195918815274) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 8043618171440365453450) (lf 105564056027200) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11806208975238779568160) (lf 113262180548666) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852630117) (lf 9395961868) (lf 7852630117) (lf 7852630117)) (node (lf 3219847) (lf 13556711498) (lf 3219847) (lf 3219847))) (node (node (lf 100617059377319) (lf 7084324429206577840156) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027399365) (lf 738667311078342668) (lf 14027399365) (lf 14027399365)) (node (lf 7181262891) (lf 7305757411287486660628) (lf 7181262891) (lf 7181262891)) (node (lf 3440955) (lf 1098992666072973368) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11208351879) (lf 3482023) (lf 11208351879) (lf 11208351879)) (node (lf 92487031301390908245950482) (lf 9150539916047970631720) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51132995510293) (lf 13557555274) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727597867061) (lf 9002947946860493013028) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12013723795) (lf 1080956280485314600) (lf 12013723795) (lf 12013723795)) (node (lf 103916399583387) (lf 954865381221548084) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398294557) (lf 1044946171204460618) (lf 51133398294557) (lf 51133398294557)) (node (lf 1130536563082215610) (lf 9002956957358282653738) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 846763051944411276) (lf 16107724912) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1613893) (lf 7896161332227578953792) (lf 1613893) (lf 1613893)) (node (lf 9003074085041038983332) (lf 8707800028486463782924) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178773) (lf 16375513176) (lf 3178773) (lf 3178773))) (node (node (lf 1333122668064743462) (lf 7084369465202851627036) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 1053962173196812426) (lf 1044912086343999500) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13429788191944845590572) (lf 945837291514511380) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3342661) (lf 7748524327043827548220) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10403029131) (lf 3187075) (lf 10403029131) (lf 10403029131)) (node (lf 64325524299827) (lf 7084369473998944649260) (lf 64325524299827) (lf 64325524299827)) (node (lf 1098995421161226388) (lf 860290894866645042) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136355885383892) (lf 115459861659686) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 14295474325) (lf 105564055535668) (lf 14295474325) (lf 14295474325)) (node (lf 68723570860085) (lf 1015860) (lf 68723570860085) (lf 68723570860085)) (node (lf 17181671632) (lf 129755190755416) (lf 17181671632) (lf 17181671632)) (node (lf 1007711) (lf 13288128568) (lf 1007711) (lf 1007711))) (node (node (lf 1269903) (lf 10469212176) (lf 1269903) (lf 1269903)) (node (lf 98530627489893313900199942) (lf 8855392028460266979400) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15503777959) (lf 91269397528596) (lf 15503777959) (lf 15503777959)) (node (lf 3227941) (lf 846774592386596914) (lf 3227941) (lf 3227941))) (node (node (lf 102816082649227) (lf 119857237147676) (lf 102816082649227) (lf 102816082649227)) (node (lf 1071971074416656526) (lf 1044916484390510612) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16175194343) (lf 7748398213060121411620) (lf 16175194343) (lf 16175194343)) (node (lf 3440975) (lf 9002902928456405270596) (lf 3440975) (lf 3440975)))))) (node (node (node (node (node (lf 155653) (lf 3244369) (lf 990899676335767620) (lf 155653)) (node (lf 8633913990596238000266) (lf 774711498374479912) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535523123217) (lf 11006631972) (lf 44535523123217) (lf 44535523123217)) (node (lf 16040911055) (lf 107763145932836) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476885643) (lf 3441021) (lf 11476885643) (lf 11476885643)) (node (lf 33538930286613) (lf 7822284272944942678060) (lf 33538930286613) (lf 33538930286613)) (node (lf 48934106587159) (lf 936846585403932722) (lf 48934106587159) (lf 48934106587159)) (node (lf 7986896951) (lf 134151559610406) (lf 7986896951) (lf 7986896951))) (node (node (lf 1237139) (lf 1597492) (lf 1237139) (lf 1237139)) (node (lf 68723839311925) (lf 963886874261880884) (lf 68723839311925) (lf 68723839311925)) (node (lf 843877) (lf 1062977062656868447) (lf 843877) (lf 843877)) (node (lf 2105595) (lf 14764703800) (lf 2105595) (lf 2105595))) (node (node (lf 2214830097) (lf 1116987273641295888) (lf 2214830097) (lf 2214830097)) (node (lf 127007486189767) (lf 116562057658446) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129453998121) (lf 7748398204264028389396) (lf 62129453998121) (lf 62129453998121)) (node (lf 3211559) (lf 9002947954557074407474) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335443) (lf 3490139) (lf 1044949469739286608) (lf 1335443)) (node (lf 103915460059277) (lf 927833887449972776) (lf 103915460059277) (lf 103915460059277)) (node (lf 102158438020456222074355730) (lf 1062939679261450276) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 141303419347153) (lf 801730899531415588) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 94568470126730) (lf 1597456) (lf 94568470126730) (lf 94568470126730)) (node (lf 100617327796375) (lf 9150539918246993887276) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426882133) (lf 990895278490615868) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528306077753) (lf 8707908129171172032550) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3959644171) (lf 864793393975787578) (lf 3959644171) (lf 3959644171)) (node (lf 103916332482716) (lf 136351656640566) (lf 103916332482716) (lf 103916332482716)) (node (lf 1925315) (lf 6936723446222775697420) (lf 1925315) (lf 1925315)) (node (lf 8658034753) (lf 13154058308) (lf 8658034753) (lf 8658034753))) (node (node (lf 125905692598437) (lf 16643981328) (lf 125905692598437) (lf 125905692598437)) (node (lf 48933703852101) (lf 136354072559706) (lf 48933703852101) (lf 48933703852101)) (node (lf 136905372803241) (lf 7231925398996240449556) (lf 136905372803241) (lf 136905372803241)) (node (lf 3375413) (lf 1098986069003108408) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221601413) (lf 3309929) (lf 13221601413) (lf 13221601413)) (node (lf 11142328850567594852366) (lf 8043681228427855724584) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327672045651) (lf 990885382885965866) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443662515) (lf 7305793448880598712356) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035389081661512728588) (lf 963877533110681628) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 11511308769138242404404) (lf 9150539919346505515054) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 138003542139083) (lf 945864779774967878) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056315) (lf 990885382684344362) (lf 2056315) (lf 2056315))) (node (node (lf 51131384569869) (lf 1117002671837872200) (lf 51131384569869) (lf 51131384569869)) (node (lf 140750441922748) (lf 7822320312737077985344) (lf 140750441922748) (lf 140750441922748)) (node (lf 6778560549) (lf 846753699786588172) (lf 6778560549) (lf 6778560549)) (node (lf 3457287) (lf 120960238452816) (lf 3457287) (lf 3457287))) (node (node (lf 127005875364007) (lf 783712105391308828) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175328519692063694914) (lf 105012756152332) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943819) (lf 7748515297854340235284) (lf 16040943819) (lf 16040943819)) (node (lf 3408193) (lf 120952453791800) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1384583) (lf 3195253) (lf 1384583) (lf 1384583)) (node (lf 837769598262853778) (lf 819749693805723692) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510330785941) (lf 14093639762) (lf 121510330785941) (lf 121510330785941)) (node (lf 112434676557187077582258228) (lf 1098968476817227812) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1220629) (lf 900814494413422636) (lf 1220629) (lf 1220629)) (node (lf 7010609527555859234970) (lf 105561438289972) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12839492372788973043740) (lf 1044949469739343952) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 68727329366077) (lf 103366038880306) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 270363) (lf 963886881576763476) (lf 270363) (lf 270363)) (node (lf 11953940565910645915652) (lf 116561655005256) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274535) (lf 90169885884436) (lf 7047274535) (lf 7047274535)) (node (lf 3375389) (lf 134156257230956) (lf 3375389) (lf 3375389))) (node (node (lf 127554691580068) (lf 9150422815860589019164) (lf 127554691580068) (lf 127554691580068)) (node (lf 100949364644900102929465358) (lf 765693306889125908) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1080994218402152620) (lf 1098959680724205588) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3293511) (lf 9002902924058358759484) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1106053) (lf 3277139) (lf 8707908145663846449220) (lf 1106053)) (node (lf 24741897609229) (lf 7379472340983537303592) (lf 24741897609229) (lf 24741897609229)) (node (lf 1513254010252492816) (lf 882810541331480612) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1974385) (lf 115459727441956) (lf 1974385) (lf 1974385))) (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 64325255864341) (lf 7822320301741961707564) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038939215052822) (lf 1098983324385181746) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130775) (lf 909818389160460326) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282159251) (lf 116561319460916) (lf 12282159251) (lf 12282159251)) (node (lf 33538661785629) (lf 131949717749812) (lf 33538661785629) (lf 33538661785629)) (node (lf 942187) (lf 7231790286609372577804) (lf 942187) (lf 942187)) (node (lf 2056439) (lf 107764756545596) (lf 2056439) (lf 2056439))) (node (node (lf 319523) (lf 116553870114832) (lf 319523) (lf 319523)) (node (lf 8486466157489772093634) (lf 136353267253326) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 108807751456828358694338600) (lf 107762072190996) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3457321) (lf 9003056040948131495986) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1409392645) (lf 3277149) (lf 1044950569250914386) (lf 1409392645)) (node (lf 130304812884133) (lf 7379517376979811090472) (lf 130304812884133) (lf 130304812884133)) (node (lf 133605361344659) (lf 91265841168422) (lf 133605361344659) (lf 133605361344659)) (node (lf 1153054011731837136) (lf 882795691481956388) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1140973575) (lf 136350381572112) (lf 1140973575) (lf 1140973575)) (node (lf 1107989974220062870) (lf 864786790262145070) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1549287205854937160) (lf 909834883244310596) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 113643749955258445950943320) (lf 108863060230186) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12550643867) (lf 107214866972730) (lf 12550643867) (lf 12550643867)) (node (lf 516151) (lf 7379562422871689527354) (lf 516151) (lf 516151)) (node (lf 1597603) (lf 8707628891700623392780) (lf 1597603) (lf 1597603)) (node (lf 17249018049) (lf 134153572876356) (lf 17249018049) (lf 17249018049))) (node (node (lf 1026913085091496068) (lf 1117024657037197328) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12101532535098593321030) (lf 16644014200) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 8855486620552901755048) (lf 801722103438393364) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3424567) (lf 945866977925742648) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1105927) (lf 3260781) (lf 1105927) (lf 1105927)) (node (lf 1071961176664260774) (lf 116559507521576) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51133264076869) (lf 778296) (lf 51133264076869) (lf 51133264076869)) (node (lf 16846315699) (lf 8707745998485074772004) (lf 16846315699) (lf 16846315699))) (node (node (lf 3422724115) (lf 864783498371137576) (lf 3422724115) (lf 3422724115)) (node (lf 32439015923739) (lf 12214255668) (lf 32439015923739) (lf 32439015923739)) (node (lf 1126020867820241098) (lf 1062958376529264710) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 8389615675) (lf 7305793452179133595690) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506572230805) (lf 14227767363) (lf 121506572230805) (lf 121506572230805)) (node (lf 581699) (lf 113262583201856) (lf 581699) (lf 581699)) (node (lf 15638241445) (lf 7674692288364302270476) (lf 15638241445) (lf 15638241445)) (node (lf 3326221) (lf 14093582418) (lf 3326221) (lf 3326221))) (node (node (lf 8486322021408760414342) (lf 900805692213329948) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99740291233317385788735498) (lf 882782499154460684) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15772246187) (lf 9002893894868871446548) (lf 15772246187) (lf 15772246187)) (node (lf 3522881) (lf 1099005860212703288) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1646761) (lf 3252619) (lf 1646761) (lf 1646761)) (node (lf 8929061901273685835922) (lf 11543150636) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134705007206597) (lf 14764728412) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905641320661) (lf 93469628776486) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10182981059645553156114) (lf 981879287706239020) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 9224227823600260169882) (lf 109959484866612) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510733455517) (lf 990907373118521426) (lf 121510733455517) (lf 121510733455517)) (node (lf 114852675792889672121417788) (lf 115460666966066) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 221199) (lf 981902379597906006) (lf 221199) (lf 221199)) (node (lf 954873085387358340) (lf 136352864600136) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16577798375) (lf 7231862348601457147924) (lf 16577798375) (lf 16577798375)) (node (lf 3522845) (lf 945853783786061874) (lf 3522845) (lf 3522845))) (node (node (lf 90068884532266470469812234) (lf 9150449837458353291292) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 114912858300559) (lf 882786897200971796) (lf 114912858300559) (lf 114912858300559)) (node (lf 1957999) (lf 91270471270436) (lf 1957999) (lf 1957999)) (node (lf 3195211) (lf 9002956967253887303740) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 9002920943954426413126) (lf 1597573)) (node (lf 59926403964941) (lf 9150359772062875484200) (lf 59926403964941) (lf 59926403964941)) (node (lf 16174948553) (lf 909817291058266148) (lf 16174948553) (lf 16174948553)) (node (lf 13577380161132323242088) (lf 129753378816036) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 24740957921293) (lf 3539327) (lf 24740957921293) (lf 24740957921293)) (node (lf 64324987297813) (lf 113261241024556) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116164759) (lf 111063492804664) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577781975) (lf 846767995316830246) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429905047) (lf 13087244340) (lf 14429905047) (lf 14429905047)) (node (lf 106115557187757) (lf 9150449851752004452406) (lf 106115557187757) (lf 106115557187757)) (node (lf 1990885) (lf 6272631652368769122316) (lf 1990885) (lf 1990885)) (node (lf 2023615) (lf 12617187388) (lf 2023615) (lf 2023615))) (node (node (lf 1368227) (lf 1080969471201902608) (lf 1368227) (lf 1368227)) (node (lf 8486466157489704943750) (lf 131955623329876) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789404841) (lf 115458653700116) (lf 132506789404841) (lf 132506789404841)) (node (lf 3326251) (lf 1044938474622779448) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 8707908153360427843666) (lf 4630683653)) (node (lf 1062952877763674276) (lf 7379562412976084877352) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8929206032956583854226) (lf 11409285162) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7852679251) (lf 990882084149461028) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745222795) (lf 89620667072540) (lf 11745222795) (lf 11745222795)) (node (lf 66524279136309) (lf 954858784151732270) (lf 66524279136309) (lf 66524279136309)) (node (lf 1549304248486494280) (lf 990899676537126980) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 136905775554793) (lf 127554758180906) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12550627467) (lf 13087801408) (lf 12550627467) (lf 12550627467)) (node (lf 1564855) (lf 109963645616186) (lf 1564855) (lf 1564855)) (node (lf 7852597349) (lf 107761535320076) (lf 7852597349) (lf 7852597349)) (node (lf 3162371) (lf 127556637229126) (lf 3162371) (lf 3162371))) (node (node (lf 56628540153895) (lf 756690507627036700) (lf 56628540153895) (lf 56628540153895)) (node (lf 14027399367) (lf 129755190755423) (lf 14027399367) (lf 14027399367)) (node (lf 1925227) (lf 81369766494228) (lf 1925227) (lf 1925227)) (node (lf 3326265) (lf 114355115524152) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1237127) (lf 3408241) (lf 1237127) (lf 1237127)) (node (lf 1466419) (lf 136350717116456) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 13154115652) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727597867123) (lf 9002902910864219226148) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10403094675) (lf 13087604776) (lf 10403094675) (lf 10403094675)) (node (lf 103916399648939) (lf 864793387331960884) (lf 103916399648939) (lf 103916399648939)) (node (lf 1126020317460381850) (lf 945866978798223434) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 16846250203) (lf 891806190613872682) (lf 16846250203) (lf 16846250203))) (node (node (lf 121506572181645) (lf 14631067738) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630403) (lf 131954281152576) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 882782498684698636) (lf 16443547845) (lf 16443547845)) (node (lf 3457297) (lf 14764703832) (lf 3457297) (lf 3457297))) (node (node (lf 57727112241189) (lf 963856087936040988) (lf 57727112241189) (lf 57727112241189)) (node (lf 1053962173398212802) (lf 945832893937762316) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 68727060930661) (lf 9002902902068126203924) (lf 68727060930661) (lf 68727060930661)) (node (lf 3227973) (lf 882808886963765308) (lf 3227973) (lf 3227973)))) (node (node (node (lf 5033271307) (lf 3449251) (lf 5033271307) (lf 5033271307)) (node (lf 64325255864371) (lf 1080958476085526572) (lf 64325255864371) (lf 64325255864371)) (node (lf 1098999269653364932) (lf 15838576735) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136355885498580) (lf 103365233573926) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 10537312403) (lf 11678277678) (lf 10537312403) (lf 10537312403)) (node (lf 35738222026781) (lf 14630469684) (lf 35738222026781) (lf 35738222026781)) (node (lf 778327) (lf 120952655151192) (lf 778327) (lf 778327)) (node (lf 1056879) (lf 134152364916786) (lf 1056879) (lf 1056879))) (node (node (lf 778255) (lf 119859854671962) (lf 778255) (lf 778255)) (node (lf 1630279) (lf 9150512912042392404040) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 738671708655091732) (lf 16040911015) (lf 16040911015)) (node (lf 3522847) (lf 7231970451485188653106) (lf 3522847) (lf 3522847))) (node (node (lf 102815948431499) (lf 113260167282716) (lf 102815948431499) (lf 102815948431499)) (node (lf 113813078204559) (lf 945837291984273428) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584210991) (lf 93469494558756) (lf 7584210991) (lf 7584210991)) (node (lf 3342667) (lf 8707908141265799938108) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1597575) (lf 3277145) (lf 8707908146763358076998) (lf 1597575)) (node (lf 59927477723149) (lf 837761893560385576) (lf 59927477723149) (lf 59927477723149)) (node (lf 102158438020456222141603906) (lf 90166329540644) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13577380161132188991568) (lf 7231925407792333471780) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 95118293049477) (lf 100066497314832) (lf 95118293049477) (lf 95118293049477)) (node (lf 31339772796967) (lf 131952938975276) (lf 31339772796967) (lf 31339772796967)) (node (lf 135254360342678) (lf 134153237332024) (lf 135254360342678) (lf 135254360342678)) (node (lf 2039929) (lf 7748524314949199642662) (lf 2039929) (lf 2039929))) (node (node (lf 1946378259) (lf 13087719478) (lf 1946378259) (lf 1946378259)) (node (lf 864795044787617948) (lf 7896107283534492270646) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1990887) (lf 7674584201973245181964) (lf 1990887) (lf 1990887)) (node (lf 8658067577) (lf 134153036005436) (lf 8658067577) (lf 8658067577))) (node (node (lf 88255274414894044227608610) (lf 14227767312) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 57729259987013) (lf 131955757547606) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789388457) (lf 129752305074196) (lf 132506789388457) (lf 132506789388457)) (node (lf 3162419) (lf 945863679390810168) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1351813) (lf 3178857) (lf 1099008059235991640) (lf 1351813)) (node (lf 1062952877763625100) (lf 864783495753891880) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 48933972369477) (lf 882798991828877354) (lf 48933972369477) (lf 48933972369477)) (node (lf 111830139851395719213236274) (lf 846766895805202468) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 13892968591) (lf 10469269532) (lf 13892968591) (lf 13892968591)) (node (lf 35737953542185) (lf 109962840309806) (lf 35737953542185) (lf 35737953542185)) (node (lf 104576584825608357357895706) (lf 1062957271447494724) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140754200477940) (lf 891806189405798442) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1286173) (lf 13423108168) (lf 1286173) (lf 1286173)) (node (lf 11806492703664705601592) (lf 117660227125306) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315693637) (lf 120955675049996) (lf 7315693637) (lf 7315693637)) (node (lf 3285391) (lf 127556905664586) (lf 3285391) (lf 3285391))) (node (node (lf 96218610196615) (lf 94568469331996) (lf 96218610196615) (lf 96218610196615)) (node (lf 15638012101) (lf 747674510333100044) (lf 15638012101) (lf 15638012101)) (node (lf 16040960235) (lf 7748479269057321205780) (lf 16040960235) (lf 16040960235)) (node (lf 3506491) (lf 115454627168312) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13355835527) (lf 3506545) (lf 13355835527) (lf 13355835527)) (node (lf 92487031319405306755432466) (lf 9150548923247225389096) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327672045589) (lf 13556768842) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528305913909) (lf 945846087607533604) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14161207443) (lf 92369916493864) (lf 14161207443) (lf 14161207443)) (node (lf 138001394393259) (lf 102262903357492) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725718605853) (lf 1062960569982378058) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732084845) (lf 1044928579018358826) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 990878240020267148) (lf 16644595832) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11953940565910847266882) (lf 9150539929242110165056) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1892455) (lf 945832893468000268) (lf 1892455) (lf 1892455)) (node (lf 3195157) (lf 127558113624156) (lf 3195157) (lf 3195157))) (node (node (lf 1333122668064743460) (lf 100066027552796) (lf 1333122668064743460) (lf 1333122668064743460)) (node (lf 1695823) (lf 1062926485121916940) (lf 1695823) (lf 1695823)) (node (lf 132507057873069) (lf 8707809040083765051412) (lf 132507057873069) (lf 132507057873069)) (node (lf 3162439) (lf 891816086218522684) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11476770955) (lf 3219847) (lf 11476770955) (lf 11476770955)) (node (lf 29140480991253) (lf 100067101294636) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269653250196) (lf 882810542271004722) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2023543) (lf 11140792358) (lf 2023543) (lf 2023543))) (node (node (lf 14295408773) (lf 109964249595956) (lf 14295408773) (lf 14295408773)) (node (lf 68723570860077) (lf 954876376337989684) (lf 68723570860077) (lf 68723570860077)) (node (lf 1802448) (lf 129749620613208) (lf 1802448) (lf 1802448)) (node (lf 974959) (lf 13556596792) (lf 974959) (lf 974959))) (node (node (lf 1237135) (lf 900812289282998288) (lf 1237135) (lf 1237135)) (node (lf 98531217785703672605851654) (lf 9150539933640156676168) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266164902) (lf 7231871355800711905300) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260709) (lf 9002857882564526833714) (lf 3260709) (lf 3260709))) (node (node (lf 129205167022219) (lf 131951865233436) (lf 129205167022219) (lf 129205167022219)) (node (lf 1071971074416623758) (lf 1062930883168428052) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16175194319) (lf 8707628904894762926116) (lf 16175194319) (lf 16175194319)) (node (lf 3457359) (lf 945863679793578052) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 155655) (lf 3162451) (lf 1062957271447437380) (lf 155655)) (node (lf 8633913991695749628042) (lf 6715389554328785485864) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62127843434513) (lf 860285396368900132) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040911023) (lf 108862657576996) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624369291) (lf 3506557) (lf 13624369291) (lf 13624369291)) (node (lf 64325524332597) (lf 9150449846254446313516) (lf 64325524332597) (lf 64325524332597)) (node (lf 65426915254295) (lf 990889780932476978) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986667575) (lf 6936777503711955402790) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237127) (lf 113254932578339) (lf 1237127) (lf 1237127)) (node (lf 35738221912093) (lf 1080980466318344244) (lf 35738221912093) (lf 35738221912093)) (node (lf 942181) (lf 1099005865245966440) (lf 942181) (lf 942181)) (node (lf 2105591) (lf 15570108472) (lf 2105591) (lf 2105591))) (node (node (lf 4362346525) (lf 11677319184) (lf 4362346525) (lf 4362346525)) (node (lf 113812943986823) (lf 117661569302606) (lf 113812943986823) (lf 113812943986823)) (node (lf 66527500509225) (lf 97866467393556) (lf 66527500509225) (lf 66527500509225)) (node (lf 3309863) (lf 9002956961756329164850) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597587) (lf 3539291) (lf 1098992666073038928) (lf 1597587)) (node (lf 130304812884139) (lf 954855485616848936) (lf 130304812884139) (lf 130304812884139)) (node (lf 120410953392339) (lf 1098983323445657636) (lf 120410953392339) (lf 120410953392339)) (node (lf 9445818464107210014928) (lf 8560090981101837107236) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 774704907278172292) (lf 113260637044752) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 135801968418983) (lf 954857687324721196) (lf 135801968418983) (lf 135801968418983)) (node (lf 66526426882121) (lf 1062952873400983612) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528305946681) (lf 11408965674) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 6107389979) (lf 12483584058) (lf 6107389979) (lf 6107389979)) (node (lf 105565801250972) (lf 9150539923744552026166) (lf 105565801250972) (lf 105565801250972)) (node (lf 1925283) (lf 93467883945996) (lf 1925283) (lf 1925283)) (node (lf 8657969217) (lf 120959433146436) (lf 8657969217) (lf 8657969217))) (node (node (lf 774711505958748292) (lf 1015824) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 57729796874309) (lf 14630748250) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789159081) (lf 7305712375291212873748) (lf 132506789159081) (lf 132506789159081)) (node (lf 3424565) (lf 909835981346619448) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074183301) (lf 3178861) (lf 11074183301) (lf 11074183301)) (node (lf 11142328850567594819598) (lf 8855337967672552390696) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327135158341) (lf 1062942977796333610) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880275) (lf 7748515306650433257508) (lf 16577880275) (lf 16577880275))) (node (node (lf 1225023081257508878) (lf 89620667662364) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 11511308765289750364200) (lf 837769590141796404) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 121510733373595) (lf 108858027212870) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615731) (lf 1044928579018096682) (lf 8389615731) (lf 8389615731))) (node (node (lf 85837127663781805736280084) (lf 13825761358) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 17181450430) (lf 7896107289032050409536) (lf 17181450430) (lf 17181450430)) (node (lf 15906709733) (lf 891789696731381772) (lf 15906709733) (lf 15906709733)) (node (lf 3178765) (lf 127557308317776) (lf 3178765) (lf 3178765))) (node (node (lf 6715398561535624495238) (lf 819740897712701468) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12175256455500754599946) (lf 76972189745164) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943787) (lf 882786896731209748) (lf 16040943787) (lf 16040943787)) (node (lf 3440961) (lf 134148203937848) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1646727) (lf 3277173) (lf 1646727) (lf 1646727)) (node (lf 1089973376620322978) (lf 837764092583641132) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 134704470319301) (lf 720959) (lf 134704470319301) (lf 134704470319301)) (node (lf 112434528969722038816768052) (lf 8707908128071660404772) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 29139004465171) (lf 900827139401121836) (lf 29139004465171) (lf 29139004465171)) (node (lf 9224227824150620029098) (lf 13422362676) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1567320846287667228) (lf 1062963868517261392) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 114852675792889672658419804) (lf 107764085456946) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 270359) (lf 1080980471888609364) (lf 270359) (lf 270359)) (node (lf 125907571875973) (lf 117661166649416) (lf 125907571875973) (lf 125907571875973)) (node (lf 7986798663) (lf 6567779561946705330196) (lf 7986798663) (lf 7986798663)) (node (lf 3391773) (lf 846774590507515954) (lf 3391773) (lf 3391773))) (node (node (lf 1400875) (lf 837755300919853084) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929432590) (lf 12819005460) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 131957302050988) (lf 9003056024455457079316) (lf 131957302050988) (lf 131957302050988)) (node (lf 3342663) (lf 8707800054874742849596) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138821) (lf 3293523) (lf 9003056050843736145988) (lf 1138821)) (node (lf 59926403964965) (lf 94569274638376) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027448521) (lf 882795693293994020) (lf 14027448521) (lf 14027448521)) (node (lf 62129856946281) (lf 11006574628) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 15944059559947) (lf 3408255) (lf 15944059559947) (lf 15944059559947)) (node (lf 33538661720085) (lf 7896107278036934131756) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038389123694614) (lf 105015977410616) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712130743) (lf 1062940778772758566) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429642899) (lf 119857706909748) (lf 14429642899) (lf 14429642899)) (node (lf 68723570810925) (lf 7379562420672666271798) (lf 68723570810925) (lf 68723570810925)) (node (lf 106994141370981130044981282) (lf 7305577262904345001996) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056431) (lf 108864268189756) (lf 2056431) (lf 2056431))) (node (node (lf 352291) (lf 8321925136) (lf 352291) (lf 352291)) (node (lf 7896134315035445444742) (lf 13825441870) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108807751488355205487591464) (lf 108861583835156) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3506473) (lf 882808885621522488) (lf 3506473) (lf 3506473)))) (node (node (node (lf 2483134469) (lf 3293533) (lf 1062964968028831826) (lf 2483134469)) (node (lf 130303739076749) (lf 100066832859176) (lf 130303739076749) (lf 130303739076749)) (node (lf 8929206034056162730178) (lf 990883183862710310) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1153054011731804368) (lf 909817289648832548) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 3154255887) (lf 10939760656) (lf 3154255887) (lf 3154255887)) (node (lf 9076653868811560468630) (lf 900815587817979950) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1549304248486510676) (lf 936856481008582724) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 113643749955258445950943288) (lf 111062083518506) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14698127515) (lf 900825483422752832) (lf 14698127515) (lf 14698127515)) (node (lf 516143) (lf 105565599039546) (lf 516143) (lf 516143)) (node (lf 8929278100447367282850) (lf 97865930522636) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105585) (lf 114362497499206) (lf 2105585) (lf 2105585))) (node (node (lf 1026915284114751620) (lf 756690502795198492) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912455614661) (lf 9150666037728258162766) (lf 114912455614661) (lf 114912455614661)) (node (lf 9150634525732254580904) (lf 8560090972305744085012) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3473719) (lf 111056580591672) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4765048839) (lf 3342701) (lf 4765048839) (lf 4765048839)) (node (lf 1071961176664260750) (lf 117659019165736) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327672078421) (lf 12819333180) (lf 64327672078421) (lf 64327672078421)) (node (lf 16309182643) (lf 9002893903664964468772) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570207763) (lf 11274616867) (lf 5570207763) (lf 5570207763)) (node (lf 94905178124558541550665770) (lf 927841584031383604) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 990912328639266970) (lf 1062958370959122502) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 8255135803) (lf 7453367404769078444074) (lf 8255135803) (lf 8255135803))) (node (node (lf 103914386186381) (lf 14228676692) (lf 103914386186381) (lf 103914386186381)) (node (lf 614467) (lf 116561118134336) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 846753701665669132) (lf 16443613413) (lf 16443613413)) (node (lf 3375377) (lf 127557442535506) (lf 3375377) (lf 3375377))) (node (node (lf 8486322024707295297670) (lf 10469408796) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314800843) (lf 891789698409218060) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224444023324234301610) (lf 7453376399873705295892) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3547567) (lf 1099008059235991608) (lf 3547567) (lf 3547567)))) (node (node (node (lf 109962438164612) (lf 3375481) (lf 109962438164612) (lf 109962438164612)) (node (lf 33538930286643) (lf 927836086473228332) (lf 33538930286643) (lf 33538930286643)) (node (lf 121510330671253) (lf 15570821224) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905641205973) (lf 6936741474914936373286) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10182981059645083369476) (lf 1080958479508570156) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1548349) (lf 13825065012) (lf 1548349) (lf 1548349)) (node (lf 14832803997) (lf 1044950569250971730) (lf 14832803997) (lf 14832803997)) (node (lf 114852565098911132447113276) (lf 11946098738) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 778267) (lf 1117010368419266646) (lf 778267) (lf 778267)) (node (lf 1026930679425286276) (lf 13422788680) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257863) (lf 7305649324896429572116) (lf 15638257863) (lf 15638257863)) (node (lf 3359007) (lf 97862440910898) (lf 3359007) (lf 3359007))) (node (node (lf 102816082665643) (lf 864776898684125212) (lf 102816082665643) (lf 102816082665643)) (node (lf 131405666967751) (lf 891794096455729172) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584211051) (lf 6936723459416915230756) (lf 7584211051) (lf 7584211051)) (node (lf 3244363) (lf 1044938474623008828) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1138823) (lf 3539287) (lf 945864779305205830) (lf 1138823)) (node (lf 33538124849165) (lf 774711503206318120) (lf 33538124849165) (lf 33538124849165)) (node (lf 131955422773448) (lf 936838888822538276) (lf 131955422773448) (lf 131955422773448)) (node (lf 13577312605488510992464) (lf 134151425392676) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9887652990688889487364) (lf 92369915805712) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 93091568025198314593337380) (lf 116559775957036) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804116066455) (lf 12818513976) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781943) (lf 7305793449980110340134) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237141) (lf 864791194952532022) (lf 1237141) (lf 1237141)) (node (lf 106115557187741) (lf 864791192335286326) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876163) (lf 90169349013516) (lf 1876163) (lf 1876163)) (node (lf 1958079) (lf 120958896275516) (lf 1958079) (lf 1958079))) (node (node (lf 1400995) (lf 13422362640) (lf 1400995) (lf 1400995)) (node (lf 1646665) (lf 136353669906516) (lf 1646665) (lf 1646665)) (node (lf 136904835915977) (lf 9932832788) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359023) (lf 1062952873400696888) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630814725) (lf 3162467) (lf 1098999263142838360) (lf 4630814725)) (node (lf 1062944631225090188) (lf 105564391079976) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8929206034056095482002) (lf 860285396771553322) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7852679219) (lf 1062939679261130788) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892706443) (lf 819744752848519196) (lf 13892706443) (lf 13892706443)) (node (lf 35737953558569) (lf 95665833541678) (lf 35737953558569) (lf 35737953558569)) (node (lf 1794139) (lf 1044942878508122180) (lf 1794139) (lf 1794139)) (node (lf 141303956283625) (lf 129753781469226) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14698111115) (lf 1080969471201927232) (lf 14698111115) (lf 14698111115)) (node (lf 1564847) (lf 7822320309438543102010) (lf 1564847) (lf 1564847)) (node (lf 7047258181) (lf 108861046964236) (lf 7047258181) (lf 7047258181)) (node (lf 3187075) (lf 129755660517446) (lf 3187075) (lf 3187075))) (node (node (lf 56628540203047) (lf 774704901304713244) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638012103) (lf 666609717040283660) (lf 15638012103) (lf 15638012103)) (node (lf 7315742795) (lf 1098959680723943444) (lf 7315742795) (lf 7315742795)) (node (lf 3359035) (lf 1044949469739221048) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1368199) (lf 3441009) (lf 1368199) (lf 1368199)) (node (lf 32439284441139) (lf 11275305000) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327403610133) (lf 13289119814) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727597867109) (lf 7748542328248197529636) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12013707411) (lf 954870334661230632) (lf 12013707411) (lf 12013707411)) (node (lf 103916399648923) (lf 900822184887795764) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810525) (lf 111057050468426) (lf 1810525) (lf 1810525)) (node (lf 16846250171) (lf 8560181056392919564330) (lf 16846250171) (lf 16846250171))) (node (node (lf 121508719730837) (lf 14631329882) (lf 121508719730837) (lf 121508719730837)) (node (lf 1663171) (lf 136352327729216) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 891789697939456012) (lf 16443547813) (lf 16443547813)) (node (lf 3490065) (lf 15570108504) (lf 3490065) (lf 3490065))) (node (node (lf 57728185999399) (lf 1080949679992504348) (lf 57728185999399) (lf 57728185999399)) (node (lf 981897982089117834) (lf 76972190007308) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 68727060930605) (lf 7748542319452104507412) (lf 68727060930605) (lf 68727060930605)) (node (lf 3260741) (lf 8560172059089269456956) (lf 3260741) (lf 3260741)))) (node (node (node (lf 5033517067) (lf 3473785) (lf 5033517067) (lf 5033517067)) (node (lf 33538661834789) (lf 94566321913900) (lf 33538661834789) (lf 33538661834789)) (node (lf 990909030104334484) (lf 16376127604) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1117027414004498644) (lf 107763280150566) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 14295408787) (lf 13087653934) (lf 14295408787) (lf 14295408787)) (node (lf 68723839311931) (lf 16107044916) (lf 68723839311931) (lf 68723839311931)) (node (lf 778319) (lf 127556167467096) (lf 778319) (lf 778319)) (node (lf 1056863) (lf 12616958008) (lf 1056863) (lf 1056863))) (node (node (lf 86441664369572614215221262) (lf 136352529088632) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 47834058006599) (lf 7896161336625625464904) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781959) (lf 8560027921910960783380) (lf 16577781959) (lf 16577781959)) (node (lf 3178789) (lf 7305757427780161077298) (lf 3178789) (lf 3178789))) (node (node (lf 129205167038635) (lf 116558702215196) (lf 129205167038635) (lf 129205167038635)) (node (lf 1071971074416656582) (lf 81370236518420) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7449731119) (lf 765702100364902436) (lf 7449731119) (lf 7449731119)) (node (lf 3359055) (lf 9003056046445689634876) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204363) (lf 3293529) (lf 9002956974950468698186) (lf 1204363)) (node (lf 103915460059301) (lf 864783491727261736) (lf 103915460059301) (lf 103915460059301)) (node (lf 102157552558725185994768402) (lf 990882084351082532) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 132507192107217) (lf 7305712384087305895972) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 774704907278172292) (lf 102265520603152) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 65424633159703) (lf 136350985551916) (lf 65424633159703) (lf 65424633159703)) (node (lf 135254360244374) (lf 882808887433527356) (lf 135254360244374) (lf 135254360244374)) (node (lf 66528440393833) (lf 891803991590617126) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3959660571) (lf 981884785264377910) (lf 3959660571) (lf 3959660571)) (node (lf 105565801365676) (lf 8043681236124437119030) (lf 105565801365676) (lf 105565801365676)) (node (lf 1892547) (lf 7748371178268217606156) (lf 1892547) (lf 1892547)) (node (lf 8658067569) (lf 108864805060676) (lf 8658067569) (lf 8658067569))) (node (node (lf 88255274378863047984037892) (lf 14362001424) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933703852103) (lf 136353804124246) (lf 48933703852103) (lf 48933703852103)) (node (lf 136904835899593) (lf 134150351650836) (lf 136904835899593) (lf 136904835899593)) (node (lf 3195187) (lf 107758045659192) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1613957) (lf 3211625) (lf 9003074085033454960744) (lf 1613957)) (node (lf 1433647) (lf 109962437656616) (lf 1433647) (lf 1433647)) (node (lf 64327403610195) (lf 936842187357421610) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577896691) (lf 8560136017098110894116) (lf 16577896691) (lf 16577896691))) (node (node (lf 927837190347636870) (lf 10940022812) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 66524816023605) (lf 8043681231726390607918) (lf 66524816023605) (lf 66524816023605)) (node (lf 121510733439179) (lf 1098986074036666436) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905708437736) (lf 909820588183715882) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 33537050976269) (lf 13423370312) (lf 33537050976269) (lf 33537050976269)) (node (lf 96718788228421268288241696) (lf 12483264570) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315693605) (lf 127552744914956) (lf 7315693605) (lf 7315693605)) (node (lf 3293443) (lf 134153975529546) (lf 3293443) (lf 3293443))) (node (node (lf 127005338443943) (lf 774704906136551452) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638077641) (lf 765688908842614796) (lf 15638077641) (lf 15638077641)) (node (lf 16846266603) (lf 846758099712180244) (lf 16846266603) (lf 16846266603)) (node (lf 3522875) (lf 990907372917112888) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11208417415) (lf 3539313) (lf 11208417415) (lf 11208417415)) (node (lf 102816619585683) (lf 1116985074887098408) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327135043605) (lf 13959299135) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329169461) (lf 8707809048879858073636) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12013756563) (lf 819749701120606252) (lf 12013756563) (lf 12013756563)) (node (lf 138001394393243) (lf 900825483422728244) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725718556701) (lf 945870277333106768) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727732084829) (lf 1098971775352111146) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 990895282651873428) (lf 1335420) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 11953868501719538221060) (lf 9150548936441364922432) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7449944167) (lf 9002956940865608237068) (lf 7449944167) (lf 7449944167)) (node (lf 3277077) (lf 134155183489116) (lf 3277077) (lf 3277077))) (node (node (lf 11342766245) (lf 819740902410338332) (lf 11342766245) (lf 11342766245)) (node (lf 44535523139655) (lf 1098983321835044876) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507057823917) (lf 9002956945263654748180) (lf 132507057823917) (lf 132507057823917)) (node (lf 3211591) (lf 8117459208518689669180) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13624254603) (lf 3375485) (lf 13624254603) (lf 13624254603)) (node (lf 64324987412517) (lf 7822239236948668891180) (lf 64324987412517) (lf 64324987412517)) (node (lf 1761367) (lf 882803389875388466) (lf 1761367) (lf 1761367)) (node (lf 8121147507) (lf 120957419880486) (lf 8121147507) (lf 8121147507))) (node (node (lf 954848892909928580) (lf 426019) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 68723570860061) (lf 963883575726948404) (lf 68723570860061) (lf 68723570860061)) (node (lf 2097372) (lf 134153237332056) (lf 2097372) (lf 2097372)) (node (lf 909407) (lf 13959299128) (lf 909407) (lf 909407))) (node (node (lf 1564823) (lf 11274616848) (lf 1564823) (lf 1564823)) (node (lf 98531217821732469624815622) (lf 954873080487510088) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 8560036929110215540756) (lf 1908841) (lf 1908841)) (node (lf 3309861) (lf 882803389405626418) (lf 3309861) (lf 3309861))) (node (node (lf 6862972516324592599178) (lf 136349911810076) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1071970524325265550) (lf 860280998322323492) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16175194287) (lf 97867541135396) (lf 16175194287) (lf 16175194287)) (node (lf 3490127) (lf 8117513256112264724548) (lf 3490127) (lf 3490127)))))))
set_option maxRecDepth 524288 in
private def p29309 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6b2874c19921d142ce19a90b2a0d3011483447f380921fca8d5c5490ce5093e0e381cd0aea093a8d4c157234f036407f47718ee205da8d2c03506c544be89783628ec320cc3b080eea3471474339478b90ea1e2a3d6c8750f5946668cc8666a34317fc314519f825a056a8cec66723370d8c8ccc7d910d1465e066917ea32b44e4434519380b646340e551918aa20dca8c7c0630af60e528c6c0b9016a00a21b1c34b06c5462e19a868f02120aaa69ecd991e2e04fc69e5057826a415a6edcddb087e115c2298dc49bb7376c22584471b8d376e6ed845f1ff910ce1ac8432a313047c0a3476d8f9e1db28c3c5fb0bf214ba8c2c33502120aa2439c87510e5460e2b885aaa30337348048441200545fe1a5803501de44bc1b144338c9e10ca8bec35906a611ea8bdc12b0136056a8bcc695093d3d4e7968d9f08923d4a219c0e3086545de1ab85cd0a5d45d6021822f0151147e28f801d03990ba619982e88f2b1f043ca517380960dca8b8c17902bd45be06c8434a2db45a48b5c057039945a62bc85750e31096e0c8825aa2cf087468b516586b20364219516386b210ca83fc109055907260ca857103911e5e83f8796a2c302bc12342eb86660baa8afc12d02c145762e680890409456e38e865b0dd5094619b8250835f064c2ab81aea2b314dc2c65157849a181e30386030a5d12c624084b086bf0d2c1af5155831e01cc0f65153882a45463978502a29f265c4f88095151544f610a913ca29b1ccc1a3514b8e1a1c1436051498e3e1baa8a3c10b09394516018913ea287063c03b81eca283064c1159132a27f14f41b2513d8a7a16e41a5818f00e600c40f6879106c91f6641987d8835b156402581aca277155c339513990661d8289bc043034d44d60cc810701b6073428e8268a267010c0d751318a9e19ca897c7db0ec71f043b1512d8a36147436d4b158af62c52895c0e9028d44a63998344a24f17d419780af04894496440888310a9448e2fa85d70c314486390833ea23f0d2c29e8360a23b14ec37285daa23714fc2dc818f00e6432c0f59119a0f61dda88bc63708ae0334077825b222b1e743ad51138e66140a888c07703d5443e0f881f307b51e7643d879ca21b064c02381aca217442c2a1853f2021442e726853b1c9d4426071843685430cb415051078a9a02a2882c35500ba02f41ca5103808602a2880c88d0f2d1d9e4418766a1ff186c0d5d07f0fed02a60c981aa814b029400780a8839706540e550fd80fe0f6258ac195162943ee1988346a1f305b406250f7824212f2843c0bd210d43d603f83daa1e7151c2e085e4a1e31b3c09382d0a1df0ccc36b85f90e3143b627784fea1d701241b750e98c9e038c13450e78c7e14bc872c68b0ced438e140845f019a03c2870c5390341437e2b4804f06fd43761df806ea1b717fc31650d9852208640d150d780720282361c0cf052a03ba35fc6c30e0e1afa86ac84b0ef5434e37185daa1a31cdc3e850cf8a2e14441da8390a19b1b8c22e8668a197062c017821b034543262db85d8a18f062c148820b03451d7e2dc82150bb11cf63eb873d0ebe03aa862c153013d430e04f90c18296060a85fc2db030542f61b090bb8bb642e63ea884b90da212a0a7c14f013d42c637286688f2342c43c850b782aa42d602080a0a1671a6408a82aa8fd71fac858c87b0fa142be0cf81d100dd42ae03d90aaa15b1fac43d8776a15701e4854c1170305429e2a0803508be0d92852c543052a068a851c699022a1272850c0c71102220c3a8509f8efa4276428875ea1371df439e875f01dd42660bb882311061dc284bc7eb10f61d1a84ac6b50d6e1c62849c04506dd42462ff8250a11b01f404f463186ae4232315c62b0e1218c2847c5b70bb542362e6808907b1422e36b82e681a703540698182a1131e7443d8862a10f18241fd5085866e093a841c60907fd41460cc90508fcb20cc3f2506ba0d61e42840c7030c36222c83fc88d10a51f7643d87ea8e6f1cdc3ee507d832606b23f9c3530fe541ee43d8790a0f31f7c3f647b58216060a3a1c7430f6941de2dc85b71d9d203639e880c907f163439dc73b107d41d62c6850b0cc141a62a590688fbf1cec3ef50738ab2419a838c7ef10da202a837c7410f2541b62ed87eb20d721ec423478590fa1e12834c35307720dba3f9c55508e60dca125c33704951d063a087f28f0721ec3c15067832606ba3aac5650b1917ae42d87548227043c08980288bcf17ac28985e6821b04440868028a0cb041c0828028868b0cc41a25063825e1342830c0af018d2c5603181cc94771edc446887e86830ca41a04a3381ae09a233dc095018519d633d85150ce928ae51582bf05620af45194a2b94562c541598a3a94570ad41608a2aa0bf349c10d8eb6a0bb345c70a82151be9416e10d8d42a0b3416421d844d1f3941667cf84431f79414606b864504d14136095812f07b5067e0c5819e9ee73dcc82690511c8609c47be50578e161c140fa82ea9ee73dcc143826f050638a2827d04f050e0a0c70b505586b23fb44a789570836254a829c70b0e0a04b4174505184ea0a2c70d504da09a3dce7b9827b052238627b9ce3904ee3dca827ce0105223c2a826ce2b1ece09fc7cc504b9e36184c78c504980b6017c0c15047808a0dca822c04101fd410e1a5845506bd410610982191be9) (ReplayFast.packedGroup 6 0x48c23fcc8230ff149264298618a48f16148dd524586ea0f9a427c74d109d490e3488718a4831b4c174923f8c921c62122c5f7048948f60239066a477163491cc73b0ef148de3a0876ea46b00c404c52338dae0baa8fac30b23e9031605780c4a4631b3416945018e5e1402917c5c3040148b6390922b868248a6376922790c21f12912c0f901ea00a2911c815091948860ac84fea43f01141b652018e4e480290ec24b04a2180c102521b8f021f6a0f4c0af03d203148939219a2021d3a90bc0b307cd48563ac80c4a4271b6426a411d823a051a908c5df0a5d483e34381030919483608482aaa3bb17cc8ee520b815e48261a091e10189481e369813104c60bb21a3c331068d48162fa9200a40707bc8425201a3ce217c30c476d8eda22228ffc207046d47f602b81ca9cdb083c73650f9a1f205228fdc571039547e62a8836aa3ef47841a051f58e420d028f9c553035147c609784d2a3df17cc1f251ed8af60e4a25ec12109ba1b2c25e51eba1aa176a8f4c0fb02b9473e36690430bea07a442991010f6e473c122461d82721b6426946178c3a1bd430b51e7830e47963938340a3c7031c8f0c7570f95477e0848118a3bb02c41f251db90b2186a8ecc07f014d475e1bb83e690bf1f3442f51d5809e474e39a87d0a3a300f48ce43ad86ee0eb28e7c16d05a5473601c91cba30201ba8e4c5f30c35471e2ff9084a38b182484251c38bee091a8e0c03f237f01640374f539bb63d4a89bc22b226d46f62a5836aa377031c3ac861aa37320343eb51b78d9612ea8dad1250dd946ce4308838a29b0cc48a651b18fb21dba3cac7950ee546762a6907ca32703dc08c51839e123a9c77c913d1a61460602980550305002e005876ea2db05dc41b5167818a18643acc75910bd45862a0919ca2af151c8c1513f8bfa189a89ac383093d448e05880c6a24300f40d3511b9c0a150470b51178bfe0932888c1e705a5443e071864f04d543de01e907ca1c7003400c80fea1c31bac29d86eca187010486150bd869642f2862c041218941d629a9074849f0654127507f866a41fa869c33722ad43360ca916ca18f064488b50a5832a464a830cddb2301410e38f9122912b14ec86648938a76434a33dc1850cf50dce1ab8372912308648b3488f865e4582446c1092269222e194912091070d2c89f48818436446a43ec5bb222121ee1ab910e90eb13cc87b43478e5e0d1a436c0332149219e2a190c690b7062c8704835806a438a419c03921b90d0e1948342848b0cbc12241ed831e07b20f5c18f03d50f361a783cc904b06248304379869a0de21bfc34d06fd0a8e19682a2837306340dc4247865e091a1e4c34f07910b3e19582ce8343062c0d0419d831606720d1c18b034509760c8825c867f0ca419f433d86520cf219dc32906750d861a583608f9f00d4821435d86960d721b2c34b06c910861a8842086f70d341bd437d869a0df21c0c34d070110761a8841c884b0d44212441f86a2107a25ec4f309790f9627b83e48e8b1f3c3a247cd8f9e1f323dfc7cf0f7d1ec63e787b08f371f3c3cd47598f9e1d620bbc83502ed1dae41a876a8fff20d43ff47c1906a20923abc8350ead1e063e087808e9b1f043a647a38f821e8a005c833001520be419882e903f20cc40f474b90661d2a407c833101d014642d805090b3216c42c47fd90b61ff23c6c85b0f191e9e43a87a6902b21d440a47e990ea1fa2430c8831101208e44188228f73220c3dc4775911a1dd239fc88d0e7d208644688209027223440947f7911a1fda3dbc88d0f6d1ea644687a890a32144433482d90a220b240ec85110391ece42887b2905721b4415480590da20123f7c86d0fdd1d264368748903721f440d480390fa200a287c87b0a1d1cd643d8734900f21ec403470391221c0a41dc8950e0520e64478702906f224c381477591161c0a31ec8610c79143e41b850e8ee720ec287476f9072143a0bbc77302ed1d163ba81768e7f1dbc0bb40518e8a0142005c73f00151ce639c800a8e6b1cd400550d9831614ec86c51af809211bc8c742d186560b42169c32b05a512ee27984ba891f13d4247448d89ea12321f3c4f707cd0f1e1a783c687970d3c1e543c5869e0f12211c351084546461a99190a2d706548b5504786a6411a8b9c35322e545de0cb9176a2df0d648b75133832644ca89bc193226d450e2dd9142a213193c88450f586ae43d2853c34b214d432e29f90caa19f016486750f1865643c287ec35721f9437e1a690dea1d70d4c875509386a6424a848c3372121422e199908a849b0cdc1264253866e094a0d3c193034d06a60c981a883ff065c0ff4203832e080a100c19704010dc61a9837086df0d4c1b7436d86a60db28c7c35306e50dae1a9836a87af0d5c1eb43d586ae0f52519c19914650ab619a82ac855f0cd4157442f86b210ba176c33305d90b9e19982e685cb0ccc17241cd832a07320e7c195039d08160cb820484cb06641324269833209a221bc359086d10c61ac8430838f06540e3439386aa0e4a154c33505510aae19a82aa84db066413642678332099a135c19904d5081e0cb8206872b0d541ca439186aa0e421c6c35507190e3e1aa838e87b30d5c1ec43db86ae0f6a21ac359086941361ab904ca2eb0d548c7515d8aa645d2296c19722b9147e296851ea35b155c88641ad8326)) (q (ReplayFast.packedGroup 6 0x162639d858898af153c33885230bc130de199833501ae09b260dc2b7164d30262e090fc980f153c3384bb98fae18dc42886668d77333438587150d761b045dc8af9184230243558c1a8d7733345dc8c070d75304622f91968d771c2c38a86bb192e2be2605c6a515f1301e6668bb919fe31bc62b8c5326da0e7401b854f066a0cdc0d0877f0ef21f6439d8363262a10e434e86770a3a4d9a5ffc5230ce52ee66688bb9181a31f41388c909773334467f8c3718423044603839d177230225f0c64301b211ac8b14bb986660cc4139826f17c2302c190831f027a054c104822717722ffc0188361023a4cb261bccff06660cd419b8331006e4dc461b827704e24db464e8c8f063e08240cf87790e76015c0e78c991926147498a869d226130de6688cff191a3204644936d186e00dc9b9819e986f0ccc1988209266e30dc105831f18f54dce1ce877f0ef21f6439d8363262a10e434e8674a6e3334413f8c48a6df494c0d04ccd999a3124668c333066a0cdc13382650a3a00640e74c8186660cd46404cbf86660cd465f933318f93206640933319a133366668c6ea6d7056411a4cfb80e6025a666cc0318a633fc01b936b199a4be40e88c9b04e2216c3bc873b262a1aac67d536ba6d64db60e892f8a6d700dc67f8335066e015c0e7851b26d6067c3bf87d906c20e7462b536b86660cdc104820f040230ca9b4c5cd0112081a9b2cc29066a0cdc9b2851126cf015c0e75365a67230a419a833726ca01b40e3536580ae30a29b1d13901e14d862dd83c8a6bf146c1ec535d86660cd4999535b901a1f8a9acc5392476216a84fc4f7016605da683c0cd04fa427a407c80f0efd33fe19a833719ef15ec03181ce992f325c6838cff0d4a33da683c6ab0d4e341a64bcc9719321a8c64e535787620daa9aac0170141496692c8146a6a7152c8d7535180ea1dfc3a58098a69f158c1bc534d897e43d29a5c05907254d2603b85bb07954d1e03a8098a68b1a8c22b8666a68315549a05343877a46f29a0c46d208d4cfe1998335267b038c327826ca67717042f043b98a960ee499cc03f06dd4c2e2a3930aa63b0ccc19b931ca66f0ccc19b922ea66b0ae499a47a18c6e03343d082bb266b03bc8ca8666a667191413353318aa608bc899532f85ea2b72996c07301314cae03f80a08e931d243bd53298a9219da993c15520894c963218678a647154498353219396272417b89d8a63f1a8c57c531d80fa07fa84fc0ef213e216a98dc55506d54c66019909aa62f1c2c38a86c0a62b0e742b19158a62718ec0688420a137426c0d053118346199c428877ca61f04f419047a184b61d843d0530d807e4c2e1de836ea6131554983c03f231d4c1631b8666a607289c15b8ae2a603190c8b752ff82fe046297ec70b0e2a1ae297dc03d0aae41f297cc335066e4bde02b81c6a5eb104c8a852f386561b343ba4b2d965a2b7c17b8ad6965b0bec1828b2ca5e31c9c904c18924114bbe90d819ea5db065c0ca824ca5d71ca42d28628a47f193491f52798052463493c41bfa10a09440f981bf0a5d4ba608584ff0e0e127a973c681094e1ab2972c5f50812186a971c75b01dd4b8638387130c514b7e1d49158a5bb04e436c84d0a5b71cac35e52d989de4b5e39584fea5ab47841a152d3823e1b3416852d18d2e0aba967c72b259b105c28152cb8d0e040c15148398f7220e2964c54506c54b1e39690faa58b38540ec8f60a5874acc01452c18226127a95fc8590ed14af6698821b1c014aee95d8fcb0d4e40fa95dc6a30d563f3a8e4c58323914ae67078f59043634ea250c11509414ade34086b0a56b04a40ad52b381c203740c152b1884e1262957c3bb24d14ab638490faa5571b2c26c9148975f13bc27e4b81866604b40c149ad825a0baa4d4c9a9135a2e042038b74935b10142048bae935326b44d4840313314aa630480bd07f94a9e1068c02a4e7380c699820d1d51488e0819222a4934a447b942d385a61ee43e2512ba4e60d82893c189224e1c9c88087c30685136e09084db225516ce3ba92488b6316c428885b2a1f306143ab876b21f121ee30491c5017a094443d81bd037e0e4c1ff52a581ee03f401452a38072027a950c42709394a7e03f9254a53b089c2f3529b882e4a163049284a5331ccc27f52978b960812376c6cb0dd94a563de8146a527095c878528d82064a32948c0d704c94a3e08a849ea51b13d4195868704ae4a2e15087b110754a268c68250a50f0d641ab84cea50b02f412852238d0e0a828c9c06500d241948c98028a2cf1c7c0c285d7012a459a3fdd2230ff54a0e081868722d94a060998182a4ef43ec383870924ed49fe3b681488f7b1dac3de527d8082423293dc041013d49e60f89084a46f042c89a43e587ce0f942b19237079549de0dd825102fa0ab293ac1ef238b02f48e2411d8e9a1f6a073c0e7023949ce2c692718e761f4a937c6d703ee0baa920c333248149b601d9181005149ae7f98dbf08be3f52934c03f06d9499e2bb8392a4cb1f0409086cb02ee121425d4161825e13ac0b052638a26148c33b52618aae06a292fc1a70352003c2898202a49f07d4927525d807a154c833525b8682052492cc76b0f95495e03e92558072028a929d21b06c549467a482191c15493e12f8028a463079c08f9230a49b04a40958028a497042c24f523185fe) (ReplayFast.packedGroup 6 0x4f6a683c0331a0d48163939204a39f0bf48e7520b8312482a866d2f92199431e14090c6a87f14f41ae4f858ad63e1261cc5451871435601790d4a80700cca0154138a6e504a9cbc18b272d4e762b2939ca87b00c41b2543b8a7a423a9c0c5332701427e197909ea8731514a1c5435842a50d20e0c4631795044608881c0a617011498552d385fe4b4a8fac18723e945161a5914490fb063c43e486d831621b2883c03d220d4c062359300a87300dc1b04e9b8ac6159474d5437863e0c9c09682eca86b01cca19c5b903d550c625f83daa43b48740ff542f808e50b60ab80fea857034c07f5429807611cc2aa83b106e14a3e34c928e858f074c13882c6a61b152c98654278d060a82a12c07d00f24212883c1e3220d508e030838e9f1b05e40ae4f858b7a151c2974de78ae60e426ecc05d030507060e082ac9b5336a413e82951f0936a66ec827f1b5137566f3827f04fa37526f3cda7052a3e0a6d7cde71f1a0a546d74de784fe09f46f351d183c64742a10d23f04d5507e415880aa83b095c14c541b8162478aa0cc6010a5d505e05884070be60f9a61cc0371871505631b825aa8270e748d254118452028aa07c807084150362409312a4f7054c03e822524f5502e93892dea813033413e917ea80f190c21b54058c8a19caa01c289034150060ef806ea6074c0c56853ff80020d8a9fec0d701fd4fee2aa9046a7f300cc14781a2a7ef161c3334c0b851a302a9fac03900fa02829f9c0cf088203ba9f8c44b0ccd4fbe2248364a7db077c97d536f806e0ea49b753eb8a4614542f453e9806e4dba9f3c07d040541160a99044a7cb154484953e384d20bb29f0c3a925be49c41b051738ab245ca1bec3df06f94f7e3ee937ca7bb14e40cf53d98c8a4f629edc3a906c14f662388c26823b04741b053d780924642211c4b908454f561659142a7a719149e8c0d704d54f3e11193bea6c715149b153cd8aae4f329bfc64526fd4f3601e9066a7974cb408e888286fb013c2b4837ca793077c15653c7845644ca9e2c4b916d131f62888c7ca35f15448d74cff8aa21cf61dd93388cc708b4833448b842a33fa244c6630fb50f8e322826a86a300b4067835108921cf48a243e1891612241f183e122d944ce2ab9132a7870b5418e53c1806e4bbc1b25195a32a19a2122c0b304894efe02381aea77b12b49ddc81b0fa54ee62a89338a5271c9c2f98189080e20e68ed83428d9f1b3c41c9292a3b7476c3e453b7a44e1baa9dac85110854ece2a9910ca7630364218510986b244229d7c55321ed4eb614a81a0a75708b42a9923ca75317041ea53a780b20e3a9d2c6d902720baa9d1c50506c548ae39086cb24554e862db93758a7a4dd29cfc195032607928f6c06323d9445639486c084bb033431b828101de445412e458ba4e2162a9cec3a90a6e4e6e35581d70b194e6610485e8a68b14d49a25397843621b23dcc7b905a14e562b78390a7270b5429653918522085c0d1538f85aa08129c6c6a309554e2e2e182270bd14e262e185e4a70f17041ec50f3841243ca9c2c5cd07b54e0e03a8096a70316dc30985d8a6ff0b54135537d80ea16dc1e451558b7208548aa537b8cc620429bcc10b0935128634c84a0a6ef144c28883e907224db600b83d8a6cb01641ca5363806e068a836c0750b6e41b41e4532583ea04d4172525ba3720d92858c3330662055c190509b897e45ba684c77f0fb232fe01b854506c930e661c81a29977007c0514c978f3a1dda620d1f50e7e1f0a61dc18724b530e63bf87d906c9108e068863b0845309e2a78678858f0a741634bdf801209725e5c54f26492b7614e8c4a8f471f3443c477384ba1e8c3b94ac78e4a0d0a489c5d10469198e3b180ee836f0ccc19a8331158e2b2417a89c68197325c601935d18ee0ccc19a82670a2a032c8a08bc081974d9c5ef83350666099c291833704ca007c1038c2717ce18cc0658bcb267e06dc61d8c4115ba30e20dbc28d0b7206dc3728c4e836f07240c68335066e0cc455b8ae515a6244c0db82b90a1e218c3314c27a6ce2f9c199833504ca099c28a80cb17be2f2c99f8c53178a45046318c8f15bb117c01a833306620a4c37290b115ba2b9443482f526c52f7e5ef8c72981b088498e4bdfa6622f025e5cc9717be150429d8c0d17964cc465d4bdf992e0ccc19a936d0a7a4ccc6138bdf2662342264bc255192e15142a18cbe992f314c9b38bc117ce4cfc64b844908be4d746794c97806e4d9464b829503421dfc89c909b027a03ca9b9c0170145426e1998335232e099264bd365006e325c84d8333066a0a249b95365a6ca07229bac36521721762674c455089233a264bc0cb192d4dce9998c9c9843151c61053718b72176c17f9142a163112c31a90b0a6db095465f536786660cd4948536583a6312a98ac6a50ccd465e008801f0141435610d819e99ff16e44494cd1a1aa1762666c3df079132de2b1858a993341e41e447938f261d2c9964c298c86458a35dc1a124360d820e4cc2903921aea64bc0cf06660cd499f826d0c8a33ca649c28b0341072619a833703c20722610c6230b511aee6148c210d751e562dd8795228532463c88360991b14448334c89a0f607b2640c6a5262931f628d85e89843077c97c46bba6ca1aec61085390a6e3032610ccb70a8a308235dd3650d7630a263dc51b0bc1))) (q (q (ReplayFast.packedGroup 6 0x11646c6552f88ba116c796552d9c06075473a552b857228c2a94ca3514920ae451646198c3253eaa93c5b70b723afaa92ca55146e0ae451755239c6e352c1068ec8aa434174107905e9bf3085410e8df8a3cb479430cc85f0c314d8603b9360aa3f110422890329a47085c1058d228017013c0055253a6c6151401b9252aa3b4d8c90d9438aa3714f429b8e668aeb14e429f85452019072e2ba81caaa3307549ac511ba236150c2a28f2caa2f112473055158c6e19a2a89c20f1b015446759820f1eb1543e7ad845f1b2d54367968f2508ae3632a85c7d10fba0f2aa84cf49041e3ac2765c2f51d95541e2c385851751537e01a845f22c147ae10d91ea8c9f193ca6f55058a7a442aa80ce0b043634e279ad5012a0a3cd41cd8f28aa0b0e8c1d48f1eaa033cc4792839d1ead3ade75b9500aa07384c75a820f1ec143c6755820f1c093ab6703820f1d59410682090f11e520e6479a50419e463cbc1ce8f469d6f410475b820b1c2954067548f1b041e380a8edc72723b6479a765c11f187539066a98ecb041a3902a7fd2b3086153f62c0861aa9f71c9c1a154f99e4a383ca3fc54528fd18663938618a1e30e841d38f1e96833c0c7ab86a51eb5280e42f91e48e9308343a440e381c611ea4f2c6cb0242137425d47bd8f7a0bdc18589e48f7b280c17a8b4089b7153ca0242f985f243c43de84daa94710a4a5154f784d214a483254f582f205f40459064a9e717141f583d48f571eaca1347bf86561a0c15a825710761ec43df94f1a84e53be0b582d0a9db13ac27f54eb85f62cbaa74c197032608ca3dcc04f03711eae3dc87aaa95f0be417d89eea3e313ac8f8476d86221db295bd4af16b1409e3d192b69f6b3edc3518fba9c433ed47109026a9cf16f42f054e595ca0ad458b54e383ca073e03281ce956f19cc55b54e1880a2d32a6fc0e30869017e084805ea9bb1dd436e86aca91b013ca4654db802a008c05054d9881e140aa6bc013004202829aac00d26a95356321913a996f0e7465b54d38a9e1782a48c0db292153460fa808aa99f00dc0198dc6872b15cc1ca54cd8c8a09a238bc1350115017e02f87169f133e2473154cb86222d82a64c5492949531e00f826aa98b15cc1c652c1a9424b024f3c2f106060c144f34e9f8aca3a7aa61c237047a0c6410354b58c8a52d2a26c197032608da5adc2bf16412d1e5a38b5b094e12945a24ab7860a51323fec303060a280a3b4c7fd0ed127064e0830b156d2716181830513891c5e38b870f0e1252e2a60c2ed064124c62e283d8917724c445d830311f952fe322913aa92f01ec03c818280bb01741c8448d8d020ddca4b848ca97b171c10154bb810a060a5adcb4909462d725a3cb5f168e12a45ad54b9a2d2073aa5bc47708fa190c33954b5a93e11eaa59c8610ee152c608082ae8edb1b2c26e81210ed952be26e8b52a95b175c57d48e7a6ca0f02472c8e711ca14ba2b5c56b0b5938968a985fb0bfa3892533c1870616222c3d186b08c171474291860a8edb051c3b6915a937326e44db82f514cd26e618182f1137152ae3398f729cb7137c72d54a9a21e428aa53d2f30d9a0bfc43f86eaa52b4b4c17f811f252952962b585a8a83316f42f24ddd8c0a5062358c71d0cb21ac2551cddd087a372a4ddc31113752a3e5518a8f1526129454654a38a5e52861ac83550931527e0cc83590c9e14ba712c71329092aa615f8a04954b0a047124aa39546129c2518aa495472a8c2548aa8942716042c38a12a93b0ed492544298852451aa4dc6590dd552160859443093d378624f8de109312e0e040820296ff2e0c5bf865d15d940965d6865d15f51fee05981030ff539a636581211cb71bac3b681469c4f197c57c47fb86ee1a1c3fd4e218d4a40926d7c7090e265212367c4f30d9d36a60ab8d70822b045415746cf865a1b3a6bbcdaf1aee389c7344d719b52396c6b882811c41389e14082951c4d4b3638492cc8ff71fec1f34de1821e10d26e8cdc71ba20e746f04dd582f20aba438c86110e135de6d78d769adf37546b754998f5a0a8aa4bc17107cd52562b19358a92700dc1b2549181be060aa47c6dd0ee952362b48380a91704541565489806e0682a3fc03728fd3e266f0827d1f110b5e06f82d6a90f061c185888aa90b19bc35c548390461f12a40d2b3086951fe97794388e9300bc67d8749033d1bb6090927f0dd951f620d9030a15b42b41e5547b852a117c61c547988ca4c9aa3bd175220a092aa3ac3910172092a8acd15924e20d72a39c00106c151c602f81cc9adf39546b782811c3d51be0958135064951b62eb8b58a8d7175c5b7546982720bb2a33c063039551962eb8a56a8c71e8c35942d785ae09aaa30c42708e9517e38487130d81517638e865b0d611f9672d82751c411e1e3c387e521bd053e03d814e86ff1cdc1bf545ba86a1e448a2545986ee1232a2bc6a5207951560ac80a4a8a71c2438986b8837706ec83f5451876e01649ca544f90e6215aa26c65b057e3e62a25caa115020bdc541544980fa028aa23c0db04d1511617589ad026a029a608c2811821510e02c8390a883162c1b0541b808e069aa0ac0f1001202629f7c0cd28294f86204941a8f2b14dc9f0434f869e1e523d0c28d0f4149e69769278837f181c0df50bd8a7a42f298ac53526294f6e01a93eea6df14dc9b752f98062) (ReplayFast.packedGroup 6 0x114c22c8cf519d6426c66b467b905a207427a84ad081a33d46758cd709c3119484d40918a9a0244602440d89e6570a048c04d081a561401b94390fb61e0486c87d7105a1d8c279816f02d205d404880c30ea21d9c33d85d7106a2fa422f84e1029203b241ac29517d119eea1c87db0f0221b45f44091a72e2fa2026c5310dfe13dc279816902ea1bdcae380372b961034a1c95850fa21f6c3ee87630f021cdcae7854719e201345da8bfd10da082430a885d0eae030c33d8091041a085c41a83c7188e329c645939319b92ed65da85190a2e13dc279803b01b200a403883c719ba574604380832151013627b84f5009a01641bd8cceab9f571c67c94390fae207427a84530959572e22395caab9b46e41b155c7ab8e34142a98c22ab970d8c8dc95c989e613d431a841cab8f151c2a68c2497672eccae383a7074a33e2ae3cbb319720eac65953f7852a4fdc42d55c580724caaa0fc4f309ea18d422295c5283e1072ae2c4f30dc61114270537b80664deaae0c07f00514b0e21f8cb2976731542a685190a2e145429883a5073257046638bb3183a514402c80372b7e33ac9618365214e10e422c8bf722de33d401d80d9098600a405b90a8a58701645d985190a2e1f443ed87dd0f020f1466b83f525862fdc01d80d90052021c85452c39766146428b939717ae00e403f92c2ab7f13cc27a84470c6a56fc44155c38dc61382ae0c54719f956fe8dc841cab7b13d422084ad2b5a201c40c44b3896656ee40e87e2ab7315641b755b780f201fc1fd43c589ee13cc2db83c4ab6b10e4934534f89ee13d49a755b383b2500aad8c075078d42be3be90aeab5f050427155ad89e613d4067841eab570f1cad4c7dd1051569e06c8028a27f1a348a3480596d62d8c397913e881b13dca1c88050819561627b9584ab4b18ec12d55a3898610d42188691249556862218c38ab3f16dc1e55073809641caaced0f70a2247f2a00c03d00ae5002acdc3350d1e1c62151c67d0e260a8c0d88250a423177490855998e4e54a29c2c0892709565e03195969c3b166c2c9852e9977004465d4d61802600840514d579c3a0a5413f8da49aab35546ab839d1ac1565e2bd8390ab2b44640d1529785ba4a5aac9cd8d04ba3b9a70ecd6d05023872ac6d2b308f54096ac68e2720492dfe5bf8e2715d6196c5be53118a864c424b5d59312d625dc32e8914ab27389c4b4865b1219564605c81cc9c4f1964713558f8c96191c38c558d97322bc432d8b96ab1708c4a2a5589816a4212ac3c46123f15616a1c88050815560e2b881cc85f3095c17c558182b2435a402c8050fa918fe320863f0e31409e0c48725204e0d0aabfc185062602540a4557d8aae19e2abdc18906120d02abcc189080a031a8e1c0b3238555de2a385a8aaeb1a2c344852e8eb3102439388250eb24b9296ac18925a93ef67de8fc7088e3e7aab9c2ad230a1a4c9e8557182121a3c8c5811927a64b6aab7c68d226b0e0c89a817d07f955b62d19114a5ab4b54063556b882617f4ab4c72f0c5d559e1e883feaacb0ed48df55638dfa186aab0c467231d557e346849eaabb10b426a528d85624a32a94c5f5015e491a7afcf5b1ebe1134796519ba33654a40ec81d71bd953161c694c52ab715dc38c4b39965a2ce2aacc55906e11236253848c825703e407a8337231a060c0959224aaaf4bb4014918d00ae0942aaac013003601baaa9c18923c90d466f28d63207a40c41a89008a80f11f4a038476aaa306241a0544f8b0217d4a2792e696732d2c1788b38aa9f062439393e106811e5e2fa82470f2e53f639194fc90af136420d9032891b17cc39185810c36215c42e88150ffe1232a87c643085d54362c086b29bf337e4a87950ca3ef128c4b440c9a3ee032202ec51d00b954bea978f271ebe117c6cc554d80de014c02c83fcaa97101c978519b9e0e466c700544fa89e186aa7bc199020a0424a7b4f4f9e9e3ca42248d9aa8c7518c1a15549830a0c4c04a86ec8f5701241b641678b920f520b2c16702ca1eaaa77c7c70f861eb43db94ef0541551e38787050c5152a6a5490b2a097412c78855458e56140aaa1c5a52a831ca431740f3807e01ba076c0f3000a03b2a9fc56f076e16b2a9ec141028a362aa9dc5510bc154de22f92529e673d74799839d1e4d546ea2786aca5f314dc97c55058a8a546aa45c5d12a09485e2fb9216a1ab14fc86a44298d2210a2a33c69929154cd62bd946687c313dc1f0526585624cd23b9c4f324c906460c887728ec3033c3b0537184264dc2923c409248d54967838ef9073a3beaa90cf352a412c96a928b252a6e2d5a592c2b705862c92a9cc2b7164554de15d8b10aa533a040e98e12aa4354a4a9082bb05862c3aa90cb21056e2d226f3c3ef1bcd466e0ea8e729be3466c0ec81d71be1466e73181d31d4537de10d8df6a0bf2d0435386ab1ec5390668a8e40a0bb4174a90905f041a35026fcd50d08a611546cf4d1b83b61e2c3e34d159a2a346a695c5c507a9345610e82130432345268dcdf91a36083c6954df9843637e2830c6a32335377e70592531e45376e8308ddb08aa10f46ef55358a8e17920e5c057039554ce0bc84d0aa6313846f5c82b0fa91aee2a280370d75344e68982111bd5545ea9895171af154c6223845f1ae5466e2a0803508be466c335552daa5a3c62a97d52f1b3e)) (q (ReplayFast.packedGroup 6 0xbd48f3811f05a554f63988344a9e30a0470b54ef8a22147433c405185f60142a5dc0bd2b1e5202a2ec1ff24330204a5d40c7911e486406354278d1e1b02217c4c1085d507649a8933005143162c181daa05f0344ad2501b8e26072c15650178b820f6a696c5270a3217a2690cd21041634b2800c21d1a312a068008aa105ee2a02800c30905e62cfa7fcc19720ba23a27c0c88b289937360cd8d571f0209f46e64de18a7a14dc2a0903e99a349a48c783b10a2a3782551c43d08a6357a4cac5470bc224de28d85130b55048e0918ff8925f148428c85aa9117149c28c85e090ff14441c947fb8a36144c2d44299857e0c1432d82988f7f169488a47bb8d1e41fa3d8d1870c511ebe1f494508f5306cc58847a5805a04fc04c475d8a7e334486a4735844e4cda374c03b28560534854463d8c7a378c8038449205d18f6551845508824002168c5f70ff50b3e15b8297836639ca12dc5b90bb5050ea9e8d0b028634ca0c5c565053a075c2c6883d0f061e740dc800704b505ce02595b882d7188c2f3400b831a002a0b2c5590e79049603e90c48247406c223901680a30ad412b86830d9a1c7432d94ef0f5205943d2886f10fe222ca0e829728ba1abc37586e90066062c228853309ae05cc3dd92d305a20b3c0b6816b02de048c09285b9041e509c3df87af0f62183c2af89950b0e0754075875b0eba206c256892f0a1e1cd431e848100a124be94c892f22a624da4cac033033e1dfc89c80ea82e7196c366871d04ae0ad43d4887f0dd21bac26b868310de1abca77816511161d3c3d6942702e205cc3df860f253213f427f84010e5e031c4ca4165856a095c0b247a98f521edca7855ed8d1a1262af5c66f0cda14baad8c56f0719013602695b0abd300ec07f55d9826e5762ae0c0392b81579e2918678abcb04bc0ae55e39bd6138aaf0c73706f149fe93f86eaabbf1ca433855dd83c216c2026c40109fa13a40265227a44e0d02ae1c3f72b9e0fea026d5c7009a1cac33a54618e0e451a9c6c2b914cd4c5627a89f8a26b04e436c82e8a1b31e8c357487190e21ab21b6c3570a9e4362026c4010a061004ad895df009a13dc5c284f718f21cac9c6804dabba56c40268401079e0db4875836b09d2109c23c436d880257741e795b106da13a4a3043cf8e121c1c89a436d88020134ad895dd0e0e52841e7872f0e5616a41b643cf8a3a14841c483ce86db013439795b1080231e41b695dd0e121cac98a95c316c94c5621c931507ee0e0c1c4836b0b5256a2aeec4f52bba571c3958b9eabbb31e4aee865909ea2e8298ad3152ba95776ad884012bba577e27484fcabbb13d45c853158872463c02490f5262a12fcaee8457089633aaaeecbf7087e2fd2aedc049231d57660998028abaf43d498a55d5abaa114c227843f196a12fc65855d59966111c22c8ceb097e33d2ad4d5a919f10f3e6ee83f707fa0f3c0be91790a5d311e6238cb2a94b1c242fe86bd2949574e2b7934aab9f05ec1fa84d4a45348a419f55cb8e0e140aad8d5b1173713d42798b9aab6313dcad884012b960e0c2798b88ab9713dc27985030e0e1c2424f817d07fa2e22ae1c36d2b85571e2008502ab8733e41d28cb8ab631004281872f09e656c45b484f308122682ad8c4f3174556a62298cb8a42704e490946d58da21b542975585841221b21b8c04906e155be2a095caa7ef021c1ed53938ada1a44297538d971e19645c6437388c200fc1b94803872e4ce2205c803081542be021907ca1371fac402400389ee13cc0014c47889e32d227dc72b09f50db61b68c47009a31e401f9339231e0ec421c9393271a11849fb88192136331c8578ceaa7ef1cdc403934f2b9233129c6ccc9271a33d29c9c40109ae13f29c6d34f2b76426a98acbf908ae33d287ac44f08ba2fda86cc5c10a5d203e40795c8a15f4d3c9ad95c8988f0db462a8c790a6a311a653c031106a1fac1b0480589ee13cc03b85bb07991b0e28d85e486db01341cb83a707564ce46594369851a4c52026cc79009a152c2a8880506d234141d58cfc86d30e5c2ac854b0a220da46118cf9073e332c9a5839709e649a41b68cef08c2109c68086e3174d0db621c941f2b923404408846f0ec62fec01986c286d30e5c2ac853107560da41b6926919d610e42308cd719ea0e861e295a908190da61d583a1072e156429890d9194e30749348369198e33ac02c843908c233d45eb840d043600bc41690ae994f1564298836d807e18d41d5839706da10e46538c1ca1b30eac1d083970ab214c490f8439183a43d431a8ca7ab924364408880708de1e044318ca717ed43d6288851321ea487c67584272696331a86cc3ab283e33d2653c03327ed2016026854b0aa21004635862b194e31e4351804d21b2184c2a8854b09ee13d42008805173a2e2c5d494532add45be39b934f198d43662a88c74a13713d49c6480589ee201266ec4eb09f9329e026854b18e1324e0ec8c92976741b432f90ca809b315463c804d0a622ecc623cc4718d50f1e0aa95c480071f8439b87ef0fa20f1c0018360988f13d422986a306ba4eec2554bb588a62f5a41ac4f709e656c233dc45308b233d2026cc7917660134638409188ca45ba026c54d0a6201343e8943906ba114c60e404d900e013422395c8809b01343ee83c50a2a14c4048883506ba19ec3eb48358872) (ReplayFast.packedGroup 6 0x5483e80970cc60f2447e80750062009c1a9835507c21f6c3a68099028a04f407f806d225211c479988ba87c300c41a983550f490d266da8097002a4fb48e88663079223f4018835306aa0d241f087a59e6a0d821f0c0750fb61d343d28d96869301d4018834906aa0d647f48fdd1b7e3a549ed80cf031a47521e4cdb50a6e45040f18f56812f36d404b853d0a6e596a04bcdb506a60d547ac80972282078c79a40978b6e23f403a80311b6a145c00a8361217a1f443ed87d50e6e1f743a6884b0792567c04b809921921b2c09081850e3e41f41aa835903be3cc47a68c671cfa0f8486f565ba3a240e2a59c7eb26f94506b2d8db4923704b417248fd9b6a145c00a907d296601b46da81df11fa4504894893512363c0a8a0c517228234eaa59cdb503c640ee1a983551e6940b67ee839d1fdd36d67818db506a60d5479a8db5296614a401383551c1e3cc42a28037205a07440f0819f1cfa1ddc02785690f0606e414d829d04d23bba816c397003b007400a806e82470d4c1aa835902460e7481684472075109627a84f308495986b228952a9670d4c79253c18a8a4f02997c0fb08ed3f1e90984f09bcb1cb449a49e7a65e279a6dace0f1b6a37947e382ef0a52145c33c8653118624fc294851706a60d64b30847709ae13a44b0867312ae13cc3658121114a0614815c8a52056254c395915329b2477c4ad8949123a4524058832d020652cab30c5290a2e11c4811d2d70ce537966f289049f8f24147cf8de49f5f0d4c1ac84ef08e93e7e29485172c913796294802706a60d5c6f2828b04e23e2c811900904d650e416482d50fa2598476f4de58a52009c1a983571f5e3e7c135943905920b543e8907b1bc93ebe7b7827f1f8d37967d791431d8536d67078db506a63f54a1c87db0f023792b24c67925b219ca6f2c3531faa4d8c29485171bca3fcc33c867325ae11c46df82891f2537961a98fd526c60a2c7c94db59c1e599cb248905051e0a441418de51b6a11c47e34db5851e0a0c6da4de58a52009c28b801501fe19e46f25649920a599c46183032c91599e707890505060a441478db50a52145c07d86791f8d599601380152859598e28b8525041217a495c5661a0f6450ab2fc68f0f7d597629485170cf1246e15882bf12361eec4a2565b8a2e005483e56598a8a067ab2bc5f50be6595647b90371291594e8688362aa171c3438286bca69312e49a447b98ad21ee284cc0770b76542a241c4830975121e41b8483090e426425d565186aa0d5c2fe841307ed590646b89670b0625a26d8c3172c81368e6d18db0ac9f1c8c05884070be6160c8dd564da29a24d2b25d06720b9592694c893490eb1c1426647f9a3de1fe443a564781d2197c72d54a189d64a1a81bc60906aa0d5c05e83fea0571a34a505005a05640142239036ac8b0d541ac9378ac87078c8d65287825e4a1a841c0bd2105590682983449553282c5548a14ac7f00e48df532f861627824f3c9e113ce4cba714d1ed250a4e9a6b3cd67052236c26b3ce291af209ec6b34e2984f20a4c714563d8a9e515ab1dd58f086958e639784feac6f4bd4a21519f8632467ab1ac2ad2c6715dc34c934aac6342a40ae562f8e0e41faa68c13529a158b68a3934aac571cac36056298aee1a349a542dd8b960b741034dcd98d20ea46294d579aae3732a82c5bd0b7e1c6263dc51118f549ae2a2926a9aeb37946ba827f1b59515e303852f0b864212498d2851262515a5ffc51317fd515e318824ca5df01b499a4e5d9c9239742248d7488570a2422a93e8821f10ac08791249c9b190c21a45758aea541472685331c9549ae01b92ef06c540f6a2b9038825704ac08c4db9a4d640f46dc84531b8140f622a84571fb13e9619b80b51bd3021c0c14b3386222cca6f1cf9d087e3e926b1c21f035d35766ae8de308a637a26aec45508be40f2551caa31aba111c6b15627840607fc2e582e88b170d742b2858aac4b01b48d6562380620d82846c1592119588625f847aac3f007c05f41f38a4607cab0ec23d00fa08d29f3c22127cd1d86220876097bf0b2c5ef81eca7d315149f443958bfa0e52b0dc72b0d1a1b02a38cf4b1e86114c79151258d1a1272373c6e7224a1852897c10928e1062e31b8275031503b689780ec9123224470a82171a81045634c8114ac330eec0374e4f9dea09f46cf4dcd9b9a393a327c4bf0c9d1e4e3c99154ac2f3d946a182151d7107ce0f990d2a73715949cd4f7d88c63df2a11c3e9284502a62ab80a8ac2b4e148e283d6ac27020c1f683d6ac23147428a85a8ac1f13140b3560d807601bab05c46f0f554dde9bb83e906de0034007935f0721582689c80ecac0f155433c4f7d8c8612fc21a4da384fe0a4414a8da29b6336c413e828f1ef936c66e082771b6103260c48307012a0322a86c681094e5432835c2130bb641ac8a146ed89ba1bb2396c72d0689579e28995e6a64311b433a49e1a642279ca5789e0828b01d40a28098ac0b151c31185e0ac071164a1e5601897e4c02244c035091157fe2918434abfb147428a85aeabf7095c7b355f984ea2be2afbd23f04d957d67b98af8abe714542f055f1880e4792af7c46d2b7315548c753918a864e42ad3c2e90da619e2331c54f0cc5569601d95a6aac71c8c3e387c910e62164ab186b298771c8409084dd1875552e058954a85a7)))) (q (q (q (ReplayFast.packedGroup 6 0x4622013d64503da4b5c40b8027094a1dcc1a9890c8ee7205c3d2835300da1dca3d2c02706a6205c25281ed0ee6235c454915305824a6427e89672c8224d4207929312c5009e3d28027002a0d4c4b480ff0f4d205e40b896506a70d640f6835308ea14a428b9022902f1e9446281ed0a52145c1ab835908724a6427f893525ae1c6c382818712de13344b8867112da0c2c26f86592a3e39a23d2c1ed25ae1e944a948018be657c23d3c5290a2e0d4c1ac86711bb51e963d281ed250e14a428b83590cee253c252897312ee25ac42b47a583da0d4c1ac932e8ee71dcc4a284a512851dce25391f683db07b4294851706a60d643b9815509de319c4a747919c0251fc77c4773a9b607b2331cde308a610f47e1448f82b6120e0bc811883db07b42474299896a4eec1af41edacc213a427781ed0a2e005414c82ef20ce087c8a689350642120c33187a4890714a4011801522fa046489d91d102f253dc8a582ec853311fc2418773225224d40c3896109d2255c365812109ea11fc26b89050f221e9c32984712056477c14c88848f4f13a427787a48f2324144b085290a2e2adc4ae477388fe2454241448f891e253a3b2c22d0bd1123eb30847f03da1d942419661094a257409e81ed0eca5984251848f08aa1cb40138517002a41f407f806d1176208a247d66103da1d943968935027a1e4424782f506ae0d643d347658a52009c1a98359285e55f46ed47458e424b52247c2ef06163792243c23d046e0c54103432b8e4e186a0f6c9752cc2123c8a9896103da0954452895b2cae1c7c19589570d961d1427a84d70eca253c27788c3030a04843b984868ecb5984247915312c207b412a88a512b6595c38f832b12ae1b2c27a847f09ae10e425284f112ba20dc8c5892d123a0bbc34391b322910cae3a284f506ae0d6490984e9294224a44a788c30656047c36684a5030a25748c5928312391d1605880af2ca9123eb3081ed0533095449f84a709ae320427784e9118625744ab89612316551448e8401114a040c19686cb024206142478949206e594447b895b0bea02bc38f8298891f06143438103065a1b2c09084a309ea02c41bb87730e8a1cfc3e58887102e20043b2848f07ce034431d86f52c9a0c2ca438d0f111243840a4802d24c9320649f84a3129d319e33c8dda92eb0ca4b2641edac8a07b44a9433f9fda10f47ec41ed867e59140f6848392c2120c4ba84a5129d25d6241895d118624b63968935129e20dca508f9f120a0c1482a48378cbe2412241c4ef11850cfe2419661094a24544a7848303da1a74274833f08e220dc8948934922b24141888960867f14a428b833e8907591424189528f4f3f1c49644838f4e07b424189350e5a25723d3d64503da1e9c274895d12c2255c48a865308e22414396893523be221648e82b11109208e1aa8359104524562748de5106f04f43d247a7827a1e443d3894e904736ec2408dbc8f4f009c00a835908721e9c21e80ff1b791e9e1a98359088211547e9479186a60d541ac8fd309023f423b8c3290ee61f2c8fa448386160c0c48a429989e605dc3b888371046120a0f6d645120a319c29480270a2e07b4b3289650cf2320469d8da7052a388a0f6c5290a2e07b434e8299067f19cc8be429982ae230c48281ed05320ce4b26429981ca0bbc26b8935057e1c940c3833f0f8e1f2c3d3876b053222243c889749113061c0908146910b135c687888511121eb43e69223290e13bc4624d0f8d961c84375479186ae0d6490984ed064107b64828c670a52009c6da826903da25bc34791df08e24b6a0f6c529004e09ac16a82c906aa352433181ed1b7e1e446888d1f1912351c1448d0e9a3f0d541ab8dcf05123e9a688cebd0512360a3c8c35306aa3e6c1448dc283db145c292835306ae0d6424081ed1a22391c6b98e571a3e37ec1cd913d0f221f3a688c35306ae0d641448d111b8a375c6448d849a9314a4013826b05aa0b241a9835706b235246ac8481203e357c7308edb1912400a6acc35306aa0d5c80a8d591ff6395476c8c8980ea00bc2a2820d0b7632241b24d4986a60d541ab8d491b7e150c1458fa71a8e3af47cd8075287a08342dd8c8999121f426dfc3551c0d352628b852506a60d5c1ac848103da0a2c7238e571a3e37ec2a0913d287a1e4672f87d120f64e648a141ed86a60d5c1ac8fad1c6635247608f9d00ea08342dd81ed07361e44a1c4db5920a0d541ac89531b7e369c2388e23051636d2711c35506b23e1c2408f829c3f061494a4dbf86aa0d6469d8da7051236d67b484811ed9369e1aa83591c46120470f4d3b86aa0d646d584811b4d325e0e993e89903477c1344c678872009c1a9801506b2319ca168dda98cf10e4b2e479f828a025c3cf8e0e814f029c95c48fdaa22383a3d2c4d706a60d6427888c312ae258423d8187024247d407292588f3f3acc1068d3a8f0b00dc2a2925b0845198e238966487c31514a4443c98a8a40bc64b948882470a74091902e86931afc57c4145812e082428b801520cd048e3cf87850f71025e1a98f25012e0d5c79d4097828a0f246da809711fa14a40138517002a0d5483e906723a2074411682231e2a048c3e887d320f61cec1a4914305920b2c1358eee86933b5476e8ec319023b7a091c031287a048c1b041459b6a025c00a86631e2a0d246da91d10a2e) (ReplayFast.packedGroup 6 0x324e00a9186990b00548694c81802a439a086c0150219319e00a9064822700540894029802a00a2297c0150a5d31862c092e6879f103c1e794d8988318c4b0a8d2b2b1130fe00a90950b9657aa61dd4f11bfd205e0c9819523351d1e0198637102d095e3a3874b20f61dfc8aa82572195305e1a596230062474a5f9c5832ac50646066863703212f4e2d18ab78d1a44521a7c515069d24be390892e8f3f113c3cf478588861e12195c5f50655279e19c89e692ef0bbc6b34975807e58624b9c30b187525160c9894492e31c8ca86496f8a72324a4b6c1892b3125a6058957884bf04c412f493b806e5962217c64b085d24e6017939092671504b0149258a7256ca491c18929f5247e0ef959c826704ccaae4913875e4dda025c04b2ab124160268bf291f3013463048f7809a32ba479c04d19c923c60268ce291df013464248ed809a30fa475c04d182d23960268bd291c7013467348e1809a334a46ec04d19bd23660268cc291af013467048c7802a08fc47a918c869f1474a5a418f831e0d3a462c2f1295d22e68e29476916f5424705482783121d3c2f591010f92223c37a83428ddb349c1058d16867b1004aa242438f920d0a08ac1150412064c0cb8d2d1d6d090617882b12bf50456120939f0afe065408a824311ea14ac0cc85190a4e14848c2806d11be226447280af0eb223bc2d288f105720d5446141158482064c28c8527032e08d49cf8115067a53a489486ed29ae241447c46ed8a5606640c98519295504561208243273e064c0cb823529d20654985808d03a223d40cc801b0a42209c77b86ed04e239d4786829d26c61ddc3c187b91e1e0edc1c98f15022a248c48c8721074a482c44e46ed8326380a121c2412252238c1218197032608d4376912911f624ec2958519127219cc32d8f1c904f066477246ed8a32149c9cf833d8b4a1782166c04d1941090e89488e3225224ec166824312490b36a74890529ad090e17d88fa8483090448e86ec84830cf489488f50332065447188f31192238439082f711ae06cc46f811511d613d444c81892aa21f2c3e188f5065e06640ca81971cea3aa477281b30486090416688df25e605dc33e94b08ddb064c0cb88c4867b0cf446e896d124606640cb82e5025a231c47a81b3225224ec0ca8e750606244219ec199032e0b940969129067a1bb445c830511691e6e3cd8826916300c499646eda25206640cb82e5025a0cf40c9830b11ee238a19ed12911ea22c419e81b30dda2322458c199032e0b9409682e70d8a25b42928193122e237c48f88b7030e1374489433d832a064c6f781991d0e065c73782e5025a0b9c3628525059244a419e86ed11da0acc74446ed8332065c172812d0a4a233446c88b10e42061c3764913987625a491648ed8332065c172812d116a065c0cc82e70d8a44a447689131266061c91649138a4a13744aa48ed832a064c89482c90a4a06640cb82e70d8a0b940968e6f1d0e37bc489833d91c6232447688b3056e13740c38c3b067a48ac017827f0a8656548aa496d833206540cb82e705ca1c346ea496b823e591a4b4c5d1011a08ea4b3c199032a461248ec01b0026247248ac08d12292596085955e92c7178c82e49619dd60b2c758495d8e4255ea4adc0b125a9255e7478fcb03aa38da04bc189012d254e2c091da929f02c446149498586160c1a9493f8a561464b2448f991f6244417b88f890030624400492f85ee554247ac8f5032a065c97691170e1224fc27f8193111624bc4a2d44d1ff124fe47a8195032e445c49f4943876a127a49fd4d70326222c7c08ff8926b13c427f492f8326065c9b58d60925b149c28c85e50326065c6b0905c9253064c0cb905c923b454c03746ed8326065c11a82330ba2023437649158ba25132486c4e909fd24160cc81970632246a47bd4d70465235e0ca8e7491ab24bc8cd48c5911608d2292c1390a49230e39292d491771cac96b84630d711bc601f8cd08ddf1bc437986ee90270ddc3fb881307ce1bf4a2c425f84be0bb2454c57103c245aa3d0c0350a821e82452c46d2321221e30f86250c7d221670784411c19215e2b2853903aa163241cc68b0af90cf639093b7067920de1828a009047005436986d71c39002e2b4800a902f09fc988479f88a610fc7ff4671889e113421d90028287050c69e465d88265512294c2ff15c914960cc81970db20bb228fc187030a228228bc01502fa02dc05d95a502310d4e3938838828b151c2f04097a7c253ea013c54106c5008e2d281e4803b0efcaa24015802a009c7814015804e0d4c00e80970a2e05141cb80972a8a105c01380230a4a005481b820301461e7a28bc5a52076051600e806d127d007604b80270e5600740a29545077e1b0446a8df10d1e147a20dc7dd26c10d66194812118810d5e18b8344814f197415f9026812f029c4a780970a52145c053867112ba25844ab865906ae106cb304357804e0d648184097812e0d5c1ac921312510d5639795c6812f25744b085290a2e029c338802706aa0d6404b94a1129e255c32c8817094251f44a94097812e230a40bc95d12c224740288904812f008c00a813d0142009c04b81452cc51e9e6918d128f4b1c8ca2747739d4e38041078f08814f009c1a985290a2e19cc28b801520ce009c0118525012e3ebc2f480a686a7082404b41ed85fe)) (q (ReplayFast.packedGroup 6 0x47b488292ee927f17d4a7e4827856e06cc413493d866a04240c1492d8e561a3c3dd81e10d8124ae6d18d851ad5249e69592c092430b54887491d8026525c0208cd30141246627492a1122f1c1c27f49158922130426187190b3e379a45ac4df1169244632c84df0ddd243e08581189213118ca8747558a6a1d52480c20920e523ee2a2940891d31554ab048df8a82469246dc471264d235605885f3248d2346096831702b523364648a8a91970a54a9b48c9a8d62daa45fc13905d60ba4318949f2425067629f819c916b1c74a4d48b39f1a0462457cd130d7922b629a8667276a1632455c6a722c1229e02b81e123f5228e3518481173d106e20d87769143147428a85ac913f14542d5489d8a8230421b4c637053a4fbc84483688cef147433b489b843651fa44cc46d2635225e2a7867e90c710f493547f987461fe240bc2152795122606684888ff312043b4935b262518662a282890c311e9e2b885ac8f3b143485e40ed806a03b23b4c48121bd19fe2e182270bc519a601793108c73150c13f95148c33524c90d83e08bef14dc01a83648913122485345679a120f82295c2c31835149e01995188a4b15048cc94928a3f00e49b9806e8a33005c0374411801a4dca14fc68b0d121c4c68892ea848f1a3c3dd86c10ae247f2122c609066e52ea0f4c65f09be1baa0c7c7a71cde34941068dee823f18dc29d86e50b7219a4431907b0f3a2f7a062c0b701763342059d0992871008635183a906ba1f5c3e988510e7641d2009c90100264bd40104051852a3682011c68d0d79004e02880130a321484011939f00da16a2011c193032a235444b401380a2004c0cc918b00462272028c199032a46148a680130166063c03680c48047014401181990326047a0c7ca2b00a1031605985210a3216a447a823f0326538a059c0130332064c0ca92c72316008c059806d03ca01442bf80c5023f0a7477a828b1bfd031647a891712421d6448c40b380264b1c011819923160cf447a80af022a0bbc06281b3122e24840c480b30bea07a4893861925e2085446f40c591ea02bc08a82ef119a236c0c480b30bea07a4893861925e2085446440238332064c0ca802281670af415888ca80a306640c980259e16380413f8ee2802701440098025004217f42d2954308221da2009c0510036004c468881700de168c0124051927e14642958673022a4b1c028409fa3d203ec2414051a9ae3e0419340258a56146433940239ce237b413f8e848043008c4ac88a30042251c20291531279008e01088a3080e251a010c0230042027c02888a3004a006c00981e92839027e01188e90c1a24b2028c02300a2045404f831b062e23a447a895f239e249a04fc60d013e535c7c0409f8c1a064c28c80210a4e065c009809f12c622ca028c8f5004617d40c780c5114e227c457871f0166226c4b3889d00a24b1c45640b3823e23d405984f7022a0bbc0cc81950a3e22841a087cb0f86427c88092f30202091c33e829f055e2272062c18f0046061412280950189091612288e883d323d405785f5022a0bbc0f44245a29a0912280cd9f1b0e09fc6b24245804a006c0108013283a045401182ef11ea02bc2fa81e9aaa62454978418f92be008c29288f50bea063c0f480af22ce23a20f4c71f022a0bbc47a88ab11321b2c26e85d7236a410a0c7c0230e3e149416488f50bea0454177832f04120c5428f81e9114e22ac45084f70166048436584dd24560d043fc85d50f961f0c3e087ff22021dd48db9217048a159c0c741e9804a006c010801303d250720c7c639031d07a647a871f022a0bbc495402392b207a40c981950a0224242fb8023123917de44d88f50bee13dc45a818512220454177832f15f21c741a38327064223ec10482c90a4a47d448787cb0f861f1436584dd24561f043ff91010eea2184375853b097a485c12285670cfe063a280c52b0a32140433988bf128b1054aa248bf8a0214642958673123a16943b4c193032a0794aaa45018332006c0c985190a42004c2808d71082a535c1b783911aae35bc3b485272c0a25123b4cd77073a24f2280c72f022a0bbc47a80250036148400980e501fe454c1c884ff09ae13a423288a3015e4de44a88947117e24f44aa83770bee04840c283e70ed2051a0f4c1e912b2228c08a893f0636064c29381951a5a23ec6b0944d123a1404b0281e48a0304540cc81931b5214026b0c72f24420452696c95f11ea04541778721125755443e58757104924a61458af883d33584696892911d1031647a80c503d21d5c495885d208537162a486788b3f01846ec45978b3e165c2974dbf89ba55226dec2bf03120d4a6ddcd1f02b936d604485cd0405369e1358f729b0b390c1408e1a9b0702ec014496b8d9a25aa6b3c07d28211ee62cd88230daa04ea16fc2df06411e1ea2986288b2311948b2458f8f0e1ee22b9c5910a0a163a095c5732ab5005600a812a9abf0054a2b4d59802a58f26a4c015251107ce00a81f29a8f0054ad24d3d802a57aa69dc0152b811b5600a86d49a5700549c947b1802a1ec2693c0152bb1348e00a95569a3f00549264d13802a55d2688c0152421339e00a94f499cb00549274ce3802a3772670c0151f09337e00a9278837f00540df4cd3802a4892668c0152549181e00a8606998700549364caf802a464a650c0152149) (ReplayFast.packedGroup 6 0x86c3ae40e181c2568a672c19919c9440e6c48ef91c02232c785420d9aca36041068d0a8a4f15942934c938bbe004c6888c930af91ea655d87a9146d42ce5ab8b590cb22d3a0e2d0b3038a527a6dbc28f052236da813d0271e2944067fc80d724193ace7028f2b043634d2131cd651b3a086c68541318262098a703d17b1c351e3e7038f148187030c3ab878e9c0f3d647778f5b023e3aca6f6ce071c1237b470580771be935be6c68e0504fa3b9a295c0131add0aee2958b1305762d72878c081010a42a2877cf251b2e383c4658f5a8f1b11ec23e84ed086d1d1e7968ee71c0a1d1c6c642438f1a090a28cc00f0a31439e8128f0aa1c32c8c1678b4ea1a70454669815a9fff3ffc0ca82a8a17f42fc863d0c7057e410c52a50c7946e0b045ab50bf9446410c57050ad846e342410350a5a99627b284fd3d10a2a41f2684c23705aa08f25adc4d50b2234224aac95505622d6a84cd58f0939422610f94c0a0d7155439e506794b654ac51c4263822a098c175506596ae196c5ac505b8392074c60150558e521af27eec01f026a4f8a599ce7503ae3c6256ac7212451098e0fb826305d114a62948ad4918b23145994dfd8a46172c2b6c56d0e3135be6498fdc9a53089c8d04c3b958206cc5904aa5939a2b7c1858aec942f0c1450b4a899a52519a543d25d03c929de5528718936f29dc4db8a68937f039461d49bb937e26ec5444a859ade0e6c6ab4a7f8582410c543439f9bfa0e7c79883991e490f5e04383d694c729fc54282cf14c5410e15e82c315f126de18589b6937f0c1418189bea07b24f416b9184a077146c291869b21dd272e0958f84821b05e4045810c93930c344e5830913b10bce179830713913f9e17581311ae20b9a7d1c137026a1b6a157c335021a00a40c180df055d3b2e69393f69d1709a4a1b4e6d8e4a3b2a72cca3f20762af2716ce8b1c5a07547d141cb8bfe072a720cd13183537f67978f2307363d0a6adce0b1cf2074c77f4d4d8666060a1cfc3a5073e3c7a690c0d32b1934767368dec842339046908211042e37f264ccd5b1cb2085c7f342199a3a08646a646778a2219da1bec28b27d101de2dd807707be32641be503b83662c621a6cc670052034c08c400b869a002a81bc2171a9540be10c821b1a8940ae77b8e0104323c22516ca21146a0ac45164df7978231cc10d8c029a53565c9474d19aa46346410a8df69a3334641078d28950343c4795456d8ada1a6a17ec20915022cbc17e8b589a6f34fc69a839d1a6d409e7ac82191c1d27be619820b18050c36180830d061e27ba376d2730dda085c1088df4874f3d5c1d38f24a047082499b9022912322447018d3304363c6a811cc33254e2f0280fc5370a663caa80ac0351ac9401e1d58f28a00758a41ff4fff8d260aaa7fdc69324193fe60be81189fe705f405c960d02313fb601c806e9fc3124438c4fdd8b9e14ba36bc6d70da6165a359c7230d6539ae2a08545291639aa7b6c2ed0da63db27ecc07f07fd3f5e38987090d793f4e2b791789fa30ccc38c8d75a1de35d27d7c70d1f5d3f1e85f945c9f87344c35c4e5f83ca015c0f291150e2a397a7d7c5cf0d253eb606d8d709f4f1b64a344f9f8aae1afa7cec54f110e19e27cdc95f05d93e5631f91309f27563c8b147878e521e1a7c5c1ff0402003c28990669f0f18fc89d4f858b3e0e4a7c1d049038d3e06341938c9edf1a4c38c42d98e1a0b64155405b80b60732691c0171a45386671c8e19050235a2732d1690399394e2df8d758da614ba691c00d1a452a9692186950a5d28ae6ba8a2b154a3992725c523040939167298e450746392a729c3a90736394a7b6c6d70a5d3da695d903c9e67010ca244e8fa566458a34bc12b07211a4e34b86930a5d23d611f88f5066e07ec16d8e8e89a7349c26945c98b921c62731cd5d200d39467318e49073a394276fc0391acd3b6e2e1852e8d9f17cc3674b0fa7ce144c8814955961e0ad45a4406180c2255276cc081017d3ac67588ed91fee1a9c7f74ed98d4a1aac7f94ed5806239a2761cec31fae0e8c7e84ec387360ea47f040f1a32a03c275ec06d22413ac67cc8f950d463e4a0c5c6a50a6a062a756d5050bd10a9e0d881c9247e0a9ca82852e9d1f319c0c14d238032348a744c151030539be14493189b673e6414a8db284c7098c2974e698a6e5102721c28d1c853986394945f0c5d397e2d287292296597ca5c40a3a92e028a72bd1150d7e153c6894e559a3e060a719c0d70051377609086cb24fd30ee6ee8c3a9c470a241468e169c3b0a247054e1b98ce0462706ce1720b63d926fdd5011e91378e0a08de30efd37be7058d39042e3c426f2c7070e2618b26f1c02d22721d2ca0a475b819e4fcc240940f0eb5377614a8e4e9bb73ab479b4dd98a8600cc9d64dd7a57a3c226eac1130935373e01793829b5356ec2554da3903a12aa6d0cd3d115d36162db90ac963b0ae458e4d779a72382c1068eb09ae348fc13447b9a0fe1eec2b685ae8037006400d80170b261ee26b0c5b920d5346e68d83429a5b209c4b44d25853a431a684c6d509a5306e19988230e31304670789631b2d2f7e887861d221128ae6ba829504fa3e2a4b3c28304e23b924b1c27d05123dba4afc135026200a24acc6bd0d1209a24aac49724cd24760208117292e2474050814b230125462a3933a928f))) (q (q (ReplayFast.packedGroup 6 0x419a985c17b0302272a800cb4316da0afc5734f93965a005c00c900096bf3ac4afa4ad195f22b8c15c8ad096532ca41588b5e8d271a4c83f4a99964a312a053ca6d153e260c54c8a83014e2a5a56fcb4316ca265c5b68b67014e2b9a565c3331f26484a4aac95515f22b2c15c8adea5df49049774fc797063f1a1c6c38d071e146c9b64fd98b8a022a50bc68b26150c3e1878a05142e282a552c0791fb108566ce8d81042a342a4f9c9f315494d7e9af8ea6a6d700c49ba535f806216e49ba535ba1720d82086c17d02194cf60418182861f0c3c51e83011451059e4d693a502cd0bf617e944a861f0c3c1848a1ea133525c0504fbd8cc63ef2695cfd30a5e34ac84c519d8c7e4ca2510c07f03f2173a4f6c04323390b061608a3514420afc52447bd8f7a27b299bd60b09fd4bb600c92eca65f16145554a4792fa28d45208801148d125624a8e8ea65b188c8a84f6b82aa0292793d49104d138c67938a5a947338c47b54a319a8a2be2513ca3114720ac4513406180c20ffa8bcc10b251e45e40e64c3f832e30fa861c32711213e160cb804100fa4c7463390c29c7715bc7c242c1a0862d241608ade94ff410c53f8a68863b2244936831c9a8b413c6a28e3b1e3930fe61f8f96a63f1a248bb531185d64cf2978c60925e14c2e3468392a5e302f412952efa46614ba976c0170276412281bd5931e593f2e29b853d1f952d2e2e385cb212919ae3358b4b206e38da817d46d16a9400609d859e9b471f5c3518da28cd72d2c81790008ccb19ac28386649b7f175c38f8dbe9f771f2442c8f7e9c633eec13f8e309f2f1adc31f8dc495ab1be456a4f7f8bae185a724c2751bfd36ce6d98e2a9c770a2c7014dc7a92209aa6a2d04f1ded2d2e6a28e2b04363e5a59fd46514a52cc6a758b5885e30bc41828b3e93db27b459882ff16c127ce4f98b4b062227a259ccdc71c9209f47bf49f3860a0c0c4f94b2da5da0e4a576cb2d16722bb22c7c4810b1d34564c9840716993266a8281448c4f534401442199932086410d821d1c75084668a8210872b0e543134977a5de2b844e7830b15f519a631b8668925725dc49552ef906e2d6418889ea906f0c0c41b49ed8f7a27b2976d12d02554b9e9c29086a4ff11f493f847a9a4f349c26a4d1d9a3a3a0a964c28f26c54a9e71191a396822be27d7c7131f5d394628891a28bf7362c78e82811dc915f62fd857c9c8b39147284a858e56509a515ca8514552a4e5068a930b062a42952c54f2a0a178a91dc5392476067a94ad50529a54a2629183d49dd3363c1398ee8a50f0b5c13582e104714a0ea6686451a9b037c06d8d4d04cd388e7118e011b120a5478551b5a36a541c529858114a949fe2618436a4f3362478582811dc5499e1479266a4e7205c753526da0ba0b54448526784fa3b92932cb850e4e256a92ece0324d63c3292dc6751eb5493e3228678a00f0a241398dfe874f401c1d34f9f807a46747cf90f6a49b3c0c77c924388aa3622915ce011b1209f477145c9ac4211f22e2c5c50b91472610491c8a45300fcaf74431897e10c28dbd1b7006a00c4685522597fe534a911ca4b14a6101c4bf4e239c463594910c28b1b3d387670e8d92a437579ca695217ab363992803d217200e3c8a90bc3a506270ea47a3430786260c1c57240e381ae038a908c4311ea5482e684826aa3ef0a5498f49bf866a1a3ca824747a2361d1c280c9bf0a0139fe73f8f46977300dc5dc51e98df248b28eec39b1dd147561f4935f28854426a8285e09edf0cd47b74e71a2c63d4a686c4f1221211ea3d0cd0d1e523d8c6cd87a11de1122622f84888a5b471429690829a1b075c7388e771af61e8474245ad8a36144c2d64bb9805e00cc68647478e8e30e41b28e17177237fa8e9c8a9162a0f028e7d385226a4da28e4cdb520b9227e28e889ea063110c81851999e16362422f8ef89ebf3d5473d81d71e9d39ee6bd8e77089239ea7aacef91b1211247804f1f914e3c7a793cf5f1e4e3c9422c8f549e4f114c2278f26910b22146b24e7f9cf23cbc77587f91e81384673f8f5d03aa384282fd1991e512d0682f8b411e0e1a8c78551c199c60ff28dbcd35005a363235dce030d763c328daca3f16da160c5b551b38e1a1c3c2be51a593fa160c4ff4f1f9bda547478f8f211cee3c8c03b8eaaa33339dc0ea8e04a32b2e5c526858317291b0e28886c287333bfc77c8e731df63a9c1cc8efca3273be4a8e8e00a323534c2e18232a11b148caf94c1b88fa11ec274843691734cd42bd88b892d71ca460d4369851a0da2244c2810911047e13d811e85f70bec4b540a7894a029a0f4c31103d10d660c383589abf454cb1b4d598026357a4ddc0131ab126e6a568a6c85e70bcc4dc430d861a26ea1ccc39900ed0bce18082f2844b08948464fad82fe3eb249fc409127d251e2bd89468f43117c3d04c618e4631826a4d2ed1a9107ce28981f2891b100c24648178062205a1a7c523069d06fe00981be990b004c642509f808e427a82dd05b18953cce1108f32961f0884587518d806e4b228c4c3b12381461e20391dc8da30edcae941338da204ca8bec4bf08c2144c1ed801f0a2a10d2102c2d50a2a087c28994c7040945a600980288ee313743b846e78e3e1b9a1acc4f306b1459e1889646a28304b4ad351278e265292882c72323911e4e10a87928ebb) (ReplayFast.packedGroup 6 0x1c5e8e3805b049919b68a985bd8262179a1c3c00d00320e1a23ac4551b250a9ea388dde826301b409883bf2a8a04c48a9899484bf0a9c349413184be1afc8a9854f026208c411380132676486c96b84712821097e12f9153244a07ca12fc25f0262454c113822d0026416c8cd85030e0e1c242de85110a3654ec23a45bd80d6019c8fe81cd225e3f8490680d7023111d61e091d3266a22e40e2900a85b33d1c70581d91dfd097e0989153045a0eec12f922523460b647118b4101f6055c71842d98262454c8a692252346103c1dd840100d608c4113822d05de1744009832105b211d42de8fa709e24ea427f94110e0a03fc06a82ec8b7b4ff47114475866601ac03384750b8227841ea8ecb2152172223ad41101ee3344463871685b3261c5a093a484bf4534098806b00ce454c1188227045a004c8cd8c7b22d644bc8fe801506420b6412f8029118e04d45544229a3fa4db497b41f396822952098c06d0261060673a87f91e1d04c6098917f22a611d40f9921b01f603f40c041f388ea01ac098917f22a6004c72981818a9e004c8468c7b0bc248940f98f27137e4edc8c54131a2a611d490d847522a64894098846d25ad04c623a915322fe44a4912866d0872153c0099191045231ec29791fd0b7a16fc3dd81312116470407d8117123a1c543858180a38344a410483971ca64bfc294909524b946468bf9153232211d28bfd2fb08e935ce21e8d72a26b2d046728af888eb454c23a42a7854e3fea23ad13508e943c68788cd0a26b55141df86bea04701ac8c74e439ffa390c7b98333247d3a7604191c0943b287451482f7143d2cf617f8b3c9d2f15942b18e97087a3a726eec59b1bb93ed67da94a29ffb4924142475583ae1d520b3c63102cd084e1da91d4823f084c08f4df788e219d22e3d0231bed09262e382489c6706647194f27832e3b6a72fc71d29b92d6e36a8b5a9c83169472f4dfd8b8e37f26eec7291c8122fe26e8ddc8eb711043ad42a783320a9a36cc6d9117d2cce22a917e83230a040c84771830e1dc22f7cb331ded07160e294668a1f17bc2f8850e9c870a145198f72870f0e1c9c840218a6a114c010452da06244d42964497892e060a71cd2e725e136de9428b8307f111d623a85e69b670254536424984922e0a6bccffd267a405a6b5d3d1146604245c047558d4a1d526b4c8c70c0f181c8424d59918e35624b0c9611e2111d623a80131ad208bc79392b49ad3351457c806d132a2d0261bcafb15c20bdc56c42859ad230dc1428e431ad50a1614382851af135a66d98db71c720a4c6b452b5a2f64ad482bc06b2053019c0144fb58e0e4dca793c06d2765394e0358e069c4338847da86a70d5640a26e0ce5305d533969fb93e6986f0a24141828b1b8104c6134813104cd130623284c088eb44a40368995211a004c793870700ce01ac9d78c3709fa33fc1da924b19ca004ca138cd108ea415c887941ca84f03fc8b280d7088a3dcc5784f2780da265484684ff00ce01ac9d78c37802630dc672c11902fa05fc0848c671e4e507261bc013284e334407b941d04d209ac61b8ce5123a08caa0ecf73264a5072a13c0ff09e2035c89a8f73283b14a47588af8a82b4cec6735411823201ac673540f808e50aaa04cef71e1609ec77153f7a7de367c1428f1ca7df0a1c1468d8aa7cf3bdc78582931b114f8ea4882648ffb1ff457c4d159a2a2d5295bd2b713d54f861c2860507ed4f6e1fd83f90c0a0e4a0f9c5e118f642340f995911ab103ce02b80f2a7972e344d284071751338e6c18ce307f54ede11980a1232e415c13553b5818a0fea9d6d207064106f60de8cdea74b2d5c5d4880117194e7e2c78f40a7333c643518f1ca05b03646ea4ec39d8640b47ea539388f6038c874928f18354976a96925ca2b3158c29b91588303060446282df189d4e466c183fc9bcf37e46f3538d9e5249ac709538786660992877c7090a05379e9c390ee874f01641da8de686270e9c18953878a024e1c57c86a31e5a494c70b53879e52366c7b1889d1de10b7e190833305bd347e3da94971a3e435a9c1cc5318d20ea463743139e860c4c7915211802200ec908537580ba33da985cd651872363216fc18305be1c6202ed1c500ba565c28894749fa73f4caaf9576a40b1fec0a25109918e092a690cd210f194296871942b2c3e03fa72cce59236a3a02260d58f0981261e4c3897aa06713e48845031a38a4e148414c8584f2499c6ff405da38a565c642805d04954026874847a9fc3231c84249e7a28e1c5480549e181064e1a462c331066614a23fec7fd214914a629489e113ce2312294c9e70a5227826c1c0b71b05272ea4895f6930f268c4c99205130d19c6217930b1396130ca7f414d829a060a260c09109823f843384cf388a610f4679479fa52228cc32689ac85c7060c1718dc68ce3563c8b244458f3e19c480484590889402633890312011217e42f94faa017042c24e90058e0e4dd23cfd0050f3e402c21e9032a6ef160c30b53758e1a1c4c53b485f90be185a495c47b21d224aa9b9c70d0e261c5453b4ffd8b824fda6a6cd4d04d13e969788b15210511162228ffc95533e940454a7f94fe2aa29add35b0bb14db6288851b0a3a4f447fd50678daa1352005c63b00150ad615a8ad1057e0ac45934b61a9ca2d8215acad116260ad45ae42bb8576)) (q (ReplayFast.packedGroup 6 0x53ba71dcf8323362cfc5118de99e123bcc1388e14970304b46f4495988da581a411cb6f16860c14573452d8a5a4b5a36bc013198514b60ab86d70a591e7e096879f05c91b5e07c80f5025a0ccc00987bb127a41244638d831db2229c8a589ac8a5b055c07c80f5025a0ccc00986d71b062e043da8c6722c60ba448d9053264a5364387914b1c7614b236bc013025a055c41191630dad208e394882305d241444ac48239046452a36bc12d00260ba4aa2914b0dae105a8b1d05104d2192496d4fd18e524c7c7e8424987ee09241fc4de9a5060bb224bc4970e31371e1428af88c4f0654a488de90c4e371a6f4c19529220a946f48028835706ac88250dd8c6a4fc2844c7250586518a833d14b28be485a82cc17d1ef9028e0be80390145401680284989f5f16fc2f44a9986620cd454c410d821a3ebc15648df88be237a822c6bf181540ee2a595da9fdb0edc8df4ee983a6500a50fc1e100ae3fb23aed073026205ca2c4c4bf2709142686a875d0ef214242c449b18072053c8e549af935e0c441858a1e935f26bc18289b094ef29dc774502ba092560a427c0752876213c91a4fd99ada3972744cc671d112c4e098823c944f2c4c5134fc58e4a1aba7dfca7f14de2be44c0894f14d137ae6f583649f433c2469892731df13e4603a811c9f1f00bc9a890a6829305b4060814880c305f40304f7d807604627b7c4950305391e21c916308892d7e389963307fd28c62f385470aa6391c312854f146200ec8a68b5f09fe055c6a28f4f8d7e468a5afc6bf27fa0c9c1838b5e9463391c07d85470aa6153c35f8f4f2a7a0c1c7588a309e9f0d1c1934e4b860e3ac23c6c119121e1e32723c5470aa6153c6b9c6bf254d35b66b684551ae535b672384411ad937f601e81e3237d33ce2b68a9699373d3c9c64c8f8c4654d25e2c4fd09fe1cbc20b4b479ca64de2594c28f1ded2c760d89284960b0c9c1838ef695a311c496b4a15942a248a078c637019a03c2409c0b12246204c3a74a8f863247fa515c3b32729099e1328267003e392a36cd09523390476018811d24690cae501832a8d3708dcb0e81f50641194682c8fa11f7e10f47e2442f802e003c86e433fa5663df2191c33f0b4e16948a891bd0e5e13fc3118347002616742ca860d03c610bc328852f0b6a1b5434d8157022e078403493fd05520c8c62985c70db237dc67946d9856a326c9b58bc4864740ec6fe823706451a6e2ce80130b2a14bc2d2811902f205f40bf810500aa042403480290d3637f47ec46d5a2c6459406ec0dd023119468a8833f0e5e13fc31086512b1e05fc08c8069235119462d385a522a246f419f872f09fe18841a3859d0daa1c54388817f023201a46fb815727fa194236ac523002618fc91f8ffb0daa2e5c331895515f2128c59446d5968e1b545b284a717211b56252866309522c72217c5a70b4a45448de81e3067e1cbc27f862125ea56c4009859d0b2a10bc29786d925fe18fcac7923f1ea628ac28086d494572be45158b7c8db31cbc27f8159232e4112217c159232e41148cb852322c6004c08c81792b8a419c278433f8b4e16948a886230e5e004c2ce8595067e14bc0f1842f0db201f484492ff023204246fe46d9846a3adc547433f802616942d3872f0b2a4544311859d2322148c8de84ff0c424bd4ad8834703a2078c19f842f02aa0a1497f8af92b1e3d4c36acaeb094e2c12217c23d11222a3a19fc4f10db21b542948f6f1ffa2be4647842f067e40ac3318f8f1c563e441cd926a867f2be4353833f15a1323e65486a7191d46462d28674a2173944abb50a7805e067a751cb6b132e101c5b140118022006403740bf80a602fa74fcea31d3e4062844d0b709fd14b61ff852d239d2cfe59f8a0e823f047c78c4f81900e107a2b6d0251c190b465668aef15e60b44558442fab1e10bc2b6487f90fe0dba690c461231d2a6e5d685d71751136654b8a9b09b22a82089c47d1d12044c69048a39e263c547878f1911463c72751c5630ad23a8a7a6d089064d06e62b281b89e77334c08c489f913e4ca2798c4a91f01298e29f91eb21a928465318a1080173c9473e8f3b1dde3cc47a68d971eb214f42db80cd001540c67878f0d07363c52807c8cd1e352d6e5ad84f0a01b128c57940e1a5d203849bc4ee982560e4a750d1b70e8d3a6677f8f4703ae39e2589d303057a0acc589411f9d6a3d8c7788f291ec2366c22f811e9aff35fc75084491d3139ae735910a86e315541b84dc1822a370250cca19147e292c51782d1149d378615e82b314f526de71490308bb748ac6088d6f07363ba2299cde10a66403c29d900c8a6714cc29a9010861b14ec2ed90b9214d0c1e186830691f7362c7018f0d11f63b92183c307136d284e15482ab0af247f2506ca1314192a4e8da8f0694272a4c509932ea2ff4b14784418f94da288c5588acd0366063a845c4c707ad402e386870525493b2e6338cd10231394e9d394430d2a451a50ac5812ac5283650a8a13141938c63b0877e89cf05042734ddf82f20c9c19082ed032e07d46334d718aaa4ce2598c60f291d2aa67968eab1dce047c79542f185e22cc2510c03921311e36082878c93c328840fc823888eb3c8c23a8f42939327bc627427784ee361a4dfc53706b90c1e18389c8932b0c2491649879b16499c70148b9a70e35c23fcc0410145) (q (ReplayFast.packedGroup 6 0x15ec843851b024e05dc24381e5236a42fc78341778c0a0fdc01c8714824f1cbc1ca40eb8a224f8499c93e10c0a0fdc1fd80b724aa421c093856f0a36144497a91130626178c07589f320ba0c9c8258a90824f181428d8db517060fea075c605024e03acadb925481d7049c1c280eb0c0a146c0bb83fb17062a2c82e803d191905de075812707ea0e141c5851b0a2241340bb870b21a505de6da800f2c962a2a093c56f0c5623e41c483850aee0e2c2bd80eb0a3a1d1c3b183f5040e007c04483d104720c6418d8997157a2d9c5b58b6916de2b9c59a826b16860cbc05785f50d96049c38f892f03124a343e58b1902ee0404968420796ce18ac28d8b6b157a17d41ed904d0a42081c18c831b16de2b9c59a8b430e3e1b3494684eb16321b4c15747638e8e0e241c2838b01d618141fd817b016e15bc31588f9132e2af45b38b6b065e17d4103831906362dbc59a8b430e3e24bc36687c30eea1a04aa28b6c840f18ac5b5851b298608e40ad904b040e011c7198db110451d1e30295b7036e148404e8e1a8e2b0e142b7857b0c0a0794aa6470b8e16515427e470b81d618141fd8db5070a1c2c82e8a8a8e1718141fd851b0e1613ac1ed470b8a2248f430283fb0a3657941ed46d3813a2a3c023904d02b903ae942857b2551002601683610fb61d8c08e800901d5182e9a684bf0a46584ca4045db802600fc02c887f07e2042c68f440b8c260f7c9c0840b109114b603a90d51b0a16dc10d8f8f09ba298a284c07f002600e474495c48a0312045bb44ed84e23bd221ac3e9181110be51f8997157a2d0c58c882710490f362e084bf286253cc00f84352c761454312933a878f514caa04371852a159a1abcce917cd058e0b189bc80b705f4155805a85973b9478e82751ded0a1e1438348849f502413782871de908d6175824f0da628ca0dbc91d0197023411a837118a6032c0db8c03079a10bc1e382cb1ed610ba165cc0d045e313c63b8c49186631cc62d854105961b946b041b786ae066c0468371019608d4199870b066a1c5463484ff02aa3ff40db92db15f21a9c625435786ae31a4104837118a6066c11a8c7720b6114c9e0448981b251e20dbcca91dea072464e829d036d0f36115835686e30dc41e681ad20b510be38584fe879b1c2c27f83cd08de465c99343cd846a0cc41b88c7706660cd40a98c4f2522287413d8c4886e301b43859336846b08d48e88371072e0c5c9c14371846a46b419a833100da4c5c4aa8c4a846b312c1b88235066a0cc498b8b2486e30dc411a870b2a8a13fc21790b686e32a6411ac235263a0cd482881c906660d5c6258c331892313c165829d13de29e21abc33102a60c9a11ac1d1041201b418b8c53180608d421c93c0858f01fc1094235839206c40f2870b09fe1524036831718a607441048c0312761df43d987770fba0cd482881c9216205541e3835727ea42dc11a8071265a105c2f08c5709e20f742da869d096e0f3464a82c719050d5e3858502862f11cc1b8429995f22b4c15c8ae4849f0b94937826103fb14bc0e1c1c30d2506860f186be82bf00ac18f40ed8026057c0b1807b025200e4814401daa8a0ed40368119020e25d4009806b18ce0414085817d003a1afca2f91df072e1a7496380ed041204c404d8cdf25f64a0c97b8237236e20e48cd81f929f234f43c88c29144e326c4428e971b4a4d62076c01d0d7e01b401591df262e004c08c806b18ce03b4963831e81db498408c810702fa123c2f3807d049e3adc8cd8a0e805714b408c852d0342477c096950b1fae00ac176872b1f5900ae29681a12a160d5c18b8fd723be0a644548a47220e0414085817d00261a7492b82d501da003c015806b007e01a40fe8729265a164c2cd896b1fa21a243c68acb24221d1c5138dd683fb16b4128820281db14b40d0950b06ae0b5452392571fae0a6408586d1220e0b2409e80130d3a319c0fe8ddd261a54d4280911b1bf246dc3a3903725723834131848923ba03b21abca47091e495c4d641a1853214b408c8a47220e042c36891df115204140be86b706ae15242bf812d0666004c34e928325b2579ca779141185219e49a18f6d1f2e495c28484ed03a201a42d291b718ce23d42f180710112002c2ed8f55110a39ec31e8da50a7e06843be87b3058e3b9c22a8d868bb7182c2ed8b07131a2b8c3ac8ab48c172a345758b4516360ac46eb450982161b440be80130b460efc0358c6711ea02246db860a89db228428c85ff04050a6629691df06661a7408c945f0d7e452c0be805502162e04523925709da23442478729222a0b5431f868b167200ac03580692696073414c866f1e4e18a214cc1191f1a25649e6860d020a042c6138c290a1254947aa8f0314860a647164509944e14245168df11aaa35b2284ce451aaa14245114d5583a607646bf4b398a5a04648ef86bf229605f45c08a4728be13b4394801318ce07f472b86288a1315d431e8da51f123a7c59c8e5d299e14246aa8e689b4b35b414482711b4a10f46d54a4780260c648cf917b013a319a276c52d23be1afc8a5811902fa2e0492b848f112e4f3416a82ef1f1a2344085945f025a0ccc7c1806b007e01a471d82511c5245ac79a94ef119a13b478492c5136e291a7c1c52d0232477c35f914b02fa2e0492b848f112e4f3416a812d066623d471d94e325b2) (ReplayFast.packedGroup 6 0x14d437742f58b0e422215dcce128a50a5e15d8a5b164e0a5c56242cb9faa3fc444d8e3c84db0194034895e849f587486b823c8403093c16541ff9e8e158c79741c994460c7c59f85e70392497c16a8de88393179c59f8a0f0392448482e41c9944644dc0a98e151b3a0a243b9419f8ab2411a0bfc4a51a0d032e09893b88133312c0658c6f261a0262065c333066a032c6249333019631249b38be7267e318c0e481d70aca026463b85350d4a0a3431a90dd089621ac4568781072e24940b98c028197032c97f81c9053a075c2bf81b1066a05fc60181e504e2286a0bfc0992c4a0c5a065c57f18ee4bf435295f8813302643ae8bc08133312c04c857f066a0cc4065817f262e25520bfc17f0196067c63b96251896032c0cf8c7726ba312404c8c530a6e2f9c13980cd166631a20cfcc530062312c04c85370392062c3aa8c49108a4cfc9b387d906ae0d8a0bfcc530062023404c81c91896075c60185c727ba1de439d87988197373404cc38502fe314c0e48333066a0cdc6378c4f18664da462d8099245e4c7410081ff18e62f04291801f04da312456e821d06660cd41988a7914f60bd417b884e81330cdc199936918b6314c10492ff01962f0401880750a4204f404c874b0efe4744629905b033d14864628c4e870b4bfc0f3817f18a60cc4065879d20b627246018bc1127601cc3bf874b246a04f429041ed80ca01a4014417f82fe4bfa0cfc93b180505fe19b817f03da31cc1c28c3301962f04629879d1806151482d80310b8e067c3bf874b116204f41998331064107b6629879d1806151482d80cb1782171c0728333066e0cc40f68c3326d2316c9878f8e83db1514018819f0efe1f648a2889b0ef6212c3a5877720f61d240f688b08f3b47446374799a73a31a23afc53722551d7606592fe83db06143af943522aa22c412d84df0e3e07b495f92e48e6309d4982411380fe12fc9a6860b2c26148c08946618dca4182265c187158d04a609484cb2bfe41322c5caa91e1914861998529189d0eae398852086ff14dc2c54217a9321e6210acef71a8a380c4b3828927a6362a106cd2300dd082e200954515f1069e0d3875d1aca154401f93b9261a4c8c1d888a51a42365c1cb8d9b0872363c6cf8d950d4614d4240820b03a2210a105c5630b1a48ec41e800106fd069e0d389011ac9069e2a881a71a160114ac58d671b16082c6c041a78336023410b820d2716362a010cd97075636341d4853108a6008443487d906b900860d385531b3a365c35183ab1b1a114c1d48857042a010c3308205004208ac89b8d810dc607446cc8159064a47641648d91287e1f443e9907b0e76450c2eb85728cc3069c1d58d8d1b2e114c2a98d9d0d46209a10ac1a70aa636746cb86a30756363422983a90a62342c8db82151b161b9410e879d0cc108561d58d8d034e154c6ce8d9708a6342c8a287db0e9a46dc42b8255040a00846c082150dc644f440b8e1f19f5215e1d58d8d1b2e114c29886a30ca6361c982827524f100860d382051b020eac6c68d9708a614c42a98d9d0d46198431a8d95221e0b2489e8d0b226e074401048278ca6362c3728ce50cc914b613580db81b604620d3cd970d460eac6c68453075235948c687d30e76215c0d38d7a875715446ce85551b2e367c35183ab0776364c309857f0c561afc5d443ab8ab235941d581d103aa03cc6bd43ab8756365c2aa8d9f0aa236742ac8d650a222f9c4138d990dc62dbc1d18d8f1226510c6c8852d0bb6342a1d5c5511b3a15fc6c9862b0c262dac1d58d96904f49a42a88d9d0afe365c4138d930c56184c1d58b6a904f15542ac85311b3e11846ca86350872365c35188271c46199a413c5551b3e365c35185591aca15446ce853117ce21ac43287810e764354685858d104e363a2c6c563074616320d3c1a706b6194c6fc8d97075223420d3c1df007a247c0d393af1b3a08fc442857f1b2e362432984530d7e2be49f7822b043e342ca2d8d8091a322146b2918d0fae207425a8d969087210c0d68d64908746246cb8d8f0ac6221429a84b5103a210c2c681d91b1122163518d968ec31d849cb4373a2fa0dca0b3c0d727fa4f440ab81671b0635aa424c155232e236a413c3af2126144490f88232695147e14a803301de4c6484e81d10efa561428f4823877611849bc85db168d14061cd85008ff308aca2a47618efe00cc14a87608f670a540198e3110d91e469968e568a5b14fc296478d8a7a43223b1c537196d1c4606587f885c71c441714747819642aa030c71300c11cd605b95668c0f0edc6fe41c7839a14740ca85110c0e071a38ac0cb21810c76104831c8e1714f49ad4703822a4bba369c3331fcd037e06f92868c5f004c6b4462da65a3f4a171c64d05c518161778c84892b05f424a42f185e230da2f1c68b0d811486317932d0c590a7e14f87be893707d436b4487865a1c74341870287ef477c4aa43d5a432080a1cac10b144109763ed825d0f0237fc77993971a5d0e460248469234d0e2e1ed8e9d07a90e264d78a3d14520c0c4da43858b86089c39a8fc6865f28fc5b691b50b620b0c78342af893a126c2bb8390840f3bdc78c81d91c0505de0bb87270e422eaa0bbcb550e3e2d62075d54501d5049e21c8e7081d718141fb856f01d655a463d40eb81d64f8430283f707160fec05b83890ade)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43b407d890f013e1c1438481190072041c0828ecb1a7647c4a0383bb178a21fc5524a7789de19d24aecfbb12b929d6450868920a929ce0858f7d080529be51e8d4685eb062417a40e182160fa41f680e1030529ae535830106122c22535caa7060a29c2531c65b1f99132e39290d90995296e986805703c9014670c8e4f04fe0142367caeb16362df45a28b7116f22dec59b86830e4a1b3a4c6c98d160e2b8caa58afc944b553c5124a438162461caa5807507c9075e0eb81d303b23a920ebce6703ae37ca1cac97b13ea101c4fe409981320e52305c0990c15208e04c88228227026408945db8132176a1e6c0990799125e04c84968daf026436b450981321422313c0990c4d28f604c95d0946702647b74a2d81324862051c0990145288604c8a76943b02648e64a1b81324012507c09920cd26c604c89b09413026481546d981321b6219fc099067d27be04c940e93bf02649f149db813243c24e5c0991af1272604c90988ce3026433849c7813240ca260c0990981053604c814c9383026485249b58132272a4d5c0991a5526a604c8f9292cf02648ce4495813212524acc099165924be04c8c98923b02647cb491581324bb2480c099187d23d604c8b4a91cf026480548db81323a3a2e2c0990b89234604c9294918b02647ce434d81320d32456c0991f29229604c8f868d2f026434b489d8132399244dc0991229221e04c8eac8b3f02642cf412b813204aa442c099110d219604c963090af0264a82484f813258ea421c0992bed1ba604c86e8904f0264a7f48178132525a3fcc0992b1d18fe04c863e8f7b0264a6247b58132472a3d8c09925011e8604c942a8f3b02643da4799813242a23c3c09923011de604c909481a70264069471981321c620c1c09903051d7695084272a651d2e09893e48e932be45358a7514de123453942419d6e282c5048a050482281a3a2c09903c20044135942103962282377c03b27f9057e0af832688570ea421545efa3161a3c39592d72ae2477c35e8a8504c211c46e2427b9df234c477e85ef1e0d09e613c827b1b3d17be29b8f908b8f1c346ba45798132330a0dec00f003e06f22b1c06d082d061e0c28187132514cea928f5516c914b62e18521946217a224ec09924320d32201c0991ca90f562048403133506f60de8d48871b16dc38543838e5e24321a5d06515c1058e2bc86c0828722440a18162862b0fa41c640f38152074407942e18aa219b499c42cf877613f2100c9c1155902a6054919a804300846cd40a9815200f40e881ad275e4bec89082cf00ce3e7c5a08af905c2093410f81f119ca38cc10042e1872e4534389907f164a3be47848f031e16114c25a93bb287d0b3e0e8803d015244840d6914d237e0044884821f03de17bc79a8aec815307440d681d122420f5401e81d105c208ac10f822d0152559416786bf1e6a0c548c283830a663c1c7398f0b1df234c47718f091d4e06342b2834b00620d8431b85b923610e0e0e8914d16490c560e8822d043e08ac01e909f01ae0b2418a831901fe10e485f9182859f074401e80a908020b841ea852120fa145435f8b411bf20b3c4d58ac5015e14b418a8b5d1762410c3a242cfaaca4e4a054c3d5007a074424e80a90a4241f428a86bf06262d046fc8b6d07820e0c5cb80e3183502a624e82e1043e0f54054803d03a2045c35f8b41221a14542b1806f2a9a4ab4167456380ce004c8a6850309fa1c1c382815720fe0c845198f9a893b026474c82e107aa02a401e81d10ac6045c35f8b41221a26a428888e70a0613f43838157093a119485245639d320f54054803d03a241f428886bf168226a448788e685c30f542e381d10bde0f5401e82e10ac50b3e74c81d100ce01644d4954d2082406c5a48ac1059e2c822b1d1290d7e2d043de8297213e126a170c1d107aa1afc5a0856305c2126e1008af885c3026406b93af04720b8424d456387aa158a2e3c1b70ac733947a7444b813200f40098297036e045c669921904710a5e0098e068153074497d81d101524574315844b25c200f4ab2924b2ada41fcaa38b0f036e0d1c2908df916820a5c071847d08f60d3c93f87f92621112e0e880a922ba0f543c3803d0c565594970907f068e54847398f35168230ea1eac1d125f502a60e8803d07aa02a422592fb0a4307443d08f0b1df23624771889d072e46fc79a444ba30a0d1c30691ad16821afc9d7941b15f22c9410482011df234c4784821f26bd02a60e89185068e00f421c80a9235a1afc22585210aa64b8431595652496151636a8b251f7914860e8910c8897074428a910c8153148405486431ebd02a60e8803d0152155c21c80130896577c09887b08a431e848cc444b887200f40e88013237e37e42ab80a92bbe1ec468890e519250f560e892fb089637e41ea444ba75e4434970851520fe28ca1eac1d121ee074497d86bf16820d1c2a992e120fe402414b40218042367a004c14100110e1610e911c86af10f49f442358132152499694d329ce16fc84a9224832733dc8519174822346b4322905103260444347913a832719149e891ad277e011c2ab819312be08d2124d2a91b6a092219bc53d192221f219ad3df0eed0cce3118950866302641ea431186620c44564830b15a50c461888303162d0cc64ed89c7060a277a17bc7c910b21f1443085d50c2a) (ReplayFast.packedGroup 6 0x29c04e8296814f0054589800a802b002c8a985bd002a03ec0968711014e058408280f92532457c17e889109b23c5a07cc105014e00540968711016e03ec00591530b7a03e42f79129112240945418a6d15420c1478e40f9802a03e407a812d029a231c0098d83020a1c4405380b70016019c03692f71db235140c740a7802a002c053806d2835029e00a81572532002c8a9812d09fe1c1c96b84fd0e2202dc07d85bd1286029a096c117002902de00a80f901ea03ec00591530b7a1fcc9df86752bce4b5c01585ef02ae0f8c39682fd022e055c0aa813d029a231c198905d1d523b946998f0d1e36380c53e825711610056082815102b602dc277812d00564b1c17e831f002904b68a680b709de056c0a881050016454c2de8df919e6056400a828514d62b8a05bc15b02a204140059153253213f4076847d081e0c7c6fc812d02ba023471180b682b7002c8a9801d013e19d20a8c00b22a6054400e8a77059d054600582cf020a13bc0a8802b258e0bf418f8d8b1e3a3c54142845715e105460d0815b02a205e20d0c4eb09de002c1dd95cb0de1054600583670a9614542888129020a454c2de8151014610440ac9449127a35340e691290152246c1204179801613bc08291530b7a029c27792af2225056e27790230015029e2b680a6825301b400541059d7a002a05bcb0915c626341848a70802b36e41428af0801f1cbc314400b825213bc53d801310fe002c0be8053016e046400a8ed901f205540ab806f2252003c082815b05e201bc4d6879f0e1a4f24119415ba74e40c456f410580260a7c967400f801605f408c801300a604a40ab912901f201bc43f84ef02aa005405b8ed9001e2b7caa292cf0b4a1afc9df88c504222a2a007c00b02fa0464029812902ae44a407c806f10fe13bc05b93a714f6003c33a810505fa40c2082c00b00a605f408c80f900de04a40ab8013002a02dc76c817b14f626b43cf923312361c34382864d20fe4f2428181fd114e28c42ad400f80564b3c2d282fd1d85002e0948651080604640bc810502b60684523800f00de453443f800b274e042427584ef104e29ec09e8013039206bc14f867507ee2dfc78541af85de04a427584ef14f64b3c36786751ea5068609486510806046408281a1001e01bc8a6887f00164e9c08484eb09de209c53d813d03922d947a98f55035e255472092ce83930e7c79a84f9082e0c8c2d286210c46078c4b383512572383c6cb947b1e4904160d081290ca2003c0378403023204140098029229a21fc00593a7021213bc53d8159013601f40e484f9082e100404681f11e6a40c419185a50c42078c4b3904f05a107c65b18b4316de265c54580b10e420c2490441c98252056453d850322a21c142f39445073e0bf480741a18252194400784030232041400980290016068403e9425238e4b320d0c00b025213ac6208651080604640828013001e00a40848ce703e2068427c84170a5a17fc84888a90c510686005812909d6003c32884030232453443f93a7020a0424277882714f6551428187091a9222a4299904112a9003e8a6812910fe002c9d3865108060464084817914f6003c034803902b606840e4954522a20e7c1978b42839313e420b9091238e22a48668d29252d068609486510806046400584eb007a01a48a6887f274e0424277882714f64bdc0d09151080210bc0e48a4d21c22b0a0e4cfd91eaa39ec0e98a4f094628620d0c06925ee29ec20b92cf073e16c472c400b825219442018119021205e427584ef10fe209c53d92f50016003c0348039007a056c4db81a1270a4a7416e806127b613e438c8601298652f20d0c4eb136e4bdc8a684ef034201849ed84f9039208dc90d892f1ae507262f3905d142207247ec8f5503a639ea0d0d2f707b6405c8e4851b0b5a08dc508934b1e6a0f4a005d2f5025219442018119021213ac277887f104e29ec09e800b2226551428193db0e1214249c283fd269631ec33b8f53056a3e82005c12909f21944037840302320414009802900e24bd4084817909d613bc43f882714f622cc01589df12b20aec1a2815b21f60c7c0d0887b270a087c03083ff0d82017c2bf8a8d119a3f644b18bb9201a002a466cac3169e26743ac8b9487a7233431e41a1825219442018119020a004c0148a7b25ea13e4459802b09d621fc4ac84ef05760d1467383d302f2056c037831f034208da547cdc307463722546cb6515ce258e7aa8fd91b4a09c44b18dac8343004c8e881a1034a3204360434582b2026c1a282fd1e3640c446648b3825213e487d81290ca2100c08c8a7b09d613bc43f882714ee3d4c20092f502120ad454646518026003400b8107029a386a094ca7b002613fc94c963909fa4b5c5e287070e12100404f88b3001a005c02c806500ae386c974812920fe2c943288a8c91672f1405b84ff0e121c1494c801314e6100c08c88b3021204148b880391a7600a41ff809b00fa4d2c28e8e8a8807004c07c8117080502de009817d00a602dc79d4a8d97222d945a78b97172a26742538a1494f7027c934473581f61eaa094c0f9002603d46c183ff01f64ec4094873518ce060a53cc59f071d25465a78b4309462d4215dd21b211a0aec35f895107fd21fe27584ef0026042c48780f501f21ba40298d83055e024428e86912909027e00984ef175e)) (q (ReplayFast.packedGroup 6 0x13dc27a8b9101c22e121b3cb99084e2e82119c15718f20cbc0bc8c5509ee4df43f8880d2b921f74423881d0fea1e043a685b70a761bfc0b481750dee13d4119960b06ce086c9cb8dcf2196435483685d917ee196c92384aa86cf05cc60c831988c249a2119c4f726fa1fc4416840d18d9087609e839082af05e463c843906ce055c33d95d70f5632d20abc439065e05e463c823302ae0874b0580d9079a32b427083190862191c92543cd887213dc2db937d0fba211c1e68c0f285e0e1464f43cda6fa1fd43c0853b04362eca10ec43902ae087422b926917d9087627b8cb30096582c1b98c1d17ee335c19a939682af10e4229845f17ee036410e835b0a7613dc27c815720da335c25f94f3109d055e21c84f70dca197c6518157285e13c460e95d521960cd466b421d8436087460e942f194508ceada82330062114cadf8cea876713dc27a948c86cf31e40bc844f08b210e487a87ab19650d4603a84f709e656ac168434589ea0e8c3518da9269d0cbe0a88c7485e31ebc66742e398f2114c27a839b277a009a0bcc15102f20eec65e803119fa054463c816b05e105e61dd83bf02f10ad627a84ac82f331e415a8cb902f256a417142b5872e31e41978031056a447c0b5916f0fa10cbe63c839709ea0ed46558cb3269e1a8c259431987d2575494484e085fb095c88f42f1877e3412171c40f059f13dc27984f5170e2e242138b84856b05e41cb8c790a82329c018815109ee13cc1d982e3004e0b3c3eb8d0519b620b420683e9056a3402171cc7909ee13cc229867b19ae12fc1f48b88859f31e42a08ca70062054427b84f3004e09043eb8cfd19ae20b420683e919ea0ad625f8b8882f30e5c63c80312ade0544678911f0fa21cdc0bc8cc5076633bc0b58cea82f30e5c9a783bf19dd05ae229824082bb30f44028cac82a319b40b593b902f2057463c83051462054462a85410cf60a7c5eb818f17b6188c15a8cbf220e2eea15ac7d10fba2014178418f89ea1a8c1d484ab277626fa0a8c17918f205749dc816b060a28c415a82e305fa0aec4438319031e2fb465982cf065e10e421f8cb10ff2164424a86950c5a3c9c65c815118790b3e65983a3059d0cbe27b84f5066230f440287f10fda20743ef84ab269e0de434e8cb90aba30820c7c319060a28c42a0818f17ae114c1cd832f100a2efc198c5c30bd10cbe27b84f50fda1f743ef87d106374ffc1bd430591ca23dc18288d6863332ac6638bcf060b1504229829e85fb4ee462a817905c628c415d8c7902ba4ee415a816b05fa13044438577031e2f5455195c910161fbc9f588051e4e2efa17ecbed031e2eda171c6250bcd0aee30f9418831f150414f845318d505ae0c788e118f205e40ae8bd1277232b40188cd708a609040b542b5a772063c0bc815d18f20aec5e1802d056a32b422f8cd7048313d412042b598f205740bc818f27722f0c15d8535056a3152168c4f32b5d0aee15d84f505c60b445e88bdb0a8e188c64793890ff62efc34e880517ae1fc440e84ae85e34e245df42d185c60b440b5c16b19b50b8e22f845719650b461678541053d0b3e0b58cb88577239447088f70a820ad622f829e831f063c47c42ab8d460ea4255427b89e624cc22c9530831f17040bc8c8f18f228c42f28c7118d6189435180131f8609ec1d4818e853f20d43f5943c8523150401391610fa6142c41f427b89ee104c5ba4233a58632c20bcc15d18f204c40bc8bc3046631aa12cc39d004e095e868934e8467088c61a88f909ea05cc62a85410062114c1198c5d066631c4120c3a91b46009a119d09b287905e60ae817918f1085e32788ee83fb18cc27041f78efe072641784e4834f1e04418417982622f0c0bc8c04831f4ee462a41798a8600bc104818f18da069c62a81c902f24d8a0e4c8f90eee1dfc3ee87d9106a0d9462e8439088e0f3463241a78aa243acac381a718d61ecc632418f831e31542a891f921d610e45f4886d052a378a0c7c459187205e61458c4c82bb063c1178c0518f208c4628829111f23b7c61a820902f21d2c0ae8c5518e24d8c2a387770fba201499d8c5c835f1cac01141a1836e243a0c7c5e702f33b7c63c88f90c4630d4638815d02c3002c052415d845e1d2c1188c0518aa314401b88670eee1cdc3ee880518ba10d462c815b873a4d3a0aad60f09f21a5a0a8d34f20f220120a6c031223d04be38682e3055504b63fb882107ce1be425d4129a28e492c39592d711365512082c6f716b213cc5a984f516a21bec0b781690016042c4f58919169e459c57040f9842e223a07ac2590d8e4a2a04fc1f70475027644892571d6d020e98680a8803b26e457b40158dc6113c31c400b803a53b4097870523e2027c041800b01ea1b5a005c00b22a60074a76872b02521c148f88cdd081e027c04183d9126e005404e8bff0a260c6409784eb09a2443c104839721ee0eec6f3409f803a04bc27594ed0e0a13448f8800b19ba103c3ce809f0daa148c87e8864803b002c00a8209013a0c6c094801d09fa4b5c85f80f902a60e5c09e806708060eec1df961304f503e6009806700d636ec04d8e1a803b02740ab81190016454c04e8157002a13bc07c81290636042400e80a7964a439a00ec00b22a602740ab801c813b002c033809d002a454c2de844a813b029c0db809c81f3007433a409d802a) (ReplayFast.packedGroup 6 0xe846098cc1052a5714332813d039221a20c7c1b711f200b4834815118f213cc6828bfb1a021b8c1d08cdb02ca4a7cae28c2302bb082409e81f710d903b60db847911f200b48348c7901da33bc675834507761cf4662851110464d2a076c1b711f200b48348c792b92202440d83bb02ca1cf4298818f01da2fec0ae8c22831f2fdc60e815d819e147a076c4f50d4612ba016c013005a23e400a815118f213cc0ae8bcd197a32d4371818f074232b403f929f042657141048cab027a06cc2728bed105220c439b8781076621b46158c0f280208ac07641b389e604f40a584e50f0e20a43ee880702ae57246a38cb0831f057401681b282bb00b463c867b02b905ae02a80530e2905760c7802d02ba05ac0db8bf882d705440168d0311f231e401a802f19b201fc1098cc904b234041df8a1f185e0ecc39b87d111be0e6c67a415d831e054463c81fd006a057401c816b1a0a33f41718ccf0c0e3fb461281d106e105ae63c803502ba05440b58cfc83fb063c0db8be8834f181c5f7418f98f2150401688f9002a05445ee8bd908b210340d38829105a00dc39b87dd0fae2eec1e2835d17a20e5ca008bbd07662f5c5e7818f0f5e2f6a0d9cc4718f105762a0815c834f31e42a0801502a22f745ec815d9bd610320abc07f00fa0572016c02d18a9012e27b84f5073612b440c881d0e6e1f5c18d402d98f200b402581b701e2055c22983a9073631740db8151034e2ff45fd8bef005e181c01b8be2834f054401a802f18e9055e0a88c7919fa2fdc66b803508be00ba078c00b2b89012e0168c7901e2012c22f8113836e2fda025c15101e233f447c802d002600e463c81b717ee00d4ab7802f19d6012c66b40f1805a06dc0788c7908a605445fe811317e20f143f5943e822731e422988f9005a004c01c807f2b8a084c0898bef08f62fd46ea83450a020efc5fd40f198f2114c27a93bd11bd012e08995c4805b23e400a815118f22f745e6802d176e00d422f802f17a22f5c1208bdb009612fc2c494f32c262efc3d780f1179e2eec1cd820f119503c62a688f9002a13cc1df860703c62f3ca0087b907362ef41298b1f148a06cc55f404b802a31e45e68bb7006a117c0a88bdd005e2f4447c847b01c100be1e287eb110500b600a802d17762f5c00a8c7908a600bc5ea815117ba14ec5e386a70516012c3e887d70fba21441e2866703fa2f42025c01518f200dc229815111062f72017c037002a05445ee95bf18f100b600a802d17aa005463c91d117b62f5c22395c91012206c27a82aa805b119410e8c79002a05445ee8bc90dca2e6400a8bb518f100560ab8c7902a2238c0d388dd005e23c4371827b11ee00b44828469002a23ac2ac95da805b005447586e304f623dc22e84e7105a213424588ed005a0a4c839821f059900b622e835111c21b8c273882d109a122c47680890b9a20bc4348141005a14ec44a80f10a1a23bc449838504124e3c166401591ae069c46e844f081a20c4416882f0f02213443489390916005416688ed124223ba017c15718f2054447188d70a7600bc47b803108a60d940c787d711e6207410b804b11d5085e01788f708a600c429d83650fb61e04046830511c2069c46e93972196241413f8465042d012e22984f5095a0e6c30388d8805f069c46e84f709ea0dcc23088e10b6e4df43f887dd103a211c01788eb00960e5c1c282cd043a241422b84ac843b0364a17402f89ee4df43fa87810e9a069c46e802f04364e5c9a3821d1209069e0d388f7283e23c446b823308de24143b088eb02e60e5cade4233834e23dc46b843f2b92202440d84f524d20e5c25641a7806256fa0abcc79065e069c01895bf02ae31920bcc4f709e62da45c4839b07d233120abc157034e31e4197853b053e05e41198367079a2fc42328b6519ae00c429d83650fb61e0414f818f19b60e6c660803b0c0e46fc60a81d1043624ea1e6c4f3097e0b3c5c98b6907d211945f7839b17ed0d9e018853b06ca1f5c416840d0fb61e043e8873720f60d9c865893904fe3294643910f12420b248aa8c44846731e41978157034e00c429d83650fae20b420687db0f021f4439b8179272e0d9c63c832f02f2055c0d382330dca00c429d83650fae20b4206829f18ba13cc25f82cf17260fa4277841313f62e8c1e6816b04b2331a1e6c04d0dfe1bec27986f723b6186c0828855258e21845d2915b15e908ce018853b06ca1f6c3c093970fae20b420687d10e6e13cc1198367097e2e9a1b3cc1f19ea063c68083198c0e500466483b3185d08ce29d829f19ae00c429d83650fb61e049cb829f182a063c8e88cda834f0f3462a8157065e05e463c817306320f4c0d38be317f21b8c2068831105a20bc3c0884d10d224e424586391b162f944908bea834f31e41978157046631540bc8173079a0c641e981a706ce33d44898cc9068a4c34680436782ae0cbc63c84f50dc61034418882d0f0221349cb848b18020d9c9c241a7982a33645f8840d034e4e5a1e9c4690f550f3662a823302ae0cbc0bc8c79079a3354ae4881110161e04415840d19b2582c0b98bf1272e30521e6cc5502f20f34934891307a64ac4383890c87a705e40ab832f18f213dc27a8b8702e613d42098b67133e1bfc0b481750dee13d45d08b91173a1b8c274924719da307c40790d4879b2e6c489937881c3))) (q (q (ReplayFast.packedGroup 6 0x5e40708bc302ba00c427b84f309ea10f41cd813f083e10740aac0070a0e594c1bd413f82ba05e4070839b020a10f45e1803109ee13d4404880d0fbe1f5c9d18378820b05e4070801511f202dc082815502ce05745fa8ceb08aa03b41cd8cef077e152409f417991f202dc082816f89f20fa4845960f0b3e0ed434b40e1802a23e405b810502aa059c5e1815d00622fbc66380e1198a11540c78cca82ab12fcb09833e81c305740b38bef08aa038447c80150a9204fc20795bd059e331209fc10509e604fc1208b78827f041405b801509ea13a425f894104662dda070c0b711f204140b3815d072e05545f78455027e13a4070413f82ba059c05b88f9072e04140aa8bef08aa08d2082c0b702ce23e40ae810517ee04fc1d4839b17f61ebc5f7413f827e069c2798b68827f059c0828bf7027e02dc47c815d02de2fec1998bfd0a7a05e40258bee82f302dc47c83e902f105be0ae8167020a2fdc0d3813f016e23e427b84f5075205bc5b28bef041e0fa45b9410591f205e4209810482f304fc0b3815d06b613dc5c282cf08ed04160d380b711f2105c1f492e902f24a64082816709ea2e6c5ce82ab042627e20d3c13f016e23e427b84f5081e2e141678305170d05e60d381f7002a23e40bc80b683ef04fc5e1815d006213cc6818cfd1a0a07dcaf181b2834f04fc05b88f902ba13cc1998d0319fa07dc271882d0fae1f3c1cd82f0827f057409f81a708b633d20d3c13f02ce2fda0b7c15d0a6e2f0c018839d04ae0d8209fc16702de057205bc16702ba02dc635813f02df11542268bf8827f2f0c05b816f106a1f743e887ed0fbe1fc44168c6b02ce0574018813f06be32fc1cb839b0436069c5f1421b86a20c6410d416f98d602dc0b3815d178613cc66c8bf102de0504271882d0fae1f3c2fb8cbf0736336c60a8607198104fe0ae8bc3053e14dc0b38d0105a22fea05bcc6b016e13a426b816702ba2f0c09f88350fba1f4497c821d08aa2fa210ecbc302ba23e401880150ca61bfc37d84f7005e2e145cc86e708262e5209fc0b709d2059c15584d717860054329804d0df605a40ba86f717e205bc4fb8b99027e1bac850899c80c3018408c40b7816e087411ac8f902ba013437f84f709e605a40ba86f717262e24209840f04822e8c4d083a92375087605b8bc302ba00c400a8cd7005e0a7c67e8537046a33e205bcbc302ba00c400a84f304b205bc10e8209016e27ea0b7c16702ba05bc5f84259827a10e427842139786013437f8141027e332412c91da83ef059c5e18bfd0282340a0ccc39b18d505be22a8cd681a341c4068416789ee13cc0cc8b890332002c0b380150df613dc0b781690dee07dc4fa8b85171e459c57741f788e211ac43a890c8333059c00a81f7042611c42358198842707dc47c840f02ce002c00a82130cea04a634681288427039400a86530df605bc0b486f709ea2f845c893151742484c59e8e5a83ef23e4207841302ce2f0c00a9301173644fc9bc914707e21c1c27f847118ae084c2798b9316d22e9425481f718390666266820f0e0a09ea0b3c19902ce0bf400a431b8016438a17ed2d70ce906660b388f9002a11ac0cc82fd060b13dc279830507d22e24107c90d0e0e083a182c91709310bf647c804d0dfe13dc27a9299170e2e745cd8b51081e4b745b3827b0e0a1cac8318b9f262a14a44a9427b921a2e6a0ccc1672c7105e62e084ff0a9e18942f0416791f20054238960103320fac1f4840f082605e413d816682f3005447c84f90c7e05e466382591b8a33e20bcc15d11f213e400a80e1087a05e466284c504b21b646774167802a23e40cc83eb09f218fcb00847102ce371417e419981ca059c00a84712c020c149bc8198860b23e40cc960f211613e4182961329e6125a182c015211618c4b0782ed0ca61bec27b816f02d21bdc2758b8513ea2cec5c782ff1cb50bf65e1815d006233c46458cfd1a0a034421e91b90365066627b84f5170d059e00a93d320a223e40b382fd08d6066217ec01500764f4c9fe802b0ce90b8e322957c833313dc27992dd17362e241f484a082cf19140cc84710076059a166c46b179509665e1815d00620e7417e421b983e0d4460a41f799ae07dc67e415d98aa00542aa880302b9083e382875c82ab0fa402c815483ef13dc9be87dd108e1fd43c0874d0dfe05a40ba86f70a7e086c86a8dcf248e43220aecbc303ee057412c82cd041e13dc27983cf05562e22107cbed09ee13cc1e789f51712050465a84e9170a03a410742cd84b223e427b84f5081e2e1a155c4eb2bc909660fb815d17da2f0c0058259196a05044f8427b8a9e4cea12cc00b03ee05741208b6517da27c40748ae6848313cc2748b6882bb057447c4233943657b4931421d906a425c9a34217ab7a3312109c471001627ba107c4f715dd07f63f98caa83ef31543f9801483931414af0881881a318ec068842483670ea429b8362831f0ea429b95cd2b590576835801482a314dc1d493bd06c503b61ce8257282500b62df8778802b00545e1802d11f203b421c92ae81db23e401692af036e23e4016815118f213cc0768461031e2fdc67e8cf507421b8c66b8165253e57140ae8c1c831f31e401680ed08c2063c1a286a3036e07240d98bee839300b447c83af2126176c86741b391f200b40a88c7909e6332466781650dc6) (ReplayFast.packedGroup 6 0x48b40f785d71379084e0c480b10426256c89188c30dea1d3c4ff87f7248a2592109c3dd072a10140fed15313e103d63dc80f520fd07de23982e2839310cca3390e8834f1a8c01982951bb24d643be850b10a24d120ccc87d20de4d820bcc1c701510566009810b228e046402c85191a8d038621c88db1ea5034628c80d080a7014c1ff40918b3a4cb42d281d1068e02440bc8439261a078c7928e0f2782159c104951101c24ae48138c1127860564a5b41798122169433a90251eb502462ce932d00264544397862109fe05e408589ab0232148c0cc924b26f21c3404880d909c2130c2e78a2d0af106662ca8d5e831f478c8fa4179a2a2100400592f5068e169c2d28323070606640bc8b9f16ae26944ff8b8d174a063c5d6419996862dbc4cb8b6713e22da45b1818f81621dc20bcc4a7133e2d445c389f91742062489191e123e905d61908d09064d038607092b882d736241388d8682ab1b2c0aa416980260c7c2e3943682cf3424421416387da02fa0aec2892441038610480e124fa23f207ac3bf1bc9000e00180f482b7000c243415780062cc20aac00322d9054e00185b282a3000c72f414b8006420209fc003294d044e00192f2820b000c39f40f1800620ea076c0030ee9038681381532571037606e90151c09037601b80331b1902e64c3860504ee359205bd1c51881013653f804d0bde378450582b1140d028e2a59338809b29a45028a7f056e17bc532404b83be382a022d2390ec500be157838e802b4cb400a8e60805710f4789401599fe06dc1a380051dbe00548ae86230c3e22142a78729002600bc01c9565008a02a441c87bb1a22029465d8faf0056028c79a89b5118a0c3c745843911f5011600a86230e52058c8fe402f8e52421488b80b9141d005600980150bba1e4200ad3311976187c01c8edf1fc23902002c0050c461afa002d32d078d000e635804d0006001447940038096013405b8003002a0b1c0028c23005e44ca002c005008a115401a84f502a100be025804d000a011422a8035016e308c66d822f005e3412025c04d000a011422a804b075231c2026c003000a039448786d08007000c62c4045800a000c05b8015009a32ac2aa8045212656e41cb8467042d01360268c5481a3002c86b404d800a02dc00a8555008a034408283972b7a558446e4005800602dc00a8005009a24145f68bef0aaa03461d79092809b001402680b70026034406e814b0b3e334a06ec005016e42d4068c0b7002a01e403f807b127a1e748288be101ba4d040ab8cb101a231fa06ec4cf1735013600181fd0029001605b8015000a190c5f4846b22ca057405b8041002a11ac00980d9063600a2002c4f309ea03c45fa843d01ba2fec1d4804d095a00147c0881881bb24140018bef076a15bc30387af0da22f8c5f8913f006e00bc6108bfc809713d4025404d89ea10f425684f309ea206440e88070fae1074283836280974ef48c64003800603c45f440078d56076496f400381ba013400380b7009633ac46b8cf9073a056c07687e10872116c3f781130006201467e8edf1885012e06e84f709ea0e6c22a84ad0392012a06ec04d01c2001c05b8015196223dc65c8cb307464d3c3f387e10f021fbc0ab80dd08c642dc3058bed195a201461e92552b023b7c7998209193e303c2ba93f881bb038465a80e11966013465c83a3269e1f843f780b702ae001c658801321ae03745f6816b1a8d03760708cb3009a32e41d1934f0fc6207427a84510959013600a804d01ba190c09f88e3265a16f4016c88b005904fe00a80dd0c8602dc1df813f265a05541188115005b31ec67085492aee00b429741558a920aec36188e70ef255da09fc3bf009a33f40708cbd073602dc27a8a1f18620ecc3f1881d01e22ff422a84ac81e306dc05b40dd800e3192026c0e1000e02dc0268cb119d60e6c00180f119a9013607080b7002a190c02688f711ae0e6c00188e12b8a2ebc00a95452651013602680b706ea0054321813f02aa03746144155816e05540aec07900f61e720aac013016e00e400a854906ea4b04493868d24c504fe009803922ca1d1c6a390b502964b040298a32809b02dc1df8a1f027e0efc2bf8199009904fe00a8463087202dc07084f3185632d41d987e30fc220b43f7815721ae04f42714113816e33d43058cd6809b02dc046804d0dfe13dc0b481750dee2d8c2098b6b132e485430d400389ee13d429e83c500061f741bd87d128e503860708105802a155484980b681c302dc0228015000e0eec47488dc800f005400380e10aaa1cf446b40e1800e0384659400781c202dc00a8007087210ec22081050fe6212465a400781c213d400388090fbe206c1d9813f1856044c256413f802a155439e80150aaa001c40487df016e424c9868397269e23ca089c0b7072e0e8c50f8cb8800f038405b84f709e613d4ad6841f083a001c28583810fc6207415a83a3036e02dc5f6890520d22fea082c0b7002a4fec5f640e189ee13cc27a80e1087a0e6c082841f083a00140aa410589ee13d4404880d0fbe1f5c1bc837b0a0a4ffa070c0b7002a0384224844317ee212467a40e181c256b408980b681c320243ef83b302b602dc46b8c2d19f20efc50f40b79786057447c8167016e05e40708105027e2fdc22495ad01da203467c87d7228a0ccc67e413f820a)) (q (ReplayFast.packedGroup 6 0x3d2c22786a70dc6199443487d906120a9c7914309806e220a182c28b1e960bf623586431b8907260e482a788d240ea0e4ceff265a00547a28e0b1e863c8c22682a7072e072416681d123a617bc8ab42cd86fa0b347a541c99c16356c0e442a79e8600547a28f23089a4cb42a38e0b054e0bf40e48233061d072677f837d27d23d2c138846b03923baa17ec547265a07843d342a783a21e9c6ad4233a65a00b200ace0b1e8611941198f4b05fa151c8d7932d28e23bfc14586a7060a0c3c1538b7d0612082400a430f80260e7c02c9451224e145c53783fa86133d2c77f8e0b05160a9c6f7867f1aed0c167a58e0b1dfe0a2c00991af1e4600dca3885471e860e5c098837d11560a9c7b58d5b0c6635dc2b88eda85fb119417e93431e450bf61198f4b1c163bfc14580d91e86114c17bc567187207446ad82091bf622dc01d857119423e12119c0d91c16190cb00854904661fcc79182f700e908ce3218465180e4cb411942f7873e00eca28801319c501d6b008f391e9216dc98084b728721f443ee83cb00e201d485b8d3885eb190cabe42d185b20b446c942f19dfe194c7918537007a0b8c6c980d728e20bc41cb81b71a7200c41b187d30e761d5473c81df00ae247ca0d910d2766427c71988c70a2a037c0f78a3d01150bc679182e31b263bfc29b9401036e3d0c73c8d3900620b1a171ceff0ca615fc82242918d4a0a4216fc6531e463d0ca3881b30d46502a168ceff1c163c8c7a3842b1e85005600a85e68247048c7bd8f791eee3a1c1cd81d306ad048e0918fdb1d22074c14e83c88247048c7f48e930736325a091c2cf1d2a074c09142cf873650348dc918c858f0ea49cd927103650aee51e8cd0856b0424a2342af80ce01ac4af419399c618bc0c942ab8a8e098a151c0570f4e08348fd402da11a00b2107c4e9041d0a7e28d851304c5050e11e8142850b2bdc570832b156100be1f8802e85030a2c2764277850a392c57c42638b5e02442d4425d945a3f82122c2c901ba49b475982631c1a09741b2420d8e5e083210ece1718723cb2106d32d21b602442ff821d077e00ec106421d89063fe4848893d115102d62ff80130e5202d404885930b46166c1228da1043a1a3cacd896b0b96471c88b874500b5094648a81cc848b02d42cd87290bfe0874347959b20aa190433c421d816a168c04885ff1152083482c8250816b091413b85ff00261ca48d086bf222a18fc33789bb0d1e02d4657821c84f73c541d48f0c84ef1ca48d080130a361e42122c72923420904af386be8483004c3c842338d6e1ad449741c38026144428d81c28463527c7ff421d8e5218a438b85c31a7a3f0a10dc6370502537a0c0cf191e263b940c08f1483fb024431541bf837e086c0fe8245136608744fc868112f6454c4f882f5046507f60df821d13f2086c25381fc837f09144d98231043a27e410d869d13fa46940df84a7094a27c44fb897b140245344f5929313ea103c27e84d709d2090436589fa837f086c34e8245136646944fe8231043a27e434086b310f21f340df8231124625ea122c21b043a27e4122915313e2129c1188f02848b08c48a689eb04361c944bd818906861f1c439821d13f227f44b88244846306fc118821a843b086c8a6821d13d5091603689f0843704bc4ff4213880a204a097c12f037f45344f5412f842606fc4d9821b04ee27d4122812e84ef084c4fe872712f606fc4d9954508020f7420b825713ba096615b895a84af55141df8a84842706fc4d99545080225ec8a992f513e227d48a689eb12d21d3c2f587f70f92084c122c2bd139d084e4bd818901620d0c10986f523ae27e2119c34713d506fe96b872b258e27ac11981bf22a64bd43df809113e21c3435f87bd11323cd20dfc1bf1401085e2b19544837f4b1c4bb8245258e27ac4fe8727125a277411989f90d0e25ec0c4832d25ae135c39583410f861f14430821701da1bac2fa85f30ca6270c4fa86bf0d7a02f42d08689037d085e4bd92c713d606244fe872706821f2442c87cb0ffe0914aa2840125ae135c45e88c10df21b1c36686cb0d92186c17b89e30afe290ca2f89f5042e02f4901424593fa25ec96389eb0312551420092d709ae26f450085d7048a0c2437c91e4848325ec0c4833904ae53ec3e2886112ee090212bc2c300da26ca122c5d7132909068ad89ce846b43140d880a884670ce4119868d12ca086c88a809102b108ce4f5806d136608cc16189ff17a6086a119c97b04260f3c4fa421d92f6087497a915313ea084c15c8a8913b9087610e8231857e273a10ec9fd0e4a25ec49182130f8e1f244fa887310b20f3c4f8840929fa160437e86af1402196c4e7421b8d1a551410d82170439086e34683392a8a086c10ed49d082d086e96b872b227e2594346810b29b2182405e8129098209148ef88bb08c2118c4e782df23a224aa10bc72b29b227c4aa2840113fa25ec0c489c30bea25b44d9892d13ba273c158812f06a615fcb0d412faa8a10044fe897b12461f2c3ab812f104a270a097c97b13fa248c3e387ad0e5627e430480bd025e1c64acd89dd02060a8a097c0bd042e2774084812e842f02f4304897b12461f1c3d688150e56536496b89f9259606c4978821707fe13149c242178d8a27c496b84d70e5627e44bd818906720dd490784a313ee243450089771352) (ReplayFast.packedGroup 6 0x444066846d09f90496088817280a7049478a401980320eec1d8805321de0ff2029c115008203ba00cc0ef007e045400c8173261a4ce428985150aaa050c07b80c50f321afc7588af91b4e04d409c895f07b6014a0a1c17302a605fc170814282ff4ce42aa930d02e606dc0664153a6721554986817302a603ba00cc17f0e7a17f40bf83ef0e121c4c17080ef007e14542aa85590a96064c0378019249613fc277890d1b5e10dc23793551b1646d47f78ff51aa238fc7f587611fed064e0e8854b0ab215540c98d8b1e2a3c6478e8e031e1e0e8c0d341938aaa152ca29871307a61264451417f82e64ce42aa80ef09fa152c0a9c46f0199049677b86ab1e3103be07793d701de06dc9349343260e155435f8eb10ab20ec41dd81250412084410c824922a24f2a092d26926864c1c2aa86bf1d6215641dd904b0c5608f455540efa2e64d0c01f95b9019b3ac435f8dc680eb517c41c405380b2014a025c10b02b2127a024c115091e00e470d4041818a3fe200ac041009606b4000c001002a387477f40158002364c00a8f4b008201d42338f41019e10e40248f471c1614e498c804905b101d60928eeb00ea00547a59309008101d60008d931c1609f4066804b008200547a58f430872119c7a091891e5e4deca06404b80923d1c00a8f4b008215540008d931e86074402580751cf203bc705803306d64d5c1cb8f2f02a63bac13e885b0a4e1ddc39b817f21bd054e0258125808200547a58555249d03be0259173008101d60ef8e0b0002364c019804b03a201247a380151e9601042aa8f4306d64d5c1cb81ff1dfe1aac1449358809700046c980151e9601042338f41019e10e40e880491e8e01d41cb83b1002603bc02585391cde3bfa077cf43002a3d2c02084671e823cbc24080011b26033c2368f45087201247a385551cf239fc3b486450fc61cdc406883d0842107c28384b70972163479c869d17fe0e2a03ac0151e9635c40204049a61a01060248e0b002a3d2c02085490002364c791803508ea3d0c77f8e1d00ea427407793f3019a3d0477590e9024a0e5c1cf96330da2124c15681e1054504960008d9308ea3c8c01a80491dfe387402080151e9615247058075213a03bc0668eeb1e864fcc7a090e927d207446ad8571114e17bc10685aa80eb1df43eb83e1231a07446ad8397054501268e880418002364c791803508ea00547a58f431e8e14dc0208eff058e4fb473c404180020b4200ac0411e46005470580011b263d0c22b8eff05a21a9c0248dd906fa1dfc1cf881f0da211fc25740498002364c77f80151c163d0c22b86a700823c8c14a82d11ab622a414d8cbf0fb61d0c16285ef2085010600a80010ca64c346b940158002364c8e882e31e8d000600a8f4300923d1c77f8075235a07440ef8e79024a3c8c9ce883d0f06010400081b905360a748288eea80833d0c00a8eff00ea46b40ef8e7900923d1c0928f23273a21143ec83130082447c7a44125802a01d48d681df1cf2074477f8f4303ee0c5c23994291dd60e5c17a8f2f053a4e7a03ac0151dfe01247a38f4b00ea09d477582f10ab243ac00a8eff00ea01247a38f4b04ea3bac178811180da06b203acf4300923d1c7a586a3069101268e88014808300548e88f4300823d2c7a386a3002a4eac78882871dfd010600a93ab277e4f3c098804100920c5c18980151e223bfc0888eeb12c209bc56b8af922960b9a024d6430029010600a93bf02621a740208f47265a442a020cf430d563bfa00ac0150082382c7a18f471e961a8c77f86bf125101063f98007802a0b640248e0b1e460c4c9358209000e494445b8dfb024a3c42003c0411e8a3c8c0248e0b002a0c4c8c687d30e761f5c428803705b23d1c7a18c5f0ba2001c7a582df0d46157c2b090750ae61b8436f8152800f153c0248e0b1e46005418982d927d246343e9873b006e3d1c29c8f431dfe0b1c355800704e20a0c166803b1cf215cc2ae81ff1dd63c440ca860d01ae191444b836d032501060248f231c16005418982d927d246343ed8781006e3d1c0208eff12de09c47a593d91dd5010600a83131e460124705926b24a222dc6fd8f1100820892024c0151c163d0c0248f2328e20c4c226843d1e8a3d0403a804928e23d0c791843d1e8211340e08f44809310e47a1804903923d1422795b91e9507261318f41002a0b640e442639e8610fc3f98f4a83930dcc79c91af1c1600547a3853909120e4469c8dfb027a3e3a00acf43002a3d040e4843d08760a9c79141c9802a3d047058f4303923d1477f82fd04c63d2c31a85430d4e199c434886b00764c343ec87811e4646341f08397073e07448df42639c1600547a08f430a920bdc77583051e460b3c797856f0da20edc89f8262860b07247a2847126850bde70581c91e8a3bfc17e87f301ae4f6417b8f2285fb0a2c1388f4b1dd61524238924e854f4d4c7a241c99dfe07242a4930d002a3d047058f4300760a9c13882831dd63c4406b864520a24dfc317829b2146229c3688e791ab63cbc1cf858e854f00ec9868f23002a3d0470595a1054e37ec92888b724f63c42153d32d21e607242a4930d1e4600547a08e0b1e721e142b38eeb1ab6035c32285711ab2229a0e4ce0b261a3c8c00a8f411e863d2c31a8eff05161a9c29240159c163d0c00a8f4503923d2477f830505fa)))) (q (q (q (ReplayFast.packedGroup 6 0x35320bec1d712ad05ae2048a14829306140a441698212284a0b3c19713b505760ca851d039a148c3228ffa82af4aa458a8e3882a702544d185d7134d053e6d9898a824f2a6c54f4115921e24242318c29085a1b52080d1e923c903362098014818705f40668ff88147194c38f857f0146055a060cb1d1a3502b605692d4814719f435c40558e5e4abc4ba8055023211bc27f409fa61a01ee170807b0c56005403b84fd013e00fc9149269231e2d041d8806d0a222ea44d28a55080e02a45c692a923f9027e03d84fd001606fc8a6801500ee11bc23684e902322d045d28101134a2d5c5d68359018225ca03dc07b077606dc18b8b4121d614543d5831702e601dc170873501ee453457c802524160c7454f407b877605cc99c85551ae501de03b83bb261a1afc91484fa80ef028c6b886be806704ec9354001814a435cae2807d00f214641cb8131013e0ef41dd918907f200040198efd2312066c03b8fb91f560f7c8bf8a4a80ef3bfc104840b1df500ce0528209011a3edc7638fb11f5201dc1ef81bf149606644cd81db030a02bc0614001814a571486b807d00f21464098809f077a0eec03d80012312082401c8127022a0764019814f1e7900ce1448033034621b428385310a7e40fc8c7901d08ce1d6c81a414fab8a435c03c8519013e0eec8c48127022a07641de80a5026201f403887770fba053c7708ed70b6e33320a7c07b051200cc05295c521ae01f403c85190262027c1de83bb00021dfc89c93f30ef6212c3bb87dd20f64624093811503a601c4104819b10fa45fc29f9361211e06fcacf91c30f362792093c07b014a571486b807d00f214641cb8131013e0ef41dd8001231208247a38289006624940ec86ab0eee52549ac907b1da6404c2ae8e9b10fa08fc8fe400180664624104819b1e060a24000811503b240e476e9019204214fc1ef841b034504561fc9151244501ee86b8519013e01ec03c879907763624059d1132a8a42fa04fc0a521ae1464098839700f201ec3cc8209232e02cc08a812724a610e404f863d034230a209dd2431e05049e05290d70a3202cc0988f2a8247118c726411582620452059c0a521ae1464098819b01660bbc12740b3a1ae01f4091851900f201ec3cc80b28247029486b851900f201ec3cc807d00e20824ae29355232e049c419812300723fb429f83970412066ca8e813b033a068c0e980331afa15c48978118827741dc104877720f61f7409d81eb047e3c7a09dcecd1da233347674127814a435c28c83970412049ca8e8f2903b2288a093c0a521ae146403c807b0f3201f410495c5232e048a059c397014a0824ae2808d1b1200cca93819b220649347538efd1df2194c9d080b3037e42f48a681870e3e22fa091d14d072e066c0ae8289217e05ac06e8d8d1b223604a66833728fe1eec11f81d9114e366a08acd9d05123c2207dc537058d03d65aa84091325009601282811c92385a05cc1c7049501361938b0511220132024c72b0091027e7318d5d1b96115c8084051843a4c2c0288e1518723caa028c051187221b479083351a69014668b8e091c0a52cc8a240498026006c45080511b8a1464008950b1fae008cacd804902f615e47fc40498036228436a92d71b8a4c3437480e125ae1ba400888a104d237148e8930d258e01245784051803616b428c8013121a4b3c1ed80510cde15aca9f804107fd0146486801b0b5a14641ed92cf00263f5c35e8041200501266ab805102ba545c513401ba3a2024404f85ef1152006c0248ff90a3200449868013258e02d405c932d0b36164c394869d117205a490e89011cd637e41228ea08173166c2c987290e1e17e47eb94bd1b42493ca1b409f813e1884aa2409fa65a08dc2cd8091054603d4104801b00224c342c987290d3a24040b38a750046049c7504049a65a474411e80490122006c2418ff90a3200442f788a90e5202d490e94bd2c4e49041344049a3a2024400d85190092120c9968011042208ec2f788a9222e0244396859b0b261ca4aa28413080218843818843017201344c08a6905e6045200dc09100363f5c2cd80130e5222bca85803b00de1e1c99685190022053c07d809f2a8a104c1c183d702760b6c2e7409f81224c3400d859b221a053c07d8439007601bc02b87bb1fae004439488b9002622bc99691bf0d3a1cb4721809f1a66054c96b84651c06048c786409f860e027c29441539f3238ac7b3866b0cd1053e01d831b00dd006e048803b00de1e1c996859b0b261ca435a814f0a4623d42e2852b003603ecaf3414f8b36164c39480131b420c6a0a1c281147104d634585930af9021e6c18029010e0fea075c013070e0aec9da40bb81760fd40758392822b062419d87cb0eae448c4128ab28033062400c4087810e060a088c7192296240435e40ef9d460f545c5840513450036006814f0f0d033600980fd19a203dc12e40198e42489c6874017a61a005c35f85550e7a03bc98680170d7e11b427d401781de005c1dd82e1019a11cc9868eb10c56412c5d4401782e60b8407780cd08de11cc00c930d1d6211a401f81150222005c02c805714b63754a968a5914be297452483771fca3f8c3718fde82234c3407780cd08e63ac4170803f00de04540328cd113b61d1c11d8211153d0336986803f022205cc1b785550199044698680ef0776) (ReplayFast.packedGroup 6 0x16400f8fa31172022c17283f1005e3fe436d93a7084e27020b7c3e902de091a118cff90699023600985dd0f22089ca9e81310bbe4cb404680a914aa002c1c48052844f4544113932d076a55ac9d34227844e0ed413d42278c4a4cb41438857076a09e4a0082312146089c290427984f2451a143c69500261a4468885210b864cb434c83b526ea2a1a13dd32d00b209ec50b911484f7189430f9565007a00ec456932d1ae509e68a884910c4a215c99681e50aa61d92118c49109264cb4009857b00c6565c2fe8279075608c428b8a73064d08c62ef82270bba08c213cc5fd002618943fc88571a221482113c1e5044e4dd210cc95f043109d63228f4c84df191415a811884c709bc1de826284df48a435f4263a61a226435f425d8cb24aaa100c9c50401095e501861684a749e414682751b0d09369268ef91e0e456477d424b864214a476140c986420322123c4170c4a13fa122c1ef1f4d090e01d8013147a0fb41a641438d7e38840a18af884231afc0e441d38d06074a0eec6730a52190417441d39f8a1e8c56341cdaa2635920c6c5f3031907162f990ff23dd0636391861a828b391c22280d92a5d04be05882c31185044608580690476074c06c80a72b96451a078c6f30df2186a073c0912ad503262948016818315943af40b580160c9a056c27b1e3102260568b6500da0222056c0b5229a02b400581bf172a2e5c2c0899d08122d3c5788dbd057e1bf481284ca815b2bc4044892d16464b5c26b80b5042e04bc34e914d169e26740c48b9508121c9c4a5894d05620c0c1a180ad1e061f1c3e587ad0ed61d5c87c80e7011e024c39c881b095e4b2c0d89285104a2b0a05ac089133a02445cc800b016a06fc1a38b4f23ea1f2c3ab899d01120d1c5a78189012255ac8918b84816b1014ab58b848167101c8914089949a022405992c7169e2674aa2825708022c8c15b8015082a103c9328b9481672d940448a4d2a8a4b1c097899d08022d3c0c280b3172a105c2c2896d0e4e2b0c0648609017a4a1454b81b12406346cab89538816702249638b4f133a1cac52680b50cba2b0c5c28d2d048e2c8a044cb9701662674044801508262e140588347169e073446140b38166022620080890a0502ce059914d169d02ce4ce800b037e06145cb8b950e46465452681cd12924a4c2fa8b8501822b0a044c72f0e662e645ca8b4f039a26748ca9293170a1c1c5cb872503120d0c3e488590f8e21cc3e68329149a002c0df830b0112100420484fd16ca135c91b8b910d021abc0598ad50c2902ce30886dd01e10226392801504224ddc27c840f0dc616c47ae4081810202241ff40a7a1c61e8407f80d9005d023699a8b1523da071485140519ae62d049e8802515f1013e2ab90ae805b0244014c05100da00a40168051077e0edc986800b21ae571403e80b3073100b601c857103c2002c89789c880530144046806b00ce004c0168029077e140c383954522263b2c1a6889f2202029a016c051077e023427e84d70a061c2438d954500d6002c88983b7005a004c986857f003e4e44027819b002a42fc0df92231a2a07740c38242809f01c41cb90bf037e00540c392231a2a346c1a187c70f961e2c3b581dd031a06fc6eb8efb1e1234c477c9193009e14fc60b883701cd0236036805180a206dc046800b03423fe4ae286d107fe0922046c70f0e121c4c8e88051229a287c0db8039011a0514016930d0016068408c8ff920fe13fc86b9197049e4fd426b808525b637e4711961115f23f7460d8adb13a639b45714085a506377a028c145041200b4009930d048a078c0348065046e044412483dd010a1c24a64850307d60fcc24e81171bf2388c02840858222584414f8245028a00b40f1823d046e019403481e100264c342bf9285010a0d3465782dd215a46ac0098517229a002c12584fd09e2573c012839f15cd02160448081010a0932125c401047a0bbc0ba8252822309140a2802d03c608f41778237229a019403481e10016004c2bf872b0b421664aa2821708024a14125811112021a24689962922ee07e41ff81ed1ff2035c129c025037e061c142424b87e61a6c1a64245809216c20a2d14d220e00b42bf800b014a091412590c3028909361ff879d0da1092620b824884974a6c942824981de0052122c8a90bde57720a2ca9d150629844c18759151500b6016854729cd00b6005866d005a151c0a28c7b211a4cec14f92db2c5206bc00992d72a8a105c1ff817b1ff201045ad423b801657a20e6ca4d05862e5a0c7c0af030a063a061c00b27f90276104809c80573c540158f0c809b17bc033804d28be1afc12681c7039a030ca77404d8bde22a40268fd7049901362f788a900d6013400f9108809b168c005910700ce01ac00992a3005208ec2cb9535240e0c94396804c8477180c765891c844b22a4507416982d24bda0cec19d043b1afc52a421985d646cc6e0414f829e06fa0a1ca3902861f92108c2c30b0625241a186fd21b107fe08c8067057507de8fa9483097905e60e8817883af0fc420b41d3803e40b20e4c0a903e502ae055816d2222094a0e0c2931b0d06e613c85fa834f0a645b082b1057e2caa0d1c2cb1a9d067695d8f691e0506667948d8d1e5a39dc1b48ee6832f0efc024412f801604ba0cac1d90855006e2d1801a832711ac17a417f8c4e)) (q (ReplayFast.packedGroup 6 0x21e00980868083004c020417380260aea0b7c013055d05960098a6e82c7004c13641618026257a0acc0131d95053600984d2827f004c114413580264e42086c0131b05031600980c4819b004c28b40a7802634ea03ac01319a101760098cae80ab004c633400f800a003a017cdd1151e0e6c1d48dd2801300bc02a805d00124744a2f86bf279a01d42ab914b1ff200f400981312c56046468989e103f24cc4a0a4075800a4baa02ec02f007a002402e93cd052e155c02a80652252120c8e894010026535433a8bff1ca252fc21c8fb5072607740c0405d801200bc8e8913480ab50048e880a91f3e0112004c03d0012474435f914b005e3fe496394010f760154005808480ab00bc08c40539682014c7818d891df23c1c7718f0b0752086a029cdf90332014c01a8d971b3e366c1d480cc80a702a40298d9b1d023d5c7b18d251de1014e02980fb07520a4474240539b2e39f477783691eb5002600d8008808b4bec0f94009a29a002c004821f064d00268a6800b064e00bc08c80bf002600f4673940109063fe48e8914d0f3a24f40548209045a0114a1181651e6a46dc5b589551e0636249268ef91a623c1c7848ea723063e841268fcb00121aa435186a10c1e16e409f90bc808b02a40928313002a25549268054805f00bc02291ad02190116092802f021a045ca0080452c6a019401791d1001606dc01e80130aae064c9df8d6320a2017403a84fd014e014c657814d229a0c8203acdf708e250bcabe92c72296035413a4045805e043402295451bee13f2022c02f007a0564086806523a2500409a8045147a24c402940458326004c03a87090e1e517c87d8d271bee255402240759ac6064c2ab93ab00ea1c148a588a480eb002c0098d270b9e01d46fb914d2002011203ad2c700ea34f429793ad01fd05668e88f3480a7004c0294135803600bc08b803d2802004c154957304c2030c81e80c5082d014e51e8163069900be8e891290016045c009813503260c5c8d6806500a614a44f9826d06263cd40178798826b5004054813516820872086d14d23a22d04a0080a90d7e295409280652756002c0db8117007a004c1938321034a087c164895f0f3205640b089550552043451e8e3282c347441898f350036075a0accf031e163be42299182829b257ca6882ed1eda00bc8d94135801644a4032805303c61afc5a087fc80a7005c78681b71a6600c478a94011cea00f403781d103c63c6402985650f29036623580d181b208ea023c047018503366bd8d9b0316361a05fd3c7045606dc83994552a5e11f4044405f9b3a302c7b240559df23c1c7398f090c260dfa00dc01b22a101167808f052a4a4f1477e401b800a1cbc00d805500c610540b983b90c520794b1c805f2c16046200dc415229a1cbc00280cd003602449708629222a0e9c79a80448037033420a914d01a204d40cb8b25082a104c06881972bfa146410680bf114e002c00287b9230a24f42a4854d05ae093c00d4135819a4534397800525c218a488a81cb20fe2c92098c06900ca0d32066cf03082a104c002860d02620244a2880d10a3203340cb8209053e0f6477d8ef91e1234c477e839b00620e32098c415082610048a6872f000a18349708629222a0e9c2fc95251df63be47848f07026207443b1884510821f64425814d1a62058487e82090f1a3bf2098c1cb015229545208a35129e25f2066c131082a0154068801b24c23c0c0028dd71df63be41cd8a8a80371054068801b019904c620a84131abe4e9c2bb81588037006c35f40cd882a104c06884010262453406684010a32002c9519121217e0c9c002866b152a2a0c4c1894f153d04c6afe829f224214641a38131026a3efc711802500760b5c3da4135a242001482e820d040504c600288911a8a3efa097c55528090336002862a819700142f340c78d9a22d2031c091234101160318045000a0b04048872f23422ae456082bf155d018e0318990808b255400282c100160114057809103fa1004970800f20fe17b40d880c680c7266415f8988800b0d540024045830a06244f44005819a00141a3800b008a19b48a781f0808b01141cb8063265a4ee482040458c4633fc0e1400580c6032c00a8623008a04bca92812f0c3e18940989401000a177c2ee803d02de188c111822d229a032c031801300162c940328219049504be30f86250262500400285df0bba05bc117914d12aa04ba002c063002604d4002863f1a2105be0098692825f188c05480cb00c618347398ef91e0e3bec69885691da9011600a862301960824031860d025e0744103816f1df23c1c7008efb008a24ea103c5dd048105be103812f026200548a686250c3e17742ef801302de2552103c0150c46032c0e1c0631e6905be0e1825e825f005431180cb00c63cd409885dd00261e448a68997147e2d8c5b6812f1685023610a82070d75018e3368063044e4cb404691f3237e58fca9e803b091e05bc55b82770cea10a4898416f80c631f49a5408d811a565c996956a811b4cb45438063a2a2189430f85dd0262177c009808d0af6018c8f68d111442192c4f3408d8c4a187c2ee81310bbe004c02c8a210e1a023428e864b2c590236046932d03ca088c009822f00d204c40b78ce70bba187c2ef862500b2288402e8693044e002c123823119a2029a123c01319ce) (ReplayFast.packedGroup 6 0xac395872f0e0e13a48ba907f005201ec044936500da147433b8544805713fc01580db0f7a132453c402b921a022427f85030016103c1f48671242614a40168263064200aa016c50309fe243420783f1011249a49a5851d025619dc264879901c1003e9a5856f0aee1b02002c993001e2d4400581bf030e008c5a1802d165e02bc03185ef16b22c44081800509d202244a88213169a4bd40bb81ec800b018caa284010bde008c5a189930e5602bc26b802d001606fc0c38005146e003c5a989a901222d3497a8b5502ee54a455d9083270a4bc448a8251225a2272031c0af09ae018c2748b53017a4544209840101222d3205ec02316862d5c0028a370b0e002c01685290b620c8478c40af800a28dc0118b43001e2d4496b8b570b0e129cb1c85b11ead018e044800f16a2008c5a18b57094e1a040028a370b0e00b4597800b037e2d64859871d10e2018a016cae1005a2d544c980231686002c0df8187001e2d44b1c92f522a2135c5a6840101620ddc891874f0ea21fdc43083e70dea1be40488b53070602240f48b588123008c5a1800f16a20ddc4c980b1000a28dc00581bf030e448c3a787f707ce1c043a987e9024204b40828103090a2c441d685ef0b0e2d5a016c0af005a02445a940af95c2001451b90bf056617bc588409180462d0c0028a370b0a18344c9800b037e061c0078b51012217bcaa28b5902ee2c4420b8dbf2a52040c5418abb250a07bc0d881a10f12076a048c0231686001451b85850c1a003c5a88b570b62129c7ab402d8272008c5a18005146e1614306800b037e061c4c9817712ee2354a948b4d157602f4942893d030628244468f19048a0c9a011c00f16a2008c5ab802d011242cc252925a805b001451b915316aa008c5ab8583001e2d44340817716b2264c01684e909fa10042078b4d016217cc0e291050786214c30e8113165d00b60078b5100462d5c340915316aa00144c9802d081e02445888b2502ae040c55d87a90bea03e2048c02d29b21c24207810901d60462016c00b000a28dc8a98b5500462d5c0df81870392264a011d15302ee2d645aa800b037e061c0078b5113261cac2f794d916222d3419681030d0e02c42f98023121a2d4c09081548047002c01140058036001400581be800b2d545ac800500da2d0c07a834b000a2d5c0078b51091a2d342c08c610f4a21bc43b8abb0f6e21647bf8a8324ea47149188b2e8047070c0444005800a2d0c4a28199042d0016395800f072e002c96b826300964d2c0118005042e02f4304802d037a04c2016c1bf13262a0c0528095005a34da011c72b0046012e2cc85e2804717bc1cb81cf005a062a007c00f0bde012c0488b43001e1a644c98b57251e41fc0dd80230362565c55d92f5015e1e5c5aa404b801e024434c804a8123003c4c983cf251e2d341ba809116ae454c0368b551a2a28dc0d59416812317bc00740239326043c8a980e729c22d0a007c00b00462d540cb80911c4a003a011c60d0046043e68a80f503c5008e0df81370e56052c49a872b021e4b5c89f81230045052e1078089038604a209bc1371576264c3068177032e2c445ab868302962d4c1078089216601b45a18581127e12a4a8d414b96221a0c306817716b204dc55d85f5065a1b2c0a5815b0b0217ac0f281d7168507964c98187016504de0cb8005026e002c0df899303ca061c5a680b316a904de00581bf032e00145aa89930c1202f409b8b5303e22d646df81dd150507c65a981970f3a02240b181bf030e2c4459782f915c107b617d8ae0800b1cbc00241e580162d543ab885d032e07945a98137017a2d3468a82170be62d5ca7e806d168504de085879d0f6204dc0c241e583ca1d3c41084b7037e2d6427889e509fe1064a3041e58ea21d9c3a78821032e264c1078b53001606fc0908b59256e55fc4f28a830832451c38981dd837a01720ebc3cf169906860908b11065a264c4108105097a02c41e18fa51699065e0eb820f16a6002c0d081bf16b2061c0cb8b57121e03943b68ae0832f551489f868d032e22ea0ebca370112077400d80292c362d5c25481d71685078e1e78b4283bb28dc5888ae105663c0a0ebc00b037e061c4c99153079e2d540e4d64f1699070e21c872b22a6536410b9545146e070c1df831b0e56283c05441c38e5653648a98217146e2b842f78b11056606fc0748d88834b55141da89648333103caa2415d804a43da063cff90261018e17f80c6800b001403140db876a140a001c6850005018628a815c804b01b4004400783320184003866d001200940308f4e815b1afc5a0849a811b02b40464061800a4894002854f0b7a486c39588d126761cac00284ff259e11c40304007800e19b40044007800e036c13486490a3a533433692db055606940c581c8834b001c06d82690a3a192428a826522d6073c0c2806903f63f8438481a481b7035c06d40078cda070c15280052772015c08c81b701ae00ec065908d02fe043420b80ef000d070eb17810927720014281841709fe070ca3382ad039643b42748d0d139603145af41cb8016072a0e1c1c3150a136a0e5c6ef0231070e0e1868f04664b6a0e1c0052409069600284ff138e140a05dc3f1017506660028028831700240f2415fa58e057a009c01320ad04c60098130830b004c0f64111802604420c0c01303fd))) (q (q (ReplayFast.packedGroup 6 0xbc08a8289131e2764514809520be355461c401f803e00ac063401fa58e1cac025801f00464d2c03480770bde002c5b7802b02323fe404c80af0d7e452ca2f824b010a02043694023a5ae04a408581af02464492001ca572a8a103c52581a52a8a4b5c00580a309e212dc20085ef00361c7c2f98023065226bc05d85d50ba625fc0df88cf11a6288c5178a4f0162554490491db0562040c3e5808f00061ffc1f240bb8036554c900897881474b5c26b9545081e1004395800b09d2292c00d85f3135e008c528832900361c7c4bf81bf2aa2554c00c91db01461f0a05bd385016d006e00d8a528143006c54e409b80360a1204cc01b042d007600d801c811b006c3a4407f8036283203cc01b119101ce00d85b080bf006c4eb405980362c32027c01b082d010e00d8af6806b006c54d4029847a006c0038029004e45348178301006a049c96c80a5064e34cc0a981be8053006c0038027229a2a0c0148127057e002c5824029803600a435f4035803600a45a0402d99ca00b40038026805b013c12a802d05de388c0218f2d015e3d8c29b8d9f017e3ae42dc85d11e5a00d46a1961700b201cc85e870b023a1b340a092d314764522027c04f1b3d016679680351a8644f40748792805b388c6cf802d009f3bd41398f0a805b087c0164043824a388a018cdf901110086012804f045606dc67281ad009e017c1178027006210e411081b7041200846cf86e5011a0162010c04f00be08bc0138031044202ec0108f2d006a10e444187d510961f4483d853d1d72010c79f937109de06fa021c04309de4caa01fc53d00f100860218021045e009c027805f0dca01fc018803f013602ec0db84e9013100fe050813d08723be405e803f0cc902f63538f2480ff08840188209045e013c02f80bb004e1b9403f830c81330264686407f8b6a16e42db8eaf00fe13a41ed40bb836e11f203cd0bb1105017e115805f13da3c6202fc57f04563c740db8d8b208a3bda010c22f004e013c0188439044208ac0db8209035a42bc4f6858b0a26047c02f847b08fa00843c7934d006a0ea40d987d120f601e478e939904363b9203cc0791d723bd49ea8f3e80f30ea4330405f8bf606e40e08ef480b336346c0853d06ba42e412d403180b206dc044819f1bf1009e0138e151eb200c4795930d1ec2017c7b286a300ee24a4784405f9eb200c40628f2a8063017c0188f6500f210f406c8f5080f3006c0148f0900623d940138e15006e017c01d8f6122fe03ec1d4936f1d0649ac141827100ae082478d8ef31c6602f403c946f0f3100c6784801b00623a0c22980271c2a00dc05d403188a6017c01d805700620e5c1d4806f03c23d82018c01b004e385478480d306f9009e02f803b001206dc1cb8f091a82049479580310182038402b81df235a474c7ac8f6501b6150435380270fae21443988ef301ae506c84f8261123e231c0bf40e19eb2006c741812500be06dc6a08f2b00623c2406d80bb81f602ea06dc1251e56017c21e84531ea2064c7b240c180be06dc6a081251e5600c47848009072e0efc7ac8f610d56036c74180a90181036e0928009077e3d8480f805f1e123d6435583b51e6e06dc6a08f2b00620e5c02b81df22f246b47b28453004e1f5c428881d0e6212c47798f51008e11940b28bde818b1fcc02f40bda4da4f4a02fcf59003600a46ce80bd1e56115401a8f6103661f6c3c0805f1c2a2494784405f80be031403680590339017e00d80291e123d848bf80590d7e017a069c02922fd03160048e15017a3cac6ce8f591e12006c0ca80ba817b02f46ce80091c2a4c347b080771eb20314064930d001238547b0931b0872341c0978ef281934c3407940bda61a3d846ce83bb024a3d6470a8077017a03168fb8f64817b4c8427e40bb80523d82057c01b0051024609d8062811b0e5c00440878412032a03dce351c2251fa035c00b00023802031c09f1df10166004805580da4bea028c23f059204fa020ce8d1c5e07547d8403fac1221a2016c2d504ce3e2c10281a924ee0c7a015c02d0f3200ac96b8bc5019a01043d58675088a0222015c02d0f32002401d87b5001600fc088801b0052045c0e580510176582c01584f080a3105c07782170cea050a01fd60b005a1e6400d802908ca03142388e53259e105c0778e2120822db2016d14d005a13fc00d80e5001606fc0c3800509ae046c0bb897700a100b606a817b0036045c01d87070e121ccc395802d007e01541ff8a3d0486061402b907f00522c9454940558076045c06a8709005a00fc399801b00520024005956502c6032429483210119014692c8340807f04d402c8086805b006c124402b80361e6401f87070e66492c0158417178a13a4016402b8e661c14066804109a213e4015403f80361e6401d8787001200a4281890d082e090c066810d09aa484c099914b0cea0142015c02b005a4d4c03d402da2a200b401483c0805b55141cf8ade805700b401f840f09fa00ac384870500c6131c1fa83d1030601ac02a4063ab8603341fd403f80561cac382805907261444031809109d213f418a814d007e52da048c51d0a221cac044867706d61b547a9406380b20e4c28e8511005a00ac395870521d6018c044867722ca0514ae784f901a64f6c26383d10dad018e27484fd01fa0c540a6402da74e00b41da84fc805b) (ReplayFast.packedGroup 6 0x84007898b061647d43e587c50f921ffc430885901122bcc47f890309be22d412e8911079e43e457786f90d8e1b2407885d5011e02c41f240158026010c57d80210e4a002c00783290672262c5798977037e0f3c10791e715de2bd43e185f30d96137400c91db0d3e03b2009cafb001606fc007804300421a04392832913160c2c8fa87cb0f861f2447f89030ffe216400984fd081e2bbc05885f31002552c0c680ed0baa174c04786c70d960f92009c98b0026010c8fa87cb0f821dac48188ff0f860c2c01084390d021c940c4832909ae13a408090f915ea175404986cb0032279444480ed0caa033c28792e280271a0434e800b001e004c02c808900be1294533904300da006a009c98b0026248c3e38873002a022434084a50d6100564c58013124600840078b09094a2fcc01140138d3a410c007806d1445003e0098025001e2be2009c02515f20ce44c5801315620ce4003800b003a010c0108015009e06fc93a91c515b2079c36682d2803b0c1c193801d029e02946a940259316010c0c4802f00620094574800b139a47d43e5875701650096018802f0086009419c898b001600cc01689af144900ce19c898b0066025caa782b9062100ce01a80330b02262c0108189159e242c48389d105723cc40e9830b23ea217c1a98afd0caa195c37187cb0ba617c4107876f21f22c043a0937d03ed00d64c584a7091a05ac15c8ace805b002c02180210062262c2c0895d005e1a740c4802d011a00cc24689d1061647d419591db0f8a2acc37c85ed10c206f445a805d15f900ce4c58aff13aa0c2caa74031805e1a744c58043004a0ce45148b6f1606025c24681a7005a2c2a017cafb00861c9c4c58021005e55443e387c910e62164573858129fa1bf42f680310d3a389c25486ac8063262c02181890042095c01283391446007404d81dd011100be185802f00162732017c98b00860ce42c0800b060e14a493a8759040100b68518a8929520194066806902c224f2012c043131607440c4802515f201cc8218ac70f8e1e2c11a4025931600b449187cb0eae00843e187c910b220943e288610f6e1dac3e387ad0f161c9c0c483390016551496b85ef001e013c26b8ab1120625dc5738acd037e182408085850baa174c96a81db06a603c40b68171036206d437e86eb028e02ac012402d856e17bc566402583220a82010c98b080200848898ae0804701b45144021867a2be400587270672101c204840115f62b9c57781bf12ee0f3c8fa8af30f8e1f2c3e288730ed621840108089004613f426b84e902921dc457a402388122b9c19e8af915f6002c0df840715de0f3c57991f50f8e21cc34087c3000e0ca401386130c220542010c6811222389c25286130d59004e570869d0416002c007818f037d00260098008803f008c0108397003e004c3368063001a00cc8c687db0f0236249648ef703a2494c8a6827d1dc6002c03581748047004c70040218076007c03180130cda0e5c0368067022e00340108e37231a49ac92987d120f6008c7e7827f1ee2030c7198181004a01c440b8fb3015e3b246a5817d0b76322402881ea80470e5c00f80630cda004c0108e37231a1f443ee811701b23f040118181004a11c47d98ec926923f22011c66d00420e5c0098063003e38dc06c8fc1231a1f44403800d24d6002c01d8f030dde1e847b8940d26263eac23f83b7128e05f2010c0131c02018c08b80670076007c78180130cda0e5c01b918d0fae207401081590302009440b8d192a4e5474a3f870b007e008c05784b50b06298a011c01f022e019c01d802102b2205c031866d030200dc00980251a32549c01f839728fe01c48c687d1100e1f7483d800b00da036423880af037e008c030802d030605bc9e8813f047e50cc75f8ec51d76108c760402d81ee01b401d8ca115a23942011c07b00821374acf40218112007e031835b1e0610e4048801f01a2198a00fc09100c63c0c21e80d91e01004e02a8ebd003e004c0928030803f004c023801f043e008a00fc00b00da004c0238021007a19b411c91d101fe43dc3d080d50a2245347a6870d00b60842009c01f0026009603381668027007c10f8013004747440564013824a0d3c071801f002607d4135401f803e0494010866d00460d3c06f812523a2038c0368ff900260844045891f0b9202da011c01f23a204940718021007a01b4033807502e6057484f94d10a223284108401f8046474435f801f00da084200fd1d1007a077c02b802d01ee01144638fe1003e05e2011c02503be015c0168ff9004500961cb8025024a02bc029402d83be05a2012c2530059008e84280b9003f1c4c906400d813e082401180cb004e007c01c802f001a32ec8b4807d150214f401280dd11fa00d422a83650fa61cec3ed87810fa21f743b980a71ff2477c02481d100da186403c8df51c120ea41cd83a526c2540c6ed801507ba28aa024c0270a7a08240068039003e26c40e383971a3a3ba49ce8e1310663fb46f64035803e0732017c01f010e0272012c1b700470824012808702be009c01a801f0046383495c80270d4e4af2012c01f000e2242011c01f0412008c44886ed0a9e0cc2011c209229a02d200fc209004a4482007c02b0e56007c0088023001e002403b92d70bde002c5b781190906041c50e822500921afca928e451a6e)) (q (ReplayFast.packedGroup 4 0x3c0008015001600ec061843908e6006c1cb801f24d60a0c786400b801e00440058b291b11005600a803b018606dc0038011001e066c0144011813e00740088013072e003c00f82710502036400680011dce3bbc4318eec803b00440098397001a003c000819b28fe35ba008c013072e00340078001002200ec061843924d60074796828b003d0076000800d00260e5c008803b018610e493580d70cda009c9e9937f05923aac00e81b71a69007629f800d0002429c88c91548023004c1cb800d000251fc00840138056004c00dc02b04de0056007819b1c45004e007819b245609c41448d868023003c03182891b19002e141801280034534002800d001600041cb801f03b20af4057951d1e5100060e880150002015c8a6800503360044037803b001e0af46c4828f1dee388c9bf922a8003001c00a805703a24534002800d001600040cd8237004e02bc00d85ef25ee071c0268ff28037028400d8eb51e0e3ca469f82bd05865474440896d1309006e0e881d9003e01fa005c01b03a2002c041401b8192001400782bd003d002e02b8975222500060e8800b0001006615e800e802b02bc05440138512362a007c00f229a2b82007c04300262be43938021001e1cac4c585ef29b202645668aef04b2288a009c04315f60054009800b037e) (q (ReplayFast.packedGroup 2 0xc01540018012003c711800704de0002001d14d0005000680380008007002c00f806d000a0064001400b803e003c03690c6800300046b240079c02000600581b7002a0044006800f0002066c00d800b01b2001c0098397003e0a0c138801703463de44318f7480370054008800f03363dca00ac011001a) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29309 : (runProg 6 (evenMask 217) (s29309,get4 s29309 0) p29309).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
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
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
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
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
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
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h68 h72 h76 h88 h90 h92 h102 h108 h112 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u79 (R u76 Z791 76) 79) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s29309 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3688,Z7757,(R u1 Z3 1)⟩,⟨Z1071,(R (R (R Z5164 u38 38) u102 102) u126 126),Z1071,Z1071⟩,⟨Z2030,Z6175,Z2030,Z2030⟩,⟨(R u127 Z2846 127),(R (R (R Z7203 u24 24) u88 88) u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3874,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1298,(R (R Z5354 u38 38) u102 102),Z1298,Z1298⟩,⟨Z2191,Z6414,Z2191,Z2191⟩,⟨(R u63 Z3024 63),(R (R Z7317 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z512,(R (R (R Z4386 u38 38) u90 90) u102 102),Z512,Z512⟩,⟨Z1511,(R Z5561 u90 90),Z1511,Z1511⟩,⟨(R u112 (R (R Z2504 u80 80) u111 111) 112),Z6691,(R u112 (R (R Z2504 u80 80) u111 111) 112),(R u112 (R (R Z2504 u80 80) u111 111) 112)⟩,⟨(R u63 Z3245 63),(R (R (R Z7506 u24 24) u88 88) u92 92),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4785 u72 72) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1791,Z5786,Z1791,Z1791⟩,⟨Z2664,(R (R Z7068 u24 24) u88 88),Z2664,Z2664⟩,⟨Z3496,Z7596,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3733,(R Z7809 u108 108),(R u65 Z29 65)⟩,⟨Z1108,(R Z5225 u90 90),Z1108,Z1108⟩,⟨Z2107,Z6222,Z2107,Z2107⟩,⟨Z2891,Z7220,Z2891,Z2891⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4006 u72 72),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1364,(R (R (R Z5389 u38 38) u102 102) u126 126),Z1364,Z1364⟩,⟨(R Z2241 u111 111),Z6507,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3079,Z7385,Z3079,Z3079⟩⟩,⟨⟨(R u15 Z622 15),Z4458,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1549 u90 90) u126 126),Z5615,(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨(R u113 Z2533 113),Z6915,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3268 63),(R (R Z7523 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z888,(R (R (R Z4871 u38 38) u72 72) u102 102),Z888,Z888⟩,⟨Z1824,(R (R (R Z5806 u38 38) u102 102) u126 126),Z1824,Z1824⟩,⟨Z2688,(R Z7095 u92 92),Z2688,Z2688⟩,⟨Z3560,(R Z7648 u92 92),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3795,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1141,Z5269,Z1141,Z1141⟩,⟨Z2140,Z6326,Z2140,Z2140⟩,⟨(R u113 Z2943 113),Z7246,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z357,(R (R Z4155 u38 38) u102 102),Z357,Z357⟩,⟨Z1409,Z5471,Z1409,Z1409⟩,⟨Z2327,Z6571,Z2327,Z2327⟩,⟨(R (R Z3122 u92 92) u108 108),(R Z7428 u92 92),(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨Z689,Z4562,Z689,Z689⟩,⟨(R Z1630 u24 24),(R Z5707 u126 126),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2549 49),(R (R Z6957 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3326,(R (R Z7546 u24 24) u88 88),Z3326,Z3326⟩⟩,⟨⟨Z951,(R Z5088 u90 90),Z951,Z951⟩,⟨(R Z1865 u108 108),(R (R Z6046 u24 24) u88 88),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2732 113),Z7127,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3613,(R Z7676 u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3841,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1274,(R (R Z5318 u38 38) u102 102),Z1274,Z1274⟩,⟨Z2167,(R (R Z6375 u24 24) u88 88),Z2167,Z2167⟩,⟨Z2986,Z7282,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z450 65),Z4266,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1490,(R (R (R Z5533 u38 38) u90 90) u102 102),Z1490,Z1490⟩,⟨(R (R Z2369 u38 38) u48 48),(R Z6635 u108 108),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨Z3189,Z7486,Z3189,Z3189⟩⟩,⟨⟨(R Z721 u80 80),(R (R (R Z4620 u38 38) u102 102) u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1735 u38 38),(R Z5752 u126 126),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2596 49),(R Z7028 u108 108),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3418,(R (R Z7564 u24 24) u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u68 Z1006 68),Z5127,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1989,Z6102,Z1989,Z1989⟩,⟨(R (R Z2800 u102 102) u126 126),(R Z7164 u108 108),(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,⟨Z3645,Z7702,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3699,(R Z7762 u108 108),(R u1 Z12 1)⟩,⟨Z1076,Z5196,Z1076,Z1076⟩,⟨Z2049,(R Z6186 u92 92),Z2049,Z2049⟩,⟨(R u127 Z2852 127),(R (R Z7207 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3879,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1302,(R Z5372 u126 126),Z1302,Z1302⟩,⟨Z2203,Z6438,Z2203,Z2203⟩,⟨(R u127 Z3045 127),(R Z7332 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4390 u90 90),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1515,(R (R Z5571 u90 90) u126 126),Z1515,Z1515⟩,⟨(R u49 Z2514 49),Z6710,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3250 127),(R (R (R Z7510 u24 24) u88 88) u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4816 u72 72) u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1808,(R (R Z5791 u38 38) u102 102),Z1808,Z1808⟩,⟨Z2669,(R (R (R Z7083 u24 24) u88 88) u92 92),Z2669,Z2669⟩,⟨Z3508,(R Z7624 u108 108),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3742,Z7831,(R u65 Z34 65)⟩,⟨Z1112,(R (R Z5234 u90 90) u126 126),Z1112,Z1112⟩,⟨Z2112,(R (R Z6238 u24 24) u88 88),Z2112,Z2112⟩,⟨(R Z2907 u88 88),Z7226,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R Z4024 u72 72),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨(R Z1388 u92 92),Z5406,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2256,Z6530,Z2256,Z2256⟩,⟨Z3088,(R (R Z7400 u24 24) u88 88),Z3088,Z3088⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4480 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5641,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2537 113),(R Z6934 u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3295 127),(R (R Z7528 u24 24) u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z912 u90 90),(R Z4881 u72 72),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨Z1832,(R (R Z5814 u38 38) u102 102),Z1832,Z1832⟩,⟨Z2694,Z7100,Z2694,Z2694⟩,⟨Z3572,(R Z7657 u92 92),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3811,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1171,Z5275,Z1171,Z1171⟩,⟨Z2145,(R (R Z6350 u24 24) u88 88),Z2145,Z2145⟩,⟨(R u113 Z2953 113),(R Z7252 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z379 u4 4) u24 24),Z4190,(R (R Z379 u4 4) u24 24),(R (R Z379 u4 4) u24 24)⟩,⟨Z1447,(R Z5510 u90 90),Z1447,Z1447⟩,⟨Z2331,Z6587,Z2331,Z2331⟩,⟨(R u63 Z3126 63),(R Z7432 u92 92),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z695,(R (R Z4592 u38 38) u102 102),Z695,Z695⟩,⟨Z1659,Z5715,Z1659,Z1659⟩,⟨(R u113 Z2569 113),(R Z6976 u92 92),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3375,(R (R Z7550 u24 24) u88 88),Z3375,Z3375⟩⟩,⟨⟨Z965,(R Z5103 u90 90),Z965,Z965⟩,⟨(R Z1894 u38 38),Z6059,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2743 113),Z7134,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3617,(R Z7683 u92 92),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),Z3848,(R u76 (R u68 Z181 68) 76),(R u76 (R u68 Z181 68) 76)⟩,⟨(R Z1285 u90 90),(R Z5329 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2171,(R (R (R Z6382 u24 24) u88 88) u108 108),Z2171,Z2171⟩,⟨Z2990,Z7291,Z2990,Z2990⟩⟩,⟨⟨Z478,(R (R Z4278 u38 38) u102 102),Z478,Z478⟩,⟨Z1496,(R Z5543 u90 90),Z1496,Z1496⟩,⟨(R u112 Z2375 112),(R Z6654 u108 108),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3199,(R (R Z7492 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z730 15),Z4668,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1758,(R (R Z5756 u38 38) u102 102),Z1758,Z1758⟩,⟨(R u49 Z2610 49),(R Z7041 u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3455,(R Z7569 u92 92),Z3455,Z3455⟩⟩,⟨⟨Z1025,Z5138,Z1025,Z1025⟩,⟨Z2004,(R (R Z6115 u24 24) u88 88),Z2004,Z2004⟩,⟨(R (R Z2804 u102 102) u126 126),Z7172,(R (R Z2804 u102 102) u126 126),(R (R Z2804 u102 102) u126 126)⟩,⟨Z3654,(R Z7718 u108 108),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3706,Z7768,(R u65 Z21 65)⟩,⟨Z1084,Z5201,Z1084,Z1084⟩,⟨Z2062,Z6198,Z2062,Z2062⟩,⟨Z2862,(R (R Z7211 u24 24) u88 88),Z2862,Z2862⟩⟩,⟨⟨Z250,Z3884,Z250,Z250⟩,⟨Z1306,Z5379,Z1306,Z1306⟩,⟨Z2229,(R Z6454 u92 92),Z2229,Z2229⟩,⟨(R u127 Z3056 127),Z7344,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4418 u90 90) u126 126),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1519,(R (R Z5599 u38 38) u102 102),Z1519,Z1519⟩,⟨(R u113 Z2525 113),Z6895,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3256 127),(R (R Z7515 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4849 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1814,(R (R Z5796 u38 38) u102 102),Z1814,Z1814⟩,⟨Z2673,(R (R Z7087 u24 24) u88 88),Z2673,Z2673⟩,⟨Z3517,(R Z7634 u92 92),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3749,(R Z7836 u108 108),(R u1 Z42 1)⟩,⟨Z1122,Z5240,Z1122,Z1122⟩,⟨Z2131,Z6287,Z2131,Z2131⟩,⟨(R Z2911 u88 88),(R Z7231 u92 92),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u15 Z309 15),Z4122,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1395,(R (R (R Z5422 u38 38) u90 90) u102 102),Z1395,Z1395⟩,⟨(R Z2266 u12 12),Z6547,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3094,(R (R Z7404 u24 24) u88 88),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z656 79),Z4516,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5661,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2541,(R (R (R Z6947 u24 24) u88 88) u92 92),Z2541,Z2541⟩,⟨(R u127 Z3299 127),(R (R (R Z7534 u24 24) u88 88) u108 108),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z917,Z5062,Z917,Z917⟩,⟨(R u68 Z1848 68),(R Z5852 u126 126),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2698,Z7106,Z2698,Z2698⟩,⟨Z3579,(R Z7664 u92 92),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3823,(R Z113 u4 4),(R Z113 u4 4)⟩,⟨(R Z1180 u88 88),(R (R Z5280 u38 38) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2149,(R (R Z6359 u24 24) u88 88),Z2149,Z2149⟩,⟨Z2961,(R Z7260 u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4218 u38 38) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1470,(R Z5514 u90 90),Z1470,Z1470⟩,⟨(R Z2344 u111 111),Z6598,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u127 Z3162 127),Z7446,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z706,(R (R Z4598 u38 38) u102 102),Z706,Z706⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5719 u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2573 113),Z6989,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3393,(R (R Z7555 u24 24) u88 88),Z3393,Z3393⟩⟩,⟨⟨Z970,(R Z5107 u90 90),Z970,Z970⟩,⟨Z1912,Z6071,Z1912,Z1912⟩,⟨Z2753,(R Z7140 u108 108),Z2753,Z2753⟩,⟨Z3632,Z7688,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z194,Z3859,Z194,Z194⟩,⟨Z1290,(R Z5333 u90 90),Z1290,Z1290⟩,⟨Z2181,(R (R Z6391 u24 24) u88 88),Z2181,Z2181⟩,⟨(R Z3012 u126 126),(R (R Z7307 u24 24) u88 88),(R Z3012 u126 126),(R Z3012 u126 126)⟩⟩,⟨⟨Z484,Z4306,Z484,Z484⟩,⟨Z1501,(R (R (R Z5552 u38 38) u90 90) u102 102),Z1501,Z1501⟩,⟨(R (R Z2399 u102 102) u126 126),Z6667,(R (R Z2399 u102 102) u126 126),(R (R Z2399 u102 102) u126 126)⟩,⟨Z3203,(R (R Z7498 u24 24) u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z735 15),(R Z4692 u126 126),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1762,Z5761,Z1762,Z1762⟩,⟨(R u113 Z2624 113),Z7046,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3462,(R Z7576 u92 92),Z3462,Z3462⟩⟩,⟨⟨Z1052,(R (R Z5148 u38 38) u102 102),Z1052,Z1052⟩,⟨Z2010,Z6139,Z2010,Z2010⟩,⟨(R u63 Z2811 63),(R Z7183 u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3666,(R Z7725 u108 108),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3725,(R Z7788 u108 108),(R u65 Z25 65)⟩,⟨Z1094,(R (R Z5213 u38 38) u102 102),Z1094,Z1094⟩,⟨Z2083,Z6211,Z2083,Z2083⟩,⟨(R Z2883 u24 24),(R Z7215 u92 92),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R Z272 u38 38),(R Z3986 u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1311,(R (R Z5384 u38 38) u102 102),Z1311,Z1311⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z6482 u92 92),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R u127 Z3063 127),Z7359,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),Z4430,(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108)⟩,⟨Z1534,(R (R Z5608 u38 38) u102 102),Z1534,Z1534⟩,⟨(R u113 Z2529 113),(R Z6905 u92 92),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R (R Z7519 u24 24) u88 88),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4866 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1819,(R (R (R Z5801 u38 38) u102 102) u126 126),Z1819,Z1819⟩,⟨Z2682,(R (R Z7091 u24 24) u88 88),Z2682,Z2682⟩,⟨Z3539,(R Z7642 u92 92),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3773,(R Z7846 u108 108),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1126 u88 88),Z5261,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2136,Z6306,Z2136,Z2136⟩,⟨(R u49 Z2926 49),(R Z7237 u92 92),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z343 79),Z4146,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1401,Z5454,Z1401,Z1401⟩,⟨Z2300,Z6559,Z2300,Z2300⟩,⟨(R Z3118 u108 108),(R (R Z7410 u24 24) u88 88),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z660 79),Z4546,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1606,(R Z5671 u126 126),Z1606,Z1606⟩,⟨(R u49 Z2545 49),(R (R Z6952 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3319,(R (R Z7539 u24 24) u88 88),Z3319,Z3319⟩⟩,⟨⟨Z941,Z5076,Z941,Z941⟩,⟨Z1856,Z6034,Z1856,Z1856⟩,⟨(R u49 Z2707 49),Z7118,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3591,(R Z7671 u92 92),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3829,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1239,Z5290,Z1239,Z1239⟩,⟨Z2153,(R (R Z6367 u24 24) u88 88),Z2153,Z2153⟩,⟨Z2977,Z7276,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z441 65),Z4234,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1480,(R (R (R Z5523 u38 38) u90 90) u102 102),Z1480,Z1480⟩,⟨Z2354,Z6615,Z2354,Z2354⟩,⟨(R u127 Z3166 127),Z7460,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z717,(R (R Z4610 u38 38) u102 102),Z717,Z717⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5724 u38 38) u102 102) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2577 113),Z7008,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3399,(R (R (R Z7559 u24 24) u88 88) u108 108),Z3399,Z3399⟩⟩,⟨⟨Z985,(R (R Z5114 u90 90) u126 126),Z985,Z985⟩,⟨(R Z1920 u102 102),Z6087,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2776 u38 38),Z7157,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3639,Z7696,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3864,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1294,Z5340,Z1294,Z1294⟩,⟨(R Z2185 u108 108),(R (R Z6399 u24 24) u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R Z3016 u90 90) u126 126),(R (R Z7313 u24 24) u88 88),(R (R Z3016 u90 90) u126 126),(R (R Z3016 u90 90) u126 126)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4374 u90 90),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1506,(R (R (R Z5557 u38 38) u90 90) u102 102),Z1506,Z1506⟩,⟨(R u112 Z2494 112),(R Z6679 u108 108),(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨(R u63 Z3238 63),(R (R (R Z7502 u24 24) u88 88) u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4751 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1786,Z5769,Z1786,Z1786⟩,⟨(R u113 Z2635 113),Z7052,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3489,Z7582,Z3489,Z3489⟩⟩,⟨⟨Z1059,(R (R Z5159 u38 38) u102 102),Z1059,Z1059⟩,⟨(R Z2025 u111 111),Z6155,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u127 Z2834 127),Z7191,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3682,(R Z7736 u108 108),Z3682,Z3682⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3690,Z7758,(R u1 Z4 1)⟩,⟨Z1072,(R Z5192 u126 126),Z1072,Z1072⟩,⟨Z2036,(R (R Z6178 u24 24) u88 88),Z2036,Z2036⟩,⟨(R u127 Z2847 127),(R (R Z7204 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3875,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1299,(R (R Z5364 u38 38) u102 102),Z1299,Z1299⟩,⟨Z2192,Z6418,Z2192,Z2192⟩,⟨(R u63 Z3025 63),(R (R Z7318 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4387 u38 38) u90 90) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1512,(R (R Z5565 u90 90) u126 126),Z1512,Z1512⟩,⟨(R u112 (R (R (R Z2505 u80 80) u108 108) u111 111) 112),Z6695,(R u112 (R (R (R Z2505 u80 80) u108 108) u111 111) 112),(R u112 (R (R (R Z2505 u80 80) u108 108) u111 111) 112)⟩,⟨(R u63 Z3247 63),(R (R (R (R Z7507 u24 24) u88 88) u92 92) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R Z4790 u38 38) u72 72) u102 102),(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨Z1796,(R Z5788 u126 126),Z1796,Z1796⟩,⟨Z2665,Z7073,Z2665,Z2665⟩,⟨Z3498,Z7604,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3735,(R Z7811 u108 108),(R u65 Z30 65)⟩,⟨Z1109,(R (R (R Z5226 u38 38) u90 90) u102 102),Z1109,Z1109⟩,⟨Z2108,Z6223,Z2108,Z2108⟩,⟨Z2897,Z7221,Z2897,Z2897⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R (R Z4014 u38 38) u72 72) u102 102),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1366,Z5397,Z1366,Z1366⟩,⟨Z2244,(R Z6515 u108 108),Z2244,Z2244⟩,⟨Z3085,(R Z7389 u108 108),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z630 15),(R Z4466 u126 126),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1550 u126 126),(R (R Z5618 u38 38) u102 102),(R Z1550 u126 126),(R Z1550 u126 126)⟩,⟨(R u113 Z2534 113),Z6917,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3269 63),(R (R Z7524 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z889,(R (R (R Z4873 u38 38) u72 72) u102 102),Z889,Z889⟩,⟨Z1826,(R (R Z5808 u38 38) u102 102),Z1826,Z1826⟩,⟨Z2690,Z7096,Z2690,Z2690⟩,⟨Z3561,(R Z7649 u92 92),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3797,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1142,Z5270,Z1142,Z1142⟩,⟨Z2141,(R Z6331 u108 108),Z2141,Z2141⟩,⟨(R u113 Z2946 113),Z7247,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),(R (R Z4156 u38 38) u102 102),(R (R Z374 u4 4) u24 24),(R (R Z374 u4 4) u24 24)⟩,⟨Z1412,(R (R Z5474 u38 38) u102 102),Z1412,Z1412⟩,⟨Z2328,Z6575,Z2328,Z2328⟩,⟨(R (R Z3123 u92 92) u108 108),(R (R Z7429 u92 92) u108 108),(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨Z690,Z4564,Z690,Z690⟩,⟨(R Z1631 u24 24),(R (R Z5708 u38 38) u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2550 49),(R (R Z6958 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3328,(R (R (R Z7547 u24 24) u88 88) u108 108),Z3328,Z3328⟩⟩,⟨⟨Z952,(R (R Z5093 u38 38) u102 102),Z952,Z952⟩,⟨Z1871,(R (R Z6047 u24 24) u88 88),Z1871,Z1871⟩,⟨(R u113 Z2733 113),Z7128,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3614,(R Z7677 u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3842,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1280,Z5320,Z1280,Z1280⟩,⟨Z2168,(R (R Z6378 u24 24) u88 88),Z2168,Z2168⟩,⟨Z2987,(R Z7284 u108 108),Z2987,Z2987⟩⟩,⟨⟨(R u65 Z452 65),Z4270,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1492,(R Z5535 u90 90),Z1492,Z1492⟩,⟨(R (R Z2370 u38 38) u48 48),Z6639,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3194,(R (R (R Z7489 u24 24) u88 88) u92 92),Z3194,Z3194⟩⟩,⟨⟨(R Z723 u80 80),Z4624,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1736,(R (R Z5753 u38 38) u102 102),Z1736,Z1736⟩,⟨(R u49 Z2597 49),(R Z7030 u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3420,(R (R Z7565 u24 24) u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u68 Z1012 68),(R (R Z5129 u38 38) u102 102),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1990,Z6103,Z1990,Z1990⟩,⟨(R Z2801 u126 126),(R Z7165 u108 108),(R Z2801 u126 126),(R Z2801 u126 126)⟩,⟨Z3647,Z7703,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3701,Z7765,(R u1 Z18 1)⟩,⟨Z1081,Z5197,Z1081,Z1081⟩,⟨(R (R Z2051 u38 38) u48 48),Z6190,(R (R Z2051 u38 38) u48 48),(R (R Z2051 u38 38) u48 48)⟩,⟨Z2855,(R (R Z7208 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨Z244,Z3880,Z244,Z244⟩,⟨Z1303,(R (R Z5373 u38 38) u102 102),Z1303,Z1303⟩,⟨Z2204,Z6443,Z2204,Z2204⟩,⟨(R u127 Z3049 127),(R Z7333 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4391 u90 90),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1516,(R (R Z5576 u90 90) u126 126),Z1516,Z1516⟩,⟨(R u49 Z2515 49),(R (R Z6887 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3252 127),(R (R (R Z7511 u24 24) u88 88) u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R (R Z4817 u38 38) u72 72) u90 90) u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1810,(R (R Z5793 u38 38) u102 102),Z1810,Z1810⟩,⟨Z2670,(R (R Z7084 u24 24) u88 88),Z2670,Z2670⟩,⟨Z3510,(R Z7626 u108 108),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z35,Z3745,(R Z7833 u108 108),Z35⟩,⟨Z1119,Z5236,Z1119,Z1119⟩,⟨Z2113,Z6255,Z2113,Z2113⟩,⟨(R Z2908 u88 88),(R Z7227 u92 92),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z300,(R Z4030 u72 72),Z300,Z300⟩,⟨(R Z1390 u92 92),Z5415,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2263 u48 48),Z6535,(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨Z3091,(R (R Z7401 u24 24) u88 88),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z646 79),(R Z4510 u126 126),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5652 u126 126),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2538 113),Z6935,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R (R Z7529 u24 24) u88 88),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨Z913,(R Z4887 u72 72),Z913,Z913⟩,⟨Z1835,(R (R (R Z5815 u38 38) u102 102) u126 126),Z1835,Z1835⟩,⟨Z2695,Z7101,Z2695,Z2695⟩,⟨Z3574,(R Z7658 u92 92),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3813,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1176 u88 88),(R (R Z5277 u38 38) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2146,(R (R (R Z6354 u24 24) u88 88) u92 92),Z2146,Z2146⟩,⟨(R u113 Z2955 113),Z7254,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z406,Z4202,Z406,Z406⟩,⟨Z1452,(R Z5511 u90 90),Z1452,Z1452⟩,⟨Z2339,Z6591,Z2339,Z2339⟩,⟨(R u63 Z3127 63),Z7442,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z702,(R (R Z4593 u38 38) u102 102),Z702,Z702⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5716 u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2570 113),(R Z6980 u92 92),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3378,(R (R Z7551 u24 24) u88 88),Z3378,Z3378⟩⟩,⟨⟨Z966,(R Z5104 u90 90),Z966,Z966⟩,⟨(R Z1896 u38 38),Z6062,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2744 113),Z7135,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3618,(R Z7685 u92 92),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z3849,(R u76 (R u68 Z182 68) 76),(R u76 (R u68 Z182 68) 76)⟩,⟨(R Z1286 u90 90),(R Z5330 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2172,(R (R (R Z6383 u24 24) u88 88) u108 108),Z2172,Z2172⟩,⟨Z2991,Z7292,Z2991,Z2991⟩⟩,⟨⟨(R Z481 u12 12),Z4290,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1497,(R Z5544 u90 90),Z1497,Z1497⟩,⟨(R u112 Z2378 112),(R Z6655 u108 108),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3200,(R (R Z7494 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z731 15),(R Z4672 u126 126),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1759 u102 102),(R (R Z5758 u38 38) u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2621 113),Z7042,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3456,(R Z7571 u92 92),Z3456,Z3456⟩⟩,⟨⟨Z1046,(R (R Z5139 u38 38) u102 102),Z1046,Z1046⟩,⟨Z2006,Z6119,Z2006,Z2006⟩,⟨(R (R Z2805 u102 102) u126 126),Z7173,(R (R Z2805 u102 102) u126 126),(R (R Z2805 u102 102) u126 126)⟩,⟨Z3661,Z7720,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,Z7769,(R u65 Z22 65)⟩,⟨Z1085,Z5205,Z1085,Z1085⟩,⟨(R u112 Z2064 112),Z6199,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2871,(R (R Z7212 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨Z258,Z3885,Z258,Z258⟩,⟨Z1307,Z5380,Z1307,Z1307⟩,⟨Z2230,(R Z6458 u92 92),Z2230,Z2230⟩,⟨(R u127 Z3057 127),Z7347,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4419 u90 90) u126 126),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1520,Z5601,Z1520,Z1520⟩,⟨(R u113 Z2526 113),Z6901,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3257 127),(R (R Z7516 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z4850 u38 38) u72 72) u102 102),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1815,(R (R Z5797 u38 38) u102 102),Z1815,Z1815⟩,⟨Z2678,(R (R Z7088 u24 24) u88 88),Z2678,Z2678⟩,⟨Z3524,(R (R Z7638 u92 92) u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,Z7839,(R u1 Z43 1)⟩,⟨(R Z1123 u88 88),Z5245,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2133,(R (R Z6294 u24 24) u88 88),Z2133,Z2133⟩,⟨Z2912,(R Z7232 u92 92),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z320 15),Z4126,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1396,(R Z5423 u90 90),Z1396,Z1396⟩,⟨(R (R Z2267 u12 12) u48 48),(R Z6551 u108 108),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3096,(R (R (R Z7406 u24 24) u88 88) u108 108),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4518 u38 38) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5662 u126 126),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2542 49),(R (R Z6948 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R (R Z7535 u24 24) u88 88),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨Z922,(R (R Z5064 u38 38) u102 102),Z922,Z922⟩,⟨Z1850,(R Z5935 u108 108),Z1850,Z1850⟩,⟨Z2699,(R Z7107 u92 92),Z2699,Z2699⟩,⟨Z3585,(R Z7665 u92 92),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3826,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1181,(R (R Z5282 u38 38) u102 102),Z1181,Z1181⟩,⟨Z2150,(R (R Z6362 u24 24) u88 88),Z2150,Z2150⟩,⟨Z2965,Z7262,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4219 u38 38) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1471,(R (R Z5520 u90 90) u126 126),Z1471,Z1471⟩,⟨(R Z2345 u111 111),Z6603,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u127 Z3163 127),Z7454,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z714,(R (R Z4600 u38 38) u102 102),Z714,Z714⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5720 u38 38) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2574 113),Z6990,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3394,(R (R Z7556 u24 24) u88 88),Z3394,Z3394⟩⟩,⟨⟨Z972,(R Z5108 u90 90),Z972,Z972⟩,⟨Z1913,Z6075,Z1913,Z1913⟩,⟨Z2755,Z7142,Z2755,Z2755⟩,⟨Z3633,Z7691,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3860,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1291,(R Z5334 u90 90),Z1291,Z1291⟩,⟨Z2182,(R (R Z6394 u24 24) u88 88),Z2182,Z2182⟩,⟨(R (R Z3013 u90 90) u126 126),(R (R (R Z7308 u24 24) u88 88) u92 92),(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4310 u126 126),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1502,(R (R (R Z5553 u38 38) u90 90) u102 102),Z1502,Z1502⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6670,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3232 63),(R (R Z7499 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4704,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1763 u102 102),Z5762,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2632 113),Z7047,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3465,(R Z7577 u92 92),Z3465,Z3465⟩⟩,⟨⟨Z1053,(R Z5156 u126 126),Z1053,Z1053⟩,⟨Z2013,Z6143,Z2013,Z2013⟩,⟨(R u63 Z2814 63),Z7186,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3668,(R Z7726 u108 108),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3726,(R Z7790 u108 108),(R u65 Z26 65)⟩,⟨Z1095,(R Z5222 u90 90),Z1095,Z1095⟩,⟨Z2084,(R Z6214 u108 108),Z2084,Z2084⟩,⟨(R Z2884 u24 24),Z7216,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z281,(R (R Z3994 u72 72) u90 90),Z281,Z281⟩,⟨Z1341,(R (R Z5385 u38 38) u102 102),Z1341,Z1341⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z6486 u92 92),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3068,Z7363,Z3068,Z3068⟩⟩,⟨⟨Z618,Z4432,Z618,Z618⟩,⟨Z1540,Z5610,Z1540,Z1540⟩,⟨(R u113 Z2530 113),Z6906,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3264,(R (R Z7520 u24 24) u88 88),Z3264,Z3264⟩⟩,⟨⟨Z864,(R (R (R Z4868 u38 38) u72 72) u102 102),Z864,Z864⟩,⟨Z1820,(R (R Z5802 u38 38) u102 102),Z1820,Z1820⟩,⟨Z2684,(R (R Z7092 u24 24) u88 88),Z2684,Z2684⟩,⟨Z3543,(R Z7643 u92 92),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3774,(R Z7847 u108 108),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1127,Z5266,Z1127,Z1127⟩,⟨Z2137,Z6310,Z2137,Z2137⟩,⟨(R u49 Z2932 49),Z7241,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z344 79),Z4152,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1403,(R (R Z5455 u38 38) u102 102),Z1403,Z1403⟩,⟨Z2318,Z6562,Z2318,Z2318⟩,⟨(R Z3119 u92 92),(R Z7411 u92 92),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z669,(R Z4550 u126 126),Z669,Z669⟩,⟨(R Z1627 u24 24),(R (R Z5672 u38 38) u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2546 49),(R (R (R Z6954 u24 24) u88 88) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3320,(R (R (R Z7541 u24 24) u88 88) u108 108),Z3320,Z3320⟩⟩,⟨⟨Z948,Z5077,Z948,Z948⟩,⟨(R u68 Z1857 68),Z6035,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u49 Z2719 49),Z7119,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3593,(R Z7672 u92 92),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3830,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1259,Z5296,Z1259,Z1259⟩,⟨Z2154,(R (R Z6370 u24 24) u88 88),Z2154,Z2154⟩,⟨Z2978,Z7277,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z446 65),Z4242,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1481,(R Z5525 u90 90),Z1481,Z1481⟩,⟨Z2355,Z6619,Z2355,Z2355⟩,⟨(R Z3175 u126 126),Z7478,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4612 u38 38) u102 102),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1712,Z5732,Z1712,Z1712⟩,⟨Z2593,Z7020,Z2593,Z2593⟩,⟨Z3412,(R (R (R Z7560 u24 24) u88 88) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R (R Z995 u4 4) u24 24),Z5116,(R (R Z995 u4 4) u24 24),(R (R Z995 u4 4) u24 24)⟩,⟨(R Z1922 u102 102),Z6091,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2778 u38 38),(R Z7158 u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3641,Z7699,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3866,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1295,Z5341,Z1295,Z1295⟩,⟨(R Z2186 u108 108),Z6406,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R Z3017 u90 90) u126 126),(R (R Z7314 u24 24) u88 88),(R (R Z3017 u90 90) u126 126),(R (R Z3017 u90 90) u126 126)⟩⟩,⟨⟨(R u76 Z498 76),(R Z4378 u90 90),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1507,(R (R (R (R Z5558 u38 38) u90 90) u102 102) u126 126),Z1507,Z1507⟩,⟨(R u112 (R (R Z2501 u108 108) u111 111) 112),(R Z6682 u108 108),(R u112 (R (R Z2501 u108 108) u111 111) 112),(R u112 (R (R Z2501 u108 108) u111 111) 112)⟩,⟨(R u63 Z3239 63),(R (R (R Z7503 u24 24) u88 88) u92 92),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4759 u38 38) u72 72) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1787,Z5771,Z1787,Z1787⟩,⟨(R u113 Z2636 113),(R (R Z7054 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3491,(R Z7583 u108 108),Z3491,Z3491⟩⟩,⟨⟨Z1063,(R (R Z5160 u38 38) u102 102),Z1063,Z1063⟩,⟨(R Z2027 u111 111),Z6159,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u127 Z2837 127),Z7196,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3683,Z7740,Z3683,Z3683⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3691,(R Z7759 u108 108),(R u1 Z5 1)⟩,⟨Z1074,(R Z5194 u90 90),Z1074,Z1074⟩,⟨Z2037,(R (R Z6179 u24 24) u88 88),Z2037,Z2037⟩,⟨(R u127 Z2849 127),(R (R Z7205 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3876,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1300,Z5366,Z1300,Z1300⟩,⟨Z2193,Z6423,Z2193,Z2193⟩,⟨(R u63 Z3031 63),(R (R Z7319 u24 24) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R (R Z4388 u38 38) u90 90) u102 102),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1513,(R Z5566 u90 90),Z1513,Z1513⟩,⟨(R u49 Z2509 49),Z6703,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3248 127),(R (R (R Z7508 u24 24) u88 88) u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4797 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1797,(R (R Z5789 u38 38) u102 102),Z1797,Z1797⟩,⟨Z2666,Z7076,Z2666,Z2666⟩,⟨Z3500,Z7617,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3739,(R Z7824 u108 108),(R u65 Z31 65)⟩,⟨Z1110,(R Z5227 u90 90),Z1110,Z1110⟩,⟨Z2109,Z6227,Z2109,Z2109⟩,⟨Z2899,(R Z7222 u108 108),Z2899,Z2899⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R (R (R Z4016 u38 38) u72 72) u102 102),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1381,Z5401,Z1381,Z1381⟩,⟨Z2245,Z6519,Z2245,Z2245⟩,⟨Z3086,Z7395,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z632 15),Z4470,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R (R Z1551 u90 90) u126 126),(R (R Z5623 u38 38) u102 102),(R (R Z1551 u90 90) u126 126),(R (R Z1551 u90 90) u126 126)⟩,⟨(R u113 Z2535 113),Z6921,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3271 63),(R (R (R Z7526 u24 24) u88 88) u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z903,(R (R (R Z4874 u38 38) u72 72) u102 102),Z903,Z903⟩,⟨Z1829,(R (R Z5809 u38 38) u102 102),Z1829,Z1829⟩,⟨Z2691,Z7097,Z2691,Z2691⟩,⟨Z3563,(R Z7651 u92 92),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3799,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1153 u24 24),Z5272,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2142,Z6335,Z2142,Z2142⟩,⟨(R u113 Z2947 113),Z7248,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z377 u24 24),Z4168,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R Z1417 u12 12),Z5492,(R Z1417 u12 12),(R Z1417 u12 12)⟩,⟨Z2329,Z6579,Z2329,Z2329⟩,⟨Z3124,(R Z7430 u92 92),Z3124,Z3124⟩⟩,⟨⟨Z691,Z4584,Z691,Z691⟩,⟨(R (R Z1656 u80 80) u88 88),Z5710,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2551 49),(R Z6971 u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3345,(R (R Z7548 u24 24) u88 88),Z3345,Z3345⟩⟩,⟨⟨Z961,(R Z5101 u126 126),Z961,Z961⟩,⟨(R Z1892 u38 38),(R Z6054 u92 92),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2738 113),Z7131,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3615,(R (R Z7678 u92 92) u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),Z3843,(R u76 (R u68 Z175 68) 76),(R u76 (R u68 Z175 68) 76)⟩,⟨(R Z1282 u90 90),(R Z5327 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2169,(R (R Z6379 u24 24) u88 88),Z2169,Z2169⟩,⟨Z2988,(R Z7286 u108 108),Z2988,Z2988⟩⟩,⟨⟨Z459,Z4274,Z459,Z459⟩,⟨Z1494,(R (R Z5541 u90 90) u126 126),Z1494,Z1494⟩,⟨(R Z2371 u48 48),Z6643,(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨Z3195,(R (R Z7490 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z726 15),Z4652,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1737 u38 38),(R (R Z5754 u38 38) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2598 49),(R (R Z7039 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3451,(R (R Z7566 u24 24) u88 88),Z3451,Z3451⟩⟩,⟨⟨(R (R Z1018 u88 88) u92 92),Z5136,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2001,Z6111,Z2001,Z2001⟩,⟨(R Z2802 u102 102),(R Z7166 u108 108),(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3649,Z7704,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3703,Z7766,(R u65 Z19 65)⟩,⟨Z1082,Z5198,Z1082,Z1082⟩,⟨(R (R Z2052 u38 38) u48 48),Z6194,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨Z2859,(R (R Z7209 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨Z247,Z3881,Z247,Z247⟩,⟨Z1304,Z5375,Z1304,Z1304⟩,⟨Z2214,Z6446,Z2214,Z2214⟩,⟨(R u127 Z3050 127),(R Z7335 u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4396 u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1517,(R (R Z5585 u90 90) u126 126),Z1517,Z1517⟩,⟨(R u49 Z2518 49),Z6891,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3253 127),(R (R Z7512 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4819 u72 72) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1812,(R (R Z5794 u38 38) u102 102),Z1812,Z1812⟩,⟨Z2671,(R (R Z7085 u24 24) u88 88),Z2671,Z2671⟩,⟨Z3512,Z7631,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3746,(R Z7834 u108 108),(R u1 Z40 1)⟩,⟨Z1120,Z5237,Z1120,Z1120⟩,⟨Z2128,(R Z6275 u108 108),Z2128,Z2128⟩,⟨(R Z2909 u88 88),(R Z7228 u92 92),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4042 u72 72),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1392 u92 92),(R Z5420 u90 90),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2264 u12 12) u48 48),Z6539,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3092,(R (R Z7402 u24 24) u88 88),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z647 79),(R Z4512 u126 126),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5653,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2539 113),Z6944,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3297 127),(R (R Z7530 u24 24) u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z914 u90 90),(R Z4901 u72 72),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z1843 u4 4),(R (R (R Z5816 u38 38) u102 102) u126 126),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2696,(R Z7102 u108 108),Z2696,Z2696⟩,⟨Z3575,(R Z7661 u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z88,Z3814,Z88,Z88⟩,⟨(R Z1177 u88 88),(R (R Z5278 u38 38) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2147,(R (R (R Z6355 u24 24) u88 88) u92 92),Z2147,Z2147⟩,⟨(R u113 Z2956 113),Z7255,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4210,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1464,(R (R (R Z5512 u38 38) u90 90) u102 102),Z1464,Z1464⟩,⟨(R Z2342 u111 111),Z6594,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u63 Z3128 63),Z7444,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z704,(R (R Z4595 u38 38) u102 102),Z704,Z704⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5717 u38 38) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2571 113),Z6985,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3380,(R (R (R Z7552 u24 24) u88 88) u108 108),Z3380,Z3380⟩⟩,⟨⟨Z967,(R Z5105 u90 90),Z967,Z967⟩,⟨Z1897,Z6063,Z1897,Z1897⟩,⟨(R u113 Z2745 113),Z7136,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3619,(R Z7686 u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),Z3854,(R u76 (R u68 Z187 68) 76),(R u76 (R u68 Z187 68) 76)⟩,⟨Z1287,(R (R (R Z5331 u38 38) u90 90) u102 102),Z1287,Z1287⟩,⟨Z2179,(R (R Z6387 u24 24) u88 88),Z2179,Z2179⟩,⟨Z2994,(R (R Z7293 u24 24) u88 88),Z2994,Z2994⟩⟩,⟨⟨(R Z482 u12 12),Z4294,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1499,(R (R Z5550 u90 90) u126 126),Z1499,Z1499⟩,⟨Z2381,Z6659,Z2381,Z2381⟩,⟨Z3201,(R (R Z7495 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z732 15),Z4676,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1760 u102 102),(R (R Z5759 u38 38) u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2622 113),Z7043,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3458,(R Z7572 u92 92),Z3458,Z3458⟩⟩,⟨⟨Z1048,Z5146,Z1048,Z1048⟩,⟨Z2007,Z6131,Z2007,Z2007⟩,⟨Z2806,(R (R Z7174 u24 24) u88 88),Z2806,Z2806⟩,⟨Z3663,Z7722,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,Z7775,(R u65 Z23 65)⟩,⟨Z1086,Z5206,Z1086,Z1086⟩,⟨(R u112 Z2073 112),Z6203,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2881 u24 24),(R (R Z7213 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z261,Z3886,Z261,Z261⟩,⟨Z1308,(R (R Z5382 u38 38) u102 102),Z1308,Z1308⟩,⟨Z2231,(R Z6462 u92 92),Z2231,Z2231⟩,⟨(R u127 Z3061 127),(R Z7348 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4420 u90 90) u126 126),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1528,Z5606,Z1528,Z1528⟩,⟨(R u113 Z2527 113),Z6902,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3259 127),(R (R (R Z7517 u24 24) u88 88) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4856 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1817,(R (R Z5799 u38 38) u102 102),Z1817,Z1817⟩,⟨Z2680,(R (R Z7089 u24 24) u88 88),Z2680,Z2680⟩,⟨Z3525,(R Z7640 u92 92),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,Z7840,(R u1 Z44 1)⟩,⟨(R Z1124 u88 88),Z5258,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2134,(R (R Z6295 u24 24) u88 88),Z2134,Z2134⟩,⟨(R u49 Z2920 49),(R Z7234 u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4134 u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1398,(R Z5424 u90 90),Z1398,Z1398⟩,⟨(R (R Z2268 u12 12) u48 48),Z6555,(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,⟨Z3099,(R (R Z7408 u24 24) u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4520 u38 38) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5663 u38 38) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2543 49),(R (R Z6949 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3317,(R (R Z7536 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨Z926,(R Z5072 u126 126),Z926,Z926⟩,⟨(R u68 Z1851 68),Z5947,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2700,(R (R Z7113 u92 92) u108 108),Z2700,Z2700⟩,⟨Z3587,(R (R Z7668 u92 92) u108 108),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3827,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1235,(R (R Z5283 u38 38) u102 102),Z1235,Z1235⟩,⟨Z2151,(R (R Z6363 u24 24) u88 88),Z2151,Z2151⟩,⟨Z2966,Z7264,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4220 u38 38) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1478,(R Z5521 u90 90),Z1478,Z1478⟩,⟨(R Z2347 u111 111),Z6607,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3164 127),(R Z7456 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z715,(R (R Z4602 u38 38) u102 102),Z715,Z715⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5722 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2575 113),(R Z6996 u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3395,(R (R (R Z7557 u24 24) u88 88) u108 108),Z3395,Z3395⟩⟩,⟨⟨Z974,(R Z5109 u90 90),Z974,Z974⟩,⟨(R Z1918 u102 102),Z6079,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2764,Z7144,Z2764,Z2764⟩,⟨Z3635,(R Z7692 u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3861,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1292,(R Z5337 u90 90),Z1292,Z1292⟩,⟨(R Z2183 u108 108),(R (R Z6395 u24 24) u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z3014 u90 90) u126 126),(R (R Z7309 u24 24) u88 88),(R (R Z3014 u90 90) u126 126),(R (R Z3014 u90 90) u126 126)⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4334 u38 38) u102 102),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1503,(R (R (R Z5554 u38 38) u90 90) u102 102),Z1503,Z1503⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6675 u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3234 63),(R (R Z7500 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4708 u126 126),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1765,Z5766,Z1765,Z1765⟩,⟨(R u113 Z2633 113),(R Z7048 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3467,Z7578,Z3467,Z3467⟩⟩,⟨⟨Z1057,(R (R Z5157 u38 38) u102 102),Z1057,Z1057⟩,⟨Z2016,Z6147,Z2016,Z2016⟩,⟨(R u63 Z2815 63),(R (R Z7188 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3670,Z7730,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3729,Z7794,(R u65 Z27 65)⟩,⟨Z1096,(R Z5223 u90 90),Z1096,Z1096⟩,⟨Z2104,(R Z6215 u108 108),Z2104,Z2104⟩,⟨(R Z2885 u24 24),Z7217,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z290,(R Z3998 u72 72),Z290,Z290⟩,⟨Z1343,(R (R Z5387 u38 38) u102 102),Z1343,Z1343⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z6490 u92 92),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3071,Z7364,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4436 u38 38) u102 102),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1547 u90 90),Z5611,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2531 113),Z6910,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3265 63),(R (R Z7521 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z886,(R (R (R Z4869 u38 38) u72 72) u102 102),Z886,Z886⟩,⟨Z1821,(R (R Z5804 u38 38) u102 102),Z1821,Z1821⟩,⟨Z2686,(R (R Z7093 u24 24) u88 88),Z2686,Z2686⟩,⟨Z3553,(R Z7646 u92 92),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3793,(R Z7848 u108 108),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1128 u88 88),(R Z5267 u126 126),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2138,Z6311,Z2138,Z2138⟩,⟨Z2935,(R Z7243 u108 108),Z2935,Z2935⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4153 u38 38) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1405,(R (R Z5464 u38 38) u102 102),Z1405,Z1405⟩,⟨Z2319,Z6563,Z2319,Z2319⟩,⟨(R (R Z3120 u92 92) u108 108),(R Z7425 u92 92),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨Z671,(R (R Z4554 u38 38) u102 102),Z671,Z671⟩,⟨(R Z1628 u24 24),(R (R Z5674 u38 38) u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2547 49),(R (R Z6955 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3324,(R (R Z7543 u24 24) u88 88),Z3324,Z3324⟩⟩,⟨⟨Z949,(R (R Z5079 u38 38) u102 102),Z949,Z949⟩,⟨(R u68 Z1860 68),Z6039,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u113 Z2727 113),Z7122,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3595,(R (R Z7673 u92 92) u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3831,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1260,Z5301,Z1260,Z1260⟩,⟨Z2155,(R (R Z6371 u24 24) u88 88),Z2155,Z2155⟩,⟨Z2981,(R Z7278 u108 108),Z2981,Z2981⟩⟩,⟨⟨(R u65 Z447 65),(R Z4250 u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1482,(R (R Z5531 u90 90) u126 126),Z1482,Z1482⟩,⟨Z2358,Z6623,Z2358,Z2358⟩,⟨Z3182,(R Z7480 u108 108),Z3182,Z3182⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4616 u38 38) u102 102),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1733 u38 38),Z5736,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2594,(R Z7022 u108 108),Z2594,Z2594⟩,⟨Z3413,(R (R Z7561 u24 24) u88 88),Z3413,Z3413⟩⟩,⟨⟨(R (R Z996 u4 4) u24 24),(R (R Z5118 u38 38) u102 102),(R (R Z996 u4 4) u24 24),(R (R Z996 u4 4) u24 24)⟩,⟨Z1977,Z6095,Z1977,Z1977⟩,⟨Z2783,Z7161,Z2783,Z2783⟩,⟨Z3642,(R Z7700 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3868,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1296,(R (R Z5343 u38 38) u102 102),Z1296,Z1296⟩,⟨(R Z2188 u108 108),Z6410,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3018,(R (R (R Z7315 u24 24) u88 88) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z500 76),(R Z4384 u90 90),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1509,(R Z5559 u90 90),Z1509,Z1509⟩,⟨(R u112 (R (R (R Z2502 u80 80) u108 108) u111 111) 112),(R Z6683 u108 108),(R u112 (R (R (R Z2502 u80 80) u108 108) u111 111) 112),(R u112 (R (R (R Z2502 u80 80) u108 108) u111 111) 112)⟩,⟨(R u63 Z3241 63),(R (R (R Z7504 u24 24) u88 88) u92 92),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4774 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1788,Z5772,Z1788,Z1788⟩,⟨Z2645,Z7058,Z2645,Z2645⟩,⟨Z3493,Z7587,Z3493,Z3493⟩⟩,⟨⟨Z1069,(R (R Z5162 u38 38) u102 102),Z1069,Z1069⟩,⟨(R Z2028 u111 111),Z6163,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u127 Z2840 127),Z7200,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3684,(R Z7754 u108 108),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3697,(R Z7761 u108 108),(R u1 Z9 1)⟩,⟨Z1075,Z5195,Z1075,Z1075⟩,⟨Z2040,Z6182,Z2040,Z2040⟩,⟨(R u127 Z2850 127),(R (R Z7206 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3878,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1301,Z5371,Z1301,Z1301⟩,⟨Z2199,Z6435,Z2199,Z2199⟩,⟨(R u63 Z3037 63),Z7321,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4389 u90 90),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1514,(R Z5569 u90 90),Z1514,Z1514⟩,⟨(R u49 Z2511 49),Z6706,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3249 127),(R (R (R Z7509 u24 24) u88 88) u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z4804 u38 38) u72 72) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1798,(R (R Z5790 u38 38) u102 102),Z1798,Z1798⟩,⟨Z2667,(R (R Z7082 u24 24) u88 88),Z2667,Z2667⟩,⟨Z3505,Z7622,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3741,(R Z7826 u108 108),(R u65 Z32 65)⟩,⟨Z1111,(R Z5228 u90 90),Z1111,Z1111⟩,⟨Z2110,Z6230,Z2110,Z2110⟩,⟨Z2906,Z7224,Z2906,Z2906⟩⟩,⟨⟨(R Z298 u102 102),(R Z4018 u72 72),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1382,(R Z5402 u126 126),Z1382,Z1382⟩,⟨Z2250,Z6527,Z2250,Z2250⟩,⟨Z3087,(R (R (R Z7399 u24 24) u88 88) u92 92),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4478 u38 38) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1552 u90 90) u126 126),Z5636,(R (R Z1552 u90 90) u126 126),(R (R Z1552 u90 90) u126 126)⟩,⟨(R u113 Z2536 113),(R (R Z6932 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3273 63),(R (R Z7527 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z911 u90 90),(R (R (R (R Z4875 u38 38) u72 72) u102 102) u126 126),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1830,(R (R (R Z5810 u38 38) u102 102) u126 126),Z1830,Z1830⟩,⟨Z2692,Z7098,Z2692,Z2692⟩,⟨Z3566,(R Z7652 u92 92),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3810,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1154 u24 24),Z5274,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2144,Z6343,Z2144,Z2144⟩,⟨(R u113 Z2952 113),Z7251,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z378 u4 4) u24 24),(R Z4186 u126 126),(R (R Z378 u4 4) u24 24),(R (R Z378 u4 4) u24 24)⟩,⟨(R Z1418 u12 12),(R Z5509 u90 90),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2330,(R Z6583 u108 108),Z2330,Z2330⟩,⟨(R u63 Z3125 63),(R Z7431 u92 92),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z694,(R (R Z4590 u38 38) u102 102),Z694,Z694⟩,⟨(R (R (R Z1657 u80 80) u88 88) u92 92),Z5711,(R (R (R Z1657 u80 80) u88 88) u92 92),(R (R (R Z1657 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2568 113),(R Z6973 u92 92),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3372,(R (R Z7549 u24 24) u88 88),Z3372,Z3372⟩⟩,⟨⟨Z964,(R Z5102 u90 90),Z964,Z964⟩,⟨(R Z1893 u38 38),(R Z6055 u92 92),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2739 113),(R Z7132 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3616,(R (R Z7681 u92 92) u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),Z3847,(R u76 (R u68 Z176 68) 76),(R u76 (R u68 Z176 68) 76)⟩,⟨(R Z1283 u90 90),(R Z5328 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2170,(R (R (R Z6381 u24 24) u88 88) u108 108),Z2170,Z2170⟩,⟨Z2989,Z7290,Z2989,Z2989⟩⟩,⟨⟨Z465,Z4276,Z465,Z465⟩,⟨Z1495,(R (R (R Z5542 u38 38) u90 90) u102 102),Z1495,Z1495⟩,⟨(R (R Z2374 u38 38) u48 48),Z6647,(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨Z3198,(R (R Z7491 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z727 15),Z4664,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1754,(R (R Z5755 u38 38) u102 102),Z1754,Z1754⟩,⟨(R u49 Z2608 49),Z7040,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3452,(R Z7567 u92 92),Z3452,Z3452⟩⟩,⟨⟨Z1023,(R Z5137 u126 126),Z1023,Z1023⟩,⟨Z2002,(R (R Z6114 u24 24) u88 88),Z2002,Z2002⟩,⟨(R (R Z2803 u102 102) u126 126),Z7171,(R (R Z2803 u102 102) u126 126),(R (R Z2803 u102 102) u126 126)⟩,⟨Z3651,Z7716,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3704,Z7767,(R u65 Z20 65)⟩,⟨Z1083,(R (R Z5199 u38 38) u102 102),Z1083,Z1083⟩,⟨(R u112 Z2061 112),Z6195,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2860,(R (R (R Z7210 u24 24) u88 88) u108 108),Z2860,Z2860⟩⟩,⟨⟨Z249,Z3882,Z249,Z249⟩,⟨Z1305,Z5376,Z1305,Z1305⟩,⟨Z2215,(R Z6450 u92 92),Z2215,Z2215⟩,⟨(R u127 Z3051 127),(R Z7341 u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4402 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1518,Z5598,Z1518,Z1518⟩,⟨(R u49 Z2524 49),Z6892,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3254 127),(R (R Z7513 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4825 u72 72) u90 90) u126 126),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1813,(R (R (R Z5795 u38 38) u102 102) u126 126),Z1813,Z1813⟩,⟨Z2672,(R (R Z7086 u24 24) u88 88),Z2672,Z2672⟩,⟨Z3514,(R Z7633 u92 92),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3747,(R Z7835 u108 108),(R u1 Z41 1)⟩,⟨Z1121,(R (R Z5238 u38 38) u102 102),Z1121,Z1121⟩,⟨Z2130,Z6279,Z2130,Z2130⟩,⟨(R Z2910 u88 88),(R Z7230 u92 92),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4046 u72 72) u126 126),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1393,(R Z5421 u90 90),Z1393,Z1393⟩,⟨(R (R Z2265 u12 12) u48 48),Z6543,(R (R Z2265 u12 12) u48 48),(R (R Z2265 u12 12) u48 48)⟩,⟨Z3093,(R (R Z7403 u24 24) u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z648 79),Z4515,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5654 u38 38) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2540 113),(R (R Z6946 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R (R Z7532 u24 24) u88 88),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R Z915 u90 90),(R Z5059 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1845,Z5835,Z1845,Z1845⟩,⟨Z2697,Z7104,Z2697,Z2697⟩,⟨Z3577,(R (R Z7662 u92 92) u108 108),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3817,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1179 u88 88),(R (R Z5279 u38 38) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2148,(R (R Z6358 u24 24) u88 88),Z2148,Z2148⟩,⟨(R u113 Z2958 113),Z7256,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4217 u38 38) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1469,(R Z5513 u90 90),Z1469,Z1469⟩,⟨(R Z2343 u111 111),Z6595,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u63 Z3140 63),Z7445,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z705,(R (R Z4596 u38 38) u102 102),Z705,Z705⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5718 u38 38) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2572 113),(R Z6987 u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3392,(R (R Z7554 u24 24) u88 88),Z3392,Z3392⟩⟩,⟨⟨Z969,(R (R (R Z5106 u38 38) u90 90) u102 102),Z969,Z969⟩,⟨Z1911,Z6067,Z1911,Z1911⟩,⟨Z2750,Z7137,Z2750,Z2750⟩,⟨Z3620,(R Z7687 u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z3858,(R (R u68 Z190 68) u72 72),(R (R u68 Z190 68) u72 72)⟩,⟨Z1289,(R Z5332 u90 90),Z1289,Z1289⟩,⟨Z2180,(R (R Z6390 u24 24) u88 88),Z2180,Z2180⟩,⟨Z3005,Z7296,Z3005,Z3005⟩⟩,⟨⟨(R Z483 u12 12),Z4302,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1500,(R (R (R Z5551 u38 38) u90 90) u102 102),Z1500,Z1500⟩,⟨(R u112 Z2387 112),Z6663,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3202,(R (R (R Z7496 u24 24) u88 88) u108 108),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z734 15),Z4688,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1761 u102 102),(R (R (R Z5760 u38 38) u102 102) u126 126),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2623 113),Z7044,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3460,(R (R Z7573 u92 92) u108 108),Z3460,Z3460⟩⟩,⟨⟨Z1051,(R Z5147 u126 126),Z1051,Z1051⟩,⟨Z2009,Z6135,Z2009,Z2009⟩,⟨(R u63 Z2808 63),Z7177,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3665,(R Z7724 u108 108),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3724,(R Z7782 u108 108),(R u65 Z24 65)⟩,⟨Z1093,(R Z5207 u126 126),Z1093,Z1093⟩,⟨(R (R Z2079 u72 72) u102 102),Z6207,(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R Z2882 u24 24),(R (R Z7214 u24 24) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R Z270 u38 38),(R Z3982 u72 72),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1310,(R (R Z5383 u38 38) u102 102),Z1310,Z1310⟩,⟨Z2235,(R (R Z6474 u92 92) u108 108),Z2235,Z2235⟩,⟨(R u127 Z3062 127),Z7353,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),Z4426,(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨Z1529,(R Z5607 u126 126),Z1529,Z1529⟩,⟨(R u113 Z2528 113),(R (R Z6903 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3261 127),(R (R Z7518 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4859 u38 38) u72 72) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1818,(R (R Z5800 u38 38) u102 102),Z1818,Z1818⟩,⟨Z2681,(R (R (R Z7090 u24 24) u88 88) u108 108),Z2681,Z2681⟩,⟨Z3536,(R Z7641 u92 92),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3765,(R Z7845 u108 108),(R u1 Z45 1)⟩,⟨(R Z1125 u88 88),(R (R Z5259 u38 38) u102 102),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2135,Z6298,Z2135,Z2135⟩,⟨(R u49 Z2921 49),(R Z7236 u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z341 79),Z4138,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1399,(R (R Z5430 u90 90) u126 126),Z1399,Z1399⟩,⟨Z2295,Z6558,Z2295,Z2295⟩,⟨Z3108,(R (R Z7409 u24 24) u88 88),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z659 79),Z4543,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5665,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2544 49),(R (R Z6950 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3318,(R (R Z7537 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨Z935,(R Z5074 u90 90),Z935,Z935⟩,⟨(R u68 Z1854 68),Z6031,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u49 Z2706 49),(R Z7117 u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3589,(R Z7670 u92 92),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3828,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1236,(R (R (R Z5284 u38 38) u102 102) u126 126),Z1236,Z1236⟩,⟨Z2152,(R (R Z6366 u24 24) u88 88),Z2152,Z2152⟩,⟨Z2976,Z7266,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z440 65),Z4228,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1479,(R Z5522 u90 90),Z1479,Z1479⟩,⟨Z2348,(R Z6611 u108 108),Z2348,Z2348⟩,⟨(R u127 Z3165 127),Z7458,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z716,(R (R Z4604 u38 38) u102 102),Z716,Z716⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5723 u38 38) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2576 113),(R Z7004 u108 108),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3397,(R (R (R Z7558 u24 24) u88 88) u108 108),Z3397,Z3397⟩⟩,⟨⟨Z979,(R Z5112 u90 90),Z979,Z979⟩,⟨(R Z1919 u102 102),(R Z6083 u108 108),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2768,Z7146,Z2768,Z2768⟩,⟨Z3637,Z7694,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3862,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1293,(R (R Z5339 u90 90) u126 126),Z1293,Z1293⟩,⟨(R Z2184 u108 108),(R (R Z6398 u24 24) u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3015 u90 90),(R (R Z7310 u24 24) u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4336 u38 38) u102 102),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1504,(R (R (R Z5556 u38 38) u90 90) u102 102),Z1504,Z1504⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6678 u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3235 63),(R (R (R Z7501 u24 24) u88 88) u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4732 u126 126),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1770,Z5768,Z1770,Z1770⟩,⟨(R u113 Z2634 113),Z7050,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3488,Z7579,Z3488,Z3488⟩⟩,⟨⟨Z1058,(R (R Z5158 u38 38) u102 102),Z1058,Z1058⟩,⟨(R Z2024 u111 111),(R Z6151 u108 108),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u63 Z2826 63),(R Z7190 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3680,Z7731,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3730,Z7807,(R u65 Z28 65)⟩,⟨Z1107,(R Z5224 u90 90),Z1107,Z1107⟩,⟨Z2105,Z6219,Z2105,Z2105⟩,⟨Z2888,Z7218,Z2888,Z2888⟩⟩,⟨⟨(R Z294 u72 72),(R Z4002 u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1361,(R (R Z5388 u38 38) u102 102),Z1361,Z1361⟩,⟨(R (R Z2240 u108 108) u111 111),Z6495,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3073,(R Z7365 u108 108),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z621 15),Z4450,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1548 u90 90) u126 126),Z5612,(R (R Z1548 u90 90) u126 126),(R (R Z1548 u90 90) u126 126)⟩,⟨(R u113 Z2532 113),Z6911,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3266 63),(R (R Z7522 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z887,(R (R (R Z4870 u38 38) u72 72) u102 102),Z887,Z887⟩,⟨Z1823,(R (R Z5805 u38 38) u102 102),Z1823,Z1823⟩,⟨Z2687,(R (R Z7094 u24 24) u88 88),Z2687,Z2687⟩,⟨Z3555,(R (R Z7647 u92 92) u108 108),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3794,Z7852,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1129,(R (R Z5268 u38 38) u102 102),Z1129,Z1129⟩,⟨Z2139,Z6323,Z2139,Z2139⟩,⟨(R u113 Z2940 113),Z7245,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z4154 u38 38) u102 102),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1407,Z5468,Z1407,Z1407⟩,⟨Z2326,Z6566,Z2326,Z2326⟩,⟨(R (R Z3121 u92 92) u108 108),(R Z7426 u92 92),(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨Z688,(R (R Z4556 u38 38) u102 102),Z688,Z688⟩,⟨Z1629,(R (R (R Z5679 u38 38) u102 102) u126 126),Z1629,Z1629⟩,⟨(R u49 Z2548 49),(R (R Z6956 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3325,(R (R Z7545 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z950,(R Z5087 u126 126),Z950,Z950⟩,⟨(R u68 Z1863 68),Z6043,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u113 Z2731 113),(R Z7123 u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3596,(R Z7674 u92 92),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3832,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1273,(R Z5312 u126 126),Z1273,Z1273⟩,⟨Z2156,(R (R Z6373 u24 24) u88 88),Z2156,Z2156⟩,⟨Z2984,Z7281,Z2984,Z2984⟩⟩,⟨⟨(R u65 Z449 65),Z4262,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1483,(R Z5532 u90 90),Z1483,Z1483⟩,⟨Z2367,Z6631,Z2367,Z2367⟩,⟨Z3183,(R Z7482 u108 108),Z3183,Z3183⟩⟩,⟨⟨(R Z720 u80 80),(R (R (R Z4618 u38 38) u102 102) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1734 u38 38),Z5741,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2595 49),Z7026,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3417,(R (R Z7563 u24 24) u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u68 Z999 68),(R Z5126 u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1978,Z6098,Z1978,Z1978⟩,⟨Z2792,Z7162,Z2792,Z2792⟩,⟨Z3644,Z7701,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3873,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1297,Z5345,Z1297,Z1297⟩,⟨Z2189,Z6411,Z2189,Z2189⟩,⟨(R u63 Z3019 63),(R (R Z7316 u24 24) u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z510 u90 90),(R (R (R Z4385 u38 38) u90 90) u102 102),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1510,(R Z5560 u90 90),Z1510,Z1510⟩,⟨(R u112 (R (R (R Z2503 u80 80) u108 108) u111 111) 112),(R Z6686 u108 108),(R u112 (R (R (R Z2503 u80 80) u108 108) u111 111) 112),(R u112 (R (R (R Z2503 u80 80) u108 108) u111 111) 112)⟩,⟨(R u63 Z3244 63),(R (R (R Z7505 u24 24) u88 88) u92 92),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z4775 u38 38) u72 72) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1789,(R Z5773 u126 126),Z1789,Z1789⟩,⟨Z2647,Z7065,Z2647,Z2647⟩,⟨Z3495,(R Z7592 u108 108),Z3495,Z3495⟩⟩,⟨⟨Z1070,(R (R Z5163 u38 38) u102 102),Z1070,Z1070⟩,⟨(R Z2029 u111 111),Z6174,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u127 Z2841 127),(R (R Z7202 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3686,Z7755,Z3686,Z3686⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29309 ok29309)
