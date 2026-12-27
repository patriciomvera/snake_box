import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s26694 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 878285499884830736) (lf 90117) (lf 90117)) (node (lf 1351843) (lf 117658213859356) (lf 1351843) (lf 1351843)) (node (lf 50033618214931) (lf 114358336585736) (lf 50033618214931) (lf 50033618214931)) (lf 13872528070710125199416)) (node (node (lf 2885902347) (lf 1474595) (lf 2885902347) (lf 2885902347)) (node (lf 1974417) (lf 123157785346106) (lf 1974417) (lf 1974417)) (node (lf 1585337444088922144) (lf 114360215633956) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 8658034785)) (node (node (lf 14026940557) (lf 1116999922186387510) (lf 14026940557) (lf 14026940557)) (node (lf 136901614280857) (lf 138550545711176) (lf 136901614280857) (lf 136901614280857)) (node (lf 1117024664621465828) (lf 950332) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3260709)) (node (node (lf 6107389979) (lf 100065222246416) (lf 6107389979) (lf 6107389979)) (node (lf 57729259986953) (lf 114360215920676) (lf 57729259986953) (lf 57729259986953)) (lf 1974385) (lf 3473751))) (node (node (node (lf 1597587) (lf 1008913528579162128) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 7600923335263932383260) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15101255833) (lf 765688905285664780) (lf 15101255833) (lf 15101255833)) (lf 16980599027)) (node (node (lf 42332338626565) (lf 13690830883) (lf 42332338626565) (lf 42332338626565)) (node (lf 8929043885775664726162) (lf 14630469704) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1876131) (lf 129753513033766) (lf 1876131) (lf 1876131)) (lf 3162371)) (node (node (lf 15944596496403) (lf 1116998271643877440) (lf 15944596496403) (lf 15944596496403)) (node (lf 855786745484361882) (lf 1135009369000837178) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16040943787) (lf 15570960488) (lf 16040943787) (lf 16040943787)) (lf 3522863)) (node (node (lf 10537361549) (lf 918813493921644560) (lf 10537361549) (lf 10537361549)) (node (lf 129206509461643) (lf 13959422012) (lf 129206509461643) (lf 129206509461643)) (lf 17248952529) (lf 3260771))) (node (node (node (lf 4764803079) (lf 918823944382414872) (lf 4764803079) (lf 4764803079)) (node (lf 12550791339) (lf 123156980039726) (lf 12550791339) (lf 12550791339)) (node (lf 1843419) (lf 111060070252556) (lf 1843419) (lf 1843419)) (lf 14020102025499227553852)) (node (node (lf 13758472325) (lf 16107044931) (lf 13758472325) (lf 13758472325)) (node (lf 93696104730989123407757334) (lf 131955757547606) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7852564517) (lf 936849889508655154) (lf 7852564517) (lf 7852564517)) (lf 3293449)) (node (node (lf 10268893331) (lf 1080977171206242382) (lf 10268893331) (lf 10268893331)) (node (lf 1564859) (lf 9298239982621621616704) (lf 1564859) (lf 1564859)) (node (lf 13429788191944845590604) (lf 129756331671660) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3522875)) (node (node (lf 1269903) (lf 105563317338136) (lf 1269903) (lf 1269903)) (node (lf 15906480269) (lf 15838576735) (lf 15906480269) (lf 15906480269)) (lf 1675407238955417700) (lf 3506545))) (node (node (node (lf 40133852274697) (lf 878304192388087836) (lf 40133852274697) (lf 40133852274697)) (node (lf 61026049810471) (lf 102266795671606) (lf 61026049810471) (lf 61026049810471)) (node (lf 2072733) (lf 11408850964) (lf 2072733) (lf 2072733)) (lf 2056439)) (node (node (lf 13892706439) (lf 1135014320159031342) (lf 13892706439) (lf 13892706439)) (node (lf 35737953558553) (lf 9298023799943902789678) (lf 35737953558553) (lf 35737953558553)) (node (lf 16040911047) (lf 13960151096) (lf 16040911047) (lf 16040911047)) (lf 3326229)) (node (node (lf 10330428896601853558792) (lf 1135030264486920288) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 614467) (lf 14966390792) (lf 614467) (lf 614467)) (lf 7584211023) (lf 3293515)) (node (node (lf 6509830161) (lf 7600923333064909127704) (lf 6509830161) (lf 6509830161)) (node (lf 8781650092016033906830) (lf 630578722407284744) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16577880247) (lf 3416479)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13087408144) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 138548935098396) (lf 1351717) (lf 1351717)) (node (lf 12470512453668770955282) (lf 13959757832) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 17249018089)) (node (node (lf 13624254603) (lf 12215148598) (lf 13624254603) (lf 13624254603)) (node (lf 63225878437907) (lf 12885491776) (lf 63225878437907) (lf 63225878437907)) (node (lf 17248821457) (lf 127554355527716) (lf 17248821457) (lf 17248821457)) (lf 8657838145)) (node (node (lf 7674566190327676371080) (lf 918841538850160698) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1116994424628740248) (lf 1135030263480287328) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 136355549880550) (lf 13959594044) (lf 136355549880550) (lf 136355549880550)) (lf 3211559)) (node (node (lf 14698127515) (lf 112159850332176) (lf 14698127515) (lf 14698127515)) (node (lf 1663051) (lf 12819185706) (lf 1663051) (lf 1663051)) (lf 1657395039200723052) (lf 3490139))) (node (node (node (lf 1409359877) (lf 1135014318145765392) (lf 1409359877) (lf 1409359877)) (node (lf 819750800901554310) (lf 1134992876326420508) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 2039961) (lf 936838891842076684) (lf 2039961) (lf 2039961)) (lf 16846315739)) (node (node (lf 9887797105876965343236) (lf 13825761358) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 101167217918116) (lf 16912449608) (lf 101167217918116) (lf 101167217918116)) (node (lf 1892515) (lf 936849888971784234) (lf 1892515) (lf 1892515)) (lf 3227907)) (node (node (lf 1243006692703223812) (lf 113262784528456) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 9224227823600260169882) (lf 918839882200711232) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224444023324234301610) (lf 129757942218856) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3309875)) (node (node (lf 270351) (lf 1116971880478736400) (lf 270351) (lf 270351)) (node (lf 8634058123378647646346) (lf 14966898758) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 7852679219) (lf 3211625))) (node (node (node (lf 11208302727) (lf 963877532842246168) (lf 11208302727) (lf 11208302727)) (node (lf 8633913991695749628042) (lf 12215287862) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 2072795) (lf 129751768203276) (lf 2072795) (lf 2072795)) (lf 1056887)) (node (node (lf 1140973579) (lf 16643981379) (lf 1140973579) (lf 1140973579)) (node (lf 101717107859607) (lf 136354072559706) (lf 101717107859607) (lf 101717107859607)) (node (lf 129757943210148) (lf 11946049586) (lf 129757943210148) (lf 129757943210148)) (lf 3260685)) (node (node (lf 14429642899) (lf 981902379597906006) (lf 14429642899) (lf 14429642899)) (node (lf 35738222010401) (lf 1135019264605519944) (lf 35738222010401) (lf 35738222010401)) (lf 16980484331) (lf 3408193)) (node (node (lf 1564823) (lf 117657945423896) (lf 1564823) (lf 1564823)) (node (lf 12322848423038629232654) (lf 1826932) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 8121147495) (lf 3277173))) (node (node (node (lf 84122371432583) (lf 927831143905607708) (lf 84122371432583) (lf 84122371432583)) (node (lf 11142328850567594819598) (lf 113261912113206) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 778331) (lf 13288128532) (lf 778331) (lf 778331)) (lf 2023663)) (node (node (lf 9346855575561) (lf 878304194132918326) (lf 9346855575561) (lf 9346855575561)) (node (lf 1405158271937331224) (lf 9150593962542034059310) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 15503777959) (lf 12348981304) (lf 15503777959) (lf 15503777959)) (lf 3391773)) (node (node (lf 12416393367) (lf 1135039060579942512) (lf 12416393367) (lf 12416393367)) (node (lf 1630279) (lf 14966423564) (lf 1630279) (lf 1630279)) (lf 7449927727) (lf 3359055)) (node (node (lf 12953329821) (lf 1008889885857742872) (lf 12953329821) (lf 12953329821)) (node (lf 132506252353743) (lf 936838891573641224) (lf 132506252353743) (lf 132506252353743)) (lf 9150697582724241866934) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 864780748316999696) (lf 1335429) (lf 1335429)) (node (lf 1315106069256880132) (lf 98966516072476) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12618104422856248573974) (lf 9127755784) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 1153058410315186360)) (node (node (lf 13624369291) (lf 12885426211) (lf 13624369291) (lf 13624369291)) (node (lf 100617462112403) (lf 119859653066816) (lf 100617462112403) (lf 100617462112403)) (node (lf 876647) (lf 1044949473765949476) (lf 876647) (lf 876647)) (lf 17249050817)) (node (node (lf 3422724115) (lf 1008913531397734458) (lf 3422724115) (lf 3422724115)) (node (lf 33539064487979) (lf 963870381587365942) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315742763) (lf 13288226886) (lf 7315742763) (lf 7315742763)) (lf 3162411)) (node (node (lf 14698111115) (lf 131951059927056) (lf 14698111115) (lf 14698111115)) (node (lf 58829174300683) (lf 122607492825138) (lf 58829174300683) (lf 58829174300683)) (lf 16175194349) (lf 3440993))) (node (node (node (lf 2483200005) (lf 10201096216) (lf 2483200005) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 100067235512366) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12765696389844703002698) (lf 765688910251900940) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 16846119099)) (node (node (lf 9731940491) (lf 14631067738) (lf 9731940491) (lf 9731940491)) (node (lf 12148162724) (lf 131955086458956) (lf 12148162724) (lf 12148162724)) (node (lf 1990851) (lf 127554758180906) (lf 1990851) (lf 1990851)) (lf 3318163)) (node (node (lf 1677910035) (lf 138551552344136) (lf 1677910035) (lf 1677910035)) (node (lf 68723839311901) (lf 1116998268757803072) (lf 68723839311901) (lf 68723839311901)) (node (lf 68726792478797) (lf 1044949476047650886) (lf 68726792478797) (lf 68726792478797)) (lf 3506487)) (node (node (lf 516119) (lf 810733705034432536) (lf 516119) (lf 516119)) (node (lf 182526178598986) (lf 1704127) (lf 182526178598986) (lf 182526178598986)) (lf 16577880243) (lf 3309933))) (node (node (node (lf 11208417415) (lf 1080971123154092056) (lf 11208417415) (lf 11208417415)) (node (lf 11476967565) (lf 13691682892) (lf 11476967565) (lf 11476967565)) (node (lf 1843405) (lf 114358605201420) (lf 1843405) (lf 1843405)) (lf 974959)) (node (node (lf 5301723147) (lf 878301994572759086) (lf 5301723147) (lf 5301723147)) (node (lf 135801968418983) (lf 136355548954736) (lf 135801968418983) (lf 135801968418983)) (node (lf 7047274567) (lf 8707908135768241799218) (lf 7047274567) (lf 7047274567)) (lf 3440913)) (node (node (lf 7896026202252887867526) (lf 1135024766928781398) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 96718788228421268288241696) (lf 1135043453861691464) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16980517101) (lf 3522881)) (node (node (lf 2214830105) (lf 138548666662936) (lf 2214830105) (lf 2214830105)) (node (lf 131405666967755) (lf 13960208500) (lf 131405666967755) (lf 131405666967755)) (lf 7986798679) (lf 3375481))) (node (node (node (lf 79174032212100) (lf 1008895937198424092) (lf 79174032212100) (lf 79174032212100)) (node (lf 16040452263) (lf 131953610063926) (lf 16040452263) (lf 16040452263)) (node (lf 1827035) (lf 15570108436) (lf 1827035) (lf 1827035)) (lf 1958079)) (node (node (lf 1224996691971784712) (lf 918841538581725238) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 106115288719541) (lf 1135009372759359546) (lf 106115288719541) (lf 106115288719541)) (node (lf 66527500755017) (lf 1062963873617641528) (lf 66527500755017) (lf 66527500755017)) (lf 3359007)) (node (node (lf 828750302635278472) (lf 7084234350616960499728) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 98531217785703672605851654) (lf 1564692) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16175194319) (lf 3490127)) (node (node (lf 12953329809) (lf 95667980976156) (lf 12953329809) (lf 12953329809)) (node (lf 123709085556881) (lf 8707610875103090622472) (lf 123709085556881) (lf 123709085556881)) (lf 66528440295481) (lf 107212584542232)))) (node (node (node (node (lf 1597575) (lf 927848735286345744) (lf 1597575) (lf 1597575)) (node (lf 1026919682161262724) (lf 7084369465202851627036) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1843415) (lf 8707908112678497615880) (lf 1843415) (lf 1843415)) (lf 8389615707)) (node (node (lf 15944059559947) (lf 589859) (lf 15944059559947) (lf 15944059559947)) (node (lf 102816619585683) (lf 138551351017536) (lf 102816619585683) (lf 102816619585683)) (node (lf 1892581) (lf 108862791794726) (lf 1892581) (lf 1892581)) (lf 17248952545)) (node (node (lf 5570453523) (lf 963875884313002048) (lf 5570453523) (lf 5570453523)) (node (lf 94905178124558541550600218) (lf 7600923351756606799930) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16040960235) (lf 127556905664586) (lf 16040960235) (lf 16040960235)) (lf 3309867)) (node (node (lf 33537050976269) (lf 98965710766096) (lf 33537050976269) (lf 33537050976269)) (node (lf 129206509478091) (lf 778300) (lf 129206509478091) (lf 129206509478091)) (lf 17248952557) (lf 3539297))) (node (node (node (lf 90169349832837) (lf 878304192119652376) (lf 90169349832837) (lf 90169349832837)) (node (lf 10994520702000933650442) (lf 112161863598126) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14698504347) (lf 9395732492) (lf 14698504347) (lf 14698504347)) (lf 68727732019261)) (node (node (lf 9731940485) (lf 15033172035) (lf 9731940485) (lf 9731940485)) (node (lf 65424767508519) (lf 131955220676686) (lf 65424767508519) (lf 65424767508519)) (node (lf 7852597349) (lf 1044949474168602666) (lf 7852597349) (lf 7852597349)) (lf 3383707)) (node (node (lf 3691175955) (lf 1008918479804039244) (lf 3691175955) (lf 3691175955)) (node (lf 516155) (lf 8265105220901695832128) (lf 516155) (lf 516155)) (node (lf 110016824881924623630630988) (lf 127557308317778) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3227961)) (node (node (lf 1319055) (lf 95667712540696) (lf 1319055) (lf 1319055)) (node (lf 15906480331) (lf 1826898) (lf 15906480331) (lf 15906480331)) (lf 68727597867109) (lf 3408241))) (node (node (node (lf 1122313) (lf 10469531676) (lf 1122313) (lf 1122313)) (node (lf 15906152589) (lf 15033860192) (lf 15906152589) (lf 15906152589)) (node (lf 15101173917) (lf 8707908114877520871436) (lf 15101173917) (lf 15101173917)) (lf 2105591)) (node (node (lf 13892722831) (lf 963877534318641198) (lf 13892722831) (lf 13892722831)) (node (lf 9076653869361651925142) (lf 1008905284255219758) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16040927463) (lf 1044936275599523896) (lf 16040927463) (lf 16040927463)) (lf 3178773)) (node (node (lf 31337759301641) (lf 1080987066810892384) (lf 31337759301641) (lf 31337759301641)) (node (lf 17248559289) (lf 9298240000213807661152) (lf 17248559289) (lf 17248559289)) (lf 16980484301) (lf 3342663)) (node (node (lf 2214797329) (lf 1008905282778824728) (lf 2214797329) (lf 2214797329)) (node (lf 8781650092566125297862) (lf 6272523563778688778248) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16712130791) (lf 3539321))) (node (node (node (lf 1138699) (lf 1134996726765027356) (lf 1138699) (lf 1138699)) (node (lf 1974447) (lf 12482838586) (lf 1974447) (lf 1974447)) (node (lf 193522637217886) (lf 828752495416639524) (lf 193522637217886) (lf 193522637217886)) (lf 8658067569)) (node (node (lf 14026940559) (lf 1008906383028650038) (lf 14026940559) (lf 14026940559)) (node (lf 136902151184567) (lf 1008911881727639616) (lf 136902151184567) (lf 136902151184567)) (node (lf 13282160193960349040712) (lf 13556596796) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3522847)) (node (node (lf 6107144219) (lf 702640711539064848) (lf 6107144219) (lf 6107144219)) (node (lf 963883583311200390) (lf 14966226964) (lf 963883583311200390) (lf 963883583311200390)) (lf 16040911055) (lf 3293523)) (node (node (lf 303139) (lf 105563585773596) (lf 303139) (lf 303139)) (node (lf 1008921229322190992) (lf 8560090965708674318344) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 113643749955258445950943288) (lf 112163272884259))))) (node (node (node (node (node (lf 155653) (lf 734172510832263184) (lf 155653) (lf 155653)) (node (lf 1368227) (lf 123155772080156) (lf 1368227) (lf 1368227)) (node (lf 63227757748243) (lf 1044909887320457224) (lf 63227757748243) (lf 63227757748243)) (lf 16712130793)) (node (node (lf 5033517067) (lf 1474723) (lf 5033517067) (lf 5033517067)) (node (lf 16174817425) (lf 131953878499386) (lf 16174817425) (lf 16174817425)) (node (lf 1843409) (lf 108862657576996) (lf 1843409) (lf 1843409)) (lf 8658034753)) (node (node (lf 10805715081) (lf 1135014320695902262) (lf 10805715081) (lf 10805715081)) (node (lf 136902151184537) (lf 1008918478797406284) (lf 136902151184537) (lf 136902151184537)) (node (lf 1117024664621465828) (lf 13959315516) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3309861)) (node (node (lf 10537361555) (lf 102264245534736) (lf 10537361555) (lf 10537361555)) (node (lf 180326886875206) (lf 12819152934) (lf 180326886875206) (lf 180326886875206)) (lf 62129856946281) (lf 3490135))) (node (node (node (lf 7158066364012550996100) (lf 1080953530431176720) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 7896071240443822080028) (lf 100617059360903) (lf 100617059360903)) (node (lf 16711868569) (lf 801717702841499660) (lf 16711868569) (lf 16711868569)) (lf 16980599019)) (node (node (lf 42333143965709) (lf 13691543628) (lf 42333143965709) (lf 42333143965709)) (node (lf 8929061900174174208146) (lf 15033172040) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1925351) (lf 114360350031910) (lf 1925351) (lf 1925351)) (lf 3187075)) (node (node (lf 15944596496389) (lf 1116999922857476160) (lf 15944596496389) (lf 15944596496389)) (node (lf 1126004372998078634) (lf 8855446063959214129210) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16846250187) (lf 15839395948) (lf 16846250187) (lf 16846250187)) (lf 3162419)) (node (node (lf 10805813389) (lf 927820693310603280) (lf 10805813389) (lf 10805813389)) (node (lf 8634058124478226456770) (lf 129755190755388) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 9445818464107210014928) (lf 3309923))) (node (node (node (lf 4765048839) (lf 918841536568459288) (lf 4765048839) (lf 4765048839)) (node (lf 15772016811) (lf 131953073193006) (lf 15772016811) (lf 15772016811)) (node (lf 15101288653) (lf 13959790604) (lf 15101288653) (lf 15101288653)) (lf 16980599021)) (node (node (lf 13758603405) (lf 16107724912) (lf 13758603405) (lf 13758603405)) (node (lf 101717107957927) (lf 136353804124246) (lf 101717107957927) (lf 101717107957927)) (node (lf 15906709733) (lf 11945869362) (lf 15906709733) (lf 15906709733)) (lf 3326217)) (node (node (lf 10268893319) (lf 1080977173353726030) (lf 10268893319) (lf 10268893319)) (node (lf 1564855) (lf 9298276011418640646208) (lf 1564855) (lf 1564855)) (lf 13429788193594314358860) (lf 3277117)) (node (node (lf 1564827) (lf 10201137176) (lf 1564827) (lf 1564827)) (node (lf 1062963875027697804) (lf 15839518828) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 1675407239156768868) (lf 3539313))) (node (node (node (lf 9739988966106397196292) (lf 864780749122306076) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 61026049777679) (lf 105565330604086) (lf 61026049777679) (lf 61026049777679)) (node (lf 16980222109) (lf 11945787412) (lf 16980222109) (lf 16980222109)) (lf 2056431)) (node (node (lf 13892968591) (lf 105565197197376) (lf 13892968591) (lf 13892968591)) (node (lf 66524816023607) (lf 1008901980485648430) (lf 66524816023607) (lf 66524816023607)) (node (lf 16040911015) (lf 12348702776) (lf 16040911015) (lf 16040911015)) (lf 3375385)) (node (node (lf 10330428900450345598984) (lf 1117024659922944112) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 680003) (lf 122609506254856) (lf 680003) (lf 680003)) (lf 7584210991) (lf 3342667)) (node (node (lf 6510092321) (lf 7896071238244798824472) (lf 6510092321) (lf 6510092321)) (node (lf 123709085573325) (lf 738665108095533064) (lf 123709085573325) (lf 123709085573325)) (lf 16577781975) (lf 3506557)))) (node (node (node (node (lf 1106053) (lf 878297594512916496) (lf 1106053) (lf 1106053)) (node (lf 160531180961796) (lf 7084333436405832597532) (lf 160531180961796) (lf 160531180961796)) (node (lf 1761367) (lf 9127477256) (lf 1761367) (lf 1761367)) (lf 141303956185273)) (node (node (lf 11476787339) (lf 13087719478) (lf 11476787339) (lf 11476787339)) (node (lf 11289920813158002606098) (lf 112163071557696) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 15101206689) (lf 129753378816036) (lf 15101206689) (lf 15101206689)) (lf 17249050873)) (node (node (lf 1204243) (lf 927848738104918074) (lf 1204243) (lf 1204243)) (node (lf 1116998273120780440) (lf 7896071254737473241142) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 136355549880548) (lf 1062977062656868412) (lf 136355549880548) (lf 136355549880548)) (lf 3227943)) (node (node (lf 12550627475) (lf 113259361976336) (lf 12550627475) (lf 12550627475)) (node (lf 50033081294923) (lf 114360618573866) (lf 50033081294923) (lf 50033081294923)) (lf 1657395039200723048) (lf 3318163))) (node (node (node (lf 2483101701) (lf 878287699444989976) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981531652258) (lf 9150593952646429409308) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 136354475983000) (lf 747674507984289804) (lf 136354475983000) (lf 136354475983000)) (lf 16846315707)) (node (node (lf 9887797112474236461066) (lf 13826023502) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 101167217918116) (lf 113263388508236) (lf 101167217918116) (lf 101167217918116)) (node (lf 1990891) (lf 11408998442) (lf 1990891) (lf 1990891)) (lf 3260675)) (node (node (lf 1243008891726479364) (lf 119859854393416) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 35738222026781) (lf 927847081589669952) (lf 35738222026781) (lf 35738222026781)) (node (lf 1941613) (lf 15570206824) (lf 1941613) (lf 1941613)) (lf 3326259)) (node (node (lf 221207) (lf 1134986279256653840) (lf 221207) (lf 221207)) (node (lf 8634058124478159274122) (lf 13557555274) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 7986896979) (lf 3178861))) (node (node (node (lf 13355786375) (lf 981891931351760920) (lf 13355786375) (lf 13355786375)) (node (lf 1400997) (lf 12483723322) (lf 1400997) (lf 1400997)) (node (lf 1794205) (lf 9396191244) (lf 1794205) (lf 1794205)) (lf 1056879)) (node (node (lf 1140973575) (lf 16644595832) (lf 1140973575) (lf 1140973575)) (node (lf 135802102669479) (lf 131956428636256) (lf 135802102669479) (lf 135802102669479)) (node (lf 1892455) (lf 127555295051826) (lf 1892455) (lf 1892455)) (lf 3293453)) (node (node (lf 12282159239) (lf 1008923977362178134) (lf 12282159239) (lf 12282159239)) (node (lf 70922862567481) (lf 1008919572671742024) (lf 70922862567481) (lf 70922862567481)) (lf 15906726093) (lf 3440961)) (node (node (lf 1826967) (lf 123155503644696) (lf 1826967) (lf 1826967)) (node (lf 12322920488879339945998) (lf 13960208466) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 8121147479) (lf 3309941))) (node (node (node (lf 84122371432581) (lf 927848736091652124) (lf 84122371432581) (lf 84122371432581)) (node (lf 11745452199) (lf 117659958689846) (lf 11745452199) (lf 11745452199)) (node (lf 778327) (lf 13556596756) (lf 778327) (lf 778327)) (lf 2023647)) (node (node (lf 10035172900632860393480) (lf 864791194952532022) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1405189058732695606) (lf 102266661568570) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 9076870068535266164902) (lf 8707755016679445807160) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473693)) (node (node (lf 10805780617) (lf 1135043458626453624) (lf 10805780617) (lf 10805780617)) (node (lf 47834058006599) (lf 114362028228620) (lf 47834058006599) (lf 47834058006599)) (lf 7449731119) (lf 3408207)) (node (node (lf 10805780625) (lf 8265069170114444247064) (lf 10805780625) (lf 10805780625)) (node (lf 123709085573265) (lf 8560027915313891016712) (lf 123709085573265) (lf 123709085573265)) (lf 2039929) (lf 3441023)))) (node (node (node (node (lf 1597573) (lf 107212047974416) (lf 1597573) (lf 1597573)) (node (lf 1315106069256880132) (lf 1008905283047260188) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 16577650887) (lf 8560199052099731406856) (lf 16577650887) (lf 16577650887)) (lf 2056315)) (node (node (lf 13624500363) (lf 12886237248) (lf 13624500363) (lf 13624500363)) (node (lf 133602945179827) (lf 123158187999296) (lf 133602945179827) (lf 133602945179827)) (node (lf 942183) (lf 114360216092708) (lf 942183) (lf 942183)) (lf 17249018097)) (node (node (lf 5570207763) (lf 1080966176089964602) (lf 5570207763) (lf 5570207763)) (node (lf 33539064422427) (lf 8265060179407863906358) (lf 33539064422427) (lf 33539064422427)) (node (lf 7449960491) (lf 129755660517446) (lf 7449960491) (lf 7449960491)) (lf 3195179)) (node (node (lf 14698373275) (lf 136349106503696) (lf 14698373275) (lf 14698373275)) (node (lf 58829979607051) (lf 14966784056) (lf 58829979607051) (lf 58829979607051)) (lf 16175194345) (lf 3473761))) (node (node (node (lf 9463472261) (lf 13087473688) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 102266258800686) (lf 1400875) (lf 1400875)) (node (lf 12765696389844703002650) (lf 97865930522636) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 9298289549712696230074)) (node (node (lf 10537246859) (lf 14631329882) (lf 10537246859) (lf 10537246859)) (node (lf 12349513892) (lf 136353133035596) (lf 12349513892) (lf 12349513892)) (node (lf 8929278100447367282850) (lf 129753781469226) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326211)) (node (node (lf 1677910023) (lf 927853686511222860) (lf 1677910023) (lf 1677910023)) (node (lf 1423205656064114716) (lf 1135012667535720512) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 68727060930661) (lf 1044949476316086346) (lf 68727060930661) (lf 68727060930661)) (lf 3522871)) (node (node (lf 86441664369572614215221262) (lf 7084252369413516525592) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1495254455082893324) (lf 1827024) (lf 1495254455082893324) (lf 1495254455082893324)) (lf 16846315699) (lf 3342701))) (node (node (node (lf 13355901063) (lf 1116999920173121560) (lf 13355901063) (lf 13355901063)) (node (lf 1351821) (lf 13825900622) (lf 1351821) (lf 1351821)) (node (lf 2072801) (lf 1044949472155336716) (lf 2072801) (lf 2072801)) (lf 909375)) (node (node (lf 5301723143) (lf 107214061240366) (lf 5301723143) (lf 5301723143)) (node (lf 135801968418967) (lf 138554572243056) (lf 135801968418967) (lf 135801968418967)) (node (lf 7047274535) (lf 12348522552) (lf 7047274535) (lf 7047274535)) (lf 3457297)) (node (node (lf 1253401) (lf 1008926176385433690) (lf 1253401) (lf 1253401)) (node (lf 11806492703664705601568) (lf 8265069198701746569292) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 16175177933) (lf 3547567)) (node (node (lf 2214830097) (lf 7084333434206809341976) (lf 2214830097) (lf 2214830097)) (node (lf 114912858300559) (lf 129757338304620) (lf 114912858300559) (lf 114912858300559)) (lf 7986798647) (lf 3424633))) (node (node (node (lf 83572078723204) (lf 1008913529384468508) (lf 83572078723204) (lf 83572078723204)) (node (lf 8781505959233624260750) (lf 136351656640566) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1827031) (lf 15838576660) (lf 1827031) (lf 1827031)) (lf 9445859000902036996286)) (node (node (lf 1224996691971768328) (lf 927848737836482614) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 101717107974297) (lf 105565196451904) (lf 101717107974297) (lf 101717107974297)) (node (lf 66527500738633) (lf 114361558270008) (lf 66527500738633) (lf 66527500738633)) (lf 3408159)) (node (node (lf 1269787) (lf 8264825971336519286800) (lf 1269787) (lf 1269787)) (node (lf 98531217821732469624815622) (lf 778260) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16175194287) (lf 3539279)) (node (node (lf 15100813457) (lf 12080873500) (lf 15100813457) (lf 15100813457)) (node (lf 132505178579089) (lf 93467615510536) (lf 132505178579089) (lf 132505178579089)) (lf 70926621122617) (lf 107212852977692)))) (node (node (node (node (lf 1204363) (lf 963877532305375248) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 837755297430192156) (lf 1368103) (lf 1368103)) (node (lf 2040023) (lf 1044909888126124040) (lf 2040023) (lf 2040023)) (lf 8389615675)) (node (node (lf 42332338626571) (lf 1335368) (lf 42332338626571) (lf 42332338626571)) (node (lf 133603213631667) (lf 13690830920) (lf 133603213631667) (lf 133603213631667)) (node (lf 1925349) (lf 111061815083046) (lf 1925349) (lf 1925349)) (lf 17248952513)) (node (node (lf 12013723795) (lf 1008911880586788928) (lf 12013723795) (lf 12013723795)) (node (lf 102816351084699) (lf 7896071256936496496698) (lf 102816351084699) (lf 102816351084699)) (node (lf 16846266603) (lf 129755928952906) (lf 16846266603) (lf 16846266603)) (lf 3326251)) (node (node (lf 10477894764999764770828) (lf 9297978747454954586128) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 113813212455051) (lf 1826876) (lf 113813212455051) (lf 113813212455051)) (lf 16175177937) (lf 3162467))) (node (node (node (lf 1105927) (lf 864780748853870616) (lf 1105927) (lf 1105927)) (node (lf 10994736881380318601250) (lf 113261375242286) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 16846119067) (lf 114358605021196) (lf 16846119067) (lf 16846119067)) (lf 68727329366077)) (node (node (lf 10537279629) (lf 15033983072) (lf 10537279629) (lf 10537279629)) (node (lf 65424767508503) (lf 136353267253326) (lf 65424767508503) (lf 65424767508503)) (node (lf 7047258149) (lf 114360618745898) (lf 7047258149) (lf 7047258149)) (lf 3178761)) (node (node (lf 5838659603) (lf 1117004870861127756) (lf 5838659603) (lf 5838659603)) (node (lf 516151) (lf 9298122889031309770816) (lf 516151) (lf 516151)) (node (lf 13429788193594314408036) (lf 129756331606098) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3277113)) (node (node (lf 1564833) (lf 12080840728) (lf 1564833) (lf 1564833)) (node (lf 13758980237) (lf 15570821224) (lf 13758980237) (lf 13758980237)) (lf 13724936103172250681444) (lf 3441009))) (node (node (node (lf 13745036271623) (lf 13087506460) (lf 13745036271623) (lf 13745036271623)) (node (lf 129753781928076) (lf 16107602032) (lf 129753781928076) (lf 129753781928076)) (node (lf 16980385949) (lf 1044912087149379596) (lf 16980385949) (lf 16980385949)) (lf 2105583)) (node (node (lf 11745222795) (lf 1008913530592428078) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651826838) (lf 9297978763947629002798) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577798375) (lf 1062950674377441336) (lf 16577798375) (lf 16577798375)) (lf 3227925)) (node (node (lf 31337759285257) (lf 1080987068958376032) (lf 31337759285257) (lf 31337759285257)) (node (lf 1153027620231119008) (lf 9298276037806919712880) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 9298240007368016167116) (lf 3424585)) (node (node (lf 4362346521) (lf 7084369463003828371480) (lf 4362346521) (lf 4362346521)) (node (lf 8191291231262545068174) (lf 76974940848136) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16712130775) (lf 3187075))) (node (node (node (lf 2885787659) (lf 1135014318951071772) (lf 2885787659) (lf 2885787659)) (node (lf 16174669969) (lf 112162668904506) (lf 16174669969) (lf 16174669969)) (node (lf 193520556818464) (lf 101166076067876) (lf 193520556818464) (lf 193520556818464)) (lf 8658067553)) (node (node (lf 9731940489) (lf 1008913531129298998) (lf 9731940489) (lf 9731940489)) (node (lf 136901614297241) (lf 1080969475765698624) (lf 136901614297241) (lf 136901614297241)) (node (lf 13282196222757368004680) (lf 1703996) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3178789)) (node (node (lf 3959644179) (lf 8264843985735028801552) (lf 3959644179) (lf 3959644179)) (node (lf 1035941177349128326) (lf 12819136548) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16040911023) (lf 3342675)) (node (node (lf 319523) (lf 10469572636) (lf 319523) (lf 319523)) (node (lf 1080987069898670224) (lf 101164197019656) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 13872528070710259515448) (lf 117660831105059))))) (node (node (node (node (node (lf 155655) (lf 878287698908119056) (lf 155655) (lf 155655)) (node (lf 1400995) (lf 131951865233436) (lf 1400995) (lf 1400995)) (node (lf 12470512453668972421186) (lf 74774575808520) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 136905775456441)) (node (node (lf 9597722763) (lf 1474627) (lf 9597722763) (lf 9597722763)) (node (lf 131954281660560) (lf 136351925076026) (lf 131954281660560) (lf 131954281660560)) (node (lf 2105569) (lf 111061680865316) (lf 2105569) (lf 2105569)) (lf 8657969249)) (node (node (lf 14026940553) (lf 864793393975787578) (lf 14026940553) (lf 14026940553)) (node (lf 864792845495992472) (lf 1008923976355545174) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 131957033582820) (lf 127557308317756) (lf 131957033582820) (lf 131957033582820)) (lf 3326245)) (node (node (lf 10537361547) (lf 105562780467216) (lf 10537361547) (lf 10537361547)) (node (lf 180324806475784) (lf 14966636582) (lf 180324806475784) (lf 180324806475784)) (lf 13577380161132323242088) (lf 3359067))) (node (node (node (lf 1089541) (lf 1080971122617221136) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 8265006121918684200988) (lf 127005875364007) (lf 127005875364007)) (node (lf 2040033) (lf 9395404812) (lf 2040033) (lf 2040033)) (lf 16980599003)) (node (node (lf 9887580933094851559428) (lf 13690830915) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8929061901273685835922) (lf 16107044936) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1990887) (lf 1044949473900167206) (lf 1990887) (lf 1990887)) (lf 3195139)) (node (node (lf 10182728842672787832836) (lf 1135012670153392192) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1126004372998078618) (lf 9150593969139103825978) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16846250155) (lf 1704052) (lf 16846250155) (lf 16846250155)) (lf 3227955)) (node (node (lf 87971467575436) (lf 981863889644355600) (lf 87971467575436) (lf 87971467575436)) (node (lf 8043708269824413548682) (lf 14966227004) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 7986913395) (lf 3342691))) (node (node (node (lf 9597689991) (lf 927848735823216664) (lf 9597689991) (lf 9597689991)) (node (lf 12550758539) (lf 136351119769646) (lf 12550758539) (lf 12550758539)) (node (lf 16980386011) (lf 9395912716) (lf 16980386011) (lf 16980386011)) (lf 17249050861)) (node (node (lf 7526974222789667537028) (lf 16643981347) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 101717107957911) (lf 123159932829786) (lf 101717107957911) (lf 101717107957911)) (node (lf 15638241445) (lf 111062620389426) (lf 15638241445) (lf 15638241445)) (lf 3178765)) (node (node (lf 12282175639) (lf 1117005970372755534) (lf 12282175639) (lf 12282175639)) (node (lf 1564847) (lf 927853678659469384) (lf 1564847) (lf 1564847)) (lf 139104396091627) (lf 3350935)) (node (node (lf 1826971) (lf 112160387203096) (lf 1826971) (lf 1826971)) (node (lf 1695823) (lf 1564788) (lf 1695823) (lf 1695823)) (lf 2023543) (lf 3178869))) (node (node (node (lf 9740205138888510980100) (lf 107212853280796) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11142112669538808283150) (lf 12214403126) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1135030266031079580) (lf 12348489748) (lf 1135030266031079580) (lf 1135030266031079580)) (lf 2056415)) (node (node (lf 7600842263877932630150) (lf 123157383241824) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 66524279136281) (lf 1116988373153153070) (lf 66524279136281) (lf 66524279136281)) (node (lf 16577781959) (lf 127555697705016) (lf 16577781959) (lf 16577781959)) (lf 3424537)) (node (node (lf 10330428900450345582600) (lf 1117024662070427760) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1630403) (lf 105012756185100) (lf 1630403) (lf 1630403)) (lf 7449960527) (lf 3391821)) (node (node (lf 10805813401) (lf 8265006119719660945432) (lf 10805813401) (lf 10805813401)) (node (lf 132505178595533) (lf 9126969352) (lf 132505178595533) (lf 132505178595533)) (lf 16577781943) (lf 3539325)))) (node (node (node (node (lf 1138821) (lf 878301992559493136) (lf 1138821) (lf 1138821)) (node (lf 160535408844834) (lf 837768497206870044) (lf 160535408844834) (lf 160535408844834)) (node (lf 47834326425623) (lf 127552476479496) (lf 47834326425623) (lf 47834326425623)) (lf 17249018041)) (node (node (lf 13624270987) (lf 12483584058) (lf 13624270987) (lf 13624270987)) (node (lf 11289920815357025861650) (lf 113262583201856) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 876645) (lf 11006804004) (lf 876645) (lf 876645)) (lf 17249050865)) (node (node (lf 1543675923) (lf 963877535123947578) (lf 1543675923) (lf 1543675923)) (node (lf 1116998273120764056) (lf 8265006136212335362102) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 1925227) (lf 111063962566726) (lf 1925227) (lf 1925227)) (lf 3309863)) (node (node (lf 14698111123) (lf 117657408552976) (lf 14698111123) (lf 14698111123)) (node (lf 58829174317131) (lf 122606955954218) (lf 58829174317131) (lf 58829174317131)) (lf 1657395039200706664) (lf 3375457))) (node (node (node (lf 1409392645) (lf 10200834072) (lf 1409392645) (lf 1409392645)) (node (lf 1035923583015338118) (lf 9298167905236374257692) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 67626072694859) (lf 91268860657676) (lf 67626072694859) (lf 67626072694859)) (lf 16846250203)) (node (node (lf 9887797112474035109892) (lf 14362632278) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12349513906) (lf 117661435084876) (lf 12349513906) (lf 12349513906)) (node (lf 1925315) (lf 108863060230186) (lf 1925315) (lf 1925315)) (lf 3285391)) (node (node (lf 1243008891927830532) (lf 123158389325896) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 68723839311931) (lf 1008911876090298432) (lf 68723839311931) (lf 68723839311931)) (node (lf 68727060930667) (lf 15838642284) (lf 68727060930667) (lf 68727060930667)) (lf 3359031)) (node (node (lf 221199) (lf 9150593946049359642640) (lf 221199) (lf 221199)) (node (lf 1679437) (lf 14966931530) (lf 1679437) (lf 1679437)) (lf 7986896947) (lf 3244397))) (node (node (node (lf 11208351879) (lf 1008913529116033048) (lf 11208351879) (lf 11208351879)) (node (lf 1400973) (lf 12886376512) (lf 1400973) (lf 1400973)) (node (lf 14698520733) (lf 8707754992490189996044) (lf 14698520733) (lf 14698520733)) (lf 1007735)) (node (node (lf 3154255887) (lf 16912769148) (lf 3154255887) (lf 3154255887)) (node (lf 135802102669463) (lf 136354475212896) (lf 135802102669463) (lf 135802102669463)) (node (lf 7449944167) (lf 129754318340146) (lf 7449944167) (lf 7449944167)) (lf 3326221)) (node (node (lf 14429642887) (lf 1080981571400237142) (lf 14429642887) (lf 14429642887)) (node (lf 11806208975238779568160) (lf 1117015860944044104) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 139104396091621) (lf 3473729)) (node (node (lf 1564815) (lf 131951596797976) (lf 1564815) (lf 1564815)) (node (lf 12322920488879339913230) (lf 13959422034) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 8121147447) (lf 3342709))) (node (node (node (lf 684626317392527492) (lf 963877533110681628) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11745452175) (lf 119858981978166) (lf 11745452175) (lf 11745452175)) (node (lf 778319) (lf 1703956) (lf 778319) (lf 778319)) (lf 2023615)) (node (node (lf 1224988445433233416) (lf 878307492667850806) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1405189058262908952) (lf 1008908583192756282) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1908841) (lf 8560199078488010473528) (lf 1908841) (lf 1908841)) (lf 3490077)) (node (node (lf 12416458905) (lf 5756068777307456864272) (lf 12416458905) (lf 12416458905)) (node (lf 56630687899719) (lf 114358605307916) (lf 56630687899719) (lf 56630687899719)) (lf 16175194347) (lf 3440975)) (node (node (lf 12953329817) (lf 8265105198911463276568) (lf 12953329817) (lf 12953329817)) (node (lf 132505178595473) (lf 8707601867903835865096) (lf 132505178595473) (lf 132505178595473)) (lf 66528440393833) (lf 3506559)))) (node (node (node (node (lf 1138823) (lf 918841536031588368) (lf 1138823) (lf 1138823)) (node (lf 12148056197) (lf 1080962877085319196) (lf 12148056197) (lf 12148056197)) (node (lf 14430036119) (lf 114358336765960) (lf 14430036119) (lf 14430036119)) (lf 8389615731)) (node (node (lf 7453250302387237781643) (lf 12885450816) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 102816485367955) (lf 131954281152576) (lf 102816485367955) (lf 102816485367955)) (node (lf 942187) (lf 101166210285606) (lf 942187) (lf 942187)) (lf 17249018081)) (node (node (lf 5570224147) (lf 1116999922454822970) (lf 5570224147) (lf 5570224147)) (node (lf 67624059232299) (lf 8265105215404137693238) (lf 67624059232299) (lf 67624059232299)) (node (lf 8255266859) (lf 13288505414) (lf 8255266859) (lf 8255266859)) (lf 3244331)) (node (node (lf 8043618171440365453450) (lf 138548129792016) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 99740291179273090748661770) (lf 114362028589112) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16175194321) (lf 3490145))) (node (node (node (lf 11074084997) (lf 878297595049787416) (lf 11074084997) (lf 11074084997)) (node (lf 32438747488267) (lf 105564793733166) (lf 32438747488267) (lf 32438747488267)) (node (lf 12765696389844702937114) (lf 101164465455116) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 2072701)) (node (node (lf 13758472331) (lf 15033172003) (lf 13758472331) (lf 13758472331)) (node (lf 1499191) (lf 138552156323916) (lf 1499191) (lf 1499191)) (node (lf 1876069) (lf 11409457194) (lf 1876069) (lf 1876069)) (lf 3350935)) (node (node (lf 3691192343) (lf 981896882039767116) (lf 3691192343) (lf 3691192343)) (node (lf 1564735) (lf 8265069192104676802624) (lf 1564735) (lf 1564735)) (node (lf 68727060930637) (lf 114362766229578) (lf 68727060930637) (lf 68727060930637)) (lf 3178809)) (node (node (lf 1319067) (lf 8264843990133075312664) (lf 1319067) (lf 1319067)) (node (lf 14027432139) (lf 1564754) (lf 14027432139) (lf 14027432139)) (lf 137455464243378) (lf 3285391))) (node (node (node (lf 13356032135) (lf 1135014318682636312) (lf 13356032135) (lf 13356032135)) (node (lf 1941669) (lf 14362771542) (lf 1941669) (lf 1941669)) (node (lf 1843357) (lf 114358605479948) (lf 1843357) (lf 1843357)) (lf 115457138689183988937637950)) (node (node (lf 5301985295) (lf 918841538044854318) (lf 5301985295) (lf 5301985295)) (node (lf 7010591510958326464662) (lf 138555109113976) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7986798631) (lf 909828284765143096) (lf 7986798631) (lf 7986798631)) (lf 3490065)) (node (node (lf 13745439023113) (lf 1117012567442522202) (lf 13745439023113) (lf 13745439023113)) (node (lf 11806492703664705568800) (lf 8265105227498765598796) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 16980484325) (lf 3162439)) (node (node (lf 4362346525) (lf 8264925054926368129048) (lf 4362346525) (lf 4362346525)) (node (lf 131405666967751) (lf 630578715964833800) (lf 131405666967751) (lf 131405666967751)) (lf 7986667575) (lf 3449251))) (node (node (node (lf 83572548509830) (lf 1080971123422527516) (lf 83572548509830) (lf 83572548509830)) (node (lf 1581231) (lf 138550679928886) (lf 1581231) (lf 1581231)) (node (lf 1827023) (lf 950292) (lf 1827023) (lf 1827023)) (lf 2105473)) (node (node (lf 9731956877) (lf 963877534855512118) (lf 9731956877) (lf 9731956877)) (node (lf 136901614297269) (lf 918839889180065856) (lf 136901614297269) (lf 136901614297269)) (node (lf 66528037642313) (lf 8707908139066776682552) (lf 66528037642313) (lf 66528037642313)) (lf 3440927)) (node (node (lf 1946378259) (lf 85771570872336) (lf 1946378259) (lf 1946378259)) (node (lf 127008023109831) (lf 1826836) (lf 127008023109831) (lf 127008023109831)) (lf 16040943823) (lf 3162451)) (node (node (lf 15101075617) (lf 100066027552796) (lf 15101075617) (lf 15101075617)) (node (lf 132506252353681) (lf 8560054936911655288840) (lf 132506252353681) (lf 132506252353681)) (lf 66528306077753) (lf 107214061027363)))) (node (node (node (node (lf 1335435) (lf 981891930814890000) (lf 1335435) (lf 1335435)) (node (lf 10847144907794593103878) (lf 8264979100320919928860) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1761433) (lf 1062924286635638792) (lf 1761433) (lf 1761433)) (lf 8255332411)) (node (node (lf 42333143932939) (lf 589891) (lf 42333143932939) (lf 42333143932939)) (node (lf 6863008549520194945170) (lf 13825065032) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1990885) (lf 13960003622) (lf 1990885) (lf 1990885)) (lf 17248821441)) (node (node (lf 12013756563) (lf 1008913531800387648) (lf 12013756563) (lf 12013756563)) (node (lf 138001260109995) (lf 8265006138411358617658) (lf 138001260109995) (lf 138001260109995)) (node (lf 15906726091) (lf 13556940874) (lf 15906726091) (lf 15906726091)) (lf 3359023)) (node (node (lf 10478020867438799962132) (lf 864770298124697616) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 129206375243915) (lf 108864469516348) (lf 129206375243915) (lf 129206375243915)) (lf 17248952553) (lf 3195235))) (node (node (node (lf 1006706695) (lf 878307490654584856) (lf 1006706695) (lf 1006706695)) (node (lf 10994736874783047434250) (lf 117659421818926) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 138003407790235) (lf 1062926485121630220) (lf 138003407790235) (lf 138003407790235)) (lf 14020102025499227619436)) (node (node (lf 13758505101) (lf 16107044899) (lf 13758505101) (lf 13758505101)) (node (lf 65424633258023) (lf 138552290541646) (lf 65424633258023) (lf 65424633258023)) (node (lf 7852630117) (lf 8707908131370195288106) (lf 7852630117) (lf 7852630117)) (lf 3211529)) (node (node (lf 5838659591) (lf 1135019269370642508) (lf 5838659591) (lf 5838659591)) (node (lf 516143) (lf 8855446067257749012544) (lf 516143) (lf 516143)) (node (lf 13429734148749317144652) (lf 1062977069367787624) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3359035)) (node (node (lf 1826977) (lf 100065759117336) (lf 1826977) (lf 1826977)) (node (lf 15906513101) (lf 15571083368) (lf 15906513101) (lf 15906513101)) (lf 1675407239156768882) (lf 3457393))) (node (node (node (lf 40133852209159) (lf 878301993364799516) (lf 40133852209159) (lf 40133852209159)) (node (lf 1433647) (lf 16644472952) (lf 1433647) (lf 1433647)) (node (lf 2072781) (lf 1062926485658894348) (lf 2072781) (lf 2072781)) (lf 2105567)) (node (node (lf 13892706443) (lf 1080971124630487086) (lf 13892706443) (lf 13892706443)) (node (lf 9076653868811560468630) (lf 7084387489496965791790) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15638257863) (lf 108863999754296) (lf 15638257863) (lf 15638257863)) (lf 3277077)) (node (node (lf 10330320810210796666888) (lf 1117015863829921888) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1597507) (lf 1564767) (lf 1597507) (lf 1597507)) (lf 1957999) (lf 3162443)) (node (node (lf 6509830169) (lf 8264961083723387158552) (lf 6509830169) (lf 6509830169)) (node (lf 8781650092566125297806) (lf 8559919828922833928200) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16712130743) (lf 3219847))) (node (node (node (lf 5033271307) (lf 11678277678) (lf 5033271307) (lf 5033271307)) (node (lf 1581201) (lf 113262180548666) (lf 1581201) (lf 1581201)) (node (lf 1585337444088922144) (lf 936849888569131044) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 8658067521)) (node (node (lf 114908697043081) (lf 1080963977066709046) (lf 114908697043081) (lf 114908697043081)) (node (lf 106115288703129) (lf 112162266251336) (lf 106115288703129) (lf 106115288703129)) (node (lf 136905372803303) (lf 15570108476) (lf 136905372803303) (lf 136905372803303)) (lf 3195173)) (node (node (lf 3959644171) (lf 95667175669776) (lf 3959644171) (lf 3959644171)) (node (lf 1035945575395639430) (lf 14966620196) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16040714415) (lf 3359063)) (node (node (lf 352291) (lf 112160655638556) (lf 352291) (lf 352291)) (node (lf 1080987069898653840) (lf 936849886690082824) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 13872496543863466164280) (lf 123158389325859))))) (node (node (node (node (node (lf 155659) (lf 10939924496) (lf 155659) (lf 155659)) (node (lf 1466531) (lf 136349911810076) (lf 1466531) (lf 1466531)) (node (lf 12470512451469747699730) (lf 111059801817096) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 16712130745)) (node (node (lf 10403029131) (lf 1597620) (lf 10403029131) (lf 10403029131)) (node (lf 1466419) (lf 138550948364346) (lf 1466419) (lf 1466419)) (node (lf 1843361) (lf 13959987236) (lf 1843361) (lf 1843361)) (lf 8657969217)) (node (node (lf 14027071633) (lf 107214866546746) (lf 14027071633) (lf 14027071633)) (node (lf 1116998273120780468) (lf 1080987067951743072) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 136355080093924) (lf 129756331606076) (lf 136355080093924) (lf 136355080093924)) (lf 3162407)) (node (node (lf 12550643867) (lf 9664266256) (lf 12550643867) (lf 12550643867)) (node (lf 180326886875144) (lf 1062940778772815910) (lf 180326886875144) (lf 180326886875144)) (lf 1657386792662171752) (lf 3391835))) (node (node (node (lf 872488965) (lf 1116999919636250640) (lf 872488965) (lf 872488965)) (node (lf 127005338427527) (lf 1008892084880998428) (lf 127005338427527) (lf 127005338427527)) (node (lf 1843353) (lf 90169349013516) (lf 1843353) (lf 1843353)) (lf 16980598971)) (node (node (lf 81000833945388945089052676) (lf 13691805772) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101716973740197) (lf 16643981384) (lf 101716973740197) (lf 101716973740197)) (node (lf 1892547) (lf 101166478721066) (lf 1892547) (lf 1892547)) (lf 3219847)) (node (node (lf 1243008891927830546) (lf 112163272884296) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 1126004372998013082) (lf 9298167921729048674362) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15772246187) (lf 15570108498) (lf 15772246187) (lf 15772246187)) (lf 3277107)) (node (node (lf 270359) (lf 1008885487811231760) (lf 270359) (lf 270359)) (node (lf 8634004080183119200394) (lf 13289119814) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7852679251) (lf 3178857))) (node (node (node (lf 10134560903) (lf 963859940656201752) (lf 10134560903) (lf 10134560903)) (node (lf 15772115115) (lf 138550143057966) (lf 15772115115) (lf 15772115115)) (node (lf 1794253) (lf 127552744914956) (lf 1794253) (lf 1794253)) (lf 140754468946156)) (node (node (lf 1171471) (lf 16644333688) (lf 1171471) (lf 1171471)) (node (lf 135802102669491) (lf 131956025983066) (lf 135802102669491) (lf 135802102669491)) (node (lf 15906676901) (lf 13960101938) (lf 15906676901) (lf 15906676901)) (lf 3244301)) (node (node (lf 12282159251) (lf 1135020368882270286) (lf 12282159251) (lf 12282159251)) (node (lf 1581121) (lf 1008918473160097864) (lf 1581121) (lf 1581121)) (lf 16175177963) (lf 3375425)) (node (node (lf 1237135) (lf 113259898847256) (lf 1237135) (lf 1237135)) (node (lf 43435743043599) (lf 950367) (lf 43435743043599) (lf 43435743043599)) (lf 8121147507) (lf 3228021))) (node (node (node (lf 9740205143286557491204) (lf 918841536836894748) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11142328850567594852366) (lf 112162400469046) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 794719) (lf 491540) (lf 794719) (lf 794719)) (lf 2056383)) (node (node (lf 1187857) (lf 131953476264048) (lf 1187857) (lf 1187857)) (node (lf 66524816023577) (lf 8265060175009817395246) (lf 66524816023577) (lf 66524816023577)) (node (lf 16577781927) (lf 129754720993336) (lf 16577781927) (lf 16577781927)) (lf 3490073)) (node (node (lf 10268893321) (lf 1135039058432458864) (lf 10268893321) (lf 10268893321)) (node (lf 1663171) (lf 12818939916) (lf 1663171) (lf 1663171)) (lf 7449960495) (lf 3490125)) (node (node (lf 10805813393) (lf 8855301930079440338968) (lf 10805813393) (lf 10805813393)) (node (lf 114912858316945) (lf 90169080578056) (lf 114912858316945) (lf 114912858316945)) (lf 16577650871) (lf 3359103)))) (node (node (node (node (lf 1204357) (lf 837759150552727568) (lf 1204357) (lf 1204357)) (node (lf 1315106069256880132) (lf 864790094971142172) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12618104422856248672278) (lf 129751499767816) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16712016057)) (node (node (lf 11476885643) (lf 13087752250) (lf 11476885643) (lf 11476885643)) (node (lf 102816619602099) (lf 117660629778496) (lf 102816619602099) (lf 102816619602099)) (node (lf 942181) (lf 114360215814180) (lf 942181) (lf 942181)) (lf 17249050849)) (node (node (lf 1812111379) (lf 1008908582051905594) (lf 1812111379) (lf 1812111379)) (node (lf 1531963) (lf 9298023804341949300790) (lf 1531963) (lf 1531963)) (node (lf 7315742795) (lf 13960265798) (lf 7315742795) (lf 7315742795)) (lf 3326247)) (node (node (lf 12550627467) (lf 123154966773776) (lf 12550627467) (lf 12550627467)) (node (lf 58829979623499) (lf 12819251250) (lf 58829979623499) (lf 58829979623499)) (lf 132507192107241) (lf 3408225))) (node (node (node (lf 2483134469) (lf 10939990040) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981061849222) (lf 12081020974) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 67626072629275) (lf 93467883945996) (lf 67626072629275) (lf 67626072629275)) (lf 16846250171)) (node (node (lf 9887797112474236461060) (lf 14362894422) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 101167217918116) (lf 123158993305676) (lf 101167217918116) (lf 101167217918116)) (node (lf 1925283) (lf 13960036394) (lf 1925283) (lf 1925283)) (lf 3293443)) (node (node (lf 1237015) (lf 131954482479176) (lf 1237015) (lf 1237015)) (node (lf 68723570860061) (lf 1080969471201968192) (lf 68723570860061) (lf 68723570860061)) (node (lf 62129722712141) (lf 936859786455629894) (lf 62129722712141) (lf 62129722712141)) (lf 3424567)) (node (node (lf 188431) (lf 85772107743256) (lf 188431) (lf 188431)) (node (lf 59928551710733) (lf 1703999) (lf 59928551710733) (lf 59928551710733)) (lf 7718199347) (lf 3260781))) (node (node (node (lf 13355835527) (lf 1080953530968047640) (lf 13355835527) (lf 13355835527)) (node (lf 1941675) (lf 1474632) (lf 1941675) (lf 1941675)) (node (lf 16980336797) (lf 891789699818504204) (lf 16980336797) (lf 16980336797)) (lf 1007727)) (node (node (lf 5301739535) (lf 16913031292) (lf 5301739535) (lf 5301739535)) (node (lf 100617327796375) (lf 138553498501216) (lf 100617327796375) (lf 100617327796375)) (node (lf 7986815079) (lf 11946328114) (lf 7986815079) (lf 7986815079)) (lf 3375377)) (node (node (lf 14429905047) (lf 1117010368419266646) (lf 14429905047) (lf 14429905047)) (node (lf 11806492703664705601592) (lf 1135030259721961544) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 16175177957) (lf 3506497)) (node (node (lf 8191210140627507527822) (lf 136349643374616) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 114912858300615) (lf 129756332286060) (lf 114912858300615) (lf 114912858300615)) (lf 7986896951) (lf 3252619))) (node (node (node (lf 684626317392527492) (lf 981891931620196380) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11745419407) (lf 123157516910646) (lf 11745419407) (lf 11745419407)) (node (lf 1843423) (lf 671764) (lf 1843423) (lf 1843423)) (lf 1958111)) (node (node (lf 1224996691971784716) (lf 107214598111286) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1405189058732695576) (lf 1080966177230815290) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 66528037642343) (lf 1044949475108126776) (lf 66528037642343) (lf 66528037642343)) (lf 3522845)) (node (node (lf 12416393353) (lf 83572547584016) (lf 12416393353) (lf 12416393353)) (node (lf 56630687883271) (lf 122604942688268) (lf 56630687883271) (lf 56630687883271)) (lf 16175194343) (lf 3457359)) (node (node (lf 15100813465) (lf 9298239960631389061144) (lf 15100813465) (lf 15100813465)) (node (lf 132506252353741) (lf 8560036922513145774088) (lf 132506252353741) (lf 132506252353741)) (lf 66528440393785) (lf 3539327)))) (node (node (node (node (lf 1204359) (lf 927831143100301328) (lf 1204359) (lf 1204359)) (node (lf 15369412773) (lf 1135006072613863452) (lf 15369412773) (lf 15369412773)) (node (lf 1108007568553853078) (lf 1044949471886901256) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8389615723)) (node (node (lf 1155085) (lf 13087801408) (lf 1155085) (lf 1155085)) (node (lf 133603213615283) (lf 136352327729216) (lf 133603213615283) (lf 133603213615283)) (node (lf 106994141370981130044981282) (lf 11140562982) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 17249018049)) (node (node (lf 5570256915) (lf 1135009371618508858) (lf 5570256915) (lf 5570256915)) (node (lf 94905178124558541550665754) (lf 9298239977124063477814) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7181262891) (lf 13960298570) (lf 7181262891) (lf 7181262891)) (lf 3260715)) (node (node (lf 1286173) (lf 783705504831881232) (lf 1286173) (lf 1286173)) (node (lf 120410416455883) (lf 1564732) (lf 120410416455883) (lf 120410416455883)) (lf 16175177961) (lf 3514795))) (node (node (node (lf 11074117765) (lf 878301993096364056) (lf 11074117765) (lf 11074117765)) (node (lf 58827831894059) (lf 11677532206) (lf 58827831894059) (lf 58827831894059)) (node (lf 16846119115) (lf 936849886958518284) (lf 16846119115) (lf 16846119115)) (lf 68727732084797)) (node (node (lf 86321394720901) (lf 15033720928) (lf 86321394720901) (lf 86321394720901)) (node (lf 31339772698647) (lf 123159127523406) (lf 31339772698647) (lf 31339772698647)) (node (lf 7315726437) (lf 8707755008982864412714) (lf 7315726437) (lf 7315726437)) (lf 3482023)) (node (node (lf 5838675991) (lf 1008918477656555596) (lf 5838675991) (lf 5838675991)) (node (lf 532543) (lf 9298086860234290741312) (lf 532543) (lf 532543)) (node (lf 68726792429645) (lf 1062960570519355466) (lf 68726792429645) (lf 68726792429645)) (lf 3211577)) (node (node (lf 1319063) (lf 8855139800492854706200) (lf 1319063) (lf 1319063)) (node (lf 130306155323595) (lf 778322) (lf 130306155323595) (lf 130306155323595)) (lf 68727597867123) (lf 3375473))) (node (node (node (lf 7305658333200028598407) (lf 10940022812) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1941645) (lf 14631207002) (lf 1941645) (lf 1941645)) (node (lf 16980385997) (lf 76973599244300) (lf 16980385997) (lf 16980385997)) (lf 2105595)) (node (node (lf 9731956871) (lf 927848737299611694) (lf 9731956871) (lf 9731956871)) (node (lf 9076653869361651925158) (lf 864790096179101742) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6912794663) (lf 114361557811256) (lf 6912794663) (lf 6912794663)) (lf 3522833)) (node (node (lf 31337759301653) (lf 1135026965952036954) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953526433) (lf 9150666047623862812768) (lf 12953526433) (lf 12953526433)) (lf 15906676941) (lf 3293511)) (node (node (lf 6509830173) (lf 864790094702706712) (lf 6509830173) (lf 6509830173)) (node (lf 114912858267791) (lf 6051162634893771505672) (lf 114912858267791) (lf 114912858267791)) (lf 16712130803) (lf 3506553))) (node (node (node (lf 83572548509828) (lf 1116999920441557020) (lf 83572548509828) (lf 83572548509828)) (node (lf 1433745) (lf 105565599039546) (lf 1433745) (lf 1433745)) (node (lf 1843297) (lf 127557308317716) (lf 1843297) (lf 1843297)) (lf 8658067577)) (node (node (lf 9731956873) (lf 981891933365026870) (lf 9731956873) (lf 9731956873)) (node (lf 106115288719513) (lf 963875885453852736) (lf 106115288719513) (lf 106115288719513)) (node (lf 13282196226605860044900) (lf 13288128572) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3490079)) (node (node (lf 3959660571) (lf 7084252365015470014480) (lf 3959660571) (lf 3959660571)) (node (lf 1035945575865442498) (lf 13959421972) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 16040943791) (lf 3277139)) (node (node (lf 8265006124671490523280) (lf 102265050841116) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1080987069898670284) (lf 765686711228645384) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 13872528070710259515496) (lf 107214597963811)))) (node (node (node (node (lf 1597579) (lf 1008895936393117712) (lf 1597579) (lf 1597579)) (node (lf 10847144912192639614982) (lf 864776895194464284) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16711950551) (lf 738667307118788620) (lf 16711950551) (lf 16711950551)) (lf 8255135803)) (node (node (lf 15944059559941) (lf 1597512) (lf 15944059559941) (lf 15944059559941)) (node (lf 8929061901273753084066) (lf 14362001480) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1876163) (lf 127554489745446) (lf 1876163) (lf 1876163)) (lf 9482761497348356702400)) (node (node (lf 97866870866067) (lf 1080969474624847936) (lf 97866870866067) (lf 97866870866067)) (node (lf 138001260109979) (lf 1008908577555415098) (lf 138001260109979) (lf 138001260109979)) (node (lf 16040943819) (lf 1704018) (lf 16040943819) (lf 16040943819)) (lf 3506479)) (node (node (lf 10478020867438799962124) (lf 8265006115321614434320) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 129207314800843) (lf 13960208444) (lf 129207314800843) (lf 129207314800843)) (lf 16175145169) (lf 3228003))) (node (node (node (lf 2617319431) (lf 107212584845336) (lf 2617319431) (lf 2617319431)) (node (lf 10994736881380117200906) (lf 119858445107246) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1126021967331803290) (lf 108861046964236) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 14020102025499227619388)) (node (node (lf 10537246853) (lf 16107462768) (lf 10537246853) (lf 10537246853)) (node (lf 93696104730989123407855638) (lf 123159664394326) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7315693605) (lf 1062942978333311018) (lf 7315693605) (lf 7315693605)) (lf 3227913)) (node (node (lf 5838921751) (lf 1008919579315667022) (lf 5838921751) (lf 5838921751)) (node (lf 1581247) (lf 9298167925027583557696) (lf 1581247) (lf 1581247)) (node (lf 13429788193594314408012) (lf 127557308416104) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3391803)) (node (node (lf 1269911) (lf 102264782405656) (lf 1269911) (lf 1269911)) (node (lf 14027432077) (lf 15839256684) (lf 14027432077) (lf 14027432077)) (lf 1675405039932162148) (lf 3482023))) (node (node (node (lf 13745036271621) (lf 837759151358033948) (lf 13745036271621) (lf 13745036271621)) (node (lf 25841409253391) (lf 16912908412) (lf 25841409253391) (lf 25841409253391)) (node (lf 1679517) (lf 11006148628) (lf 1679517) (lf 1679517)) (lf 2105535)) (node (node (lf 11745222791) (lf 1116999921649516590) (lf 11745222791) (lf 11745222791)) (node (lf 1515577) (lf 8265006131814288850990) (lf 1515577) (lf 1515577)) (node (lf 15638257831) (lf 111063023042616) (lf 15638257831) (lf 15638257831)) (lf 3293461)) (node (node (lf 10330428900450345598996) (lf 1117015865977405536) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 581699) (lf 12818907144) (lf 581699) (lf 581699)) (lf 7584211051) (lf 3244363)) (node (node (lf 4362346513) (lf 864774696171208728) (lf 4362346513) (lf 4362346513)) (node (lf 8781650092566125265038) (lf 8707493781512778776584) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16577880279) (lf 3391869))) (node (node (node (lf 5033287691) (lf 13087653934) (lf 5033287691) (lf 5033287691)) (node (lf 1974465) (lf 119859250413626) (lf 1974465) (lf 1974465)) (node (lf 1585337444088922144) (lf 11006345252) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 8658034801)) (node (node (lf 10805715085) (lf 1080971125167358006) (lf 10805715085) (lf 10805715085)) (node (lf 136902151184565) (lf 123157382692936) (lf 136902151184565) (lf 136902151184565)) (node (lf 136905372803301) (lf 15838576700) (lf 136905372803301) (lf 136905372803301)) (lf 3227941)) (node (node (lf 6107127819) (lf 12080775184) (lf 6107127819) (lf 6107127819)) (node (lf 8486466157489704943750) (lf 114362028425252) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8855513644349823500462) (lf 3424599)) (node (node (lf 417827) (lf 113260167282716) (lf 417827) (lf 417827)) (node (lf 63228026216531) (lf 9127297032) (lf 63228026216531) (lf 63228026216531)) (lf 13872528070710259417144) (lf 136352529055779))))))
set_option maxRecDepth 524288 in
private def p26694 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22109c1f9097a084a18bc339062d0c6619c8318886711a4219440f88d6103a208c46b08210f2623683c8879b11b41e6440986c6102223cc46708f111ee233847a88fb078c23e4df9868237e21adc33f06b537661a08dd89c330bf42d64e1783c2371a6c9c6891b25364628b8d90844f037c1134db186ce36c26d9c3671b65366e1b38d9a9afb12fc6be4d8b86be362a139c34504e50866100821887c311d41f043ab86ce0eaa1d2c36707490e8e1b383a287b711d41ed43d988ea0f621efc47507bd0b5e1a182d685b70d0c16d42dd86860b72194c34106510c8e1a0832286430d04190422f840608ba115c203045508c6101823084db0814136429d840e0a72150c207054108a6101822886fb0d941be441788e6105a16ac34305a90b661a182d8854b081c152429f840e0a7a151c20705450926102824886f70d941bd437786ca0dda1bcc36506f10e9e1b383a687530d9c1d4443f88e210fa6a2c3671a890dfe1b2837e9c0b0bec7024d73868635ca29fc2030a7d3856088828b1b7e04aa709c7910dcb1f5437246f38de606ca3c1c7970f051cbe3ea872e9c2309041904e0f830e0692706c2290456002c24c82189c171b7c3e5454d89ce137c30845458a8a1534259437f80aa13a41bf4e09840e189c31082a481b7037c06d80229c0f129c00c822c9c0b0d0c2ee814505b111f6233868908f9380e54489c305c22992700c177033937fe0eb8799033a1bbe3a986ee9bfb078c6f24dfb83d605c26fcc6270645120623384809bef137c2834df58ade15b42594df38686051416a4df18f221f4e3ea87d29bdf37bc4e082e3137937be17382e514c537b641982e7112d37ae26f850294e729cc4e74de9830a02cc0d24de78d1a15443234de588ce1a2423e8d9706a50c961a083249bc706d40df81708e371d1438d4a73952e0b845394de1837a072c0b84ddf89ce138c3394ddd84820c8a145c1ff0515376e0f281709bb3189c192435b8d220d6a360c78b0d81375e16d8145029601ca35ac20309be08aa2d6c33f03da0d6a26ac0cd04d10af626a85ad057a125c10f86b50f490c9e1a083269bab0d0431383269ba701ec28880a51b9b37346e7423983fa01ec11c447f88fe272a6e8c57b0aee12ca6e7c1fd00f608fa6abc07b075e355a6e6c7770d89355e1b085171aae36460fe8083047d1e5608980311ade359409446df8f161b7a370c7450dc11c7625184a50c651c56344832b06721e343ca87e90f2e1cf43a78d911a860a1c16f82ac8d7313a435c470b8cce198c330822505ba071c13942278cce198c11382728da70cfc34e81f506b511fe13a89b904fa25bc13f89cd067e20c441684670d0a078423f813983c21a142338563067a0334187878d0f261fa43df86f10e3a1f9c36987bd1b9609a407780f10b12162c11984d3007e01ec0138511096e08fc38c87150f161f3c357879f0e16002424b821f0272173c0d9865502e6184c1934dcb8ac60cf406682669b9319f41a84dc788ce1a1423f4dc584a630e26c0c4bd1b01370e25f851103fa01ec6be823d1b831ddc37d4dbf8e461b62305cda90d1619ca302c6050c1619ca6dec08304791c8e3ed87229b7707ac6dcc0d9021136de6db84c1097e34b26dbcc8b097a32326dacd23097a349215fc33b057d364e19b8d929b6702241d24db1831206141d24daf8fd21c726d6c1bb039a04226d5c78f0dd31f843744da98c461884259422d840608b235cc2030d71367e6918d9f1a2d369e29183a70746007431484b29b4b0cfc1ad4da3835a03ba6d0c1790869367e1d78c429b3b158c2c543dd88ea038c1ee4d9b81120ea26ccc46703c6364c23f8d978e9e36563cb87949b27078c1aa4d918c3e060418b4d8f868218bc2b686729b1b11c41a086310ce535fe24b8d7f0a81084625d82109b17135c02183729b1301946c3c6fd0d7b1f7435e4d858c4e19ca6c1c7ad0dfd1b8e3be87e90dc5360631d85409aff1eac3ed879a841b07e41064d7d83f200bc1094d7b8a1e14f26bcc5110a791eb63e787ac9aef18ec2e04d758f5614f26b9c5e7029e0b626b8c113025535be26082129adb075c6b5c1b308fa1bc43f4878c9ad30d8c2d381130811359e0958d658e021b763da86dc8ebb1d743ed86c48faf17fc03bc6e70f2e1f5a03ac077001601d26b1c5011ac3180c30486728a870d9c6b0453f89be0b24028822e891b150c246853e9ac3149c04983a69ab313ec383cd590e0d0f762be83dc9abf11d42be83e09abb051417981708e1f11d41ee46b58d6a1c3a6a9c70d0eaf1e2c3ab47119aa61c426adc6550b161f9c3f487b68eab1f6c3ae46a38d461d526acc7db0f4d1dde3ed87108d5b1ab43bb47a989a20dc2353c6a70f511c9e35687269aaf0e54358c6b10e3135562a0875d1aa71f6c3d547098fba1c223b0c4c5098e34a2358c6b10ec135463ed87068e6b1c1c3ed87349a9f1f3c38a4d4d81e6352e3c9814d8f7e1b4a0a4c149029a008a6a4c14b028e008a0a0c1430282008a6a3c0cd01e11ae602a822e86a70cdc1a946b78ac61a1423480cd03c211fc3c687930d721adc3c286d30f7a10d407783af0b1109b6045826d049135160c281890751307e66f83af19cd2f8e1b38bd799f20ebc67f420f83f2083a5eacbd717aa009c0158c1e97ab2f5c5f1802f17a92f5e014802d00622f5a6a1c1e306a1) (q (ReplayFast.packedGroup 6 0xb72794c6891e493c9e0f08ed29e4b07842404f23826e172c2074f218e0a1be278fc287056139b61978e6c8e671ccc3cc4f1d9a92008c14882d89e37075c0bc8e469e1f0b9478742c185ca04d42e682c09e3313d45654f1789ea2b5278ac14f082d3c4e0ee81629e23172c2fd4f0f826a3c2a786c18303493c2e3408e9383ba3a4a74ec67d0c323a72784c341030e073a783c187064d3c160308ec69d8b15f407183de873703741cd4e4f86321cfe39f87489c47078c7274d438a6a19e40eb8d471a86388a285c7a11d89142628484990a15368e0e986d50dda368a781c0a303a6351c780cd4b01dd38fe0f08e3e9ad7119c09b8d6a9dff00fc10f4efd80c2058a77dc1d71a8d3be630c86409def0f2c77ac76f0f253a6e3e085889c3f120470f863e9c4719ec711476d9d361db2779c6f50ee53bc615182d89ddf38c407846ef8dde067a736c1770c3639b40cf4d438f26193c6a14eed807e134c6eb4eeb86721cf43598317025e0a1c16c4ee982f60c5a773c23f007e3b963578718848f18bc12383269dc7387c2404ee181aa08cc75b4edf8dca1d2c1aa4edd8efe1e4276dc7870f1d3b660f281a49daf0d4c76ac19f0dda1d3a769c0cf01dd3b4629a8eac9d9f0e241ee4c3b814630ea766c2411ba93b2e099813105161c9c3554ea182ee3a82764c183030a008a750c32f1d413b1e09a81628ed71e1c3b54ec58f6e162235bc1810c3e1ada761c5411d831b343d94ebf884e01d275ec67d065a39ca2efc5df0ce53aee1c58eb98ad60f2a2d8c5b10ce53ade2b582669d6b13ec759c6a70df93ac629282489d5f1a8437d820e9d5b03342b18da69d5705dc195819e9cc30cc47304ea9829a3a9a2b4c32f0ad13a9e06680ee9d4b0cc47414ea38466372a750c61b06313a7e33e8e9d86a619043e487489d371dfc2084e9980c203c274bce390b113a560f080611d27120470981629c431a147108e169cdf1a1c7374e91835a39ca720c0611c813a3e0e381709d1b187c1c584349d170d4437381629d13352416d4e8785be05c2742c0d507993a0e0ea8de49d0318c421f4e7f8a9e12ca73ec36b1cf717542e9c13f082115a630d8177067219ec0eb84670f1a1e3c39e86e90f920c6418b819d033e190431f8a7300f614442d48111014614f43d587770e461e6c11e828b0ba615a43d04e79828a0b6273bc0cf079a0e042c54e75819a39ce1a98e5101dd39c62b18e6f9caa39142c44e6d8c821bbe37787e48dd7067c37580ee9cd7051416d4e69809208b26d1cda3033d399e26f822c9ccb05bc03a4e63826e058a730c67d06a5397e2b083ca9cbb13a41be4e5b8382042272cc619086936ae25f8d7d1b0615022c6c1d71b550e6e1cd80948b0f163432585869caf075c2404e5583aa394e34383529ca31b543a74e4f8d120d4a726c035043136ae70b8dab033d38fe71f80f09c9705340784e498f7a162a723c19f1b561202722c7510f85390e01a8dec9c8303cc71fc14d0f261202373c6e70e9d38f61c5836b1a5d38ee6ee80709c73120471bcd950f8138d66ce8e338dae03c2718c7690d9d38be13e80749c5b041403a4e2b8ad609a2714c19f01e61bae0a686ea9c4f18642194e258256001c0564e23890238863208e1f8f921e3a70ece171c37352c0784e1186a21d3c6f7cd9509011c6e38d86f89bdb131410c4ddd808a011c0e74dd78d5e1bda6e4c4c30a0535366a68e169b7b06cc3d24da781de162436bc6d70f8536862b883de80db00540364d998ae2168a6b7c6190f9d35b606780f09a8f19ec2404d438f7a16223a0c7410f3129ce31f84bd0c8104e61a081388fdf119c6b647ed8686375a15ec1fb05791fae2608d768fd30cdc6cc47e7868238423f0cded1195135619e84d48fbf0d146ee47dd9bde29ca3edc3371b911e560fc87948fab145c6de47cf88d236823d4c35f0f511efe0188d6e8f2f1304107421183f208423c5c3671b4d082e0fc820a86ab0cdc1aa4267867a099a11dc1fd047508fe0fe823e847b07f411e478983be351a1b9c35f06e50b0619d82c0843f07ec10f421d83f60872110c1fb044109a619e826884cb0cf4132439586c20e52146c1ff05191d4e19b8d4286a30cdc1a8434f866e0d3a1a6c3370699101e1b1840686e30d7c1b8440586c6101221ac46908690f2e23683ca886311a421846f58ea61bd23a8c7530ea11d063a987408e671d4c39947218ea61c8236bc7530dad06ce3cb81b28ddb1e5c37647678f2e1d9a3b8c7970ee11d163cb87888dab1e5c36a46e78f2e1b9a004c74500111c163a287048d9b1d1436646c38e8a1b0a395c7450e551abe3c586ae8d971e2c36547798f161de23dec7bf0f791dbe3df876e8eff1f543bf475b8faa1d6a3e4c7e10fbd1e1e3f087868ecb1f843b2473f8fc21cfa3d0c7e90f411ace3f486b28f0b1fa43c2477d8fd21df23b4c7e90ed11cf63f4873c8e5b1fa439647b58f6a1f223a1c7b50e851cee3da873a8ebf1f3c3af46c78f9e1b1a39bc7dd0e6d1e6e3ed879a8d431f6c35047758fb61dd232ac7ef0ca91e963f686548f471fac32a47a18fce195224bc7a1092d1e7e3cf84968f3b1e7424b479b8f36125a37cc7a5092d1bde3d1849683671bdc0d946f58df206ca378c6f503651ace37881b280131acc00446af8d5e0022355c6ab00111aa635480088d4b1a9400446a18d42) (ReplayFast.packedGroup 6 0x12ca802c1d503be076c4b650038656284a73bc561019e1d3c3a686d50ee21ef473b80f0a00315d42594fff819a3c0470b4ffd819e15841e64ffb876a3fe6048843907513fde0f48da49feb15847dd4ff383ae0672755c1d51d553c463408f10871b0d7c351879b071a3df2145c5a905153fc623784751fdf04041fd4fed8b82065c31a84649b8307e43df8dc10fa90dfe239847506fd3e6e0188f9a9eeb00cc07d80708eb3354435d46c38d861d626a6c1e11a9916be0fe84b71ee9046608c85af17113fae3658703041d3fa6269803f04393f9e6cb847c9de73bcc1e54fe588e611d476b4fe3819e38fa7f0c47308ea134c268837f970a0dfc5d44fdf809201ca7eece370b113f6e2fb87a38fa61e8a6d9c3bb1b650dc602184d706e13f662d38e0b1ae13f5e08083f88ebf1aa43af83949fab07747e9c6811fa312046f885fe9f9f04dc0ee867b1e613f3634087ee9f9700fc3504fc9812e096a7e3c47108ea034e04985270755034606880d30d41382e70585c09d6f035475b4fc583ae3f0e7dc84809f83044c2d38dd69f7f1a1c2b081df1f7b39241aa4fbb8d0a385c7dcce370b153ede34487e89c9339243a644c7898e39327dac27d06193ece28e83a29daf012c1bc4e918146074c33c83311d223b5a7d8c5cb026e1a0c17383550e961b943bf87d302c63ebe20883810bfd3eb63188193064d3eae6f884809cbb015472e4d858d1a36126dfcdbf0519396e0da8e5a9f53010c10e4fa78c1e141a7d2c26b04591b2609586dd0d913e8e6b38d7c9f431dd436c4f9f8cd2168a7cec1991ae13e6e0cc8d67041d3e6629383a89f2f120c1fb4f8980fa0ebc0544f8382da05a40e7439580fa143c1ca4f7d89a20e0402083709edb08c40cc87cb0dbe35c27b5c2c3045d3d1631386469dff134c77f4f158e121a921cac3af07293af633086590c8d3a6e2f38f149aef00541d34d5580fa143c1d78d5507292eee017802b17b52ec673086b30e8d2eae0ea8ed6974f001c1464ba38ea21f623d7c7b50f5d2e26146872b0df12e0e34185fb0fb22d9e3a8835496bf1a0c1aa4b5d819a1ca60ef8ebc89f71a8436c440384ae191a09dc13b16f6094c5b3413b827613045e243c780663daa1b9c00f0036031219ac49d094a141a118c5a71aed04ee1068b670276095c5df413b8e021ed45e28bb50b4e1fac5cb4117822e3d145b3411797621ca408b8bab076e3dec5af8f7d005601645dd84bb03f22e0c11882110df61c0c3518ba71eda2e8c7c18bbf176a2e241af84d106e61abc288813a822f01f408b836116be3df40158059177612ec0fc8b830462084437d86a3174e3db45d18bbf176a13441b986a10a1e04ee201879a822f01f41b08b5f1efa00ac02c8bbb097607e45c18231066a14ac10886fb0e061bf435186c10d4e2e9c5ae8f6d174613441b983711f121a8403284f909f62ed409d8561078e076408b867f03663a6a7cac70504193e4e1068f859b0614f27becf7d17053d1639483bf17612d9605e828496bf2e0c7a28b6516be094c5bd4b5f96be009c5b34f7389a213e27b6cb5f00822e9a5b2cb7b16ca0d041a28b83068608ac2518229002a09245c44b6597063d141188b6517762e8e5af8381174d2e767ac8b8f8e321b2c7ad4b6583fa2e0c1a283430456132c114803b1f0a1ca41d682311776094c12a8f930b022e3c7b6831117462e745b284b70a220d7c03d853d1ee61eaa7c9cb831f0a0d1419f828501ce3db45c781fd068a2e0c1a1822b099608a401d8729075a08c41888ba3173a2d9425b851106be01ec7c086c51ee71a84144879a9edb0d0453c4bbb9ee62eea394cb831eda1ca27c8c4ab04913e0e03d807d17123dec5d5472997063d145af8341068a0d0c11584a30452005412484cb00763e145dd8f9104622e9c5c78b8906be0e040ff8b71178a2e5c08885a906223e4c1468bab1f061ca27c9c5170e3636420e4c1c9037605c27c8cbbb09722f127c7c72f0de13e36251855a9f17197c33686109e973d2c5244f898082019a759ceb309ed3e0e3ab8f83074d3e1e298879a9f0b0d041a183450452005c15284a504553e0e1e283709f0301ec0544f7f89060ff27becf4516bd3dee1a083451ef3149c04982489eef00ac1084f758a221e6a7b9cf6d170537be28b83948e630b046f787309ee3044c2d384069d6b12ec75a82108ef31de43814f6f8d5e1c0a118c343068a13a402a82309edb0d0c1a286b49ed701bc7b4c01501893d9e1e785429ecb012c1be4f638e021ed42dd4f618a3a156a7afc7ad0a753d761058a0f01512bc61958af09eb701ec0564f598622285e2888dce941f1b1c37f4a0d941e28341968a169eaf0e04268804106e53d5626e837c9ea716bc08c84069ea31ed43804f4f8b5216fa7a6c4c10b521f362df87cd0e0a083a7a5c9bb05c229327a4c42906093d1e1718a4c9e8b0d0c1a28f43809208a27a0c5630b1136861f68da09e7f0ce430d87a09e7b2bcc1968aea8e5b1cb43a34e738d0e077c73945b18b6616c279dc61b0c813ce624183f89e6f00c41054f358146074c0cf4eb981aa3ae2356c6ad092d3bde046808507851dbe0f080cf1dee1202325c0cf0f021df43b7878d079a192c7924d879b0e083a799c1dd1e63057c37287910901387e33d8e1e9e5f01ac03480229ca339441aa4f2d82ee186c18b4f2b8bca))) (q (q (ReplayFast.packedGroup 6 0x43762618504a1b72a0c1958a04a1b341fc18550d38656434a828d05115a1435e5498a0306562a027e1c6851f8543565378acd20662b2a7aec07b1eb9425e1f38dba9d8700c45f240a98a2201ec76180a8923b21cc48e832b122126d64da90969c931a1c7248e549d6f36bc75b50d382ee2eaa74bc68503ba3a5a84ec1db05ce42a284bd09d212d17f634185fd06a93ee66e384f51f71248e27a858a907b20f44914ff382f23fca854c68706a920f685482e7107943463438588a19f419471bce370b0d43361039000a1971a1474b4b27872e0f6a516ce451ca526d684e81db03aa26d250eca2d065a0cc450e4a2d964e0cac51650c9817a0f0a863c2411e0d431624e82a28e833bec3a08ea09247248c42950c3837e071c04a81408cdf147c1e883a28a4319c433785210492428c04581cea18307840518e468bfb2e8c2fe40438086087a85fc5351e7542f63318669052e16d259fc683167d42ee01980c492ef076c0e88976a17314642ad50b783c6120285ac555096542ce3e4863ca16315440b24fd18d02172c7e8508f851e423c19250af8b9a0b8c82450ad806601ba810c67b204103ae34080611d2a06bc07550ab8a1e35fa008c011003a03127b4c00b1ed1375e03d85111bad3a362368e8ca15320f41718836967f19dc59f492392460b8448050a785260aaa852c2450129428e047909aa0c714d483150a18d060d4258eca25163a0cbc59f4a1b865a286a84fc0d907b5285650a8afa967b1a043418b3ca0931a0c824509d83c6075c0ee89b2a1371484124509989c20dda577c49915dd2c4609b81351621425e4f281d114494216261908495df126c2bf4a15942a0cac5775095810e02140e750938016003407250618b960dac8308410a12338dc8324dd9851e3764847c1bf05b1423633b84808fb70b9c3ed508b82f21fba3c1c1b705b11cc63c1874e8157077483e87910fa61a0409a873101563c3a81ac297206923b62248194907b20f417288ec9f5f0dac7d78480a11313642824faf9dea3a123e8c2f30fa13a2e25284ab0afd1f6e09b85cb03b61a0c19887db1d161d2c3bf87d31f5d415616c82d7029608b2378d0550de104660ff8118a10f080c10382d69be337c42fe505783a212043c8878f0dca1ba482b815ea10b13642804d89805636247bb50018af24002217c42f07951b8e0ec86e29c27384c0ae476d827e40da3acc76d20dd02ae3ac80aa8fa30a4c73c461f8c3e0604219476d8b961df43e885fe8c9312fc1074601819e1db22fec6010c9217f2841c5cb0bfd3bce33d84789d1b0e2c779476b9d1a1dac75d508181aa1db609f876c9dc73b8c79d503b85ce40ea3b6c36b0baa1db283fce9b08553a4e33d8e928dc70184371507d8d02120283dc28f1ae53cc60a782dc8eb31d647984dff9bfe12027abc1dd03b2263a361c68115a101960208f570d86019283ccc530bea3152819c4f5206541de14782b08edb1db41e646e3826e41bc3718162a0eb0cc43a94f0b8bea3c2a839c1dd205901de09a82e500ee02aa818c67f206141c609a8e92a0df04dc83546bd826a4092352c6bd0d4941b627a81e3205941ae1b590698b961042833c1dd0e6141963428478a0c713d48165061835e0f32641c3811905361e6c38062a0bf173417285fea05b1a14816848080ef01dc0b14c13983e30d25eecc1918260ebc5ee4c59829e0b6a5efc02b005e2f7a626cc5917be0e04626505d8d0203aa7afcf5f0dfd03ae0f084811a9603aa7d4c4d71f51416e0ea83310fb51e1e3c387489fd700bc7f58f80a0b3183c26446ef82f21bbc77c41a78c1e14220b2c6630cb6191a0b0c165034e058282bc1ab033941563979024a0a7105c2155051952a0b8c538504f8d063a2a826c051045d412e4e68a9505c229c2745c1db1d153fa602384169e0b064c19447d780aa08b2383c5cd0fae3c1227cc4d31fd21c1c27c504986a22e8c2ff504780a610541be40af959602bc54a475980521d62822c00d002a01ca821c5cd026a36f2820c049008e0b7281fc6811b17077424047578e1a1d5c6c5406d801a01b2819c67f206540f60148be6a077076c057503986ee404281bc36b082138461c08d128ea711f46cb8752815f1a2470840ab8b9a17fa000c0af000202aa81ac18706491e8e3d185fea0671734818c5850bfe40be3e987baa05b1e4c3de8584990b32141d78c2689f713ec0954759807e3fa43ac8064a057079c0d2500b8b520444146428b82220a2a7b5c49d09320b0c7b58017054904661b181189f2712fc7c94fa3805e3e8a6b5c1dd1ad539060ec8e409edb12f47b64f0583b23c12738c6871ce139d60ef8e749fff04748054f9d83c23ffa6c2c3411b093cb60168f9c9d77035475d4e8d83023a32730c1df1d4d38660f08de49c1b08047064da1865e3cb2492c1d51cc11f560fe87d48f7f07e43df47538d121d4a48bc0d91b4121e63488e1890bf249442f8917065621e242fc32d0662217a492c905124a0cbc431502980f6144411e502789b2136c3394fa589be3e92812c5cd057d408e1208faca043120477a83cca03f129c24f8500a03b13d445f501b80a60de280cc51f0755405e270837aa02b013c0e75013819e0f22808cd0f18120e04690500f85ea08aa806c4d30439402e0e281c3201316c4151500788ea03640e7484983b6057a423c8471092) (ReplayFast.packedGroup 6 0x469e2918437075146961e784e8a34710dc88e51a18b3e14228cfc5a70f993e1e25e85a71f0e4382834c5dd20d138161478e049f1f04d47c786bc9d5b074c0518eac9cab0cac72a503385ca40ca8cec2e116cd466e2a087111b2146660bb832f033d0c0e34b83029d8f0b8476345df88e6177a137c5b1054906a624e855a81e709bc11640ed81da06a407951418cfe1d2c3a687d30f7a45042ff5197867604d437a51958b7214cc31e4325837e0c928c9c67d02f22eaa7fec38b08693bbe0ef80cf1dde3ff276dc5e105b60b74149830c886b120476d84349c9f0cac72a81771c9d40862b59020a17f19e485f4e379c6e385a8c8c3bd0ab5463e1788c589dbf158c7dd4843894612ac15190549083210c420802282c305840ed8edea31b0eb478a8b7aa31712ec10651898cd2438c16d51878a3a0ea289ac6610649283e102820104b50296017820f141e029278ac4ad093e156a5e2c20522692efe25183a8976b177416c4b979d9206925bdc4831b3d2dc678a821c84172e5c5df8b7b02762ed4017820b16e21c0c36f8f2c84172efc1058b7a977f04ec12a8bbf178a2e5a8c2c02d033202b28c1c4bf1f0a35f28c0c6cd0f6636025e2cbb5178a3db45b8497383b6077c4b9517f828a0d0c3398e6b05ba0bcc18f8ffea10315ac840517da16a191a8bdc5110a813b067608f5aa2f3075c70f51779c2e365c854457b868a15ec339419189ba0dda0c6c191031945d617886d28b5b064c318832486070c0c2d6517389ba3d920c6c18d0045007600e84b2a2e31ba43a48924a2df0f641ed86691d03071c20b462d83263a02314c6290c5a12ca8b6c0d907bd45ae02591608f2f00bc3cb516980f608f28b3c58109ed459634985a2a2c714447af87bea2c300d40394d758a1e35d2202c5a708d211ac20240818eee020411f817b0d413b766e38edd082114ee31d84bd0a751bc672684991cd10436087810d02221bc28afc035009201c28aecf790e1d456e1a185dd0ce539fe2a38e7e9f33024c7cc44e980aa13a28acc4ff09fa12ca656c5db0c21320e6568cb107022fca5f3cbe7190632228abc97f00c226ea274c4e906f54556251849b0a0d454e2d8829e8f9b13043e6515189be08ba6cdcd9b0c5e149c1934e2b81aa38aa8a7c3311fe545362ec85d70965452e1aa81af0e961b9477e50b58a9242d28a4c69705fe3fda2a2c6930a8a175c30851478ac21622728c1df1ca145161808508a0d30bec735475d9f121d741ca4e519ca203c271cc13720d1367671c8d9c9dfb076477e51438cfe3c943c887930fa61ef42fb91418ca2162a00ec01d075144fe1bb9099227b1394339513b8932086289cc3e31d8944de27a8a5aa26b080c1395133809e0de2898c563124544be0ef8352a25b13d46ce512b941e3d6a73bc1df0d0e39dc1a949238cfe248a892c5610cfe13d42c587bb0f821dfc89251299ca203ba893c14502e13596018820f1aca0492892c77120c1448e2b090f2a24301c4022804b07bd447e0258070a23b148c1d14fb98cfe3ee23f4c1ed06b504b634187e8824f13fc27e8da8800704b40018126a237137428251199ede082a7e2c6851f89445e1c585610cf214d430c85850f821d143b88435035a0f2a88ac32d13ed419653c89fb06562a2258cca2116320cbc59b4b1d93f22a641978a76943b287458e4b418d0a19ec5a04231897a08c27b6c02d1ed909161229064967f1a0459f497783b225da59ec67f167942163108de68b1f163c84246bd85ca1af2742c56b1d091f462f087d0a06b18ac81a4c598bce31623ebc4e90fad0e36268838c971307fc5c44ecb826a3b2a7f4c04b1fd1437e2c790de815f198c32d8647015e4352709c1dd1c2502be14080aea227003c00b8072a223426c12d40af815e0592887c9fd14f60cac545510d8a3e0e8a2bfc08f063604740ca440389b215fa057c453015e0b7c295816f04fa1574201510b841a44267a885c28dcf058c373834ca1c701248715065831e0c9a057c28108a602ba6dcc1f307d636e253fc17902ee29fa7eec6851fba419286ac2550565138e271822a961704dc58550cd83322e72057c6630cb6191c12a80aea17b298419589f4a0db2a2455382e314c937be5448aa705ce270a5b3cdef215102be15986630cb6191c16f827d0aba14ac05783010807100c5498acb1396434434381db16ce1f0a201cfb713823a5c54a40af8ab2100c1fb824f0aaa14ac16f827d22120bcc230855d0a5641b40578df9217a4332836c89f1196230c44b906d117502be2ae90ff015e3ec486a510985be1574185901708c2442280bc28f1bf1100e201855d04fa0b7c29590f70cc6093c72d8327221207ac86f901721fd44264da80af815e435c86591079f6e2a5286dd0db1529441626c9103898a1412880cdfd1545405e0848db9202e404287fca891f6e2a8a80bc0d7202d299e4e28a8b05c2299a87ecab315160b8c53350fb951643e67db8aaea1ef396c81550f589c20f542bf50f39bde394a878ca9314de0b8c5664fb183c6075c4fc40afa1e202ba722c1db1f6137be72290d08107020c6f750f1a1e2432c50150f1a19639bc54950ef83e20d6a876c1411bf5439e873830a8a07183c28150eb938a2acc1738a8a8807198c32d8402a1d30acc873c2c30561439625d84bf1a51438e271822ca1c3169c2e050df89b2)) (q (ReplayFast.packedGroup 6 0x17633d81d709021e3c3748ff3065e453c44b91e10c321e44372805d01d204f409a82e502bd04f60eb848106ba1fdc46888e9027209fc47f40e98cf605e40eb84810f1e1ba48a791e11fe6186444b805d0336027c3c687851ade01f419784330f921e443bf86e506ba0d9415a8e9b04fe04f409b8e3907fe10040ae805b01d21fbc19e86530fea23747dd90cb0d5e4654268850f0ded04f61ae87fb121a253409c88d880bb017413e827f1049017633d84811b2a119c1b2827d10160cf42b1881a8043233c01e867b03ae12043c786e90f1a1e140108019003e004c429805d1082111c425861902f235bc10e8433100204f48a79230827b214c09e8331246104f633d81d71c8e00b403e813c843b19ec0eb84810f1e1ba43c687850c3205e46b78433043a027c04c813d229e3fcc8f08897106a0a341978838851b1fc41ae813904fe214209ec7f10cf6075c240878f0f92065c1ae8113033204a470f864114e61b6436d85b70a1e1dd43cd86a10f5a101c2e4813d06de3b746bd421d8cf6075c240878f0dd205e40cb8f1b03360cc48f08ea9112d017633d81d709021e3c374819708ee0d9c1d6805d1002476c41c817f8c5a119202ec1d706ca01744228e7d122e20d441f88510ac6418a02ec67b03ae12043c787c90dd21e343c2876906ce485c425862d10720cbc8cc8f3b217e0ebc4288eb904f620d201ec833119600f43728791207d00f64678365007a3a6c23b842a807b00f4172888a807b077433d846706ba0d9424087910f1a1f4c01e87851e26058c42e87f7025e06ac0d881370262117c22588f511e223dc20b86191cb2389c2e287a1071e043c2fd85ff099a101c2dc86ac807b077433d846706ba1cbc01e810f00ba04d42e686bd20be0b040af85fb03fe044425c84d3007e00a46b886d91aa21c8c3cd8481201a098c3c685671e7d017633d803d021e1dfc0ee835d10ba1fdc22f844b090223c447b878f0eca0174089802902561b6436f87750f96101c71c8f11210613442dc8f87071a0ec2087c5ab0b6e17ea02ec1dd0cf612043c6878506ca0d9c0af8fcf025e06ac47a8e59082e0e2c477866911e601841f080d9101900f63978c6f03ba19ec233835d005212043c68799007a043c09586d90e46087491a818102fe098c3fb86a100ba23ba131c5cd0d7a0a342fd421d86ba0d9c316844b10c21fcc42e817d1f960b0201ec78500520d9c71392350c5a112c430917910ba3cfc2ff86bd232e0b0413184cd022200f410e812b0dbe1c3291ac36511ee417c4959233870234428fdc365026e04d48fd48d986ca234474d88d89d5319ec41588351cae075c0cc827d0f263aa440051df86ca22bc74d888aa2f30d942e585cd23bd42ce859878e9c3f45e470f81dd10553a360bc8e8ca46309f444b522f8662464a916c36506ce0fdc1fe922b81b20f82914c67d1ca1489e19b833d23c2236a912c6870b15488e2b08563244324fc73e88daa05b075c8165201819e0334900521f88aa21aa816c5612059487622a8876a437115443242a985fa0aa2396c2fd0da50afe39682bea433028c7ce5217871635ba0cec1d502f206728cfc02f233d1cfe39f8da0a42b09ec0385213838a19ca908c2df1be61f84907c5dd05ad48360c38320a4170cec19b82e89d5f07e4017807d1d5d3c860fc84bf0a1e3c841074af184fe225a506ca0d15e1422e33d908aa41300ac7c2c4bf1f0a083a903c67b1c8d234e8f088d2a40b22bc1b588aa864b0a3c16b82d50cc20c92901c27711a5480646a8e7d126547fe1d78e5e8087135c02151fd8cc2191a4a7ce9b129d47ee4818e9b12a147e61b385a31b3e15cc46a51f7906a3c3c46851f586760cf44684e819d020f828f9c0cd01df078407751f186ca0d9c8e84f0183c23c0424051ef8ac63f728f6c3e7213d0f661b283670ae20fa41ec51eb859608ba8f4c84b0c5a20e2483c367120e18b449551e786ca04d409b88fb12973a6c4a5481b8f4a17342e5880d1d36206a409c825102613d440c801900260d941fd8d3120220dac037841d103547968f2895f0d0a25928f2c67f0d02256a8f1c1e12195478613a8896a3bf217474d886ca3bb158486551db814646628ecc28f05553cee1978f3a9c3b078470e51d7829a1e4c70b51d58146353273ec57d23a9192e1b5864b1cf947561b2836701c60f828e9c36506ce15c41f051d18ae20f626afc0e31abd2ed61478bb48a9b177416b854d20a9472e29a90ca8e67077484687330d79322e8e58aae990b32146454a0d86622832578caf1141941ee17a907aa39f19143218672a39b41d44fd51cb93fa41d455a51c9851e0c328e3c4e50bce3d928e2c2f71be542960c790a49bff075c6ff51c3865a3cea28dca350a362a328e0c68b0c2146fe27285db1ec93bd651a8e851519146e77a8e848a33146428d86729e2704d41728f12a37b41d44ba51bb9f5a11928dcc5570a9612ca8dbca97150a0cb456a51b58116023429451b3a1ca322c25b8c88851b16a41464f61930a0b8c4c04ba795260b8c53746b186222e9c11f408381061ac43ea45d587723d821f6c0d90ae20fb438745d3871217542e9840f06d210b41f0855d0f4136763428d9ca0fb078483e504d828a4132798c5e71e612e3e5c78a16a36307b489351af849609ca8d6c015001a01c28d5c3cf203546a61fc828107ed) (ReplayFast.packedGroup 6 0x19843318e8086df40fc83e8800851b0d941a88e9b046a22ec010845d07fa09f444b883d1f6d04f681f878d0ed20e2c72f8d33035e3c2c69a401f871a0a3400f836f0042109c2248953104204f4230845d10e624e4051817903a61bac6f3827f0c4e24721c6c38d00420a34213836f08ba0ff21c6c021051a109c00f895b24464794913844912a6172c2358367125a407c27a8d331a7210b46ad401f8042117400f403d85be3c4200fc68106de0084224838d103a205423c87990ea20a34213889f007a206400f801308c2031440283c903ae1a342a891f10b3e0f621c6c89f0d020dbc010828d084e127c00f84a70026078479287990ea20e3423080c507921a342a8850707b3006400983d923a606e40e3827f112e01c47438d9287b30d9c1fc8d9f23f201fc49943c986ca407c1fe90111a4a05bc67085f51a410e3622e802086df0dbc146842711750dbe1468021110e1a04224846110f202bc44b90b708ba1e443c6877f0ed20dbc45388b3071a21ac432838b20d60dac0d783c8871b05e434090b70f1a1da43c8877f03c60e347fe8ebb0c9e4184901438d815e0dbc49480af06de1a0485b87151216189c13b8de711ae250c27a85631f890dbe1b2836724550d4611a842a851b08d4205842a846b114c010421d80e64042010c021110d057e258849f095a129c1b285cb0b9a211c74d883680bb077484640218042109c02e41578ac63ee202ec05d119d01fe2b58fae80bb22ec010841d0032004c33d807f03ca112c46588b30c32227c0ab807110123574792888b0f261ef402e82e30259055e44f88af0b96079410e81570f1a11e20abc89f115e172c233801900261da43be815f111605141798157115648148308e850ac221fc90a88c282af0d941b38e7d07da055c84f91892459057e3be836506ce0cec0af421d88ce0d941b38d5d111611e419d87910f1a1dfc0afc7a10eda157491588aa80ff216c45d867b03ae12043c987bd00fe0cc444f805d119501fe46588bb0cf6075c24087930f7a227c6fe805da3c2225c43f827f225a230a01ec36506ce0f141c5836b07f234ba010c021117600f41b2836700ba01fc0af845510ee219443a84f508821144241886f10ce427c88b886a82bf00f403f801900260d9480f806f08aa21940aac4832021034619b833d11a501fe03f80d108aa2012068c3d906ca0d9c22a83f508a221ac4328867088210644378e3d10d901fe03f8455105501fe1ec921f2436034403f921c81a3106422a886c80ff018406781d9026e41ac725878080bb00f422a887a807b00840cb805d12c221544b581d123f6114449e803d112e0cdc173868300fe20a40688969083224c480f895109ea1d6469083eb128d03461ec827b128e110447080d512ae15ac746407f927a007c00980e7018a01fc1ec894710aa24c4371841912a101fe1b3918c80bb008402e807f109a257c49c821d1042034446d8157127e03542b5815482af0d941b391ec81a30874410867703a2479c3fe835d1cfa478449f833105ce057c3a5874f0e921b9437687450f922124090812304f6256c9118155035a034436281571ade3be47c4819e843b479c09e81552446256c10e893f0ad6236c8f0833105ce413c030892c843b0f948f8415f85ce416a0aac15502af111c4a941558cee07448f3922706ca11a430c81790366410c3d288fb0b96252a09ec0cf019a488203fc05d08a2229a02ec02100fe017444b833103aa0d9c20c813d02ae08742958b7b012e067c0bc81550882057a10ec33103aa087474e8154843b0d9c10e890702be18b448a87db12190876198867d03aa0d9c77c86ef0fc61f9404b87450ea2463490b905b07b20b9c4a2415f920e25243ed895482af45c444b415586ce47a209ec02100ba225c0aa86e90e9204f20aac02100fe017444b867d06ce3aac04b8b7b0a563cec3f28751027b1f8482d407f80ba225c198867d03aa065c426895f05ce0d443a787490dda1f2403f891123b642fc410828112b501fe1d6836702fd01760cb803d12be19dc42681d1032e00f41b383ad08ca18b4488832f00ba09fc1d6895b1e2a14d45f18c3c80bb0eb40cb801f0026025c0628e6d050614d44ad403d875a007c009836704fe09f4062918c80430d9c23b803d032e00841d6817f0042233c01e867b03ae12043c787c90dd2223c19791991e7614ac5f140218042233c01e867b03ae12043c786e90f1a1cf40cb846706ba0d9c02e807f23c2225c09e87f911aa24d419e862d12120cbc30d91991b423a840bb80e91c3e00b42d482351d961acc900827d102904f622388b2821f0bc414782ac81d30cbc700407fa0ea0b9c49d844712a9017633d81d709021e643a8805d124a225a02ec34723c2017409181210c3219ec0eb84810f1a1e140bc84331ade1e443bf846706ba03a409e815523ea043c06381af00fe033406780cb0fea234446b80090e66174c3bd8f5282ab19ec0eb84810f1a1cf417882ad050e0a3c6d0888e821f075c33d84810f32119c8cb812302421e443e9835d23ea1fdc3f781370266055c0aa810f080e1dec82e807d001104f613e880881d30d1c8f088df067a03a4066827d104d03a60eb84810f32119c1b287ef232e04dc4a7890080bb19ec0eb84810f1e1ba41ae914f1fe6478444b832f00ba1ffc46f891504fa209c09c827f12c9)))) (q (q (q (ReplayFast.packedGroup 6 0x814466888d0d42201c33e85730e921f2436d825b0a56470a36dc8070716025c73a46538ba60e2c10082050ca61b6c2cd88cd111a0a0412d8807012e2d7236dc2a90716097410084a1095e0814142855b0d5b040412d46a58402128425782050502215c05d825b08b2156a350c8cd065a2232329c2a9112519061c5825d040208145b2825a8c5b24943a487c90cfa05dc10082052386159c5d545d3919a081c1028321030e0aa42e988930662215a2e9c2a9040e081419081870646184c1948201112622c442b81d52326159c74f42a984fa09fc15488b7071608041028807117e07842b18f9d2196159e2958fc8893f081c10191c485530aa446642bd8ee23a1211bc23705790aa636982df04fe1094441917511120aa446388bf0cf2201c417889b203a1c1a154c20704020aa21e5c20704020bfc155438b90fa0e2c13b880687170e2c43e827511250e2e24f81e11bca21f42b380cf0ba621f424f862d06560cb42b088cd10ae0e2c1e587690c5f1e3470b438b889e22c41c58463114518b613c88be8ba7174c43e45678ace22a22e9c5d31119127e24f88b68c2f033c728461583c6432a2fdc1df2151127e228849e8ba7081c1028321064607043318bc48b57110c1d5449f90fa228c13c827504ee159c10384a1095e081424f852b0ab637e422d85ab0ba6215c05188231022203c2b0832b1cdd174e40b80a310d116ae2958207040a1284257855b1bf222fc403889310ae223419585aa893f09d413b8567141e025c008849f08b6174c4118941123e244c4b380cf0e51174e04b8567119a174c2b088a88ba714d433c88a9100e224c06781df1b4d16ae0ef8e73018e43cc2ae8bc48ae70cb4897456781c615f45e244f98a56161a258c56121a112b60618553141d129e3a78d951e49127e103820524190ca60c9832888d7081c1028df888671a0c72843cd86d61da43be83cd0ca240da131c2631e5110be3978f1f0d7910b672e840fa38e39aa200c57323110fd645188bf0a6a23321f9c5d909d50fb657f8fb715e50f66009862b0c5e45621c6c1d703aa074c4cf4329840e0814318832886df053c2f3905286cf1a1c7de435d8986156a09ecbff070233f2009c013084a22ec1ae813d23c2225c443801305fe0c0c1b7883286cb0e0466e435d827a48c21a8cf6d17c904f609e8fb68507327c1c08c9884f70f841fd413d827a20cc2148012827b0d4409e835d06ce48c209ec27b0b020d7409e82df0026127c25385dd0506225c0ed88bb0a0a223c8e0838d119d09ee1ae82df050609ec45d4283868e0f6213dc1dd06ca0a0c15a835d112e1a2446191df113e245c455807f04f621fa141c28306ce225a141c35d0506230a1ecc013112e0f2634b81f183e236921c6c32d1bc90d9e170888a86bb0d7416f8367112e0dbe13f8809113e21fc46181d900c20334078814d0f26385c36988ba86cf0d7470382df00260d1c170828523be202444f887f1116102c030821d038e474c45592051d0a38c43c4435d9cfa478417088ab23be202444f836b00c23bbc13c88c286a31094009428d8e6e1bf20afc6971fed04f60af82e1027a222a131cd4b0f1108d629a8fdc827b004c16f813d110e2ed414781bf0fcd04f60af8347061e04f4443417d866e05e45d8415f85be004c8f088970d2e36940f8817d02be2024066887e82fb004c34b8da5036e381c10e415f85be478444b815f00261a5c7fb83670c5a1b4c42d91f502fa04d445d83670c5a233c84588b282fb05f447d421d8bba0b6a0bec013120623dc845841b026e23d20afc013112e1a5c3138da5036a0c9c1278646827b381c447828f2421043630b86150f39034620781ab1c4d02ae340847880df189c6f340659a5a34741d78c4a80430cac1a9401f8d4a019a00cc1db2151004e465801f002610744574013846a22ec00f8021089218d41b2836706a23a6c0558013106640fc3c687690032034407383ed07e60194037903f0f221f4c397868106ca0b942e6905f0d7a17ec27983810b52170468887c50eea3d4a068d03f0f221f4c397879903ba1a341b28e9b0d02119c31a813d026a0b948338f3303f600fc01480d10d7a417c17283651d3611cc1ae8e7d23a615c41c691f5018e073433985c5232e17ec08685a9097217043e287230d4205f4131413d91de018440640198042007c11a88bb06ca0d4474d80ab002620cc81f8793029a3c3c00c880d01a239f48fb878915e1034622e83f88033112478788f7207e1e343b4836707da0fcc00c406f91ee006647988f11d7609dc46c4013893e129c283823506ca0d441b3916f004202ac22e85811d3622ec340801f0892006400980d100de0dbc80887910f1a20fc49588ef1252249c3e9876905ca1734833905f1e1e3aec2fd84b909f1034600c801306ca039c10e8065907e019481f40ab86ca0d4474d82351176007c010844906ce407c146916f01a2039c34084790d02119c224836506ce1e443c686e500ca404402c80ab109620dc0af8851108a0cec27a85611a7234cc21687a0815711241b38f1311ee23fc479813d08ba23c2032c78d0ed21e443e98681107e23bc494813505ca417c7878f33005202ac0328e8481a31a04233801900260d94037836f102640443c681e1107e24bc49580d111de24a43b481350b9a158406786b3085e1e821c6c36506ce) (ReplayFast.packedGroup 6 0x2f24237847509820dfc1fc83fb075a0ed41de8581175a2f0c6be8d831af50dfe5d981050251072e0cc80a4837b129424e8504825306f45be8b7516c200ac0fc81cb037a11c423a81290e522da45d6836100fa2f245dc84c1022619745de837f07e9197623a84710e522eb41b088391752010475741298cba2da45e18d7d0e061b2c36f84bf00562ee41b181130cca2eb47578f8900b604a2332c3b517651976237847116d22f0c5e48db7177235f441981130e023e8c3da8fec8397072c5b18393877e11bc23a8fd6839706f432e81cb177a0dfc7f0884116ea2df40fc84bb1eee1bec38187050eea0d845e48bb91066044c20486f907261aba0e5c1cb176519765d6847108ea36ca2d7c6fd0d4e3dca239c26b04b5072e2cf8ff0837b06f45c9866b037a19742d78611107219940e5847308ea27244e389c306d62ea2332cb6102b62dd22d7c1cb08de11cc21541cb9bc206f60de8255109a2f220dec255037a2dd45de86650cba21045e18b9b0c8e2f2425b863b03960efc5d941cb88de11c423281971fb22ee20e2c5a70b5d06f6129860f03960a9c12a8471037a07140d2846f0cba19943238465075a2104284859f07863f1c4268ba510962de2426cb9b16ea2da45e18f6d1771072e2628665038a0864005800f04960c9c30781ca90972e445e98b6f219a2e320e5c1cb1cce09e46f541cb839619ac42582dd066a0a8a425c30704fe1422424c35f1751211e1b090aa908b0864005822c90832dd40148b60907f0a0403a483d894639a241dc273050920e62398475032120de27a8a06905320a451448359e920c1a1bfc03f00820dfa419c5a717711a3e1a0846f0d1e189c270482f85b60b7417982a2905719ec74a48299436287a413c2ff21dd20962d484bd0c7614442e087c50eee1c8c35848239f5a0a92410c67d21a5207e33c85351e8120763628f5a90371a142c54819819a387240bc053202920563428e569027028c6d1481183ca378c0d2480f81c2008a05bc0b7205520363fb8ebc90171f5c1ee84e8901309e47bc48078952137c26e80570045201659a8adf161a420459c48039416286451090811445200630c87a10f1a351a3ffc6690cb618423fec1f922311d5e0ec80611c66248a021c75700851fee26f850489c3138489e47f99aa63ea2009c01323711fde00990b48feb004c8be401d80260072314c0130c510636009818c8fe7004c5cb47f180263b22093c013024d151600985448fdf004c8a647e580263a223f1c01322b11f860098e7e8fb7004c876479d8026430a3c0c01320011df60098f2e8ef7004c78e476d802637423acc0131be9182e009860a8e93004c6d44737802635220a0c0130281052600981488047004c01144b3802612ca394c3b91f651c1e1d78c9a8ad315a477d46ef884a0c32375c1370dc51b9e08885a917111b8e0ed86e68db7070c90942ab83ae0aaa352c1d7240d194e33c8ed08c83077c1aa45738cfa15ca317c563244918b61a38a0c8acf078c8bb44ad85ea2ed224fc2f723610f2e0f1897286331a245a040db802609741c580da855719ec77142a983fe3b2a130c02f1eb9004600884610551097e06c870e840b09fc185419fa07e10bc3c840118022114c1544011916e09840cf84670ace09f412f82ab002218b41038205055237e41c5833d1226208c1898311019a239c1e5887912c63e3c42742618ace09f4102838b0402098412d80971f3a201a130c38b0ac6067c29590ca84bf00441038205055237e4130825f10ad0aae1038205055237e41c5833d040612b424f831904fe0a0447588630db6204479880cd1232238c15582f305ea20ec49081371f99127e25688f91236127c4724319895a0c6447e891f11ce127e17882aa863312b444980110c5a081c10282a91bf209f4444820704063cc424f88070d0a0e2c19e80cd111a22b441783131ad5097e195888c802300444448207040a0aa46fc888d04be080c64b425f8c5a0e2c45b825f0ca60e2c0cf82a9067a09f413f8857117e201c0bb862f026a20bc43c888284c309fc449419f83c607840eb886304fa200a008c2050716080432086a5123621c4008881f050225642b18687033e025c12d852b1cdd067e1038205055237e4869890e80231a94320891b10e2067c49b8207040a0aa46fc890f0c5a0e2c100820301ce028c0088c2b04b609842a88959063239520cfc2070406075410282a91bf2243c0bb82010ab2096c04b80bd103e067c3a7912f069a1a0c16f920f12b9067e376819e8db724140bb88628d4b190432946a18ac643ca329cdfd1125190610382031e6208141548df907160cf424f827d04fe223442b88b7117e22b4417880702ee1a140668d6a8557081c10082aa8c5f119c359862e8c5b159c13f8567071622dc45f827d100e174e6e5871f1b2a385a2b3c893095b12b42b3832b10ad159e6fe88b6895f158c86544ad840e08141548df911190fd67b78f7686331d343de874f0daa0e2c100820521a2159c7304237862e08dc18c42a98ba60aa41c583f5095a224c466888d0d420a04320861b117e14ac73888cd0552224c35288b703c63a7a256c3f50ba60aa41c5825d050a12b4154885f11262334446862d10ad0fd615488930ca6174c154838b04ba080425084af040a1b6c142855b04b602ec42f83f51a0d1b6e2e982810402)) (q (ReplayFast.packedGroup 6 0xf62417c145105d05f60ea817c8fe7076c599462b80221fca14bc62b052d245633f891490db051443649678b66259a335c21b0cd52cde0fd8b70966b0d84757417d88d205f2599c563233902060fe80808c2b158430a4b298cfe46523bdd0870ef523361d688cc8b5716ac1e14947928e0f0a1d5c3c3088e0eaa4b2d04112c9284e547836b1519221e4438a129237246c10182d496430b9c4fc4b1da1d6255258dca0919f52c665498acd05ce272a58ac68116852c4e16a82db040e23aa3f2d0870fc92c3e4b181ce95bb04740e74297852e0c8a401c80314392a1e4fd8aa906622a224afc6930c21200e58c895f10060cbc33d81d715ba01fc58d4a09950e2822586ca7714c20b8c54248f791ee2742585caf920062bb2578c1d5215e41242e58a6a950f2c74198832b150d2826504911513f12b9e14a832085370a6c191491f923e2d1a4f4c92113d110ee21d846495c31d4c414c82906620cac5904adf824e249a550c08f049129ce5478a8d14c6420451a4a2994222bcc1988b008c5b18b458e4a23887e1192510c67b21661202488c95f122219ec74990711615287e1438da08bbf177c23a4a1b824e1812155c32f0555286604883a4941f178c1524a0d90c608b2505ccd30c7633a2486c189121927b61a189ed1416068472d4a0b83d603ec034806b0fe527b60a280ff1db127ae313892693c7189423a49e18bba18422a2c545119524360e186db030e24324efc31f10950d3e341834e8efb21c4048877c92d70d044b549dd9ebe083a2a2c5450bb247024edc21b045619ae08b866a93ab406c3eb8f2b06ed274e1b08f2092e7195c33185a285370a5c14d830492d701cc0c788a6812b06fc04a873692d3006c04888ac92cf0c7c08e82a492cb0d0c39b8023039e047416e415182a2073a4b1c18d10e925861588e0f0549257e5998b37161e2cec8408ae08dc71b8c4af49119222277a4afc9dd0dd62c524aeceb304211b8e09a86e292b7272c54982e114dd22b633988ac91f70a3c47d495995262b345408a030d06434a4abc451085525566458a8a92a70d040e749518056361a4a7ca0713ea0b8c4fc494d8cbe19c42d1494b8cb23e7a4a4c2db23920b724a3c4390755251621c83a492870d0c25988eb0b6241524a0cb031f6e2bd249fd101151124f649e89df165a3a4c599493d8dc63edc4f4493b925e30e249cca55149228bc8408a52926f2b3c6fe8a98926b2abc6fe8a8a915304a445481ce926722c4656884092630c34470492f875e33e2496c4e906ee406c795492b94ea2a641718ad4925327145578ab307262a2a493c68d0c8d248e2d882b0924327744f589d5210227b248fcb1316aa2b9c8408b52923b2ca47db8b46923723ac16c49199502186c56749178cfe17fa48ac6810cee2d62332c08907c1178e1a084750cca178a487c661121d244e67085f51a4901b6453806c9223276c4f189d321022782487c52911d518c63188f04921b14643194151802a0542485c12906f924260dc8d5c920f23ac23a490582520de2481ca8915524734551490195121d4c55148ff8bba0bd48e048fd8d1620ca0a1c14300ad23e647c896e91f70bcc73c48f985c2260247bc2e114e923d661f8c4707022f6a2f1c62b0965177e2ef85e3096523ce0ee897091e313841bd48ef98e22f941c08c6891d717942f084b291d3148c23a48e79c26362a0a8c01b02a12396303860d08e9238e0088749116d238662c842a91bf17d468048dd879e36c246dce0b025523666948e11181d235e34988d58fde1842469c13d19ed234683c8c36919f1c3c2749010919b150c6cf48cb916e19848e048c38c4e22da45fc4e723d522ee10d81170b620b4428c84b2916f1a2c32348b388363972458c6610cae18420d1c1a30342073a457d0e7061922b60a881ce91571fbc30548a9882a0de2453c16702d6073a3f8c7f1039d03fe07f80f5039d228e6e68f80873b0e7404a489f8ac2392244bc62911051dbe2b5876e91271c0c447c02d0dbe1b2c71246c985e62222000c113033200b43648000911b06645c7488b8636096a444ce6b20d2136c283488796120cc457c48838a460eaa43fc27f060d21f6288919a90f70acc40b4877885201d2325ca5514a629245278a590c9625fa1ecc34107b211d20c7c18f0316008a249c4930b6e13da43ac0910751175626185d490e706e47474871868605140e7486fa2da4482436c2f31bb521ae20e836e90d3130c88d48678cee193431b85f890cb036c139486380a201340e74861838236c46a2857507bd217e13e830a90bb040c0e7485b811e073a42bc4bf0419205e5248f4714b904a6094881689c304a427048558252454a28cc1290a31214e09491ce90a304a46b0484f82523e0a137c12904dd15ee094857a909b04a48bf484b82524022424c12921292106094913e907304a471d48338252456a3b5c129204d1ca60948d848b6304a42d8470582523c22339c1291bb919ae0948dde8c0b04a4302460b8252182a332c1291b1d19760948d6288eb04a433941cf8252073a238ca9d153628dc53c876b154111be094881706f50fd673482dc87270b9c7db437f8092399a094c129176604141bf8b7d176604a47f28ba910922f24419846f08ea0fe41fd915f075a0ed41de8581170a2eb45e181fb09ae12f4287879b1ae90dfe5d9839316d2) (ReplayFast.packedGroup 6 0x13aa3b7cbab08c91a960f081d712d90a5653f86a4848b29745298a2f14b225fc340876e80af09141918295064e008c0df81c100ad320600a91a698df09e43eb4b6f96d23bd47428b6e979703bc79380cd14752f0e05f80b30fc92eae7d6862c96ff21240624b6b842e13225b0c0110e92379a5abcb6313812cf69078f4a80ab01543f24b2380c2098a588c50f24112c2612982b29243005c490428d85de0a3410744e589d21392582c1ed0d363692576caed07bd2bde7b0899295db1374485439d80460e742594a1d9e9a33024f4c3df13bf0384733498b91d60b6a272cc5906ee406c27282da92cb26444b7898f13163d5c8ee49578afa038c13949458b2e167c6cf493d88ea13842f44921802a0654431490fa0aa1ad22e1cadd054916f60ca8128891f170c24785bc91c7051c10e48ad9cce005c42148298ac641ca371cadd05450c6634b8da483770c641a1830b084a06ea0e6c829151106ee12f916b063207343388343061601d408283df04aa199c45b81bb04a6070c0d282df08360d041a1834500b21b8c69a8a1c8f03066445645b5a1520d5459e8b5687e72bb41968b08863301d412f824b06320c3410b825f061a0a9c185916b020a040c07b8255006a080482291611fbe1cdc33990411db619a4487895716a6251218cc60704be01d413b8105020603dc140803504aa080416f805907e60c1420d86f1208a444c8b0873712ca19cc64f89df0e0a059421289b519f6221c18c8fb70902275c3c886e51cc62bda1f9c6070c1e097c8b5807504ee0414081825304aa0bd410b8f4311c6458433983f30b6a2f8c7fc45b59b3e348c67d8d250c762ad21f9c0750206097c8b08673208a095413b82f51e86181c8b5860f042e0a9c082825304020f0c5f183f3128e198c2da8780915b00b45ce425f80ea041407d825f06860c2c2f58b6b16fe2f448cf8bca84bf38b412f4883878610dc441425f84be0c3415882df04be0c2c18682c7058a01d407b8103039e41dc140850904ee03ec88990451242096c7bc909b049243246cf850d0a4a30ac23a893d08aa1104456493d8d3e34f46298c910c6a36aa490d07700ea444c822892108aa11040ca4921974a0a0467d85090dd62014690491f865a2c8a402cb411f6e3c64566471d888e0652375caa915120cb453c43f58e3a0df212fc07507ea09dc07d90450c1a247c306825f060a17741fa82df100a106c2128059117e2c144438af90dd6276245fcfb714992016182807504ee03ec889904517a6112c402904100e622fc16e81bf016d247e12d86470a4a2f0a456c2c5039e222c0ca4805a222212a12fc2f507ea0b7c3068425083601d408180f7222622b413b80fb208a2eac637819504be1124402425f80ea012c12f837d086e1382402c07501f631bc8899045032a111c13b80f700b206542ba84391a6a367c48f46e3927a20145b086e3124124f649e8b61162227a2637c88b05612eae5e99111124625821fac3f5009646fc03a90450c1a146420d825f06fa138421b83b90751277e30689df11c924467db8a81065a2b3a449cf3d16012016488880487eb10945d582f50c1a17742f583f50c6a17ac03a80fb1a4a321c26091091a390fd603a911301f603dc13b83f5049e224c6378464912701d407d80e7112531be7d68b1a87eb0a048158bd308c206fc22f85751772322c1fa4bab883601d408180f7222622b41828277049e411463782b10502259c4728bab093a2bbc411918707b531be03a824f01f6039c2f58893875a32044498c4596f2321a449cd25190e1f3426085a71a3a31bc4498c449a6b3edc4884d2f8aa242c42d145bf8b7e3d3c2d38cc8990334bc6404d339a5634646588dc118e134be6558261187134765bc820e9a230a4c158471d8e3a13821eecf9907b9341e404825a966706fc599457587b645b42ba8ff8995b252450449578bce255a64fc5dd05ba0bd48628e4c99373c1c1524c998cd2243a172ca5d14920b944dd4c8b85463a2c42548bf917e39a4871871d08e92b7608d8adc8adf15bc2754c25984a31cc1d78c6a987b147c1d14953949a3edc52c411d823a046c4a9829e986f297489b8a4e98572a6c55884f515652f9628f83a893c735b436b914691d31a444f1451f8a3e23a25f1c51f0a462392451c51111452f4e0f38e0e84bf3b5c7b2857904bd2f264dd8a4d05ce29725e2c9f314a6296c8168a589787189c1244bbd90660c125dcc4991f192ed62aa88d48e0f32843838c2c97672e241ae47798ef23dc25d8cf2d1f423dc25a0cb4115292eb63278e9e920f0d0c4834bab815e42e25d4c54911d62e960578852973719fc75648f791ee2a6218dc31b172f3e441524b938bba1dea5c8ca7b15160cb455a4b8d8bca39a25a1c9cd16862a525c4c4a3093614125c2ca8f20de2a325bed0451fbe1f925bcc02f00623092471c0af09d6238a5bac0af09d6182a44bc18715410fce47283f322da225a2d6cf990b5a3de2447c199111d2dc6241907e96df28c417089b896d3271c53482e115192d961968a8096c726fc19689d096c31d4c4884b5d83ce06940e1885312192d662b18e96906f20dc5024b55940a2b4c56582ab1505224e0cc889296a71e041ef4b4385ce2b425a0c4f5152d2cee38e866a835312ac0d44b398cfa185a59bc111166d2cce0db81a4892712e424943d98d26))) (q (q (ReplayFast.packedGroup 6 0x25644a78b0d08f60cac1e0879287f30d941e78c1321f50fd622e813c84b304f400e825904fe15448368ebd1cd50f060a68d7684b309fc6ba8ce0848b27e40518984827b00dc00e8281002204f42cd824519c209fc2a3854f120e43f44a78af70146310a122c553027907be1fa8015002e16f209ec07f003a091409e84210d322f0a09ec24504b207bc13c827f05020e7c01b807f027a28246a4817f0782028c47a85d718850f06504894f064a27ca09ec13d19f6234c61c83cf17ad0e7e5458aaf156a3a944fe425983de01fc00e827f006e0a041228ce106ca109c1fc8955079e304a122c01d04fe109c38841ef80fe007413f83c1087e0e7c1f2827903de00dc2d583ad050204f45048d49048a092c7d682591cd619846f1832684b343c44a7892b1df60cc43c68a35151a298c5488daf067a033471582b72115091613f807f141200dc140858104b608cc12c84e5064a23645f391830a1e091212cd0f1129e24ac77d83310f1a28d475b8a8c827b24dc469813d09ca43c457b8fb11bfa28d412c8a8c873f01fc01b85ab003a0a044a583c3202239ac1c4836921e22bdc4a7892b1ac60e7c3c68799072e1e143a88d6f124a2a420f7c07f006e16ac47a8c4305020f9427281ee887f00dc13f8581186a10fc1258cd314120c3c67383ad17f6009c632888d194d10fe6738ce1076a0eb43fc43c188a209fc388439fa1e22bdc4a7892b1ac61e343cc87690ea2404c14ac92515190966067902083df24ac4a78af721e22f2c6a58efa806f00740088b051ae200dc2a3854f04b20acc4838816806f01fc14a8d71003a2c1421f81ef050202240628037234e2c141e089270022119426482b3102e3ce4735839f11d50f064a583c0887f01fc14a8d71003a2c146f1843f03df10840f7869909062534893906c887f2c1421f8253124e1984735887a9aef28d47538984887f288c33083c19cd62c2440b42959ae200745828de3012e01fc00883bf07760f044b9894b1cd602d4060824d02820c9c6978171129e24ac50481ef087e0a548784d719ae200726bac48321fd35c65828ce109062c244a9407f8b3e01fa6b5c6811f56357634085f690af215c4084d4583de449a678c7490c8d32a609481cf08de037401149e18252073c0458022920f23ac735471195122a1c880407f803a109c03f824b098a094c2cb827f0b3a164c00e91550a0e222426e8711120e338487e8d9f03920e8c21b876a920f21cc1ef471189ba165c19a91550b3a164c2c083ad08ba111c43981c907be1dac1d5863300f20c3c6da8caf1a4614446bc8711047d01fe03f801d05660cd413f859d0022204467088171cd6198426d87f519f6216e52689f30662297a03fc281003a164c13f827910b60acc20e801110e6215c7b48f5507be254c5278a4d14b228bc52a8a5319f60d241a5807e91c3293452f89f3245e295a42dc01d0b2e2c2406183ad049a09fc6f1845d10b6205c7358661064e2c6a42dc58118fa33c465485111f25215e05f80b30282376a2f1c08b10b50b5e2468d8310ad007600e842511c2153c2a3855113c2007434c80110b2209fc3ee8bc90bc623ac16b8907052611043194bd1844e0de25b1c37d121600540ca48e1803a109447089e1003a1a645b1827f0fba31645e1c48312992d8e13f8dee929b25cc6cc894d10824042576c37706f2282e2518d768b571a641f783c31b32252c4a68d450a3e00542d549e1803a120c67048e18b2e2384212801c91c3167c00e88e104fe27845848bc919c127868aa84190b2627845bd8ce11ff2121c22087dd07520e8c1a1808d15d927865598a8b138a2a6c7228aac91c3114400e45d7879e0fe21d9c1e108f61e3c3c98765029a0ecc5e580ef0712031c387401d803a238434989e11416175c13f8f4a96470f4c0e74a0b8bae09fc4a945d7803a238434989e1003a238400886930c22175c2ec87e111c20074458827f050200442a28a0b04f223dc7018bc312b637f45b182e10c162c8c5184b6391ee0cc45b189af1e0e2f3e12582b297872704305806103b228d406680f1029a1e4c779895a973f01840f08e1b1b15282e00e88e1002209fc2a28c9f1416339a47cc995130a0cb44c148438d2600441ec884a8c1723e44c2409580c2270200ec8e109fe13f434980110b3e164c30183d904fe09e400e8343106608744a1860b028e210c292851f012a2f0c58d4095838e02543f1c2150071007613f801d0b3e3d2c670401d84fe23842cb859f09fe13f45b0801d172a23dc5e78bd10c762e7a00ec8e10b26165c0088603161213f427f8b6104fe167c34984750c5235743f18a67128a147c660801c8fc7117c27f801109fa1a4c30184750c521f8c2324d6383c2351a6b0c5111f091f8e00886930c060f0c28f8cc10fc51996042866499bf26044c9896f131e067c4bf4b11930a263c8de89948ff32fec63d8b1119bd0dc63fc83709a9326144ba83311329238613f88e11a910d96672836517f535266a482551ac2339c61a8cd318ca338c7b68ce89ac3094c6a44d5d8b3e33826a9c08d0751238647087dc8c2f018430b4d4984fe0acc45f4d4592e640446cc88f0917f29645e488be9a5f1a346974a7b955e2ad44fe82ab14f534d604681ce998316c41564c9f959e2eae7db8a9894ff249c224911c8bc71f741928bc889d713ac2f1496d8cc2) (ReplayFast.packedGroup 6 0x310214dc95708361834420829b06ed035e4599010814b029413e87f8814b067c30783bd04ae0954127825f00ae067c2ef82ab04ee041c0d480a505ea11fc06b91bb1411035e5dc88d30416106c3068607121610ec43240a5906a177c1fb805703522ee412b8255049e097c0cf82ab04ee029407c81070a560b7c17d85dd01ae18343218d7107aa2d72321c9b508ca3eb450a40d78bba0d0c469860d208e035c18f82dc814b029426187fa814b1f5c07388d30fae0292155c2ab07f9177e0cf8d6304fa09d4181852b146e270c552888d154515ee3eb822909c601341f042ab876e093c1fd828512ae22cc6af419f8a12067c1d6857b04be093c12a8257190e32bc5dd8bd7041e1c0c36582ab01ce3e0462142ab84aa142412f857b0c86321c5eb880f04ae2eec10787030d96067c1d6824f195e33ec22f80570a56177c17e8c871776310c6048f8100c20aac4e545df88be1424142825d0772177a321c52b0c8609d451b8aa523de2a8a321c19f08be015c16f8902833f15ec02b824f04aa095c29581a9101e190c1ab827d04ea0bf4178847f08ca3eb40cf464390460c2c407882300ae15ec12f824f04aa095c29582df007243a483b82b10522190a411c25504ae097c4078057177237240d4824f05e60b7c158841d02da11fc411480f8a562c2c13e827510f515ee1de880f00ae097c127825504ae0b7c5dc81a907fa372413e81070af6217c20e847f0562208e2328fad1046005c1be8d7115122b84551457b80ae0ff413e869f020e09dc1fb81a9101e095c1a182f3085641fc0a785e707aa401c2bd80d6901f0ef4407486591a6082c06b480f87fa09f458547f78ac61e920cfc19f1886337c5aa8a7b0ac6028c4f8464399f628245ab90f71eae0a144938c9f10ca2a4c2ae8b67123d15ee5ae843a88ff3c344b042ab935e274423f82ab137d155648a867b0d0a2d6a23ac0dd101d035e28c90f508e9015e02b842500ae183c06b827d002215242aa80570fde097c12782570af6396c6ea86428edb432c2b18a348c8733ec2308ba504b115ee02b80110a9215543f780d704fa156412f824f04aa095c16f90ff0c860fdc3458d7107aa11c6105847481af015c30780d688433d4424740d78c86035a14dc95717a1035e2ac825f07fa015c00885490aaa1fbc345841b01ae14ac16f829b10f60be617f82848537093c4ab857b207235f206bc55500ae097c16f87fb0836397414d827d01ae0b2680890fe81af09f413b8559049e0fdc08380f901ad0a6e02b85550ff6106c72e855904be0ff480886430d160b7c3358d7d04560be414241178416239206bc0110d16156410d87d7022e10a406b866b0af218941f09187001a005421082c90451035e10d81170aaa00443fb8749045a0a6c22484611241015e229825704be015c1a285490ab2155400882550a56035c13e835904ea11c417882fd0856153c23088530aba067e6c38ad91fba2b444e6819f14e111c606b827184ea09f4295887a81af095c12f8057068a156412782710eda09dc72d8dd517360c2c20e884f034e035c2248379202211c25cdc76d161600445d4476d84e2095c12f8057068a0b7c142876d061610740d386430c8a21048088d7c8edb0a1412b825504be15542a4805716160d1400888eb0022214c688876c84e3095c12f80571616004413882851b762ea41854271849e255c76286b9002215542a488eb049e09c44ab4b0b85be254a02bc48300ad1c2e385830a80af36140d385490ab2155412f8011049e095412b83fd04ee09f402b8307068623ac6b890f510a5029647a80a5160f066447740578ab20ff4057805701f2041c00882550c8a2ea4158820b15ba09ba56ccb9b140525367db8b07129a2b6250aca1516163edc865856315ad36162ac8d8504fa114c1fe4d87955e3f745584b9b931e2b2c5208b9b1599015e12f8011049e095412b8341052e189c3fb80390c8a19ac02b4d8588a6358e16f90fe868b0d146b14a3b8ac6158451d4b239ff22c8a6c1cd911a2d358e19f8d629afb09d487f4d779536261c55289fb154e2e6c51b44db89b6214a5d4c3430aaa2ea26bac4c11ec6083a5d2cdad174909c610d8117174a214c13882849ae3404447a803719062f9c46988ef09060ff4260807b01ce072a6b1cdad05090c7e0e7831f0dc534ce39b82dc9a5f450400c4bd7898212ec6954b3b967608b2052c8f517ce00dc641807b09820292385c70b05092f2e6dc8bc392ae0a125b2c86505091cc63988e38961f3c5c56943f387e62be24b2cacf16ca2a4a4a6c56316cd249e142895710ca15744b28fb703c2432c54a427b876e09ea02bc4e100ad22367ab84ae90f7296c52c897f145e158c8f14875814603b212fc25f1cc91fe61de83fc84bf095412f466d82de16f22efcd3318da310c2ebc199106d16f671781ba84bf09f40b7825e8b570bfc180825e8a9f1984334866d0bbd0a8628e8874823b047415045479d8a1ae44ab443f92ae1ae46af44218a3a0f4c58743f981260c7412443f5935a028c51543c1851e23ec330832284b3292c4f9832b149904f6526807f9bfa296201bcc111a2a0e04695401d806e10a400e40378022007442b813d003a1544346803723fa39aa01bc28104fe01fc09e82591a5e1544241803707ea3ce41fc894f071a43f413c806f0782028c57b43c19872)) (q (ReplayFast.packedGroup 6 0x1ec0e544898a1230dc677434f821201ac008806912d610a401281eb050209dc13e834f0de2393424e848906861b8c6f944898a120fde40b8c3719c90d3e13b810500d60044034896b04b63de48648d9f14a10426012810921aa042429581eb004a09dc13e9127050210a4213841d102e24e487f410984fa07ac0848429084e1074012834f10e209dc3ae865f1bf615d414083f70a120044159824b042a1e741e784b50bae253c244906c8aeb0a0428485752356073461590fd19b1197e6fd82810a1207ac43890970cbe406c4a7906d091215d23aec02503d609dc1a78871021210a4213841d102e197c14083f714a2175e2848c1319ca0f3c2eb465f83d621c484b82c88aeb0a042848cfd11a641b42eb44b58a1230ac87e8ce4869f378c012c16f00490c8e21c8a1886371d8462383af1a310b1e72e827312ae42620e6c93b19fd00961408025228a073415382fd0852109c20e82df0026092c16388ba8593258487f42c785020b1c1a7896d21fd0b1e140824b1bf20d3c87f90d71f6e2d02012c27d00490af66388d271eda34aa012c2810026073416f8025057a092c14084290a12109c20e82c70bae0b245148cfc85931dbc46942c7850210a4284842701ce0eb448188d306360c3c31642bd88520a04213869f106a0d0c0f5827702d2107416f8e5d096a0af472d824b07aa213433082c7064618b41a74025906a0a0421481eb04ee004c0b48427083a073416f845d0496197c0b281eb0502109c21482c90686142410080e70aea128c24d84ab19e2086432c800b001e0094116882f061e1d7447a83ec8ebb0fb464188d311de23640cc8dd28baf14241a790ff11ea175c47742c98a120fdc164465f906a0d0c140850901ce12d472d83f7078a0f3c32f8c25186e2f740148d29188e1d7468c465f85be43ea18dc8f511de00b464188f5114623620e6c1cd0502004c4db914505e60bf40f58169084e107416f831b04b6247432f86671ef6191c511431b84ee0a04009831a839b0a0400989b705e60bf413b8429084e107416f909708ba275412d844701a6432407c891f109e0d040e689111005247e16f8281123d27564db82f303d609dc140801302d20c6e0e081c304b60c6c15849b784fa26da48ec281200e12d41fb9011119a24724dbc4271615246e31d88d88efb0a443be483d9be620f448d49b38c0a1422499cc37124d0d3e4808933159a2a4c565834f133f13d48a043459546242c1a2496d961e2d041988836923f247c4804961929a3edc539494d94822afc5379081156d24e61a28fb11f6e1db454a4345959a2afc56585cb0689247e48f89339f621d4c5478a9716823f42493cd3f1a7232443ca8c76923f2a8c5668a0315262b2c27a8af0922f24e45274913954a14d455446498c9234a218dc1cf15ba0c6a2bad00701b215d459183e090f70f2c43d48eb879623ac0ec899e92172b2c5578535159d24164c489910a6a265223ac1c7023e11d2352c6a51eae272a318c3410326278431848f384fe0c32475c3cb10f62792474c64712da33c2472c2b10636096a46fccb300f6312245dccfd1a56332c65888251a5122366078c07075e2f6a43dc1e111e5219680289b28c7b19dc31e415182de0aca045c2491542022c0a8485f95ea1d4c58146459496297c1968a4c8a9315243228bb48637023c18d452785ea2e4a1fcc52707f1155623b85549083167c0d3433f867e23a2411c0bb17a508de3268236902700444f6480188d22002406cf8b12651df60f5877c840f081c45d446b88d620323fac0110fe9203e32d8da48ff3030401c470f91be33f21eec3dd12ad0a861508d35230d089e4a68ad7044e2be22a7c6590a9d1c2e4898d2081b7036c14245858cfe1612352cf570d49190e4f789b70662279a306c8130e9d15e638783db0af20df22bdc6b91abe15ea2f4c4830ff1177e29083e08ab72f5c64684b91911146623a83de896b401c4824489960e23d221dc92104590d6679889d485570cb4541404f809e039214bc00d0431097e50380a31325089e2578afa83df2b3c54c8ad507262742011c0b3017e008a06bcaeb15e60cac50840a596022bcc57f90751421015e0e081b90349004e05284510556004c178835906ae0cfc12b80a508aa1064212824f04be015c0d380d704aa2ee40d485e90a32156c25a84832022321c657890b177611047fc820f03de177c37d401384ae093c12f8057014a069c06b84250832109c21d82270a96155c22a8011061623ac00990111cba2f2c80d8cac802702942138425049e097c02b81a701ae1064155843b044e11541f88a09061600441278297051e004c191422799f6234c105848907e20f8c1bb884106f2089c14245df8eee0c3c6c1443b80ae2ee412b80a50832093c12f81a701ae055472e8bcb06ed0d1627a8587205e245a15ec34306ee2754420901b06f21294027831e8557029421281a7186e120c690429b858a0b1c18f86db039d035e0528455014a109429580d704fa09d42288d7681af015c06b80a514520734213842504aa41dc18540138e16004a138c2751499067e15e87c081af33ec24180a5833e029417f8270814b067c3078d6304ae097c0528345033e015c1278255202233ec6438caf1776035c14d828501ce396c8158bd714120c3c7d6820f0df61c0c23283b90eee1b2c1d68d911f02) (ReplayFast.packedGroup 6 0x14c41d841ab88f61e443bf878d0f0a03441ff86190eb606ac0d8840d086a20041c1838f099a1e6a0e4c00112fe109c214841d14b2297452a868120fa172c3c8877f0fa6072416f816f0bfe13b447783691cf6292417b8952839300044bf842714b210a452e907d0f221dfc20e8a550b96072402c8a5912fe31b41fe827f149a098c32f41c983ca376c89381c91bc604bc208836911de142438b801c8813065c0a980030db2044c528800112fe078452f84090896295c29bc3ff083a2952204c67b0eea11ec3c8875b110a220420384090c32288429885350a6e296c3cd827f0ba20db45268383066e1334400466b8896295a263c6610cb219ac2634835898220ae015820e902701247ba45af89763ddc1c085ae80e717748e0407180e200040394807898a13747d340f781ee2172363c07b1a9e1b1c3d68a17015a0cbc8bd474393e60cc4526471790c64542199c7170e860cca402c3fd19dd200e13c82488fdb1a342d147db9be240fa3cec24d10751df61258b648bf31a0c2fc41838382060c403476f80c22622300c2c71abd15ae2b58600853703d4693411d853604723b0c035223d07161b181c48ebb267c2fd47278cf61c9c41547578f2606bc725473f8b52044446d4727835e38fa392c3e91b311c1609b8efc8dcf076c2e582e717051b3e06685630ead1b0e33c8535228d19c61738d2e8cdf0764030868305ce452c72843cd819e35b41e686ce8c1307640308e348807100c34286c288072b2c33f8acc845b44ec116407f850201fc8b9841b0a110d0e13e8a6682bb09f43ee407f85022e2403f815d0a12180c0d381bd00024114889810301ee041413b837f0686390c01a9161220a1fb44378047074e100c15282ac88071c14212817e86870a045c4810501f601fc0ae835d0a1236dc2f58c871a4a2de468e87010f6a1f3424785a71a7618ec681415d8502142430486030002411403f80f7020a05741ef909f0ce211245f2415d82ba0a042848603034e2e24000904501f609dc1bf84030686214431382492226096c72180350fda38241564343820a03ec13e800102ba0a045c4904500fe0e9c6cf81a70686299c5ca415d8502069c000810504aa09f4337834305660572337c28121be1424301885280ff0a045c48001208a01fc08280fb075601fc07d82550502069c28482b30c12180c0de90df16ba14ac140850909da10941408bc4847f144411f4643967a2f2229ccc4b0c7630e20aecf4b172902de000827d037501fe00085bd0cde041407b83df05024414284855d1d8a0dfc59384ed00b214e410e812f037e0acc22e80b70dce10941a38001050226d403f888708fa1e44372815d0c863f144d8415d868e05744f9819911c11b9e13e8a4c8db72b3c5408a030e7e249229cc10501ee0f7c140910505660a0428484250a7119be0008073000216f408280f707be011c1408509084a44147629189056614e613e80011e96254a277ca2d0c5d125e25e87250e4e1c8c3d684970f8a14e427785ba8af329644bf80590cde28bc06685788cdf01d413a89530852205a32fc279145d175e6a580ec8af30784078814d0f2611ea2bac94d1545153e24191a88a2f05bc0dd4505801e005c03840e5808a0392270c425084e0c2a263c2cb045512d60e980a3033512a654a8fb7159512860588d2d1a3631cc6668cb306c2145c18886e686b31f5c1ac422780020a04113843d887a27640ed8af8891319447e9443d83ba078c4eb4417987e34341d78d1287e70664624421f89a6087a1eac16511d104ee2848b890276130c86f8bb30fde214a1e8c80521fd0dde16a8b8d1cf10d3e0e090a322b90d16270837c86370c6c54d406b87a2024403586da86372acc5588aad224a2aaa15ec37906ee002c89d41eb906e27ea09dc4a90942141207fcaef211103d69198c0a817302441d3406b887a0ea2034c54f082d000605c806903d6000403580bb0c5502e600080bb050210a42848001102210a421380b90002107414082df01ea0bf4153845f08c2004c12588bb21fe2d047db834481eb02e416f8429084e0004225841d05020954230882304fa092c183869f1db2117c4098f9701ea03fc3378fff02120fcc4498fb7168222ea084c8d3120103fe14080ff07e6224c7db88d911ea2d0415e40ff91a6073457e40f58d3e080472e88dd07aa213464c80f507e6224c7db8b410636250207ac1cd10bd02e621380010172127c0f5912710da2c2a05cc0011022000401c81eb0c5609f41408017000220d413b801311ca3b62012c2f71cd619646d24001800203ec01240b1816234ac25e8d28816312dc25c8d2c804b000405c80b100221f6c2148427083a009413e82770002095c12980f5020202c400880b9028202f404b815305be04ec07f90ff050214240089011021206341bc837d177e15e2084c03b0502142464382df2366039c4a8820d0e021ed4692893904623052012c001020233ea000c0250002071c07b8dfa8003000401290d5069d0006012834f04fa0a0421481090a1201ac008806912d6059c073810504ee122410b84b5107a1df48648d9f185631b467d8c53000234e225ac429084e0a04012850919c234844a7906d21e22d046fe832b161912261a7802505650d3e084834f098e10a40128105049e0a0428480e70ab6297461b8489192232e483c8d0518ee))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4961538255199a0a9c6678cc90a82330c7b68253186502461d6866d04a20244092845704a62f8222bc2550cda30746028541054e333c0168b9d04962fda092c541054e02446678251024a0eb412a80291a1235041298c55173a092c65d40918122049467d40918a82125c0148457012212e41288125054e18ec39f8cc6892f04943368c0888af094433682550a820a9c67f8c0f199a00a4088812b0db21c8c8058311049632ca048c251012219b412a8541054e115c6688d0b18320444014812b0db21c8c8058311049632f222bc0910cda0a9c22b8bf9180620941258bf488af150401484bd04a202441538ccb0e7e0eee31d8cfc84a3115c12882531895094609282a7198e115c6e28255012204941538251092e34a40d58ca10776202c68984d10496128224bc4571b8a0eb4129824b0e11094612a8091054e125c69481ab0776134c12884a0892f150412a809101620eb431d8497188e0eec68c86d704a232c224bc63b0b5207fc1d684d30e2e0eec4238d1688af04943898540824b024433682550a820a9c0588457024a1b8424b8199198633fc6808cfd076a07fc08885a919f20d8403e850f1dda325c00487630df20e5426883c50c65002608881ff0e5600241458041056a1ae467b44978a82095404880b1075a0a9c1df83b5189631246238c33188214e40ff85a906c2143c24b828b056a35fc26984d1185a1b3461f46e197fe0efc0cc8bda88af00b41df8718824b0a9c2a082550cda049422b8c0f199a0efc1da81ff0222312468d836100fa13ec100803f00820ad46508d130d9b15ec2744457854e150412a866d0122049405883ad077e0ed422b8cf917fe330c67e8c3906c201f428781ff022216a4053c0a70ec61be41ca84d309a20f1464b863389d233da22bc3b5077e0a9c2a082550cda04941d684571866331403e850f230202b222bc2a70a8209543368091024a02c431d8456824b0eb46678d011a5a30441df80290c66312a053c6e10d9a0494004805b014d18ce5ce824b1969115e39f8029181e20941258bf287571074164420584f20b22100c5a91c29070e01687188123201c1298090823f1ebc2474091898a0a9c04881a70c1e455419a8507023e115c34c820b08861dac0e18632823f131415381a70c1e37dc08f842b1e62081208fc169040213140d382a704aa024430783350eb2455408f88410416213c77b83ab042a146238cc02917b51c263848c2e8c0b46bc14241e983d20692281c4bd19fd070e1258320812309540e1809110820f0a0e1c8410382131412a81c3094a12ac4a383df0ae2140a0e1c4c5038609541e18439038208045a99019110618144a384a30a0d1c5e6218713833233ea387c199005a04442d483111b7e04aa2e0c0650b8232d43c08c4a8b8332fc62e8d370622223c38c8d908a830954639854104a631d463382a7184620941258c208a8331b43898c71054e318c2e0854118ea319c25e85cf18d20d7c268870f03fe144438d8f588e272104636470f849631822e0cc75054e17022a0cc75054e15042e0c5a918c515062958253184a31d4633863b097a17043e387ad0a82143c63547098c7612f4288917b0f561ac63bb87230d611b5e188887c8d6316a435846738ce64582335cc13111a056c61242698ac609a2333c2f50439197e3da87ea8cbb34ac32e8c710cbe169c693465f8f7e1c043da87eb19f9197668c83af1912094c623429d837e06dc0e38add058a375414e461d8b2a0ff20c7c011031d18060718600804b07b4012431f8cce0c7a2e7c3b5086903ce02680f28317062c573458b91d611dc43d452f80fe01d2218ce170f1a36bc6e58f9d0f261ef43428f410d6e285c6a7852f0ac6162c25b84d503f6134c3898709019a387477f833d08ce36543d285cf0ed23aec6ab878508620d8c3cf45b59b2616d22e8c8ad0d6916ce1da8b22863f16cc18f45b980b2215a2d8cde713d6188c401458f8cfe19e45a841d183a2074c0ea89708ab7234c49f453794a243ac47f8a668a6303c436b881a85f317ac8b382f88a0314043408683165914065a68689166113ce64384bb1a41136e13f90fc886b0f3c2a7440d898a1fea204c7490cb9101e0008fb487ff0ed46af421f8986163c28084db177100166368cfb0ab600146148c5518a21de410740058ab600146498bb1191d00161078f9b0df600140898d511946087c69c43c7a15a0f1c022804703450fce220842a840f35cc1038c58858f39744ab9133058d0e3e5908a06870b326473c43839ab23bfa1b6cb3f04fe2452144c61d05123ba21a0c187068220e40198e0e85ef00f452740d180020a0406889c083931c3c66941b199ae34142fa8d0883570fcc639411d8b6204720c7c18f1ba9034654a8a93151a07748ee403d807a109c52c403d807a118452f403d807a00044bf81e108f61e343c287910efe10a452e841d14aa172c068866a807b00f42148a5c807b07243358113032e054c00186d90eea00f429b8406807b2944000897f039219ac44288810362065c0a980030dbe1f2c36c81e1081a04bc2e5868108f61e443e9875b07060e1427980590356438401e8dda836311840cb81530392000c36c8775036235a420441b194be2944000897f03c211ec3c8877f0b9610441b681c9032e054c00186d90f1e1d94442888107fe10242dc879b071e) (ReplayFast.packedGroup 6 0x17bc67746b3949e033419e8419084e29544dd813703b21b3c52d845513e61cfc0bc8f350dd21aca39fc27f0e85122e24581f68827104c39f47c5990e359463641ff80221d62089c11303fd029e08980a68f43044c6de450b8226142a3bac1131ab51bd608991968de7044c7ed46c582263baa359c1130de506ce08981b28cab044c35945b982261bd2236c1130ca911a608987a088cf184445885dd19350f1e0b783c688af104c1c140fd80da03f400884670066115a001c1970005115e0a090bb084e115c8d44467809642b2036c085010e01b2202c5a108e1072e2dc850682272dcc0898bc1178e11a45db8d690eea1f141188b98822709540e58257080a044c5b6440583962f1c23387970df61dd420281131799119e0898b808397095c12a824f0502004c0e5825708da0acc2338db914a5119e2338a588397039c0828b81178e13045b68b8b174201ec0e58b768a670a9c15982f50b8508de2b180cd0a5a14cc2338f9d1c3a385c013878d1b5e1cf46e58269171e3d6c01f8f3f0d8a020411b47e19296257a3edcb3304391f2e32e8d3c834b093444b81a48f8f077c89447af806606842e0445780220f5c0258456825304a41bc47a58fa211ac47d47a389161b72324c2110c910c5e0bb83168ce72a5c7db8acc8417082c339429d84160a722e1c20b0b8501b6105806c8f3f082c4b44409841610221e3c20b078d087e105821e81ef082c07b434584160d1208ec20b023904ee105813a8f03082c5064779841626ca150c20b0541022e105808a8ed7082c5bf443b841610ea2d9c20b0b651d961058b628347082c0d14763841632a23afc20b19811cfe105893c8dc7082c371472b8416248238dc20b15b91c661058be28e27082c645470f84162dd228fc20b0a3d1c261058c3c8df3082c50d46e18416248a36ec20b11511b6610588a68daf082c47846cd841622aa237c20b08dd04a610581288d63082c42a46ab8416214a319c20b10a117b6105884e84df082c13745e98416212a2f1c20b1091170610588388b73082c3b541cf8416073a2c1caa3154a16e42e0898703c2160c53c85e31b8d160e55185c1130e07842dc8aa90aaa351c5538aa30f1a36bc6ca861b130e078455284670bd228842c18a4f1e7e172c2e68a9f14ca463c10d827509aa28da2f4c61b154a17b40ff8275146d178e44e889904ea04e451b45c184fa16e65518a890b7200046f78fb68b732a245548aa3130e3a940f585b9012e170453c85df865a38622e0ca89154e0e4c4e181e51c1d16e65528aa915122a8c4c38ea503d62a9c1c989c3113643fc6a682df0b71169e10585e3049116660ec8e98863f05ac18f459183b63b1a2a0c63b006d14e601b891b11a511fe0bf8a0885f3169c2d48cc8800b11542cd82790b2e0a0413f847f00ea001452790110fae2c2c00e40058416095c23f82550b32164413c8551002209fc49187e1000a2aa45448aa321fe37f419682df1c06476453c40058b3631142cb84f3050201d4643820f0dfa1a9c38186df20221f5c00e8c6d188633ec2658f2d05f210ac185840b056a001217cc01d09e60a0417c8d3888ff095c0f28ed90aa60bdc10582570aa209542cc85910022248c3f0890d0bca11fa281cb41151113ee1058593108512267dc84f50911128614382a6892f0b9c8504457841607943f8439189ea1f6a048c02d01210e0e1e78aec85633de42ef42a785620024156425180123932100c5711d8a27a20ffc33d0fed074626983828357096c080828480fb0d8403e875e824b07444bb886482330414089c59b0bd1044631d88f6813b137c487409186c6044c27d40098012024404e825504a606aa048c09d0122095408c8253054e01041af809d0a8200a4092811103fe095427d824b11bd04664038d12813b024404e8581034d029e19d85cd0f45027604e8009024a046428886b1014d04661258541024a002404e84bd04a60464617412b850200044e6409184a6049404e85a9001215041538029022207fc04882550162094462481991a521c3c0958cb30db21a8c1008d1306be01042688f7d09f61e6c1e283910a86346a100c2551a4615040048199013a0a9c0148125022207fc04882550e1e08040958cb3056a1b747b386b91a3632841b0807d007e1aaa128c009013a095405881250a82092c08c8825185d046631d8250814f1eac29d409d813a0954696409d84a6027412580090a820a9c09282551a4a210405885cf014e30c462d8c4f06221444268811918ad029e2e78029022207fc65a8d150622144403d8dcf06be0104772409d8496095412980090a82170409240099a0219b404e800919f6210446940098a82024409282a71b8a095428184970b5200a408881ff19f6201c67e85cf0a9e33e41e283610a1e01f41ca8eed0ec6002464b409d813a14e467e409d813a150409282a71b8a095424b85a9022207fc67d85030052115c4978cf906c2143c03e80a688af140c01484570b9e33da22bc35f008213441258dd7195502762a08125054e371412a8503092e16a4014811103fe1284497809d19f614e467e85cf19ee0d7c02084d10d5e1bdc12584568a73210467d44a181222a6a24bc25519fd115e2888caa854f19b45ff82a70cda095460742a78cda30440928541097a18ec1288253024a2094336824b17b1094601681990e7d)) (q (ReplayFast.packedGroup 6 0x372c13481810c3e01ec363803f0caa0454354461594ba09943398285152e2b442308ad508be2acc29a8fb71bfa18548db8abb030e090481187d9087e1f746cd8ed88ce72a5c0f1826515a2118456a8277148a158c8e5845f15650996140899303c2118456a8d470f2605343c68daf04fe2a5c33988c704f23edc6fe8a45236e03343c48a5d00b2215c3ee8325051e086c132920c8ce711dc16f827f0ce51c162288acc88872b5454b8a0715a2205455384430002273c400833103aa13bc382444395a22a5c1988993124a39dc748874f15762acc3a2844307c62b246b78ecf050920565038a9715aa3a94566480195aa2a5c5038331100237f45664801952e2b54568833103b611446158535175a39ba382c2771489166640084f50da60b7c2cc86d10dca1c1420c8ac28b331664066880b84ea2912401c599019a09d45214801939a273c27a89c28fef27344c8806115491fc68ab8a4e8fd71cf412d8da100120a1c15647d9830e0a3c3f347b9a14e37642f2846a879b0f34556478b955e196434d868d151624d45288b911f6e43f447d89288efb0acc1818a5c85430a843b7cf9904b51d66758825a85330a6453b420789ca39741ba820689f72de4613802d18bd0dae2a78e0316d20a0482587dd07e2256c4da8dc70f1a1da45b7836b083613ec53582e1151d1d0e2ee87e48e7f26e474289c68e6f244c54d44e38fae138c1ef462f89a23ad2025c04b0c5d1c9626e90468e3700d4024807084f709ec1ef466189061982359c21d1e951ac67d8838d144919961ee826b0a8d198607f861c8c8304e470b42cf8cb219843348f070bd10abe1578a5c845f12546ba40b58a7e137c028822f0d6210942f582cf0c82399c13b82791f4a19941018c65037e14bc2eb86b30ff2338439b83fb016a0e6a359c3fd19e6287463e46b180a2399c13c85088ccb137c826464180a2399c13c840c8bb71a0c2ff87d90ea219022ebc031207917463c58a19074a44348da81ce8aab2a6c3b789c4839718cc0e5454584f2265a218c43114b914c615982a70e360b14152443194be29442188a568a471a6439245078aaa120227fc001025627444d789c51a86272a27ec427075513ee4e389c31372272484089bc89d727444e68535138911d60f085308487090c142407f80fe131401a847489b33b046bc44758a5e1fec84485090a0a0c0c3be444b93a20b9c54c443d8d1219ec58a43d985be0f64297801c87b30f6416f843d09be141c26282b2887b0f6413f8bc887b3164c2ce801105be13f427f843d07b2112c13c84750ba2164c00883d90b3a1ac447184fa88eb0b7c13f827920aa3d2a225c4fd05be11842cb859d0b2613fc21e801108e2452422583d90b3e09e44a185230566094c1e18d9f172233ea225c2df050201d427e82790456007221ec28100ea167416f86610bba09e44ed801c87ff00442a283ed8022165c56f43cd826e076403083cc84cb08cc1324127824e18ca1e3c1e1091105863418160868b0ff41ff83fa853326fc1708a60837708d45284109a122206a07fc0ff020201fc6dc810904fa0004420828109b2440c159843c8213210414084d9220604241598a5a8213210414084d9220615742768fc30566296207fc28104ee03fa02ac01500a903862eb907c814b1d442364053877e014c21291a880a7095c129859f2366014c2ca866507d213ac303827f0a2e045c1e382df03760efc3498011234e0f840708429060a04246c6844b068a234c052410981c2070428b82df08ca02fc011847505320d1408443c789d60b7c13f8253049a095c2cf81bb077e014c14085810c6a0f1c24191b307da236401b88ef17ce458c64144eb8bb600742148e2c87ab0f846af89de83772c241df805304ae1a4c140801105be0c0417a82ff001206ec2cf84250c0e153c30e84c90cca045c8d3857b07aa13ac87f86b311a5047e31d811f0a751ace47c896516ae01847db87271531174611585d112851a0620d82c88bb7167c2d0848b84f2068a1a2c8930c5a23bc5f38197004600c4107810b1acd068e30888b10bba276a0bfc3d70345047634187c682371a0478040fd84de0a9a029c3bf084a46a41eb828101fa014c0d18f6881fb0efc21291a907ae106c1c18e5d050203f434985db068a0df4252801d05be0a04212861d08521a4c008825304fe046c1b9848b023a0a9c4a9411d884a047417a85331c1205fa08dc023016602fc359811b03451ace1538d33060919de0088759141d18f62ca84708bb719842ed83448c5f01141f04619832a073a015c02b1d8516160ca85c088d327cc5178a5b08ee486411a897f000209f445f423594b211a452b8585089e08d452f458594b2296c51789f3102a48643c9897f0f7a00042c28a5f04fa29344a9862f05be3d2c27680728b0b296c52c8a2f0ac627cc0eb91ca88d3296452d868508f21e4c3de8a2f0ac608d452f868b1fba206c29584ed1d7a3d148e08a4b05be1adc4a9827d12fd08d652d8a2f0ac608d2218ca2f08d228bc2f5861914b216144bf843114b618f413f813c8c7b28bc52c86190bd616144bf843114b60eb452780ab0f26053431e89bb05ee1cfa31eca2f019a16622c2c2810002296c61b89bb0a6a20a2234c33d0cee17ac30c86b312fe0a0452d8c370a1214d42b191170b0a294c3db87b907d611a43e4863d080e) (ReplayFast.packedGroup 6 0x4044023807481a719b480840b789e61f12023d01101f602dc07b8173033e0f0c023844701a5011e073901101f6067c1d6815d202205cc05b80471a4604dc670810300021c6c105827d037e08744658d25022233ea0cfc173202202dc07b804701f604dc67081030002067c0e2871b006a082c3a1834303e30c8c6cf41c582e6404405b80f71a4603ec64391b3188a07c469088cd195e083c69286fb1a3e07142688d0e83e3404407d80b7008e31140b991b3190e04dc2f581e3841e1bfc3d68d25188a321c6918cfb1b0218ec117419f800241148084047a02202dc07b842504fa011a0b9c1192021057664384f3195e3fac62140f7a2da1ffc0ae4047a022046480880fb008e04dc0818ce1000210642288173033e367c24283f314321c241d282af01ee0b4c1bb419f800243aa0b9c451083207cc00082810636114420c90111a42367c24283f30e120e8c1d28d250946126c1bb85f50ba20b34670415d84fa00041408ce11686075c27a8d20808f04dc0008ce120221c6c01a815d08a645845be80470cb207c422a82c7163505760ae8ce0826f338409b815d8002057209bc00120fd04a6066811a80ab0b547a1401984fa0a0413b8369000200644e68a951486076c02a83eb03e60fc42728ab914e2035474287730ea21bd40b9812908de107c5dc81d708c21a3c86d849680ab0a0413b801914862a5400089cd0fae0da456586891b161e443c6877f0ed23a1455c83e700aa412c318405580020a044e6886906d231645608137082238e42e281d700aa47045dc837c803309dc1b4852b033e006451a81e316b22a4a0f1c52b06d2067c1f581e309ca298a00cc52b04ee0a04434801883c70a04434852b07d628ec81981d70d2a203200cc36904fa1f5c00c812f87d60fc42a74019833e04bc0ed80011482158c3508b671632296400c85dd23820c944b2412f83b611f41c984af1f6e432c3c881d705c219443bf8a31043a316409784111479067e00089b91382158c86887c11b2a1dc439f83eb1396078c6e34019a1a2067c00c46318502441a00cc56321a21f0c3a887c11b2a1a1c0008d8b0fe600644ad83eb14d10a7e159829e8c3f22bc159456b92ea27c450089fb13ea15ac4ff46158cde272a306cb851381182621281d68bcb24943c38d6e852b2af414a89fe84cf135477382668bc30acc12c45bd85e61dea2dad05b06623b522d5c6b3179116668aa8df720da241c6f743db83be2d7c3a5872f0d060a9c1439025035e1f1a16dc25b000a004a0f4c5ab05b60ab400081e50b56004442b8da50cb2166413a85b51cd61ebc02b81e9068214146f4827f0606109c5cb825b006a18ac88f8fe908be0ff443083db1b3e0c6a2dac8130e3616f216dc0110b56215c0b381e51b4a196413a85990b6a0b6c37888130b7b39a412d84a3034916d600085ab0022215c21385788b57117c17e82f68b3309fc00980110232215a0c0c18111f5060e0df818280ab002c02a449783b6125a2c7c0090b55163600888e886530ca43184377811a1e7a0c1c18503050c6616f864280d7147c03542d5828a0dda163cbc90fba06c614782d482331634000816f02d60b1c13f8da50fd2196434e81191772095413a82b31cd239ac2bc411984aa16340b7816b058e0eb418c827f0232142412b824f05661df461b8c4511a206c46488d3f18ee32e43cb819922550b1e08c82550b1a05bc16385530aa20acc01ec001149a25fc527803d14be29440ef867d10b627cc1a9c60d06a50b1e2c680010b1e093c142841d058d163e12a858d02de000402c852b050a0acc7628a5b149a25fc529868703be278a2c6c0751c5a09f414082550b7a14bc2c682b3186e2f24677458d8b7a14bc45887ff00ea09dc716827d0502095429582b3145e296c2b18ce11e9620cc2428fdd14b1129e1408876889b397400e4443954a1cdc4c389fb1536163c7568a36846f207c32987b7012e36bc751825a83af075c2218a45046e1782221c27503ad08de0eb844d154e033422189cf046e2b540eb8115159a160433c85990c11110e08a84271599075e11b81d7022a2b3422a844284bf2eb487941d783ae281c08a84551599075e13c823715aa075c5598281032e097c54b83310cfa264c73a8a44846f04542298acc83af1c1408ac11503ae2b545038237150a129c2da8ad10b1a178613e89928b1b186c0bb832f0b1a388470b80970a5629743a0878d04661faa2dac27f094f2a5c08a81d715aa3a945034237822a075c56a8a07046e3a9454b4237846e291446488c504fa264c320844d84fe2b4211bc1d7022a09d413c844283af04545038477046e100c22681d71326129c54b85b51d9a09040da81bf1cae3edc3c982df029a297480b87dd08ba2acc43a805902e116d6253823703ae0a12253c1d71326113411b8ad11192231413a86411489075e13e8a97046e045450381d708ee11342538fe70b69129e13e800105be2f243ee846b9bb217942f0846a889b2a14226845d1565113611b8ad1089a2a5c13e8993022a281c90c880a889b04545038265865637f211bc115140e0a044c9827f152e1a240378a850656129c71141818bca1e9208ac197119223142308ad50cf60994568861504fa09d44c98a4503c20cf4066856323962acc2268ac91a8e3e7470e8fc323c61e3409c8027096e08dc6d78785150a))) (q (q (ReplayFast.packedGroup 6 0x1124140810d08c207740f1c487033d07762cb859300221be422489eb021a1184403872509ba0a047328597007209fc008830d06160a9c14887630afe096a086c16d083a1374230810d1ea907167fc8d530bd9070625284ab093a1b3419a410d802e1d92036c06d1cc6010408641a583c2362c3ab88e68337152446541798d8a1d1a094c1dd1f85043633e8337210638e437385cb09723dcc26885b70f4e1a9c351879b021a1ea42b2846c8027004c13f8005033615442cd8255025233ec0bc907709c104a609486ef0337066c009419f86ae07da0cdc59b0aa61544127800508ca3eb467d817984fe28220aec17308c222dc224862708ba3dfc20d827502ba3b148d181788323293c8ab8c0882bb05740c8417999f6443c6cf82530bc105ce0b990dd21be17643554173802215220aece5d07b904fe1208956825714d4199823e825304ac13f82df02520bcc13c84fc8257166c0954137884e1192095c427025215c4179827900020c042a88553000a14ac13f82df1622075c4aa812b1f6e29bc50180a307b504ae5498245076504a613f85530aa200f2087cfb714050136114804d09c503ee52c897f025228ba075c3fd0c3a1012069c45d043d02de0858d648167033c2b08474813702fc059852680bb296c07d80eb139a034c565809b15a6017405b8991118222f42b4841d15062b040878a71067604fc13a8a43019a3c0c8458ab1088e2b1a075c0d31596026c569805d01f603ac0eb80b71322230445e8a5b0ad22a0c0878a710223128439940fb80ba026c56980fb1529040e12083c080bb281408889cd00ba03ac06980b70022117c08182df20a2215c20e8aa50a120ff42168002820701740814111940a03ac0eb805d152a0b9c081c0d30951017607581d701a62b2c04d8ad3016e26440f081e9139a01743c9814d04ea04aa075c0eb0222026c56980d315963bec3c9814d02062a5405b899103c209d4181812b948603343fb80f0820703ac081811188be2812081c09b15a603ee0698ea5159503ae04d8ad3016e26440698acb03c22ac46a387930f3205343a880eb140a028c07d8925152903ee05b899104ea47cc52140eb81d62a5421480d3016e0ff44c88acb03c2026c5698d470f221b944e687f700ea164452d8a71054e0a3c1558c0081d7452452d409b81a62b2c04d845d08c202dc5028449158e05e4075830300ea1fdc1fe8c0881d7281455880b71322004454a86892182436c31388b70276004c2a4409b81361174558409b816e26440eb80d31596026c4e68a5b10f22a541538461140a028c6fe90db051e29c482883da8137296c069845d01f60b7c00480b713222b2c0eb907d0f221b94558815311822a9403a87f707fa3bf40758be9026604c404d80a10ff903ee06980b708ba054c07d80750fee0ff45fe40fb816e26440698acb03ae117483e878f0dd22ac40f08461140a11240518ac701c205e40ad819a81a7114422a8453140a2b4c069810301f62b1a081c0b713222ac40518a95245e2b4a07dc0b71562034c54a899101f62a0c811828481f7028c41040d3884a296c39689cd22ea29c4369800903ae02dc4c88aa5085e1b4440140b7816e034c502812b03b60d1c00080fb159612a46fe82df1686412c86d833114b60c942ee828f04ee2b4c04e91c081f71144229844115622b4c56380f78662179491783af1d39034e230882315062b4c19684551bfa2b2a05bc27d152901b60ed873116bd011e21481d68063002c00a82230fc9000e018825d1d8a000c069403180da001c02382848007000c8088119119a02dc2f58031190e46cc27d81e281a740440188c870232000c07b8d22816f01b480880471cca01d40188c8702ce04640038003016e0a1412e8d2301a603de6578dc31885034e1428011048609ac264898a816f001c80880471cca338440b8031056501b680880471cca338408c800700b201b42b885231b320f7c8b28675018e02dc57b8e3f21e102de036857107be07048088119000e3b143f691d1129600c4023807502d639947358781094602dc40481a519f6476442d40b7a0220464018800304b501b6808804700ea05ac03685c10db209e4849406da022011c73281190fc202dc80880470006001c08c80751cca33840f8816700da10042d186990f1502de80881190b02011c0188c87000613ec8d683ad128e14347c28d228063404401a8071008a011c03a816b0b821c6c7328ce1235a0464003800300620a143028ec50aee19a43ff89471cd601b2018cd25008e404403a816b006a170438d8e6519c246b408c800700061f844a58e6b006215c42b6894700db07c487e4031800e40440238e6519c201d438d8119129639ac3f68d2319f618ec49540078006034c023901100ea31b458283031a421c5c0f481ea8007000c1a380d319c231b4023901100da00cc12982571c5e09fc1268275190e13cc691815302d607a41818cfb0da6369465780311e6e0a3406284030cb6144438086ff075a44847c2873b0f5a45ec6c08a3b09ea482c17486390b9a1bca001c0d301ee000c2c0825304ae348c1268caf0a2233ec6368c871e6e1bec3bb8153008e0a1412e823d0476001c18780b7032e1782001c25301ee09346578c6d190e00c40a980031ac2095c691400398da321c8088f370e061b7c023806d00660eb400180c481ef) (ReplayFast.packedGroup 6 0x7cc411827d08c22e420c1c0bb1666208c0c141f3825e09f40f9845f126907ce04583ad017640ac0828281039a3fec46e8b8908c2234c39b8cfe8357130c8c8418385022e2408280bb0fc609f40f382772056169c0c1910321ba06aa0cdc00905b501e60cd827d001604bc082871103e601e446941f384fa002c504827701a20bd42ee88b1211d034609783e700020dac340407985020174097800b04fa24dc33c83e701a209dc00089b5020e03e41b484e90dba06fc333836b00f212043a9851a8337002c20d8281025e022c13e871123521194082819b05be07cc46c8cff070611fa0cdc281011604bc13e839f00ba04040828bcf1f5a282449b84ff0a6a19ac1e788d88117004c86a4079825e0a0448583e70d01002e03c88ff0016209c05780010502041c13b819b0022004c00490590c0e045c38781ab0c46189c2d38415011501e641380af0c66189431384ed025e0004140827708c201744da80791f8611ec2b18a3f146628d438a89f080f3290454990d709dd002e03c8203015e0a0426f800b081101e603c8013033501e608380f9104e02bc097810511fe1ae405885eb11960b7c004811721fe18843138be7006e170c03c41fb98220d4460540ff81fe1ffa0aec15d00b903460978001050201740688dfd13962adc0ed912283e743ec02e85351756242a0d4c4f503ad066e008819a80873a140218e2a834b1974694413b80c20692069c25b002a3ac2056c02f0416348a017c02f049e32ba017ccfb0416348c00981f3190e34940178635015a34843858421231502b6017820b1a4602b431a8d2503e6321c08c8c09084220d2056c20b1a46165c01785eb01a500be1058d23005e095c621402f83e6321c69284c10416348c0098ce1175e00bc03d87970df61c0c38086fd0eee1b2c3da873b0d4e06a46e78d910472124424a85130a2a04ec690870b0b7613dc33c850b0b121f043db87671b5e0ec40568f810662135415c82ea827707cc6438d250f2e1bec3bb81a91b22345c09d820b0baa348a0d4c13b00ba0c446638315061e04ec0f98c871a4a1e5c380873b0f6a1bec3bb807b0982082c691801319c22ebc0fd81a9053e0ad410f851d06ba1c2c175820f0ac6157c11e421f83e6321c6928797061e07ec1888cc70416348c009813b03520a7c15a83150e021cec3da86fb0eee13046708baf1a2e1f542b181f705d6083e0fb834b065a142c2d285ba83f7082c691831503e6321c69287970e021ed438186cb0df61ddc03d802f002633845d783ad015a0cbc1dc8d1703f61f5209dc1f3190e34943cb86fd0d4e00bc260820b1a46004c2c085971a421c2c09d84f709a631bc64e420d85020172105cc6d1a4a347c0f98c870f7e1c043da823119f507ee2b1848f03ef17bc2f985f50ee907ce12982551886348c67d8c6d1a4a3db468f412b80f604ac5c741f180f63b9481441b98006261a04ac985012a2a2209dcd0f1a42000c31740b5844a0a441ce4079841a1c043da85be805b1b2c61c8cff19f200b47c44041986a0eb45fd802719d204ec6738ce1183e12f42cf843519ba1984241854f06be01041fe81071712142467185b30c6602d421b91a7192a3e6403c81fb09ae329c2888fc118c904ee1d685970275064613a827f0c1e1a5c6d281b7032208741e486d309da103415981f08323183c13f86d3079206441fe83fb0d2e36940dc81f305661314882911b076a0f820f9c60f079209fc0f941918c1e09fc34b83030da60f2429781911b4a06e4159910309ba44141ef8b89002213140db84ed00d2017451d81090ae907c60f8805c83e7017436984ed03e328bc4bf8edf14b107ae0d9871f04d1078e29a8e3683bb0054006807082bb28ec7e141278ac6033423a411b93723b7c4b740f38bf22e8c5af40c7897e277204ec009061901462eb8c5e8017131400582b30016031c7b582a68017130c75e8165018e131424e849b00a202740798e67001600542cf82490355027624e80c708c2027409382a2813b130c75e809d04f2046a079c4c304ee127406381651d7a0144079846108a605b40fb40f38a7e1314261826b04b6031c26f80f308c20574093c45d024d05762f188ed039d002e261800a80a3137c2308275067e399c35a843b002e01441ab8ef0824f1314261800f0036005c7338fa504ee031412d40c7898601bc31388b70a11002e063800b02ba1f5a005c0c70a121a2c10181a70c06049c0f1800b002e059445b81dd0a32189c389809c83c7399c0eec0c702bb069c08d4127834e1034159411b8a12043613b815c818f031c13c86b507da37dc26290e9018e165c2c9827f0d1a09e41f686b51cce052c00b806f08c217a40868ebd05b10436165830d08e205b4312872a818f04342c982810022049c2cb827f08c2077416f82530382025c346806f08923af422e837301fa20bc18681e3038a114c06381d712b204b408d898481fb03f418341dd821a00742308281235a141403a803302d601bc2248584838b0a9c29882910bc61862086c45d07da45542cb8ebd0d1a191c224810d050200748d6850500ea0ea473589451c120a9c528410d88ba164c00886f922aa165c2cf844913d633ec086827f038a2514230910e821b167c0868cfb0b2e27ac75e845d0b26004437c846103ba071c1ef8a7f128a09fc88741dd88a6414a086c59713d6)) (q (ReplayFast.packedGroup 6 0xdb40c1815d12ca07220aec4790f261e640a6875102b9060e47c810682bb078407880cd148e28d42b98a3282b700141f28d98826346a4056412f85023afa094c01910ed0456179907e822314ec7ca87b2820f26146fe898e820b0e3c4d740e784f216742c9837f1c861314128803505020ab429780e702d6072c4b385c08077084c01d8701092a197a073c4c5111214ba05ac0a31da500860ea8020800337bc2138def01ce41b40a282df1bb600040828aa28003041c2be8def20da039c484814505be376c00080f904a6092c3028255078202d41fe906519f502d610b87d104ba0e2c11284b3044608544848399070a378c05a4107954637bc836814505be039c6ed800101f2041412583c1020e140c4ce8b2f1fea2caa083c9fb04ca29e2082ca8913f63a9455487b920ca37f2073c0e710261c6c08c847281cf41b46f7800101f20b7c735840f0cd2039c280810501c60d141ef410580b2261c54e8fe3154503e6140898701f237bc0738501020a0164083893f154603847f18a9d07ca2a6c05189fb03ca0d0423086ea820f039c5a6810505020164544898708fa1e4c0a6878904f22b92082c0e720da37bc0a282df1bb6041454d845d0e2104165448def20da051416f8ddb13f6039c2808281130e028c6f18a4f1bde41b48698a7911f60a3c89a410198de316207cc2df149e03e415940ff800a096a07ccdef20da293c3e881450022001416f821703fe16644a585a30fda39ac34c871b1bb61c42073c4271bdd0366066846d0f421c8415b84d481a310dc23240bd877a153a002c0bd050215442a980d10b36165c002825704fe2a1c4fd8a9b187606e2068c119017a165c2cd9010817b04646378013003902ee25d895c809b3b1402640b9826204cc35740a982ee06ca01dc63b018d0066056800b80160064097803b04ee0a040dd403b84fa002c0978001117d006613e800b025e00041408019007602a420391a107a23392054c41b003100ee20d8bc88033111c13e8001025e117c4da83e704ee002c140801909da057452c4019820e03e400c803b07ce1b7400580b9149d006600c80b107ce0eb4080800b020a039c12582bd149e23d401b88d911a623bc641863b038602a205cc019020a00dc46c88d30c7602e201dc12f0002117c21583e704ee040413e8019017600ec1bc8017032a222c1ac80d08177006404786ac8077117c097803b04fa002c082885b0ab502e601d800b14bd00ee13e800b000200ec5e480b900760b7c00c800b025e1a2c461845d01fe46a447e80d90c42041c13b86e30a9902e6000803b04fa002c7a5403b84fa00ec0058a4c80773edc01d40af87460e9424d8296808301041b2407980d602e201dc00b025e2962016c46914b1006600c84c3049e004c0058001050206f45c487fb04fa00b42d58319037e06dc0e386e31baa06aa016c27704fa14ac005812f044d006613e812f003243fc00981050059006613b800b04aa040413e824f002604bc08280010502039c5e48a4f003223d46418be7046a0982016c01906c9002e016845d0016004c080800904fa00ec16f8635025e0a0403c90fb1b6e321403281a500ba43fc27a910a80f300b405782810076002c0098101020e03e4004810517aa00440e085090ef217ac17a86270b8601e4642806505f21f3203cc00b005a117413e82df025e43ea01dc101005a002c00983b5001211243b7400b8566095401d812f005a002c22e82810a1243bc31a8105016204048d483c521fe14241b28c3519ce173c60f8d55185633b201dc12f005a002c000845d23520a04284803b21de26d458c8b430fba37bc29b8dc703521e4c3de84f9034a0f3c83f400b801600b601d802d00f200ec05e80bb041a13b413b8001135e27c406ac563025102f606a84ed01790356016803b00f102f613e80bd0076000409789b5041a02ec13b8d9d148d02f605d8ea504fa083405e8a8b0a6a09dc13e80bb000200ec09789b50eda083205ec0bb000209f44e083e7151a02f4531833b026a09dc51a80d52116111c54840bd805a09f41f38a8901763bec3c687690e7a02f450982771de902f617a907b1ae6287c53b402d8176083401d812f000204540ad818304fa26d44e0903f0f221dfc088802d05be2a2405e8b1d07ce13941b7860c817b418c2b18277146900b608a8001138240fc3c787c90336193432885c70b922ca44fc8115000227044488895025e26d4342828101ce2a242819063072241cc58e852b0a5a18ec05e86f720ae0ed4016419b8002270414085031fa904464e0811114c5060e13e8a9882b704bc000834703de02ec08a803b0002056c1988393135d056e05d81150076000481d8e83135d02ee13e812f152604bc567812f0076280c19880bb041a0a04492874d0f7a060c48583e7156e056c44f41838076161c0adc4ed00f102ee0978a9300760834000812f163226d405d836703522a8a05dc001025e26d458c90a90ac602ec13b8ae8817700040978b19133e2a8a01dc203030607cc05d882304fa00ec23090d500022d5c1d6902b020a19ac46e86eb06ca236447788f502b607ea01dc28100ba080c1d68183020a02ec3f181e70c5600ec81581891bd22ccc411827701ce004c004819b0542148475881a5111a32146c481170351080e22f8202841f28d47158a8c841723dc19682988407) (ReplayFast.packedGroup 6 0xaec0f5401981c6022c00c404da3ae03ba011c1fb0045011634b8191040500be08d89ca80473ec40228022803300640fa802f0aae152c13a824f04ae095408c81d3017a004c3fc81410856052402687d700d1013605e801903ea00bc12b824f0232095400981d30ff205042158149009a00142ab854b1626075c02e823b149e29641728488829306fc1cd8148828307b46f1817107360502026c1f508be00ba00cc1d3017a006414d82ad009a3b1420c8e5c809b02f40e9848300330014009802f0d3e093c0de829f0aae15f400c82070099074e05e8013084a00bc2a5855703a60a943088697053e0aac0098425005e152c2ab81d3054a184434b829a853f001414f42a5884a00bc0028191017a155c15242ad849e255a155c8b300310a963fd829f849e255c0de40bd817a02b214dc005037907d60fa80130d3a369214cc225037901360268956852f13d486740e38ab200be002800b005d013635c8005009a15ec1db800a80330014762857d01c6006400541cf8a62073a148ce0d0039077e81f87910e5e128435e4051867a03342dc404583be0112015c02b00a106e6021887e803300640dc41838032060a083c019020d0a3600c864a812b006404a411b8032046a027c019009d0a1600c87f081d70064075419f8032067a140c0190ad5036e00c80da84fb0064221402380321ac2008c011004509ee00c87ae84ef006430e426980220e12132c0190f39098600c880480d30044034424580321412072c01901c9090e00c858a847b0064482423b80321a9211cc0190ed508d600c83f484630064122422f80322bda113c0190c15088e0088856843f00646a4421380321552106c01112c5080e00888d483ff004446b41fb80320e320f9c0190795079e0088628831b00440c641d380221fba0e5c0191ed1071e00c8f56838b00641b941c180221d220a0c011028105260088148818b006406241bd80320a120ddc01907f505ae00c898c82cf00644be415d803226220adc01912fd049e00c8980824b00644ba40fd8032261207dc0191305039e00884b2816700644d640a98032263a03fc01912dd01d600c8994809700644cd4045803225ea01ac3390151001e0038025803201d2003c71b000e00d40128427003215e201ac035000e01c4022801900fe05bc38d815d0c0a19a43ff8e6b07ed001e03f816f02ba109c03f80190ec203ec02e887901ce1c6c02c804b000e2a8c4c38583024e02cc69883711949012e07d816b003200d4038816f07f60ff4407816702d6012c1cc85b281f7109c00c871b01f60fec05640e7806a01c4022807f02de1c6c00c815d06061ffc302407f81ce01fa07dc24b178503de1fc85ac816b129c22640739eda0a6a037c1d508a61184140806f08ba3da2037c0b50d1a001403783bf02b625cc36b800280df094c07b844905661184037908505021a34002827f04a602b4029861d02620dcc07e82f3033e22bc0e283d700e503de14080ad00a609e404b80fb14b902d6056804300a609fc83690fe80e713242c6404384fe2a240398aa3068e00640de81c1024a010c16f80ad07de0fa407b8453037602d40a6874d069a2d7c51482f503ad02d605a89fa81ef02b41f483ef068e00640de81c1024a010c16f89a1134603dc0e389a916be1d3c3b88445134a3aec2a241c785ea266207bc3ef134225e44d580f7088226920e0c04305f607020dec07308aa2a8a0ddc0190aaa2d1459c8b4880db00644c3404380e60ad400c81d3037606f4551898708b62aa405683e9068e17ac07c81df16be1d1c6d7874f0ee21d2c3e9877f0dca1d442c082791132270c54e8a3700da010a0ddc34703a617ac07c8683037601cc056801903ce39ac73c81cb04360a1c0ef8b5f0e8e36bc39e81f3144e07ec5a58e2b038d07ee0ef80ad0ae20f945a380a30f8e06b42da8b4f0d1a1ca42388b1f0c260cac18b41f387de0fa40e441e780e62a8c0e983470bd603e400c812516be1d3c36a80ad07de0fa40f38555134235b45a241e78e9e1b5400c89fb130e02d605a8a9c83a7075c03981d283ab167c05641d3884a2a8a0e5c9a7025e35120ddc073015a06ec1f48aa2837b05140e541bb8bba06ec05681c907de06f20e4c427026106ee05685dd0bce120c21540739f6e06ec1a380ad05be03e42cf8072837707240dd81451f6e0b7c0e5c19b1bb506ee1a381bb03921a4c2ee8fb705be0f6430841c988ee0d1c38841c784f22b8a0e0c427037b0d1c0ca41bb81f23eda036c06d06c63c8a005c00b07f903de0ea80f68373001489c827a836f0e5c2f28ac4836722c419341aba34a234a0cdc1ab075a20fc0cd82f68357066c22f8a508337066c41f81e50e360014140827910260d04734825b1db2128c550419b850220fc28281e506820acc10b81ab0d92129c0cd41ab82ba0aca0cdc335054a0a9a0cac0f921fd0576125827f0e3605741408505107e04bc00281951cd637cc75e82cf027b216c09e4195850204bc2bc415d907e10a410b883f055a00d40b582810b821d84282827904a6092c38d815d12ce379c0ca856f015a16842ca875f0ced06561408505107e09fc0b5812f000a016432c8669129609bc7078fad026e0f940eb8b3f07562bdc878892b129e074c6a38fe30f321d4414a415d907e0a0413c824b04fe1c6c097800500b239ac1e08ebd03ae)))) (q (q (q (ReplayFast.packedGroup 6 0x7427680ad005200142d080650bea122c0eb4015801a00a4002894503490036010800d003a31bc01b80150b3e080201bc015001a00840148005003a31bc01c814900d623d446c81ab006e01cc477406b8072010c00680210166007201cc00d0042007463786930d36168400180f919c100360068279002a15c408b80f7007200240194039801a043400a81d504fe15c40a0806b060a03ac01c406b801a00540ea857102c20f3c34985eb004200142c088330086469c04988d311b2320c01b8511023d00e60688116801b02b42d08279002a07540a083cf04fe436407583d3001a008401485ed007201ac2638143031a0834251849b16c204da006c0ad0012003410c801504fe027424d83d31ff617b2006c0ad002a0f3c00483d3001a21fc8d38b7101d617b421c8ffb0b4204dc25184ab0fe9023e2738e6880c7013c11880a3021d005600a80050a8600a412d401b977a0c3200ac0630012006c13c808f074e003400a822c811f128c24d8844803709fc0318009003600341d381c90e320c3200dc0630012072404780af0a8600a40028ded043202c424c849b093a0e9c00a801b04fe3eb40b7830d060a0a8c2f582b50bba0b741bd8b330c5a2ffc67e88d303a2325a047c251093607741d3406383aa008400e8c6f04f2018c09881550085018e1158a0b0451013e07e8fb70151010607080ad0082023c06e80050b3e46cc2d08595004200a45ea827f04f2013c47a828302aa2f9c8d3803f105602f408b87030b8a075c18586c102a603ac0318023046223bc5c185db0f2a03d206ec08f01c20014056859f23660104010802917aa160464281a516f6153c0fc821107021bec37e80e30d4e0f5c032803304fe09e40e68119193e18ec2498c491942346c01f84d306c22cd427b879b021617ac286830b049203ac0b4816d0bda04dc01c888b0651023e05680410052001407f854f01ba096c014800516f6023c2f6827f214a0254185810d039a3edc4b240ff812600ca070c0ad0b42153c059857a808302b40108029000a007460985cf0b42010402180b384f2276c64082288043016433681a104fe03fc09784a700a6008454980590462038407e402180b2014c336812f094e03fc05980070d12008c24087990ea21e4c0a68279020e08bc092802101f647640ad410784c621d44f840b38cda129c0978053000e02cc8788a5923b2435a059c66d025e129c8788053004603fc0038059020e297451580b3046a476459281771c51041e0118683020e0d4c50140ff8cda129c0978053000e03fc26d8175151629440888dfd155d04468ec910e81ff04bc87c827f1515038e0148005082d031e06580f080df2a2c0ae8a39019a10cc91481d7021a2ad2019c0ff005300a401981dd00de038c062406f8052014e01280eb033500a60ea8028805709bc17885e8805300ac01480ad00a6031c01d842b04fe0c2c0a780e3026201bc0bf8b7080df00ec07180ad005200ac029830b02620014264842b0bce01bc5b8846506ea079c05e40e3877e02b2063c27f013900ee24180ac8053038c01580eb005209fc0378a09049a3eb409b402981c600ac088813117fe319c0148cfd00760c04004827f05be00142c081d7015a43fc63f84f111a60f3c67f8cf90a1e274c68085b7018d0446015803b05e609fc27040e3884e02b41f2802b00760bcc13f82df083a081201dc0ad077e09fc037803c8057038c015827f01f2007463781d5000a094c8d9824d190623645f38511000a23644698581022200da015c253005600146738c7b0b0233a401d8cd280f3143c90481a0809f0f3c22b8131009e01e43d1408981120312061c1bd04d6030c12d408da04606f2027c08d009d06866718bfb034202b47168c6518f6054c3ca8ce88343001c5fd40e181c2075a0bac6d3015a09fc0054081955227ec7488a88809b158c066833d03c2371c70e84af1dbe01343c6879900b6017c6d78dcb09aa144403d80b90102019c40e40b98dea195477f80b90e19019e066817702ea099a00fc51100f6009c033801f0d761afc3bb879b0d8e0a2411f419587ca02b20c4c595015905ce70b878f0f921ba43c6873d0f3219ec19c8f3b1b4205dc8cc861b0e82026431f85a9055201440b98654830b0d940214173819607c20b8c65106cd04360b883ff02e6232c0c8810d037905c600988b70c4618840b888c300120bd4180846108a611740cf82a70a66382413681c504b505c60b88429004a0a14604417182e2114c22e800a82e3114c13f8b0b07fd035e06b8cfa82df001453f40798a3e01e20b0c00522c905260028d9882830014291411b83ea006208cc0050b61036e1738160817f018439340b781d6069c21480b7017e118c17b40bf83ae109c075805d05be006422f800b21fe13d469e890b078e08f205bc45f05fa03ac213800b0602451400482df03ca02dc0df818903420a841e880190f9643ea05bc2fd01d6109c0058301228a002416f8019032e054c76c80bf236617b41e880db192202dc63b40eb885202b4075842708be04c40d081e504f617b4037827f05be0f5c2cf8019032a14e464f40eb9db20614213801902320024599805703ca383c22f81310ae20bcc12d82791d62225c158834f01d612ac2d084128233117c17b40ef8b3e06e40b788d281c7014c05640bd8b4218f2034c33d0572) (ReplayFast.packedGroup 6 0x142400589330006002c284815304a60acc17e82df07a2249a00ac00308a600640868253049a005422e846103960314044818f010a005c00d87e902ca099400182b30016142446780d68037005c230845d049a072c0c781c508a600640b28ebd0036008408682e517921a441ad85e90f050086001800b19c1006e584801788c211741268453021a094c00d82a7002e067c1848239029e114c086842a802f118422e801701890076001805d145e056c7ce8a588037031404380850bda031404380850396063c00c810d033e08e414e82c5039e0c2c0b286910dc1005e04280870bd90056038845d08c2072a006c1c10a52039a002cfef000707540568003002a00ec00683e504fe117400d8023002e016400290f1087a120411787930f3205343a88d6d0529005e00d80030072007400b86b906ca003422e827f00761c4200bc0030072007435c821b001a117413c827f07ca005401d802901f243c411787dd11ea078421e8223090223bc4a7878d033236bc6fe820e800700e400a803b00063164637886a8007000c01c8017003a39740c240178006001601c80368007008400d827f000a00940a28039008610b412281dd002e005400680f900060f9402081b104f2039438e86d8808300140208279011d0106002803900860094216801501f2000c2d0801711f609e4024800d088e2cea002c041002a09fc07c8039002e00341d68029000a160446c88f511de02c40e18bcf190613640cc88d280873a6c01c8100808300e4006819509c900e613f8279002a00e418580ad001a0f9416f84fc807300e400b800900820a3c0068029000a341c1e14041802e0bcc00a803b08563cc4637803b002a045400b40398076005c17882f3002a00a4002800904f2096c006842b0bce053c22f90e9017a25240cf85250b4d00ce0eb80951f6e18540544017801a065413f801705be005401d8a5d149a04b452c40178072007401d801700720054056827f126237cc13c8029006600142ca85a103ba091407285e911161b6201cc033000a075400680ad09920ed41f284e9002e005401d827f007200840218d73008210ac02a826b04d1010e526801514ba00ec16f830d025a03bc0758886807302b400683e509d209fc2ca85a1002e0b44020824500721ca42f44041801a005c02181d500660eb4002858117ce236429c82d6807300ec029813c8067075400b8043000e00341d68029000a160401988d911ea234c29c824b091a320c3d8807b0d9646144774033802e02b400683e5002a0af4272841d11e5008622e800c802f005443f801704fe205c01082790066007401bc059034100ce3468029000a276c114862701a5008600a887f0041005e00a887f002e008600382790521005e00a887f04fe205c00680ad07ca00ec0108a4f10b6005c0194021801a0eb4002858119b631e403c83b519a9005613f80148037117c00640178052014c4084015821a005c00a803b00360b7c180803321fd006e00d8279002e06243498029000a009400381dd00423d0c4198e050eb1008601281d5001a005c2c78423000a001c26491b302a600ec00a80590082014c13c8021075a160483481ff05921434027853d0f5a1ce2019c065193d005e0c4801504f2005c01281dd0846039401989170d260b544198145063d00ce28b801680371a4c0ea82790035005e0ea869304f2005c00dc1a30039005e08680170042075401d82df0072234c2a08c9e802f1a4c0c4801509d200dc012801d060a006c20d8379125a0af400b85e9063a00ca01bc01509d200ec834842305190086010803680cb01947db867d156e272c30b80a880cb2a4c4e080bf01f9008616f803b0042254a01cc2df007643fa010c03b000a0084094803705be0024180803917d900de09481d500760014086806511b200dc87f406583aa1a4c00a880c8043129c010404f802a17ac01d82ed05de0ad40278dfd04f215d2027c015066209e41404041993e24dc5678a9900ea2af41a58fe28043082400a803b005200140108041021a24dc5678a99157a0d2c1a484810f1a36bc13c825b1dc2291a020c10d0076327a010c41b03aa18d4010803705be001405a88d8806f0b7c01d80430e22088c70140218076075487f800500522f7c00a86930bd6160487286490df61bf43bb86a700820c0401084cb09ee00da020c80d17f633d41c08cea804300ec0ea90ff000a0c040108037806e3062010c3010076075487f800500522f7c00a85eb0b0202ec24884d3099e1334268802109d2403c1358c4d196e09748b440218076090c0c48005170e2fc408b80950c2619f40528354802b0654006c04104fe00a40108005001a367c241801500122c2a020c00d000a00a401080151b3e19b4446848303aa069416f8581190a2f5410885af0df609fc6a890ff0082038c15a8c6f1dfe1c1a01cd0ff006f013c03089cb1f6e0252010c021084e09fc545801505be43e2010c27f042609e400a82df00dd00560068021002a007401b81310af602b413b8043007231bc1e28029000a16041ea8c0711ea23641ca87550f56303425b8d7a807302b40068021002a00dc0988277042600e443983e080730084637801c806f008400a80ad07d209fc01b8bfb084e084a01bc427138a2a6c875841f15560f340ae4015801a00540148005182500560068021002a)) (q (ReplayFast.packedGroup 6 0x3400e806b1836008c5fd8013001230645f5800f003600ac185825d00660eec015807f08a61d7400a4033856a1a0c5fd80db03b61efc5af86fb0e96354439186e50fa60a2c0b185ff17f204cc2e482c304422fba007c06b003a00940118bfb0026306460d801f001a114c1788bff0c7609d44e8800f03b201d2007c06b001e01dc33f8058801f003c02586cf15b5008e0068025004500be1f189c680470b7c22986d317fe00ac028844b06620412006c1d700d600340198023001a01940eb806b00b209d411d802f00c202a40ab81668067009400e8c0c8047003403281d700d6008c015803716322d7c019874b0eb60e1a01bc02b072604b46fe82df17921f740828331065607bc23589be801b00dc015801b00ca008c0eb806b00b20034023801f00ba19447e18a03174e014c724405d805601ac0118059008e007c00e8cfd1ad62e9c029c10321ad011e0b880f2801b007c0068059006e00ac03281d700d600740238cfd00a60cc431d82971405014e0158acf125604b2023c00d03ae00dc00d806500d600740818a0919f9003602c80370056006c032802303ae01ac00c801d008e0b8c00f8cfd1d7a014c23e8fb90f1a193c2b0878500ba27fc00689f480bb00ac00f82e300360cac037800d217a021c03983890f9e29b2006c01902ca3af416f8e6b0062017413580670fa2085410b85bd01ce0e840064053803e0b7c5d38dd921ad011e0298b5e806f00dc17e801e806f00740eb806b19fa1fa401b81d700d6011c00e801919ea00ec24f8091159e18ec03c4037806e011e02382df093e1fa401d805903ae01ac00e8091159e01e453782750676290467e85630c6e07da048c05900d602ac08482970f2219442b187d31aba0eec13a8a4680f301640358a6f04ea173452085f7205e44c2032c06503d201940eb806b04ea01e402c802f00c202a406a816680f3009400e8c1708be002a032c1d7003a01ac0288065004a00cc67e8019183200ac0f985fd0c76118464f4065816e117c020405380b2267c0eb405180ca014421380790032014a028c09108be1064028406585be019462c841d0fb9019600f82df00ca024622a842a810f090421f4011828e052c0088b3280f30b7c111406580f2088a029c0071026021a015c02b153211840158a9908a6001422e8a8b001608c4621404785be001c033402b80a6109c02980470bd600ac00e8095004a120c60b40539526016402385eb005603f40f0863500a61e4c3de801d22860eec2c34047808e1824028c00b0159011e22f805901fa225444880471382019453b8091153227e450480510c122a4a028c1770cf20142048c10d03ad01960328a9103ae024c02c8091151a03f4067804713821a145cf8a88812303f402389c103b2075c02c8091151618245498dc70f261ef404b89f908c22a6440f8a35027e22cc0058ec4812f03f40238059012a4752048c1d70122024e2128a928123024c0488a8e8127016407e83ad008e270444888950816385c026878d146a1e14120845d1532117c4fc8d6f07121802048c41b03ad021e239801a80d717ac0354069854e007a00bc017072e002a033c2b3003d00fe77d878d0e7a3684250801e807b061c0d9402d81be004402b401f803e1144220801f084a114c2188271003e021c0ad8a4f0cde26ec213801f82b600f400d8059007e00b452c81e913e6486400f845d14a100b6016801f803e297a016c03f021a297402c803d14b2221444089bb207e04e40268a4b005a1adc2278a56807f00f4517401f807a28bc52c81e100b2158c8e5801f03d22214440804d1375007e4f98a5903c201642b191cb019a0cf477d8edf1f3a20648f1878d0f3212dc04f80990a5a36bc39e88851102019c6e584d50172134c01f89bb003e10a40d4405180a204846ff403d80b2296470b87990ea201a413a8a4d1c3217ec0488bc910b6117c01e409194b209d45268e1900d21914811805914b2385c5268793029a1e343c281e10d0a10a414280f101da031c0d681af0192220452f89bb14ae3a9447380911c4d01a60348a5900b2385c3cc8751003200140498275149a38642fd810d1792118412c82411d9a096c0da8007224d024e52c80591c2e1e643a882df0bf609c2034ca4914b209d45268fb705c629742148f4a80a3385c3c786e903c205cc09180e8804f371c3c68daf1b2a1e642b190cb1f861a147ce88191b961354013812b06260c54028811300d205642f882ed0e6a3bfa047c0a31e01023616086bd0ce2134c59b4089804a2fea043c42514b902160c8801c80f3001c0a8407383263b32034c563019a0cf403480d880e305e4729406f94d2294c0c08a7c80d706a402c40038006030a032c003011901760018298805b000c01640598006017202ac00304f9014e0018506809f000c27540498006160a021c0030819010600182608077000c201403980060f42015c0030a0500a6001890a8043000c11e401d8006142200dc0030379005e00181ba8017000c0054015800627ba007c003162d0016129810d08a6005400780170036007401086910c3e0012010c01902ca0a9c12986470c4e382401590e9000b093400181bd12ae0014056401d812e114c00b810d00360074186401b812e094c22980170566006c00ec2750039006e159810d117d005e0018153002a0304229810d04a6) (ReplayFast.packedGroup 5 0x12e001802b03b600a40cb800500760b9c6fe8059007a009c023801f05be0b840eb804300661774018809b00ae371c3c987bd0032478c258855d00962af4026804904d61f6a026c0030056076c0148197000a00ec1738dfd00b200f40138047003e0b7c17081d7008600cc2ee803101362ccc16c404b80b2478c2ae81db1b8e1e4c3de84b10bba00c404d80570bbe29f45e7806900930a4c2ee80310136096c1398007042e085411285270cd60e84073404380b240d40c387d90482431c3f38a750316195c0f184ed08cd00f6001802b000a076c014803b003e060c11387d9003500ee02c8dc70f321d44854802a8053007c001802b03b6001402c8029155e2b3c0548e910036097c5018965030e1f64120832112b629bc1438b670bf604d432882be800b001400f4015802a2aba002c461007a04340eb84530076117400181c7000a40fc0ef878d0f261e640a68275008e005401180590ac60cf46d785d3019a47cc76f84d503fa01ec0478e1d01423bfc42c805b0e1a190405c86af02f627da00ac8a5002900162298a03000a114c054845d155e028c025403d88c200ac229845d0006016408681d712520b9c01e8089008602a445c8a03213a016c02f80a3023a25643a5874f035a0334064846b0e5e1bb425a808d14dd010e1c9802a807b114c22e810d1252000c230830b005604340eb82e708a6006c1c9806312b2189c14787de805b033413a80468007000c02c807f009a272c418882d009204344e8802d135e3bec01f89bf006f09d409c8046805b000c024800ba292007a001c04d139601fc02c802b1386000c0eb875d00a200da001c02b009a272c00c807f106220b402c810d13a23a944d78e170ace37f43c982df16ae26ec3de8641008e408c12087d9218e062c331802d04e6000c00589c50cca1b0c4e340038006010c01e404d884a012600789c2808f011c52084250091012e0058c42808f011c024c00f146d011e00d816700b21a1451b804713e20c0c4dc80251c82018409d819917fd011e0868a47146e059c0f4815f13720b7c05f40338056256c1058dfc805f2aa402c80491c6e0eec8a14023801e01b200ac059114205740268a38802710a4007c00d084e003400e801f001e01640d481d7002600ac00a800d003e003c00e808b00b206a40eb8013004600ac229866f13a200bc0288105066233f2017c45319ea3efc677802f009d008e01581d700b20b7c3ae801580fe391420c816a8027016433f845304ea1b4c67e917505be004c03a812702ce17342b180a70c7240c2009c0590cfe01844e889b9137a0cf489885630b9a1eec3ba87d310cd003e0eb801f004a))) (q (q (ReplayFast.packedGroup 4 0x1154008401580b2000c0eb802b0cde001400a8081153500562288011800600ac0028015005202a400881d70cde2a8a008c0050006004400a801f00522b3c0158a03124a1d1c6d7874f0dda0cc445a80a903b601640188a6f026a005c0138fad158a48bc2f2819d02fa3a7404f81210196033c03e4017959e24943a780a9075a016448c8a811c9e00d411980cd019e011c0418ab70bca151c4ab857b002e2b12018c029159e00ac50189250e8e36bc19880a9075a076c02c85dd05ea00c436d891915020a1c0bb8e4f1ae601c411980cd019e011c0418ab7036e1802018c027006500a601581db00b200c417382e1003e075c01d821f0052365c729403b8056076c02c8687090238643c68a091b5e009c0198a751d4a27d2019c28f095a06fc19040318056076c02c90a90e9e3654014c02b00b2076c3438480802b117c008c02b000a007c0148011156a43ec7528a6713fa00545c88dfc802b000c3ec8014802300a4001802b03b601640028dc70f1a36bc6fe80111412087c8dd8027846609046e580468023007c00280030056076c014803b05ce0b7c17081d71bfa00f40cb8059004e011c02180330bba00c404d8dc70f1a1da400c804b00920044026404980b214d48d48abd1886033c8ff40118bba00c404d80570afa004410e826b0091) (ReplayFast.packedGroup 3 0x164551806d155227ec44c889d1df600fc01b8a788007001402c8003159e1a1400b40038022016433c801700060bfc52c40038012016433c80171406000c005806100221a5c00c802514b202145ff8da5065e06d400a8a80802f002c0088003005a2e7a005c0110032002400280750152049401f80fb010a002c00f86971b4a06d400ac24716d60112005c2ff003d002600880050006016400481c7001602a413a8047095e117c010400b802200240058011010a00140eb800f005e2a8a004c011000a000c02c8425002a07640078aa904ea1b4c22c811b008e2a6c11b8009003d00562128022802300442128023002a)) (q (ReplayFast.packedGroup 2 0x60058003001a001400e800100131fa436980088023002c03340018002007a005c01f0016007c00182f30602003c16f84e121fd0036009800280170bf4001400983ae2a8c017806c800b10a400140018036003c0004003802200140048003084a003c13a845100a9000e0048011000a002c001800c8017) (ReplayFast.packedGroup 1 0x5001e007400580030012001c2298005003a0004005845d00720102003c003084e00140078011000e002c00182230e21))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26694 : (runProg 6 (evenMask 217) (s26694,get4 s26694 0) p26694).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6285 := (m.poolC false [18, 53] [30] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h34 h40 h84 h86 h88 h94 h100 h106 h108 h110
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u110 (R u108 (R u106 Z2163 106) 108) 110)
  have u98 := (R u110 (R u108 (R u106 Z2173 106) 108) 110)
  have u122 := (R u110 (R u108 (R u106 Z2174 106) 108) 110)
  have u74 := (R u110 (R u108 (R u106 Z2175 106) 108) 110)
  have u44 := (R u108 Z2242 108)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26694 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3976,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z5067 u20 20) u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2096,(R (R Z6832 u40 40) u94 94),Z2096,Z2096⟩,(R Z3097 u44 44)⟩,⟨⟨(R u1 Z211 1),(R (R (R Z4197 u20 20) u26 26) u84 84),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5254 u20 20) u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z7241 u40 40) u94 94),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u88 Z395 88),Z4464,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1436,(R (R Z5550 u26 26) u100 100),Z1436,Z1436⟩,⟨(R Z2694 u100 100),(R (R (R (R Z7696 u34 34) u94 94) u98 98) u122 122),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3493⟩,⟨⟨(R u15 Z634 15),(R (R Z4771 u20 20) u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1828,(R Z6207 u40 40),Z1828,Z1828⟩,Z2859,Z3721⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4036,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z943,Z5140,Z943,Z943⟩,⟨(R u108 Z2275 108),(R Z6886 u74 74),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u127 Z3151 127)⟩,⟨⟨Z260,(R (R Z4217 u20 20) u84 84),Z260,Z260⟩,⟨Z1285,(R (R (R Z5272 u20 20) u84 84) u100 100),Z1285,Z1285⟩,⟨(R u113 Z2529 113),(R (R Z7360 u34 34) u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3317⟩,⟨⟨Z460,Z4546,Z460,Z460⟩,⟨(R Z1494 u94 94),(R Z5671 u100 100),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2739 113),(R (R (R Z7751 u34 34) u40 40) u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3543⟩,⟨⟨(R u110 Z706 110),(R Z4859 u100 100),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1913,(R (R Z6507 u40 40) u94 94),Z1913,Z1913⟩,(R u88 Z2905 88),Z3771⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4086,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 Z1051 86),(R (R Z5218 u20 20) u84 84),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u110 (R u106 Z2375 106) 110),(R (R Z6993 u34 34) u98 98),(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,(R Z3201 u46 46)⟩,⟨⟨(R u86 Z292 86),(R (R Z4243 u20 20) u84 84),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1366,(R (R Z5300 u20 20) u84 84),Z1366,Z1366⟩,⟨(R u49 Z2550 49),(R Z7571 u40 40),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3357⟩,⟨⟨(R u79 Z539 79),Z4638,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5751,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2778 u22 22),(R (R Z7832 u40 40) u122 122),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3596⟩,⟨⟨(R u79 Z748 79),(R (R Z4926 u20 20) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u110 Z1970 110),(R (R Z6563 u34 34) u98 98),(R u110 Z1970 110),(R u110 Z1970 110)⟩,(R (R Z2990 u26 26) u42 42),Z3831⟩⟩,⟨⟨⟨Z159,Z4144,Z159,Z159⟩,⟨Z1142,(R (R Z5235 u20 20) u84 84),Z1142,Z1142⟩,⟨(R u110 (R u106 Z2393 106) 110),(R (R (R Z7072 u34 34) u74 74) u98 98),(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z344 79),Z4368,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1400,Z5463,Z1400,Z1400⟩,⟨(R u113 Z2632 113),(R (R (R Z7645 u34 34) u40 40) u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3420⟩,⟨⟨(R Z589 u44 44),Z4720,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5992 u34 34) u98 98),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u63 Z2814 63),Z3668⟩,⟨⟨(R u15 Z767 15),Z5004,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2029,(R Z6730 u122 122),Z2029,Z2029⟩,(R u127 Z3057 127),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3984 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z864,(R (R Z5072 u20 20) u84 84),Z864,Z864⟩,⟨(R Z2108 u42 42),(R (R (R Z6841 u34 34) u40 40) u98 98),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u108 Z3114 108)⟩,⟨⟨(R u65 Z227 65),(R (R Z4202 u20 20) u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1254,(R (R (R Z5258 u20 20) u84 84) u100 100),Z1254,Z1254⟩,⟨(R u108 Z2497 108),(R (R Z7254 u34 34) u98 98),(R u108 Z2497 108),(R u108 Z2497 108)⟩,(R u63 Z3274 63)⟩,⟨⟨Z401,Z4480,Z401,Z401⟩,⟨(R Z1444 u84 84),(R Z5583 u26 26),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R (R Z2698 u84 84) u100 100),(R (R (R Z7717 u40 40) u94 94) u122 122),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,Z3500⟩,⟨⟨(R u79 Z648 79),(R (R Z4775 u20 20) u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1871,(R (R Z6310 u34 34) u98 98),Z1871,Z1871⟩,(R (R Z2883 u24 24) u40 40),Z3739⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4048,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z964 u84 84),(R Z5156 u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z6910 u40 40),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,(R u127 Z3162 127)⟩,⟨⟨(R Z270 u22 22),(R (R Z4222 u20 20) u84 84),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R Z1335 u74 74) u94 94),(R (R (R Z5276 u20 20) u84 84) u100 100),(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,⟨(R u113 Z2533 113),(R Z7427 u40 40),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3321⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z4560 u100 100),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1499,(R Z5708 u100 100),Z1499,Z1499⟩,⟨Z2750,(R (R Z7766 u34 34) u98 98),Z2750,Z2750⟩,Z3560⟩,⟨⟨(R u15 Z728 15),(R Z4866 u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1922,(R (R Z6536 u34 34) u98 98),Z1922,Z1922⟩,(R u49 Z2921 49),Z3794⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4100,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1075,(R (R (R Z5222 u20 20) u26 26) u84 84),Z1075,Z1075⟩,⟨(R u110 (R u106 Z2380 106) 110),(R (R Z6999 u34 34) u98 98),(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u15 Z302 15),(R (R Z4247 u20 20) u84 84),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1375,(R (R Z5305 u20 20) u84 84),Z1375,Z1375⟩,⟨(R (R Z2593 u98 98) u122 122),(R (R (R Z7591 u34 34) u98 98) u105 105),(R (R Z2593 u98 98) u122 122),(R (R Z2593 u98 98) u122 122)⟩,Z3376⟩,⟨⟨(R u79 Z551 79),Z4676,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1618,(R Z5760 u100 100),Z1618,Z1618⟩,(R u86 Z2788 86),Z3615⟩,⟨⟨(R u79 Z752 79),(R (R Z4931 u20 20) u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1999 u40 40),(R (R (R Z6568 u34 34) u98 98) u122 122),(R Z1999 u40 40),(R Z1999 u40 40)⟩,(R u63 Z3023 63),Z3847⟩⟩,⟨⟨⟨Z172,Z4158,Z172,Z172⟩,⟨(R Z1154 u24 24),(R (R Z5239 u20 20) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z7128 u34 34) u74 74) u98 98),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3257 127)⟩,⟨⟨Z354,Z4424,Z354,Z354⟩,⟨(R (R Z1415 u20 20) u26 26),Z5504,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u113 Z2636 113),(R (R (R Z7651 u34 34) u98 98) u122 122),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3452⟩,⟨⟨(R u108 Z601 108),Z4728,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1765,(R (R Z6064 u34 34) u98 98),Z1765,Z1765⟩,(R u63 Z2824 63),Z3680⟩,⟨⟨(R u79 Z787 79),(R Z5017 u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2064,(R Z6757 u40 40),Z2064,Z2064⟩,Z3068,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4006,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z5105 u26 26) u100 100),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R Z2214 u44 44),(R (R (R Z6847 u34 34) u98 98) u122 122),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R Z3119 u122 122)⟩,⟨⟨(R u65 Z238 65),(R (R Z4209 u20 20) u84 84),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1264,(R (R Z5263 u20 20) u84 84),Z1264,Z1264⟩,⟨(R u49 Z2514 49),(R Z7275 u40 40),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u1 Z414 1),Z4500,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1452,(R Z5611 u100 100),Z1452,Z1452⟩,⟨(R u49 Z2707 49),(R (R (R Z7735 u34 34) u98 98) u105 105),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3517⟩,⟨⟨(R u79 Z659 79),(R (R Z4781 u20 20) u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1887,(R Z6448 u122 122),Z1887,Z1887⟩,(R u88 Z2889 88),Z3760⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4055 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z969,(R (R Z5209 u20 20) u84 84),Z969,Z969⟩,⟨(R Z2316 u46 46),(R Z6945 u122 122),(R Z2316 u46 46),(R Z2316 u46 46)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u86 Z276 86),(R (R Z4234 u20 20) u84 84),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R Z5282 u20 20) u84 84),(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R (R Z1339 u74 74) u94 94) u122 122)⟩,⟨(R u113 Z2537 113),(R (R Z7450 u34 34) u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3326⟩,⟨⟨(R u15 Z513 15),(R Z4588 u100 100),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1516,(R Z5715 u100 100),Z1516,Z1516⟩,⟨Z2761,(R Z7779 u40 40),Z2761,Z2761⟩,Z3578⟩,⟨⟨(R u15 Z736 15),(R Z4907 u26 26),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R (R (R Z1945 u34 34) u40 40) u46 46),(R (R (R Z6542 u34 34) u40 40) u98 98),(R (R (R Z1945 u34 34) u40 40) u46 46),(R (R (R Z1945 u34 34) u40 40) u46 46)⟩,(R u113 Z2953 113),Z3816⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4112,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u86 Z1108 86),(R (R (R Z5226 u20 20) u26 26) u84 84),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u110 (R u106 Z2385 106) 110),(R (R Z7016 u40 40) u105 105),(R u110 (R u106 Z2385 106) 110),(R u110 (R u106 Z2385 106) 110)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u15 Z315 15),Z4320,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1382,(R (R Z5310 u20 20) u84 84),Z1382,Z1382⟩,⟨(R u49 Z2597 49),Z7630,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3394⟩,⟨⟨Z562,Z4692,Z562,Z562⟩,⟨Z1629,(R Z5788 u100 100),Z1629,Z1629⟩,(R u86 Z2794 86),Z3619⟩,⟨⟨(R u15 Z759 15),(R (R Z4936 u20 20) u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2006,(R (R Z6650 u40 40) u122 122),Z2006,Z2006⟩,(R u63 Z3035 63),Z3858⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4174,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u88 Z1162 88),(R (R Z5244 u20 20) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z7134 u34 34) u74 74) u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3261 127)⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4436,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1421,(R Z5531 u26 26),Z1421,Z1421⟩,⟨Z2655,(R Z7671 u40 40),Z2655,Z2655⟩,Z3460⟩,⟨⟨(R Z612 u74 74),Z4740,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1788,(R (R (R Z6130 u34 34) u74 74) u98 98),Z1788,Z1788⟩,(R u127 Z2840 127),Z3686⟩,⟨⟨(R u79 Z792 79),(R (R Z5058 u20 20) u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2071,Z6777,Z2071,Z2071⟩,Z3080,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4020,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z914 u84 84),Z5116,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6881,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,(R u63 Z3127 63)⟩,⟨⟨Z249,(R (R (R Z4213 u20 20) u84 84) u100 100),Z249,Z249⟩,⟨Z1273,(R (R Z5267 u20 20) u84 84),Z1273,Z1273⟩,⟨(R u113 Z2525 113),(R (R Z7353 u34 34) u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u1 Z426 1),Z4530,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1471,Z5655,Z1471,Z1471⟩,⟨(R u113 Z2727 113),(R (R Z7745 u34 34) u98 98),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3524⟩,⟨⟨Z688,(R (R Z4816 u26 26) u100 100),Z688,Z688⟩,⟨Z1900,(R (R (R Z6495 u34 34) u94 94) u98 98),Z1900,Z1900⟩,(R u88 Z2900 88),Z3764⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z4076,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R Z1044 u22 22),(R (R Z5213 u20 20) u84 84),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u110 Z2330 110),(R (R (R Z6982 u34 34) u94 94) u98 98),(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3186⟩,⟨⟨(R u86 Z285 86),(R (R Z4239 u20 20) u84 84),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1350,(R (R Z5289 u20 20) u84 84),Z1350,Z1350⟩,⟨(R u49 Z2543 49),(R Z7471 u40 40),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3341⟩,⟨⟨(R u15 Z524 15),Z4608,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5739,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2774,(R (R Z7820 u40 40) u105 105),Z2774,Z2774⟩,Z3583⟩,⟨⟨(R u79 Z744 79),(R (R Z4922 u20 20) u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u110 Z1958 110),(R (R (R Z6548 u34 34) u98 98) u105 105),(R u110 Z1958 110),(R u110 Z1958 110)⟩,Z2976,Z3827⟩⟩,⟨⟨⟨Z141,(R (R Z4123 u20 20) u84 84),Z141,Z141⟩,⟨(R u86 Z1121 86),(R (R (R Z5231 u20 20) u26 26) u84 84),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u110 Z2389 110),Z7034,(R u110 Z2389 110),(R u110 Z2389 110)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z335 79),Z4348,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1390,(R Z5427 u26 26),Z1390,Z1390⟩,⟨(R u113 Z2621 113),(R Z7640 u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3412⟩,⟨⟨Z573,Z4710,Z573,Z573⟩,⟨(R u88 Z1650 88),Z5870,(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u86 Z2799 86),Z3651⟩,⟨⟨(R u15 Z763 15),(R Z4975 u26 26),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2024,Z6716,Z2024,Z2024⟩,(R u127 Z3049 127),Z3864⟩⟩,⟨⟨⟨Z194,Z4186,Z194,Z194⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R (R Z5248 u20 20) u84 84) u100 100),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),(R Z7227 u94 94),(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u88 Z389 88),Z4454,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1427,(R Z5538 u26 26),Z1427,Z1427⟩,⟨(R Z2670 u20 20),(R (R (R Z7689 u34 34) u94 94) u98 98),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3467⟩,⟨⟨(R u15 Z622 15),(R Z4758 u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1813 u100 100),(R (R Z6168 u74 74) u122 122),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u127 Z2849 127),Z3704⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5062 u20 20) u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2078 u100 100),Z6815,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3093,Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3978,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5069 u20 20) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2099,(R Z6836 u94 94),Z2099,Z2099⟩,(R u108 Z3105 108)⟩,⟨⟨(R u1 Z213 1),(R (R (R Z4198 u20 20) u26 26) u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 Z1228 88),(R (R Z5255 u20 20) u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u110 (R u108 Z2491 108) 110),(R (R Z7248 u34 34) u98 98),(R u110 (R u108 Z2491 108) 110),(R u110 (R u108 Z2491 108) 110)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u88 Z396 88),Z4468,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1439,(R Z5555 u26 26),Z1439,Z1439⟩,⟨(R Z2695 u84 84),(R (R (R Z7712 u40 40) u94 94) u105 105),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3495⟩,⟨⟨(R u79 Z645 79),(R (R Z4772 u20 20) u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R (R Z1839 u34 34) u40 40) u44 44),(R (R Z6254 u34 34) u98 98),(R (R (R Z1839 u34 34) u40 40) u44 44),(R (R (R Z1839 u34 34) u40 40) u44 44)⟩,Z2860,Z3722⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4038,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z960,Z5142,Z960,Z960⟩,⟨(R u108 Z2278 108),(R Z6888 u74 74),(R u108 Z2278 108),(R u108 Z2278 108)⟩,(R u127 Z3152 127)⟩,⟨⟨Z262,(R (R Z4218 u20 20) u84 84),Z262,Z262⟩,⟨Z1286,(R (R (R Z5273 u20 20) u84 84) u100 100),Z1286,Z1286⟩,⟨(R u113 Z2530 113),(R (R Z7377 u40 40) u105 105),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3318⟩,⟨⟨Z470,Z4548,Z470,Z470⟩,⟨(R Z1495 u94 94),Z5702,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2743 113),(R (R (R Z7752 u34 34) u40 40) u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3553⟩,⟨⟨(R u110 Z712 110),(R Z4860 u100 100),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1918,(R Z6526 u94 94),Z1918,Z1918⟩,Z2906,Z3773⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4088,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 Z1053 86),(R (R Z5219 u20 20) u84 84),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u110 Z2376 110),(R (R (R Z6994 u34 34) u40 40) u98 98),(R u110 Z2376 110),(R u110 Z2376 110)⟩,(R u110 Z3211 110)⟩,⟨⟨(R u86 Z293 86),(R (R Z4244 u20 20) u84 84),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1369,(R (R Z5301 u20 20) u84 84),Z1369,Z1369⟩,⟨(R u113 Z2568 113),(R (R (R Z7578 u34 34) u94 94) u98 98),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3359⟩,⟨⟨(R u79 Z543 79),Z4640,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5752,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R Z2779 u22 22),Z3602⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4927 u20 20) u84 84) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1973 u98 98),(R (R Z6564 u34 34) u98 98),(R Z1973 u98 98),(R Z1973 u98 98)⟩,(R (R Z2991 u26 26) u42 42),Z3832⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4146,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1148,(R (R Z5236 u20 20) u84 84),Z1148,Z1148⟩,⟨(R u110 Z2394 110),(R (R (R Z7097 u34 34) u74 74) u98 98),(R u110 Z2394 110),(R u110 Z2394 110)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z346 79),(R Z4378 u26 26),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1401,(R Z5469 u100 100),Z1401,Z1401⟩,⟨(R u113 Z2633 113),(R (R (R Z7646 u34 34) u98 98) u105 105),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3432⟩,⟨⟨(R Z590 u44 44),Z4722,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6004 u40 40),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u63 Z2815 63),Z3670⟩,⟨⟨(R u15 Z768 15),Z5006,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2058,(R Z6731 u74 74),Z2058,Z2058⟩,(R u127 Z3061 127),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3992,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z5091,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2189,(R (R (R Z6842 u34 34) u98 98) u105 105),Z2189,Z2189⟩,Z3115⟩,⟨⟨(R u65 Z232 65),(R (R Z4204 u20 20) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1259 u26 26),(R (R Z5259 u20 20) u84 84),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 Z2498 108),(R (R Z7255 u34 34) u98 98),(R u108 Z2498 108),(R u108 Z2498 108)⟩,(R u127 Z3291 127)⟩,⟨⟨Z406,Z4484,Z406,Z406⟩,⟨(R Z1445 u84 84),Z5602,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z7730 u94 94),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,Z3501⟩,⟨⟨(R u79 Z656 79),(R (R Z4776 u20 20) u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1873,(R Z6323 u40 40),Z1873,Z1873⟩,(R (R Z2884 u24 24) u40 40),Z3756⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4052,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z965 u84 84),Z5188,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u108 (R Z2293 u100 100) 108),(R Z6921 u94 94),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,(R u127 Z3163 127)⟩,⟨⟨(R Z271 u22 22),(R (R Z4224 u20 20) u84 84),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R Z5277 u20 20) u84 84),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u113 Z2534 113),(R (R (R Z7434 u34 34) u94 94) u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3323⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4572 u100 100),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1503,(R Z5709 u100 100),Z1503,Z1503⟩,⟨Z2753,(R (R (R Z7767 u34 34) u98 98) u122 122),Z2753,Z2753⟩,Z3561⟩,⟨⟨(R u15 Z731 15),(R Z4867 u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1923,(R (R Z6538 u34 34) u98 98),Z1923,Z1923⟩,(R u49 Z2926 49),Z3810⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4104,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R (R (R Z5223 u20 20) u26 26) u84 84),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R u110 (R u106 Z2381 106) 110),(R (R (R Z7000 u34 34) u98 98) u122 122),(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u15 Z305 15),(R (R Z4248 u20 20) u84 84),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1376,(R (R Z5307 u20 20) u84 84),Z1376,Z1376⟩,⟨Z2594,(R (R Z7594 u34 34) u98 98),Z2594,Z2594⟩,Z3378⟩,⟨⟨(R u79 Z555 79),Z4680,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1619,(R Z5764 u100 100),Z1619,Z1619⟩,(R u86 Z2789 86),Z3616⟩,⟨⟨(R u79 Z753 79),(R (R Z4933 u20 20) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2001 u40 40),(R (R Z6630 u40 40) u105 105),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u63 Z3024 63),Z3848⟩⟩,⟨⟨⟨Z178,Z4160,Z178,Z178⟩,⟨(R u88 Z1156 88),(R (R Z5241 u20 20) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z7129 u34 34) u74 74) u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3258 127)⟩,⟨⟨(R Z375 u40 40),Z4426,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R Z5522 u26 26) u100 100),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2645,Z7658,Z2645,Z2645⟩,Z3455⟩,⟨⟨(R u108 Z609 108),Z4732,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1770,(R Z6074 u40 40),Z1770,Z1770⟩,(R u63 Z2826 63),Z3682⟩,⟨⟨(R u79 Z789 79),Z5032,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2065,Z6761,Z2065,Z2065⟩,Z3071,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4012 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z5111 u26 26),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u108 Z2223 108),Z6860,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3124⟩,⟨⟨(R u65 Z239 65),(R (R Z4210 u20 20) u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1265,(R (R Z5264 u20 20) u84 84),Z1265,Z1265⟩,⟨(R u49 Z2515 49),(R (R Z7277 u40 40) u122 122),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u1 Z415 1),Z4502,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1455,Z5621,Z1455,Z1455⟩,⟨(R u49 Z2713 49),(R (R Z7739 u34 34) u98 98),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3519⟩,⟨⟨(R u79 Z660 79),(R (R Z4782 u20 20) u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1891,(R (R Z6456 u34 34) u98 98),Z1891,Z1891⟩,(R u88 Z2892 88),Z3761⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4056 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,(R (R Z5210 u20 20) u84 84),Z1023,Z1023⟩,⟨(R Z2318 u46 46),(R (R Z6961 u34 34) u98 98),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3175⟩,⟨⟨(R u86 Z281 86),(R (R Z4236 u20 20) u84 84),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R Z5283 u20 20) u84 84),(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R (R Z1340 u74 74) u94 94) u122 122)⟩,⟨(R u113 Z2540 113),(R (R Z7451 u34 34) u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3327⟩,⟨⟨(R u15 Z517 15),Z4592,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5716 u100 100),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2764,(R Z7800 u40 40),Z2764,Z2764⟩,Z3579⟩,⟨⟨(R u15 Z741 15),Z4910,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1948 u40 40) u46 46),(R (R (R Z6544 u34 34) u40 40) u98 98),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,(R u113 Z2956 113),Z3817⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4116,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1114 86) 88),(R (R (R Z5227 u20 20) u26 26) u84 84),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R u110 (R u106 Z2386 106) 110),(R Z7019 u40 40),(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,(R u63 Z3245 63)⟩,⟨⟨(R u15 Z318 15),(R Z4332 u100 100),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1383,(R (R Z5311 u20 20) u84 84),Z1383,Z1383⟩,⟨(R u49 Z2598 49),(R (R (R Z7633 u34 34) u94 94) u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3395⟩,⟨⟨Z565,Z4696,Z565,Z565⟩,⟨(R Z1630 u24 24),Z5792,(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u86 Z2795 86),Z3620⟩,⟨⟨(R u15 Z760 15),Z4955,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2007,(R Z6712 u122 122),Z2007,Z2007⟩,(R u63 Z3036 63),Z3860⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z4176,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1181,(R (R Z5245 u20 20) u84 84),Z1181,Z1181⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z7135 u34 34) u74 74) u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3263 127)⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4440,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1423,(R (R Z5532 u26 26) u100 100),Z1423,Z1423⟩,⟨Z2661,(R (R Z7672 u40 40) u122 122),Z2661,Z2661⟩,Z3462⟩,⟨⟨Z618,Z4747,Z618,Z618⟩,⟨Z1789,(R (R (R Z6131 u34 34) u74 74) u98 98),Z1789,Z1789⟩,(R u127 Z2841 127),Z3688⟩,⟨⟨(R u79 Z793 79),(R (R (R Z5059 u20 20) u26 26) u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2072,(R (R Z6783 u34 34) u98 98),Z2072,Z2072⟩,Z3084,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4028,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,(R Z5128 u100 100),Z917,Z917⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z6882 u122 122),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,(R u63 Z3128 63)⟩,⟨⟨Z251,(R (R (R Z4214 u20 20) u84 84) u100 100),Z251,Z251⟩,⟨Z1274,(R (R (R Z5268 u20 20) u84 84) u100 100),Z1274,Z1274⟩,⟨(R u113 Z2526 113),(R (R Z7354 u34 34) u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u65 Z446 65),Z4538,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1490,Z5657,Z1490,Z1490⟩,⟨(R u113 Z2731 113),(R (R Z7746 u34 34) u98 98),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3525⟩,⟨⟨(R Z693 u46 46),Z4837,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1901,(R (R (R Z6496 u34 34) u94 94) u98 98),Z1901,Z1901⟩,(R u88 Z2901 88),Z3765⟩⟩,⟨⟨⟨Z88,Z4078,Z88,Z88⟩,⟨(R Z1045 u22 22),(R (R Z5214 u20 20) u84 84),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u110 Z2331 110),(R (R Z6985 u40 40) u94 94),(R u110 Z2331 110),(R u110 Z2331 110)⟩,Z3195⟩,⟨⟨(R u86 Z287 86),(R (R Z4240 u20 20) u84 84),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1351,(R (R Z5290 u20 20) u84 84),Z1351,Z1351⟩,⟨(R u49 Z2545 49),(R (R Z7473 u40 40) u122 122),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3351⟩,⟨⟨(R u15 Z525 15),Z4616,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5742,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2775 u22 22),(R (R Z7821 u40 40) u105 105),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3585⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4923 u20 20) u26 26) u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u110 Z1959 110),(R (R Z6558 u34 34) u98 98),(R u110 Z1959 110),(R u110 Z1959 110)⟩,(R Z2987 u26 26),Z3828⟩⟩,⟨⟨⟨Z146,(R (R Z4124 u20 20) u84 84),Z146,Z146⟩,⟨(R (R u86 Z1127 86) u94 94),(R (R (R Z5232 u20 20) u26 26) u84 84),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R u110 Z2390 110),(R Z7035 u122 122),(R u110 Z2390 110),(R u110 Z2390 110)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z340 79),Z4356,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1392,Z5442,Z1392,Z1392⟩,⟨(R u113 Z2622 113),(R Z7641 u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3415⟩,⟨⟨Z579,Z4712,Z579,Z579⟩,⟨(R Z1655 u94 94),Z5872,(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z2800,Z3654⟩,⟨⟨(R u15 Z764 15),Z4980,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2025,(R (R Z6721 u34 34) u98 98),Z2025,Z2025⟩,(R u127 Z3050 127),Z3866⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4188,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1218 88),(R (R Z5249 u20 20) u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R Z7228 u34 34) u98 98),(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u88 Z391 88),Z4456,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1430,(R Z5539 u26 26),Z1430,Z1430⟩,⟨(R Z2671 u20 20),(R (R (R (R Z7690 u34 34) u40 40) u94 94) u98 98),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3488⟩,⟨⟨(R u15 Z630 15),Z4764,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1814 u100 100),(R (R Z6194 u34 34) u98 98),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u127 Z2850 127),Z3706⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5063 u20 20) u84 84) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2081 u100 100),(R (R Z6819 u34 34) u98 98),(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R Z3094 u44 44),Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3980,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5070 u20 20) u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2104 u42 42),(R (R Z6838 u94 94) u122 122),(R Z2104 u42 42),(R Z2104 u42 42)⟩,Z3106⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4199 u20 20) u26 26) u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5256 u20 20) u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u110 (R u108 Z2492 108) 110),(R (R Z7249 u34 34) u98 98),(R u110 (R u108 Z2492 108) 110),(R u110 (R u108 Z2492 108) 110)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u88 Z398 88),Z4470,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R Z1441 u84 84),(R Z5573 u26 26),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R (R Z2696 u84 84) u100 100),(R (R Z7715 u40 40) u94 94),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3496⟩,⟨⟨(R u79 Z646 79),(R (R Z4773 u20 20) u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R (R Z1840 u34 34) u40 40) u44 44),(R (R Z6256 u34 34) u98 98),(R (R (R Z1840 u34 34) u40 40) u44 44),(R (R (R Z1840 u34 34) u40 40) u44 44)⟩,(R Z2880 u40 40),Z3733⟩⟩,⟨⟨⟨Z35,Z4040,Z35,Z35⟩,⟨Z961,Z5144,Z961,Z961⟩,⟨(R u108 (R u106 Z2280 106) 108),(R (R (R Z6891 u34 34) u74 74) u98 98),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,(R u127 Z3153 127)⟩,⟨⟨(R Z268 u22 22),(R (R Z4219 u20 20) u84 84),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1287,(R (R (R Z5274 u20 20) u84 84) u100 100),Z1287,Z1287⟩,⟨(R u113 Z2531 113),(R Z7380 u40 40),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3319⟩,⟨⟨(R Z480 u26 26),Z4550,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1496 u94 94),Z5703,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2744 113),(R (R (R (R Z7753 u34 34) u40 40) u98 98) u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3557⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R Z4863 u100 100),(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨Z1919,(R (R Z6532 u94 94) u122 122),Z1919,Z1919⟩,(R u49 Z2914 49),Z3774⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4092,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1057 86),(R (R Z5220 u20 20) u84 84),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u110 Z2377 110),(R (R (R Z6995 u34 34) u98 98) u105 105),(R u110 Z2377 110),(R u110 Z2377 110)⟩,(R u110 Z3217 110)⟩,⟨⟨Z295,(R (R Z4245 u20 20) u84 84),Z295,Z295⟩,⟨Z1370,(R (R Z5303 u20 20) u84 84),Z1370,Z1370⟩,⟨(R u113 Z2571 113),(R (R Z7589 u34 34) u98 98),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3372⟩,⟨⟨(R u79 Z544 79),Z4644,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5753 u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z2781,Z3613⟩,⟨⟨(R u79 Z750 79),(R (R Z4928 u20 20) u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1977,(R (R (R Z6566 u34 34) u98 98) u122 122),Z1977,Z1977⟩,Z3018,Z3842⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4152 u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1150 u24 24),(R (R (R Z5237 u20 20) u84 84) u100 100),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u110 Z2398 110),(R (R (R Z7108 u34 34) u74 74) u98 98),(R u110 Z2398 110),(R u110 Z2398 110)⟩,(R u127 Z3255 127)⟩,⟨⟨Z349,(R Z4406 u26 26),Z349,Z349⟩,⟨Z1404,(R Z5471 u100 100),Z1404,Z1404⟩,⟨(R u113 Z2634 113),(R (R Z7649 u34 34) u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3434⟩,⟨⟨(R Z591 u44 44),Z4724,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6058 u94 94),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u63 Z2820 63),Z3672⟩,⟨⟨(R u79 Z785 79),Z5008,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2059,(R (R (R Z6738 u34 34) u74 74) u98 98),Z2059,Z2059⟩,(R u127 Z3062 127),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4000,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z5103 u26 26),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z2204,(R (R Z6845 u34 34) u98 98),Z2204,Z2204⟩,(R u108 Z3116 108)⟩,⟨⟨(R u65 Z233 65),(R (R Z4206 u20 20) u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1260 u26 26),(R (R Z5260 u20 20) u84 84),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u49 Z2510 49),(R (R (R Z7256 u34 34) u98 98) u122 122),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u1 Z408 1),Z4492,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1446 u84 84),Z5604,(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨Z2700,(R (R Z7733 u34 34) u98 98),Z2700,Z2700⟩,Z3505⟩,⟨⟨(R u79 Z657 79),(R (R Z4778 u20 20) u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1874,(R Z6348 u122 122),Z1874,Z1874⟩,(R (R Z2885 u24 24) u40 40),Z3758⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4053 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z966 u84 84),Z5189,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2312,(R (R Z6922 u34 34) u98 98),Z2312,Z2312⟩,(R u127 Z3164 127)⟩,⟨⟨(R Z272 u22 22),(R (R Z4230 u20 20) u84 84),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R Z5279 u20 20) u84 84),(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R (R Z1337 u74 74) u94 94) u122 122)⟩,⟨(R u113 Z2535 113),(R (R Z7444 u34 34) u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3324⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z4576 u100 100),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1504,(R Z5713 u100 100),Z1504,Z1504⟩,⟨Z2755,(R (R (R Z7768 u34 34) u98 98) u122 122),Z2755,Z2755⟩,Z3572⟩,⟨⟨(R u15 Z732 15),Z4899,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1924,(R (R Z6540 u34 34) u98 98),Z1924,Z1924⟩,(R u49 Z2927 49),Z3813⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4108,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R (R Z5224 u20 20) u26 26) u84 84),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u110 Z2383 110),Z7007,(R u110 Z2383 110),(R u110 Z2383 110)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u15 Z308 15),(R (R Z4250 u20 20) u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1377,(R (R Z5308 u20 20) u84 84),Z1377,Z1377⟩,⟨(R u49 Z2595 49),(R (R Z7595 u34 34) u98 98),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3380⟩,⟨⟨(R u79 Z556 79),Z4684,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1627 u24 24),(R Z5784 u100 100),(R Z1627 u24 24),(R Z1627 u24 24)⟩,Z2790,Z3617⟩,⟨⟨(R u79 Z754 79),(R (R Z4934 u20 20) u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2002 u40 40),(R (R Z6631 u40 40) u105 105),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u63 Z3025 63),Z3849⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4168,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u88 Z1158 88),(R (R Z5242 u20 20) u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R (R Z7130 u34 34) u40 40) u74 74) u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3259 127)⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4428,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z5528 u26 26),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2647,Z7664,Z2647,Z2647⟩,Z3456⟩,⟨⟨(R u108 Z610 108),Z4733,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1773,(R Z6075 u40 40),Z1773,Z1773⟩,(R u127 Z2834 127),Z3683⟩,⟨⟨(R u79 Z790 79),Z5043,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2066,Z6762,Z2066,Z2066⟩,Z3073,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4016,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z907 86),(R Z5112 u26 26),(R u86 Z907 86),(R u86 Z907 86)⟩,⟨(R u108 Z2224 108),(R (R Z6863 u40 40) u105 105),(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u63 Z3125 63)⟩,⟨⟨Z244,(R (R Z4211 u20 20) u84 84),Z244,Z244⟩,⟨Z1267,(R (R Z5265 u20 20) u84 84),Z1267,Z1267⟩,⟨(R u49 Z2518 49),(R (R Z7333 u34 34) u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u1 Z421 1),Z4508,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1456,Z5639,Z1456,Z1456⟩,⟨(R u49 Z2718 49),(R (R (R Z7740 u34 34) u98 98) u122 122),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3521⟩,⟨⟨Z669,(R (R Z4783 u20 20) u84 84),Z669,Z669⟩,⟨Z1894,(R Z6466 u40 40),Z1894,Z1894⟩,(R u88 Z2895 88),Z3762⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4064,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1037,(R (R Z5211 u20 20) u84 84),Z1037,Z1037⟩,⟨(R Z2319 u46 46),(R (R Z6972 u34 34) u98 98),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3177⟩,⟨⟨(R u86 Z283 86),(R (R Z4237 u20 20) u84 84),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1341,(R (R Z5284 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2541,(R (R (R Z7452 u34 34) u98 98) u122 122),Z2541,Z2541⟩,Z3328⟩,⟨⟨(R u15 Z518 15),Z4604,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1553,Z5728,Z1553,Z1553⟩,⟨Z2767,(R (R Z7802 u40 40) u122 122),Z2767,Z2767⟩,Z3581⟩,⟨⟨(R u79 Z742 79),Z4917,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u110 Z1952 110),(R (R (R Z6546 u34 34) u98 98) u105 105),(R u110 Z1952 110),(R u110 Z1952 110)⟩,(R (R Z2961 u105 105) u122 122),Z3823⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4120,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u86 Z1115 86) 88),(R (R (R Z5229 u20 20) u26 26) u84 84),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨(R u110 (R u106 Z2387 106) 110),(R (R Z7021 u40 40) u122 122),(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u15 Z320 15),Z4336,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1388,(R (R Z5312 u20 20) u84 84),Z1388,Z1388⟩,⟨(R u49 Z2609 49),(R Z7635 u94 94),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3397⟩,⟨⟨Z567,Z4704,Z567,Z567⟩,⟨(R Z1631 u24 24),Z5803,(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u86 Z2797 86),Z3642⟩,⟨⟨(R u15 Z761 15),Z4962,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2009,(R Z6713 u74 74),Z2009,Z2009⟩,(R u63 Z3037 63),Z3861⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z4180,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5246 u20 20) u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R (R Z7136 u34 34) u74 74) u98 98) u122 122),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3264⟩,⟨⟨(R u88 Z382 88),Z4448,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1424,(R Z5533 u26 26),Z1424,Z1424⟩,⟨Z2664,Z7685,Z2664,Z2664⟩,Z3463⟩,⟨⟨(R u15 Z619 15),(R (R Z4751 u20 20) u84 84),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1808,(R (R (R Z6132 u34 34) u74 74) u98 98),Z1808,Z1808⟩,(R u127 Z2846 127),Z3697⟩,⟨⟨(R u79 Z794 79),(R (R Z5060 u20 20) u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2076,Z6790,Z2076,Z2076⟩,Z3086,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4032,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z940 u20 20),Z5134,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z6883 u122 122),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,(R u63 Z3137 63)⟩,⟨⟨Z256,(R (R (R Z4215 u20 20) u84 84) u100 100),Z256,Z256⟩,⟨Z1282,(R (R (R Z5269 u20 20) u84 84) u100 100),Z1282,Z1282⟩,⟨(R u113 Z2527 113),(R (R (R Z7355 u34 34) u40 40) u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u65 Z449 65),Z4540,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1491,Z5659,Z1491,Z1491⟩,⟨(R u113 Z2732 113),(R (R (R Z7747 u34 34) u98 98) u122 122),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3536⟩,⟨⟨(R Z694 u46 46),(R Z4849 u100 100),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1907,(R Z6498 u94 94),Z1907,Z1907⟩,(R u88 Z2903 88),Z3767⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4080,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1046 u22 22),(R (R Z5216 u20 20) u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2341,(R Z6990 u94 94),Z2341,Z2341⟩,(R Z3198 u46 46)⟩,⟨⟨(R u86 Z289 86),(R (R Z4241 u20 20) u84 84),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1356,(R (R Z5291 u20 20) u84 84),Z1356,Z1356⟩,⟨(R u49 Z2546 49),Z7486,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3352⟩,⟨⟨(R u15 Z530 15),Z4620,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5747,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2776 u22 22),(R Z7830 u40 40),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3589⟩,⟨⟨(R u79 Z746 79),(R (R Z4924 u20 20) u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u110 Z1964 110),(R (R Z6560 u34 34) u98 98),(R u110 Z1964 110),(R u110 Z1964 110)⟩,(R (R Z2988 u26 26) u42 42),Z3829⟩⟩,⟨⟨⟨Z150,Z4140,Z150,Z150⟩,⟨Z1129,(R (R (R Z5233 u20 20) u26 26) u84 84),Z1129,Z1129⟩,⟨(R u110 (R u106 Z2391 106) 110),(R Z7036 u122 122),(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z341 79),Z4360,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1393,Z5443,Z1393,Z1393⟩,⟨(R u113 Z2623 113),(R (R Z7643 u34 34) u98 98),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3417⟩,⟨⟨(R Z587 u44 44),Z4714,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1659,(R (R Z5915 u34 34) u98 98),Z1659,Z1659⟩,Z2806,Z3661⟩,⟨⟨(R u15 Z765 15),Z4987,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2027,Z6728,Z2027,Z2027⟩,(R u127 Z3051 127),Z3868⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4194 u20 20) u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z5250 u20 20) u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R (R Z2477 u44 44) u46 46),(R Z7231 u40 40),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,(R u63 Z3268 63)⟩,⟨⟨Z392,Z4458,Z392,Z392⟩,⟨Z1432,(R (R Z5542 u26 26) u100 100),Z1432,Z1432⟩,⟨Z2678,(R (R (R Z7694 u34 34) u94 94) u98 98),Z2678,Z2678⟩,Z3489⟩,⟨⟨(R u15 Z632 15),(R (R Z4769 u20 20) u84 84),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1815 u100 100),(R (R Z6196 u34 34) u98 98),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u127 Z2852 127),Z3716⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5064 u20 20) u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2082 u100 100),(R Z6822 u40 40),(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R Z3095 u44 44),Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3982 u20 20) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5071 u20 20) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2107 u42 42),(R (R Z6840 u34 34) u98 98),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u108 Z3107 108)⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4200 u20 20) u26 26) u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1235,(R (R Z5257 u20 20) u84 84),Z1235,Z1235⟩,⟨(R u110 (R u108 Z2493 108) 110),(R (R (R Z7250 u34 34) u40 40) u98 98),(R u110 (R u108 Z2493 108) 110),(R u110 (R u108 Z2493 108) 110)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u88 Z399 88),(R Z4476 u100 100),(R u88 Z399 88),(R u88 Z399 88)⟩,⟨(R Z1442 u84 84),(R Z5581 u26 26),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R (R Z2697 u84 84) u100 100),(R (R Z7716 u40 40) u94 94),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,Z3498⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4774 u20 20) u84 84) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R (R Z1844 u34 34) u40 40) u44 44),Z6285,(R (R (R Z1844 u34 34) u40 40) u44 44),(R (R (R Z1844 u34 34) u40 40) u44 44)⟩,(R (R Z2882 u24 24) u40 40),Z3735⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4044,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z962,(R Z5153 u100 100),Z962,Z962⟩,⟨(R u108 (R u106 Z2281 106) 108),(R (R Z6907 u34 34) u98 98),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,(R u127 Z3154 127)⟩,⟨⟨Z269,(R (R Z4220 u20 20) u84 84),Z269,Z269⟩,⟨Z1316,(R (R (R Z5275 u20 20) u84 84) u100 100),Z1316,Z1316⟩,⟨(R u113 Z2532 113),(R (R Z7424 u34 34) u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3320⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z4556 u100 100),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R Z1497 u94 94),Z5704,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2745 113),(R (R (R Z7756 u34 34) u98 98) u105 105),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3559⟩,⟨⟨(R u15 Z727 15),(R Z4864 u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1920,(R (R Z6534 u34 34) u98 98),Z1920,Z1920⟩,(R u49 Z2920 49),Z3793⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4098,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1058 86),(R (R Z5221 u20 20) u84 84),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u110 (R u106 Z2379 106) 110),(R (R Z6998 u34 34) u98 98),(R u110 (R u106 Z2379 106) 110),(R u110 (R u106 Z2379 106) 110)⟩,(R (R Z3225 u94 94) u122 122)⟩,⟨⟨Z300,(R (R Z4246 u20 20) u84 84),Z300,Z300⟩,⟨Z1371,(R (R Z5304 u20 20) u84 84),Z1371,Z1371⟩,⟨(R u113 Z2574 113),(R (R (R Z7590 u34 34) u40 40) u98 98),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3375⟩,⟨⟨(R u79 Z550 79),Z4648,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1606,(R Z5757 u100 100),Z1606,Z1606⟩,(R u86 Z2783 86),Z3614⟩,⟨⟨(R u79 Z751 79),(R (R Z4929 u20 20) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1990,(R (R (R Z6567 u34 34) u98 98) u122 122),Z1990,Z1990⟩,(R u63 Z3019 63),Z3845⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4156,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1153 u24 24),(R (R Z5238 u20 20) u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R (R Z7118 u34 34) u74 74) u94 94) u98 98),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3256 127)⟩,⟨⟨Z353,(R Z4410 u26 26),Z353,Z353⟩,⟨Z1413,Z5477,Z1413,Z1413⟩,⟨(R u113 Z2635 113),(R (R Z7650 u34 34) u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3437⟩,⟨⟨(R u108 Z600 108),Z4726,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6062 u34 34) u98 98),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u63 Z2821 63),Z3677⟩,⟨⟨(R u79 Z786 79),Z5009,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2060,(R (R Z6754 u34 34) u98 98),Z2060,Z2060⟩,(R u127 Z3063 127),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4002,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z5104 u26 26),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R Z2212 u44 44),(R (R Z6846 u34 34) u98 98),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u108 Z3117 108)⟩,⟨⟨(R u65 Z237 65),(R (R Z4208 u20 20) u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1262,(R (R Z5262 u20 20) u84 84),Z1262,Z1262⟩,⟨(R u49 Z2511 49),(R (R Z7272 u40 40) u105 105),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u1 Z411 1),Z4498,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1447,Z5607,Z1447,Z1447⟩,⟨(R u49 Z2706 49),(R (R (R Z7734 u34 34) u40 40) u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3506⟩,⟨⟨(R u79 Z658 79),(R (R Z4780 u20 20) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1879,(R (R Z6410 u34 34) u98 98),Z1879,Z1879⟩,Z2886,Z3759⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4054 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z967 u84 84),(R (R (R Z5208 u20 20) u26 26) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2315,(R (R Z6936 u34 34) u98 98),Z2315,Z2315⟩,(R u127 Z3165 127)⟩,⟨⟨(R Z273 u22 22),(R (R Z4232 u20 20) u84 84),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R (R Z1338 u74 74) u122 122),(R (R Z5281 u20 20) u84 84),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨(R u113 Z2536 113),(R (R (R Z7446 u34 34) u40 40) u98 98),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3325⟩,⟨⟨Z512,(R Z4580 u100 100),Z512,Z512⟩,⟨Z1510,(R Z5714 u100 100),Z1510,Z1510⟩,⟨Z2756,(R Z7769 u40 40),Z2756,Z2756⟩,Z3575⟩,⟨⟨(R u15 Z735 15),(R (R Z4904 u20 20) u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1934,(R (R (R Z6541 u34 34) u40 40) u98 98),Z1934,Z1934⟩,(R u49 Z2932 49),Z3814⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4110,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R (R (R Z5225 u20 20) u26 26) u84 84) u100 100),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u110 Z2384 110),(R Z7008 u122 122),(R u110 Z2384 110),(R u110 Z2384 110)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u15 Z309 15),(R (R Z4252 u20 20) u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1381,(R (R Z5309 u20 20) u84 84),Z1381,Z1381⟩,⟨(R u49 Z2596 49),(R (R (R Z7596 u34 34) u98 98) u122 122),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3392⟩,⟨⟨(R u79 Z557 79),Z4688,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1628 u24 24),(R Z5785 u100 100),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u86 Z2792 86),Z3618⟩,⟨⟨(R u79 Z757 79),(R (R Z4935 u20 20) u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2004,(R Z6646 u40 40),Z2004,Z2004⟩,(R u63 Z3031 63),Z3854⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4172,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u88 Z1161 88),(R (R Z5243 u20 20) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R (R Z7131 u34 34) u74 74) u98 98) u105 105),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3260 127)⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4432 u100 100),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z5529 u26 26),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2652,(R Z7670 u40 40),Z2652,Z2652⟩,Z3458⟩,⟨⟨(R u108 Z611 108),(R (R Z4734 u20 20) u84 84),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1785,(R Z6100 u122 122),Z1785,Z1785⟩,(R u127 Z2837 127),Z3684⟩,⟨⟨(R u79 Z791 79),Z5055,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2070,Z6776,Z2070,Z2070⟩,Z3075,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4018,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z908 86),(R Z5114 u26 26),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R Z2241 u105 105),(R Z6866 u40 40),(R Z2241 u105 105),(R Z2241 u105 105)⟩,(R u63 Z3126 63)⟩,⟨⟨Z247,(R (R Z4212 u20 20) u84 84),Z247,Z247⟩,⟨Z1268,(R (R Z5266 u20 20) u84 84),Z1268,Z1268⟩,⟨(R u49 Z2524 49),(R (R (R Z7343 u34 34) u94 94) u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u1 Z424 1),Z4510,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1470,Z5651,Z1470,Z1470⟩,⟨(R u49 Z2719 49),(R (R (R Z7741 u34 34) u40 40) u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3522⟩,⟨⟨Z671,(R Z4803 u100 100),Z671,Z671⟩,⟨Z1899,(R (R (R Z6494 u34 34) u94 94) u98 98),Z1899,Z1899⟩,(R u88 Z2898 88),Z3763⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4072,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1038,(R (R (R Z5212 u20 20) u84 84) u100 100),Z1038,Z1038⟩,⟨(R u110 Z2329 110),(R Z6975 u40 40),(R u110 Z2329 110),(R u110 Z2329 110)⟩,Z3184⟩,⟨⟨Z284,(R (R Z4238 u20 20) u84 84),Z284,Z284⟩,⟨Z1349,(R (R Z5288 u20 20) u84 84),Z1349,Z1349⟩,⟨(R u49 Z2542 49),Z7459,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3335⟩,⟨⟨(R u15 Z519 15),Z4606,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5731,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2770,(R Z7817 u122 122),Z2770,Z2770⟩,Z3582⟩,⟨⟨(R u79 Z743 79),Z4918,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1953,(R (R (R Z6547 u34 34) u98 98) u105 105),Z1953,Z1953⟩,Z2966,Z3826⟩⟩,⟨⟨⟨Z139,(R (R Z4122 u20 20) u84 84),Z139,Z139⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R (R Z5230 u20 20) u26 26) u84 84),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u110 Z2388 110),(R (R Z7026 u105 105) u122 122),(R u110 Z2388 110),(R u110 Z2388 110)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z331 79),Z4340,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1389,(R Z5420 u26 26),Z1389,Z1389⟩,⟨(R u49 Z2610 49),(R (R Z7636 u40 40) u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3399⟩,⟨⟨Z568,Z4708,Z568,Z568⟩,⟨(R u88 Z1649 88),Z5869,(R u88 Z1649 88),(R u88 Z1649 88)⟩,(R u86 Z2798 86),Z3649⟩,⟨⟨(R u15 Z762 15),(R Z4968 u26 26),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2010,Z6714,Z2010,Z2010⟩,(R u127 Z3045 127),Z3863⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),Z4184,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5247 u20 20) u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2454,(R (R Z7155 u40 40) u74 74),Z2454,Z2454⟩,(R u63 Z3265 63)⟩,⟨⟨(R u88 Z385 88),Z4452,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1426,(R Z5536 u26 26),Z1426,Z1426⟩,⟨(R Z2669 u20 20),(R (R (R Z7688 u34 34) u94 94) u98 98),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3465⟩,⟨⟨(R u15 Z621 15),Z4757,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1812 u100 100),(R (R Z6143 u40 40) u74 74),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u127 Z2847 127),Z3703⟩,⟨⟨Z810,(R (R Z5061 u20 20) u84 84),Z810,Z810⟩,⟨(R Z2077 u100 100),(R Z6792 u122 122),(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R Z3092 u44 44),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4034,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z941 u20 20),(R Z5138 u100 100),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u108 Z2274 108),(R Z6884 u74 74),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u63 Z3140 63)⟩,⟨⟨Z258,(R (R (R Z4216 u20 20) u84 84) u100 100),Z258,Z258⟩,⟨Z1283,(R (R (R Z5271 u20 20) u84 84) u100 100),Z1283,Z1283⟩,⟨(R u113 Z2528 113),(R (R Z7359 u34 34) u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3316⟩,⟨⟨(R (R Z455 u74 74) u105 105),Z4542,(R (R Z455 u74 74) u105 105),(R (R Z455 u74 74) u105 105)⟩,⟨Z1492,(R Z5668 u100 100),Z1492,Z1492⟩,⟨(R u113 Z2738 113),(R (R (R (R Z7748 u34 34) u40 40) u98 98) u105 105),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3542⟩,⟨⟨(R Z695 u46 46),Z4855,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1911,(R (R Z6506 u40 40) u94 94),Z1911,Z1911⟩,(R u88 Z2904 88),Z3769⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4084 u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1048 u22 22),(R (R Z5217 u20 20) u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2347 u105 105),(R (R Z6992 u34 34) u98 98),(R Z2347 u105 105),(R Z2347 u105 105)⟩,(R Z3200 u46 46)⟩,⟨⟨(R u86 Z290 86),(R (R Z4242 u20 20) u84 84),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1364,(R (R Z5299 u20 20) u84 84),Z1364,Z1364⟩,⟨(R u49 Z2548 49),(R Z7488 u122 122),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3353⟩,⟨⟨(R u15 Z531 15),Z4636,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5749,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2777 u22 22),(R (R Z7831 u40 40) u122 122),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3591⟩,⟨⟨(R u79 Z747 79),(R (R Z4925 u20 20) u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u110 Z1965 110),(R (R Z6562 u34 34) u98 98),(R u110 Z1965 110),(R u110 Z1965 110)⟩,(R (R Z2989 u26 26) u42 42),Z3830⟩⟩,⟨⟨⟨Z152,Z4142,Z152,Z152⟩,⟨Z1141,(R (R (R Z5234 u20 20) u26 26) u84 84),Z1141,Z1141⟩,⟨(R u110 (R u106 Z2392 106) 110),(R (R (R Z7043 u34 34) u74 74) u98 98),(R u110 (R u106 Z2392 106) 110),(R u110 (R u106 Z2392 106) 110)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z343 79),Z4364,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1394,Z5460,Z1394,Z1394⟩,⟨(R u113 Z2624 113),(R (R Z7644 u34 34) u98 98),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3418⟩,⟨⟨(R Z588 u44 44),Z4716,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5990 u34 34) u98 98),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u63 Z2808 63),Z3665⟩,⟨⟨(R u15 Z766 15),(R Z5002 u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2028,Z6729,Z2028,Z2028⟩,(R u127 Z3056 127),Z3874⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4196 u20 20) u84 84),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z5253 u20 20) u84 84),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R (R Z2478 u40 40) u46 46),(R (R (R Z7238 u34 34) u94 94) u98 98),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u88 Z393 88),Z4460,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1433,(R (R Z5547 u26 26) u100 100),Z1433,Z1433⟩,⟨Z2684,(R (R (R Z7695 u34 34) u94 94) u98 98),Z2684,Z2684⟩,Z3491⟩,⟨⟨(R u15 Z633 15),(R (R (R Z4770 u20 20) u26 26) u84 84),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1817,(R Z6206 u40 40),Z1817,Z1817⟩,Z2855,Z3719⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5065 u20 20) u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2095,(R (R (R Z6829 u34 34) u94 94) u98 98),Z2095,Z2095⟩,(R Z3096 u44 44),Z3966⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26694 ok26694)
