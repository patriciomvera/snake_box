import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s31228 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211601) (lf 57349) (lf 57349)) (node (lf 8191210140627507527822) (lf 7822347334334842257472) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8781650092566125297862) (lf 114358336749576) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1085498367919587536) (lf 9003074068540780544074) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 13624254603) (lf 3539325) (lf 13624254603) (lf 13624254603)) (node (lf 7315218469) (lf 9298167937122211463254) (lf 7315218469) (lf 7315218469)) (node (lf 134704470204565) (lf 9002947933666353479692) (lf 134704470204565) (lf 134704470204565)) (lf 13872528070710259515496)) (node (node (lf 12013723795) (lf 131951596797976) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 111057050353700) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827031) (lf 945859281344233508) (lf 1827031) (lf 1827031)) (lf 2105595)) (node (node (lf 101715631349897) (lf 8855446057362144362542) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564847) (lf 936856481008582724) (lf 1564847) (lf 1564847)) (node (lf 136905372803303) (lf 114362363281476) (lf 136905372803303) (lf 136905372803303)) (lf 3522845))) (node (node (node (lf 2483101701) (lf 3178845) (lf 2483101701) (lf 2483101701)) (node (lf 10805780625) (lf 117661569302606) (lf 10805780625) (lf 10805780625)) (node (lf 132506252353681) (lf 945830694713180168) (lf 132506252353681) (lf 132506252353681)) (lf 16846315731)) (node (node (lf 85771370446980) (lf 7084369458605781860368) (lf 85771370446980) (lf 85771370446980)) (node (lf 131403384971407) (lf 891787499385962504) (lf 131403384971407) (lf 131403384971407)) (node (lf 14430150809) (lf 81370034765844) (lf 14430150809) (lf 14430150809)) (lf 9445854497302812360888)) (node (node (lf 10537312403) (lf 8043600157037493141532) (lf 10537312403) (lf 10537312403)) (node (lf 2039993) (lf 12819185706) (lf 2039993) (lf 2039993)) (node (lf 942187) (lf 1062964968028782628) (lf 942187) (lf 942187)) (lf 8658067569)) (node (node (lf 12550627467) (lf 117659958689846) (lf 12550627467) (lf 12550627467)) (node (lf 1459221260487139332) (lf 945866978798223434) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 16040943819) (lf 115462680232016) (lf 16040943819) (lf 16040943819)) (lf 3506477))) (node (node (node (lf 2617319431) (lf 3260771) (lf 2617319431) (lf 2617319431)) (node (lf 12282290311) (lf 138553498501216) (lf 12282290311) (lf 12282290311)) (node (lf 118211795902611) (lf 909804095509135372) (lf 118211795902611) (lf 118211795902611)) (lf 16980549875)) (node (node (lf 7600842263877932630150) (lf 9150539902853831098384) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 133603213598867) (lf 909804096918732812) (lf 133603213598867) (lf 133603213598867)) (node (lf 138003407855819) (lf 828743701471100948) (lf 138003407855819) (lf 138003407855819)) (lf 9298289549712696230074)) (node (node (lf 3691192343) (lf 123155772080156) (lf 3691192343) (lf 3691192343)) (node (lf 9224227824150620029082) (lf 12617244732) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315693605) (lf 107763548586026) (lf 7315693605) (lf 7315693605)) (lf 17248952545)) (node (node (lf 103914386186381) (lf 119859250413626) (lf 103914386186381) (lf 103914386186381)) (node (lf 118211393151111) (lf 1062977068226936936) (lf 118211393151111) (lf 118211393151111)) (node (lf 138554573168868) (lf 7748569357542543196210) (lf 138554573168868) (lf 138554573168868)) (lf 3473723))) (node (node (node (lf 1188963496839159814) (lf 3539313) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 15570763912) (lf 131956428636256) (lf 15570763912) (lf 15570763912)) (node (lf 64327135158341) (lf 114358605185036) (lf 64327135158341) (lf 64327135158341)) (lf 7986667575)) (node (node (lf 720655664502898824) (lf 105563317338136) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 134153036562580) (lf 891794096455729172) (lf 134153036562580) (lf 134153036562580)) (node (lf 53332555767837) (lf 12348489764) (lf 53332555767837) (lf 53332555767837)) (lf 141304224719085)) (node (node (lf 10330320810210796666888) (lf 100067235512366) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12685107357) (lf 15838576735) (lf 12685107357) (lf 12685107357)) (node (lf 6912794663) (lf 107764488110136) (lf 6912794663) (lf 6912794663)) (lf 3293453)) (node (node (lf 221199) (lf 1572928) (lf 221199) (lf 221199)) (node (lf 119860593516682) (lf 9002677715489687502856) (lf 119860593516682) (lf 119860593516682)) (node (lf 1974385) (lf 909830484996472892) (lf 1974385) (lf 1974385)) (lf 3342661)))) (node (node (node (node (lf 155659) (lf 3162451) (lf 155659) (lf 155659)) (node (lf 4362346525) (lf 9298167925027583557696) (lf 4362346525) (lf 4362346525)) (node (lf 8781650092016033906830) (lf 9002812823478508863496) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 9002956978249003581520) (lf 1990771) (lf 1990771))) (node (node (lf 13624369291) (lf 3441023) (lf 13624369291) (lf 13624369291)) (node (lf 4093943821) (lf 9298276029010826690656) (lf 4093943821) (lf 4093943821)) (node (lf 12618104422856248672278) (lf 9002956940865608237068) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16712130805)) (node (node (lf 14161436819) (lf 8855392002071987912728) (lf 14161436819) (lf 14161436819)) (node (lf 66524279136281) (lf 6376095780) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332555735073) (lf 107758314094628) (lf 53332555735073) (lf 53332555735073)) (lf 2105535)) (node (node (lf 6789122479188201341064) (lf 9297996782744185028662) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11806492703664705601568) (lf 1044942872669577284) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16712016101) (lf 129755526299716) (lf 16712016101) (lf 16712016101)) (lf 3178789))) (node (node (node (lf 4630618117) (lf 3342685) (lf 4630618117) (lf 4630618117)) (node (lf 15100813457) (lf 123159530176596) (lf 15100813457) (lf 15100813457)) (node (lf 1080987069898670224) (lf 9003074032256896827400) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 2007157)) (node (node (lf 5301739535) (lf 105562780467216) (lf 5301739535) (lf 5301739535)) (node (lf 1071961176664227982) (lf 74773166784520) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16711950549) (lf 101165002326036) (lf 16711950549) (lf 16711950549)) (lf 8389615707)) (node (node (lf 10537345173) (lf 102265050841116) (lf 10537345173) (lf 10537345173)) (node (lf 1531963) (lf 891817740988891178) (lf 1531963) (lf 1531963)) (node (lf 1990885) (lf 134148203970596) (lf 1990885) (lf 1990885)) (lf 8658034785)) (node (node (lf 1286173) (lf 138550679928886) (lf 1286173) (lf 1286173)) (node (lf 15302434948) (lf 1062960569982378058) (lf 15302434948) (lf 15302434948)) (node (lf 15772246187) (lf 134154378182736) (lf 15772246187) (lf 15772246187)) (lf 3506479))) (node (node (node (lf 10134560903) (lf 3211625) (lf 10134560903) (lf 10134560903)) (node (lf 127005875364007) (lf 119860592590926) (lf 127005875364007) (lf 127005875364007)) (node (lf 133605361377491) (lf 1044912086343516172) (lf 133605361377491) (lf 133605361377491)) (lf 16980582645)) (node (node (lf 10035172900632860393480) (lf 85772107743256) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16443187379) (lf 76972190040076) (lf 16443187379) (lf 16443187379)) (node (lf 1126021967331868874) (lf 936830092528189460) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 70926889558125)) (node (node (lf 10268893319) (lf 116558702215196) (lf 10268893319) (lf 10268893319)) (node (lf 4362575931) (lf 13556768842) (lf 4362575931) (lf 4362575931)) (node (lf 15906709733) (lf 115460130095146) (lf 15906709733) (lf 15906709733)) (lf 3162371)) (node (node (lf 103914386137229) (lf 138550948364346) (lf 103914386137229) (lf 103914386137229)) (node (lf 117661570228358) (lf 630578717038575624) (lf 117661570228358) (lf 117661570228358)) (node (lf 7449960527) (lf 7453331383668640809016) (lf 7449960527) (lf 7449960527)) (lf 3375425))) (node (node (node (lf 9731907717) (lf 3342709) (lf 9731907717) (lf 9731907717)) (node (lf 7181033515) (lf 138554572243056) (lf 7181033515) (lf 7181033515)) (node (lf 51132995510293) (lf 129751768203276) (lf 51132995510293) (lf 51132995510293)) (lf 16712130743)) (node (node (lf 936836693155233928) (lf 1245208) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 93696104730989123407757334) (lf 81370236551188) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12839366271999406669852) (lf 13556596772) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 1153060609606975724)) (node (node (lf 10330428900450345582600) (lf 7822284274044454305838) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 16980123837) (lf 936846585403932722) (lf 16980123837) (lf 16980123837)) (node (lf 15638257831) (lf 129754720993336) (lf 15638257831) (lf 15638257831)) (lf 3490065)) (node (node (lf 1319067) (lf 119859653066816) (lf 1319067) (lf 1319067)) (node (lf 1695823) (lf 936823494652755976) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323242088) (lf 8707809062073997606972) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3260743)))) (node (node (node (node (lf 1204357) (lf 3293523) (lf 1204357) (lf 1204357)) (node (lf 6509830169) (lf 1736788) (lf 6509830169) (lf 6509830169)) (node (lf 62127843434513) (lf 7453376393276635529224) (lf 62127843434513) (lf 62127843434513)) (node (lf 7852679219) (lf 9003074071839315427408) (lf 7852679219) (lf 7852679219))) (node (node (lf 1946296333) (lf 6715299469142098378768) (lf 1946296333) (lf 1946296333)) (node (lf 1351139265865924620) (lf 666607518017028104) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 14430134423) (lf 8707908114877520871436) (lf 14430134423) (lf 14430134423)) (lf 141303956283625)) (node (node (lf 10182728842672787832836) (lf 9298167903037351002136) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16711622839) (lf 129749620613156) (lf 16711622839) (lf 16711622839)) (node (lf 12987084341976450596896) (lf 945866977925742628) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 2056383)) (node (node (lf 6107127819) (lf 1490998) (lf 6107127819) (lf 6107127819)) (node (lf 1153027620231151800) (lf 909835982755938374) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315742795) (lf 13288308806) (lf 7315742795) (lf 7315742795)) (lf 3309861))) (node (node (node (lf 9463472261) (lf 3440993) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 119861129461846) (lf 1368103) (lf 1368103)) (node (lf 50033618231379) (lf 7453151215494289850380) (lf 50033618231379) (lf 50033618231379)) (lf 13724936103172250681428)) (node (node (lf 9731956871) (lf 9150449830861283524624) (lf 9731956871) (lf 9731956871)) (node (lf 1378164162030886930) (lf 666609717040283660) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 136354475983060) (lf 111060607123476) (lf 136354475983060) (lf 136354475983060)) (lf 16980599019)) (node (node (lf 14295441557) (lf 105563585773596) (lf 14295441557) (lf 14295441557)) (node (lf 103916399583387) (lf 1044940128319766570) (lf 103916399583387) (lf 103916399583387)) (node (lf 133056612319460) (lf 103365233573926) (lf 133056612319460) (lf 133056612319460)) (lf 8657838145)) (node (node (lf 51131384569869) (lf 8855446061760190873654) (lf 51131384569869) (lf 51131384569869)) (node (lf 56630687948871) (lf 1062963868517261392) (lf 56630687948871) (lf 56630687948871)) (node (lf 13429788193594314408036) (lf 134154512400466) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3309875))) (node (node (node (lf 13355835527) (lf 3195245) (lf 13355835527) (lf 13355835527)) (node (lf 15637880999) (lf 123159530176596) (lf 15637880999) (lf 15637880999)) (node (lf 981902380739747986) (lf 6936723446222775697420) (lf 981902380739747986) (lf 981902380739747986)) (lf 139104664461525)) (node (node (lf 10035389081661512712200) (lf 9297861658262689251352) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 12685090965) (lf 81370236092436) (lf 12685090965) (lf 12685090965)) (node (lf 9224371956382669815962) (lf 9003074038853966594068) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 68726792364093)) (node (node (lf 14429642899) (lf 136349911810076) (lf 14429642899) (lf 14429642899)) (node (lf 8389107771) (lf 14094426194) (lf 8389107771) (lf 8389107771)) (node (lf 15906676933) (lf 134151828045866) (lf 15906676933) (lf 15906676933)) (lf 3260675)) (node (node (lf 846764701413228684) (lf 138550948364346) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1486237360290619402) (lf 630578720796672008) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16175194319) (lf 882806688208945208) (lf 16175194319) (lf 16175194319)) (lf 3506497))) (node (node (node (lf 1138699) (lf 3449251) (lf 1138699) (lf 1138699)) (node (lf 129204361715851) (lf 9150539936938691559502) (lf 129204361715851) (lf 129204361715851)) (node (lf 14295916741) (lf 7748461250260765179916) (lf 14295916741) (lf 14295916741)) (lf 16577781943)) (node (node (lf 3422724115) (lf 123155503644696) (lf 3422724115) (lf 3422724115)) (node (lf 135802102669479) (lf 105014769303588) (lf 135802102669479) (lf 135802102669479)) (node (lf 12839492374438441811996) (lf 15570108452) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 1139548161054703804)) (node (node (lf 101715094462601) (lf 113261375242286) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564735) (lf 882806688410271800) (lf 1564735) (lf 1564735)) (node (lf 16577781927) (lf 111063291478076) (lf 16577781927) (lf 16577781927)) (lf 3293461)) (node (node (lf 1826977) (lf 138551351017536) (lf 1826977) (lf 1826977)) (node (lf 114912858300615) (lf 1098953083654012936) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507192107217) (lf 9003056046445689634876) (lf 132507192107217) (lf 132507192107217)) (lf 3195211)))) (node (node (node (node (lf 80273610948740) (lf 3408215) (lf 80273610948740) (lf 80273610948740)) (node (lf 10805813401) (lf 1966192) (lf 10805813401) (lf 10805813401)) (node (lf 1513271052884099088) (lf 9002920909869565952008) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16443662547) (lf 1062977062656868444) (lf 16443662547) (lf 16443662547))) (node (node (lf 702640716170477700) (lf 7822104113566684741648) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11142328850567594852366) (lf 12818907144) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 118211661586583) (lf 846758097832935444) (lf 118211661586583) (lf 118211661586583)) (lf 17249018089)) (node (node (lf 10182981046451145187332) (lf 95667980976156) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1581241) (lf 936839988334166054) (lf 1581241) (lf 1581241)) (node (lf 843877) (lf 114355383959588) (lf 843877) (lf 843877)) (lf 1958079)) (node (node (lf 12550643867) (lf 131953610063926) (lf 12550643867) (lf 12550643867)) (node (lf 178127595274309) (lf 1044943972181205062) (lf 178127595274309) (lf 178127595274309)) (node (lf 16040960235) (lf 13556744266) (lf 16040960235) (lf 16040960235)) (lf 3309863))) (node (node (node (lf 13221601413) (lf 3539297) (lf 13221601413) (lf 13221601413)) (node (lf 1324114369164140550) (lf 131956025983066) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 12470512453668838203410) (lf 8707529812508821061644) (lf 12470512453668838203410) (lf 12470512453668838203410)) (lf 139104933028083)) (node (node (lf 13892706443) (lf 131951059927056) (lf 13892706443) (lf 13892706443)) (node (lf 12550824083) (lf 9396019212) (lf 12550824083) (lf 12550824083)) (node (lf 136354475983000) (lf 127553281785876) (lf 136354475983000) (lf 136354475983000)) (lf 16846315707)) (node (node (lf 14295408773) (lf 9150449837458353291292) (lf 14295408773) (lf 14295408773)) (node (lf 138001260109979) (lf 12819251250) (lf 138001260109979) (lf 138001260109979)) (node (lf 7047258181) (lf 127554489745446) (lf 7047258181) (lf 7047258181)) (lf 17249050817)) (node (node (lf 85837127663780156267462668) (lf 105565599039546) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1468229558850871302) (lf 1062964968028889170) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 1135039063399416036) (lf 129757942218856) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3506487))) (node (node (node (lf 7305658333200028598407) (lf 3375473) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15570763942) (lf 123159664394326) (lf 15570763942) (lf 15570763942)) (node (lf 1744981) (lf 103363488743436) (lf 1744981) (lf 1744981)) (lf 9298276040563618513108)) (node (node (lf 88520417976457) (lf 102264782405656) (lf 88520417976457) (lf 88520417976457)) (node (lf 103366442500244) (lf 12819005460) (lf 103366442500244) (lf 103366442500244)) (node (lf 68725718605909) (lf 11408850980) (lf 68725718605909) (lf 68725718605909)) (lf 114852675792886373586534460)) (node (node (lf 7896026202252887867526) (lf 9150593952646429409308) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 68723839311901) (lf 1826908) (lf 68723839311901) (lf 68723839311901)) (node (lf 7449944167) (lf 11946131506) (lf 7449944167) (lf 7449944167)) (lf 3178761)) (node (node (lf 270359) (lf 8855446063959214129210) (lf 270359) (lf 270359)) (node (lf 129207314800843) (lf 6936642379230459625480) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911055) (lf 945857082992246840) (lf 16040911055) (lf 16040911055)) (lf 3195205))) (node (node (node (lf 5033517067) (lf 3219847) (lf 5033517067) (lf 5033517067)) (node (lf 128655344099466) (lf 8265123246295321624660) (lf 128655344099466) (lf 128655344099466)) (node (lf 134704470319253) (lf 8560136003903971360780) (lf 134704470319253) (lf 134704470319253)) (lf 66528440393833)) (node (node (lf 10134659219) (lf 113259898847256) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 107764957872164) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778327) (lf 101161244229668) (lf 778327) (lf 778327)) (lf 1007735)) (node (node (lf 10805780629) (lf 136351119769646) (lf 10805780629) (lf 10805780629)) (node (lf 516143) (lf 882808887433527356) (lf 516143) (lf 516143)) (node (lf 66528037642343) (lf 127555966140476) (lf 66528037642343) (lf 66528037642343)) (lf 3490073)) (node (node (lf 1826971) (lf 123158187999296) (lf 1826971) (lf 1826971)) (node (lf 114912858267791) (lf 8707628889501600137224) (lf 114912858267791) (lf 114912858267791)) (node (lf 141303419347153) (lf 8707809067571555745862) (lf 141303419347153) (lf 141303419347153)) (lf 3342667))))) (node (node (node (node (node (lf 90117) (lf 3260753) (lf 90117) (lf 90117)) (node (lf 1318945) (lf 8855392024062220468288) (lf 1318945) (lf 1318945)) (node (lf 8191291231262545068174) (lf 115457848393736) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1153054011731837136) (lf 945870277131780176) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 11476787339) (lf 3359103) (lf 11476787339) (lf 11476787339)) (node (lf 4093992973) (lf 9150666042126304673878) (lf 4093992973) (lf 4093992973)) (node (lf 1098995421161226388) (lf 945832893736435724) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 13872528070710259515448)) (node (node (lf 14161207443) (lf 136349643374616) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 114355585286180) (lf 1515577) (lf 1515577)) (node (lf 1827023) (lf 103360267517988) (lf 1827023) (lf 1827023)) (lf 2105591)) (node (node (lf 10805780617) (lf 102266795671606) (lf 10805780617) (lf 10805780617)) (node (lf 1581121) (lf 945863680263340100) (lf 1581121) (lf 1581121)) (node (lf 16175145191) (lf 115461874925636) (lf 16175145191) (lf 16175145191)) (lf 3359007))) (node (node (node (lf 4630585349) (lf 3244381) (lf 4630585349) (lf 4630585349)) (node (lf 12953329817) (lf 123159127523406) (lf 12953329817) (lf 12953329817)) (node (lf 131956429430990) (lf 8707809033486695284744) (lf 131956429430990) (lf 131956429430990)) (lf 16846315699)) (node (node (lf 85771571798148) (lf 100065222246416) (lf 85771571798148) (lf 85771571798148)) (node (lf 855780147877691534) (lf 909801897895477256) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16711950551) (lf 1062930883167944724) (lf 16711950551) (lf 16711950551)) (lf 2056315)) (node (node (lf 117108525670547) (lf 8855256896282189807644) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711622809) (lf 11409285162) (lf 16711622809) (lf 16711622809)) (node (lf 1594336947366314084) (lf 1098993765584617508) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 8658067553)) (node (node (lf 14698111115) (lf 123157516910646) (lf 14698111115) (lf 14698111115)) (node (lf 125908377182341) (lf 111057050501194) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040943787) (lf 13959397456) (lf 16040943787) (lf 16040943787)) (lf 3359023))) (node (node (node (lf 4764803079) (lf 3309923) (lf 4764803079) (lf 4764803079)) (node (lf 15503646887) (lf 136355548954736) (lf 15503646887) (lf 15503646887)) (node (lf 133605361361107) (lf 936825693676011532) (lf 133605361361107) (lf 133605361361107)) (lf 16443662549)) (node (node (lf 1187857) (lf 6715317487938654404632) (lf 1187857) (lf 1187857)) (node (lf 1089973376620322962) (lf 936825694683004940) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 120410684874907) (lf 7674692292762348781588) (lf 120410684874907) (lf 120410684874907)) (lf 2072701)) (node (node (lf 5838675991) (lf 131951865233436) (lf 5838675991) (lf 5838675991)) (node (lf 9224227824150619963546) (lf 13154902084) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852564549) (lf 108863060230186) (lf 7852564549) (lf 7852564549)) (lf 17248952513)) (node (node (lf 88521223348365) (lf 123157785346106) (lf 88521223348365) (lf 88521223348365)) (node (lf 127007486173319) (lf 1062977062656868447) (lf 127007486173319) (lf 127007486173319)) (node (lf 1957999) (lf 9002947954557074407474) (lf 1957999) (lf 1957999)) (lf 3506491))) (node (node (node (lf 1188963496839159812) (lf 3178869) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 1400875) (lf 136354475212896) (lf 1400875) (lf 1400875)) (node (lf 46734814781461) (lf 115458116829196) (lf 46734814781461) (lf 46734814781461)) (lf 16712130803)) (node (node (lf 7674566190327676371080) (lf 105563317338136) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1499191) (lf 909808494965243924) (lf 1499191) (lf 1499191)) (node (lf 68725987057693) (lf 12616957988) (lf 68725987057693) (lf 68725987057693)) (lf 141304224719037)) (node (node (lf 10330428900450345598996) (lf 102266258800686) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16980091067) (lf 16376127604) (lf 16980091067) (lf 16980091067)) (node (lf 16040927463) (lf 108863999754296) (lf 16040927463) (lf 16040927463)) (lf 3326221)) (node (node (lf 188431) (lf 113262583201856) (lf 188431) (lf 188431)) (node (lf 128656686538890) (lf 765686706262540296) (lf 128656686538890) (lf 128656686538890)) (node (lf 70926084186217) (lf 7748569363040101335100) (lf 70926084186217) (lf 70926084186217)) (lf 3162439)))) (node (node (node (node (lf 1161938600137375748) (lf 3195219) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 6509830173) (lf 9298239982621621616704) (lf 6509830173) (lf 6509830173)) (node (lf 1712209) (lf 846751502910849032) (lf 1712209) (lf 1712209)) (node (lf 7986913395) (lf 1062963868517236816) (lf 7986913395) (lf 7986913395))) (node (node (lf 13624500363) (lf 3506559) (lf 13624500363) (lf 13624500363)) (node (lf 7315365925) (lf 9298276037806919712880) (lf 7315365925) (lf 7315365925)) (node (lf 12618104422856248573974) (lf 1044912086343974924) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16712130793)) (node (node (lf 7748434236364146507923) (lf 8265123213309972791320) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023577) (lf 127556167467044) (lf 66524816023577) (lf 66524816023577)) (node (lf 12986944728738600452128) (lf 1044942872669356068) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 2056439)) (node (node (lf 1269787) (lf 105565330604086) (lf 1269787) (lf 1269787)) (node (lf 11806492703664705568800) (lf 1062957277017636932) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16712081641) (lf 134153572876356) (lf 16712081641) (lf 16712081641)) (lf 3195173))) (node (node (node (lf 2483200005) (lf 3318163) (lf 2483200005) (lf 2483200005)) (node (lf 15101075617) (lf 131955623329876) (lf 15101075617) (lf 15101075617)) (node (lf 1080987069898670224) (lf 666609713080860684) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 68727597867123)) (node (node (lf 3154239499) (lf 105562780467216) (lf 3154239499) (lf 3154239499)) (node (lf 8781505959233624260750) (lf 1044909887320743944) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101239449) (lf 103364025614356) (lf 15101239449) (lf 15101239449)) (lf 8389615675)) (node (node (lf 117108525703317) (lf 8264979100320919928860) (lf 117108525703317) (lf 117108525703317)) (node (lf 94902964506261946789871642) (lf 936842187357421610) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1925351) (lf 1062977062656868388) (lf 1925351) (lf 1925351)) (lf 8658034753)) (node (node (lf 33537050976269) (lf 8855401025763917086774) (lf 33537050976269) (lf 33537050976269)) (node (lf 125358554259588) (lf 945870277333106768) (lf 125358554259588) (lf 125358554259588)) (node (lf 9224444023324234301610) (lf 14093615186) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3522863))) (node (node (node (lf 11208302727) (lf 3309929) (lf 11208302727) (lf 11208302727)) (node (lf 127005338427527) (lf 131955220676686) (lf 127005338427527) (lf 127005338427527)) (node (lf 120410953375891) (lf 1062926485121433612) (lf 120410953375891) (lf 120410953375891)) (lf 136905641205973)) (node (node (lf 10035389073414974177288) (lf 8043483061248158040088) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12685041813) (lf 1044912086343999500) (lf 12685041813) (lf 12685041813)) (node (lf 999919527894007962) (lf 8707800032884510294036) (lf 999919527894007962) (lf 999919527894007962)) (lf 68727329366109)) (node (node (lf 12282175639) (lf 119857237147676) (lf 12282175639) (lf 12282175639)) (node (lf 35738222026781) (lf 13959299135) (lf 35738222026781) (lf 35738222026781)) (node (lf 16443580645) (lf 11409260586) (lf 16443580645) (lf 16443580645)) (lf 3187075)) (node (node (lf 6936696433977169445004) (lf 116560715481146) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 126457663250566) (lf 76974940848136) (lf 126457663250566) (lf 126457663250566)) (node (lf 7449731119) (lf 7748479288848530505784) (lf 7449731119) (lf 7449731119)) (lf 3408193))) (node (node (node (lf 10268778629) (lf 3252619) (lf 10268778629) (lf 10268778629)) (node (lf 58827831894059) (lf 138555109113976) (lf 58827831894059) (lf 58827831894059)) (node (lf 64327672045589) (lf 134149814779916) (lf 64327672045589) (lf 64327672045589)) (lf 16577880279)) (node (node (lf 936836693155217544) (lf 113259898847256) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 93696104730988573316399126) (lf 1044916484390510612) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 105181121531399715726983196) (lf 13959299108) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 9445872513900345131196)) (node (node (lf 84122774184073) (lf 9150449847353957941294) (lf 84122774184073) (lf 84122774184073)) (node (lf 139101174472861) (lf 945860937054306354) (lf 139101174472861) (lf 139101174472861)) (node (lf 16040911047) (lf 134152767569976) (lf 16040911047) (lf 16040911047)) (lf 3178773)) (node (node (lf 1319063) (lf 123158187999296) (lf 1319063) (lf 1319063)) (node (lf 44535523139655) (lf 945830694041714696) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577380161132323242064) (lf 1044938474623041596) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3293511)))) (node (node (node (node (lf 1138823) (lf 3342675) (lf 1138823) (lf 1138823)) (node (lf 4362346513) (lf 1753174) (lf 4362346513) (lf 4362346513)) (node (lf 62128917192721) (lf 891787499184635912) (lf 62128917192721) (lf 62128917192721)) (node (lf 7718199347) (lf 1062964968028864594) (lf 7718199347) (lf 7718199347))) (node (node (lf 9887580933094851559428) (lf 7084234350616960499728) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1433647) (lf 105012487553032) (lf 1433647) (lf 1433647)) (node (lf 16577650887) (lf 9003056020057410568204) (lf 16577650887) (lf 16577650887)) (lf 17249018101)) (node (node (lf 10182981046451145187346) (lf 9150666008041444212760) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 12953526455) (lf 134153237332004) (lf 12953526455) (lf 12953526455)) (node (lf 17248821457) (lf 111056849027108) (lf 17248821457) (lf 17248821457)) (lf 2023663)) (node (node (lf 6107389979) (lf 113261912113206) (lf 6107389979) (lf 6107389979)) (node (lf 9445602264933595545760) (lf 936857580520210502) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7315742763) (lf 127556637229126) (lf 7315742763) (lf 7315742763)) (lf 3326245))) (node (node (node (lf 10000343173) (lf 3473761) (lf 10000343173) (lf 10000343173)) (node (lf 30239724199943) (lf 123159664394326) (lf 30239724199943) (lf 30239724199943)) (node (lf 12470512453668972429395) (lf 7674512144379207122956) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 13724918087124272316500)) (node (node (lf 11745239183) (lf 1179664) (lf 11745239183) (lf 11745239183)) (node (lf 12550856883) (lf 76972189581324) (lf 12550856883) (lf 12550856883)) (node (lf 123159665344664) (lf 114359142055956) (lf 123159665344664) (lf 123159665344664)) (lf 16980599003)) (node (node (lf 10537312389) (lf 105563585773596) (lf 10537312389) (lf 10537312389)) (node (lf 138001394393259) (lf 1044928579018416170) (lf 138001394393259) (lf 138001394393259)) (node (lf 1876069) (lf 107763280150566) (lf 1876069) (lf 1876069)) (lf 17249050873)) (node (node (lf 85835946946058649289785356) (lf 9150666024534118629430) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 56630687883271) (lf 115461539463250) (lf 56630687883271) (lf 56630687883271)) (node (lf 139104396091627) (lf 15570108508) (lf 139104396091627) (lf 139104396091627)) (lf 3326259))) (node (node (node (lf 11208417415) (lf 3244397) (lf 11208417415) (lf 11208417415)) (node (lf 15637733513) (lf 131955623329876) (lf 15637733513) (lf 15637733513)) (node (lf 1089988771796639890) (lf 93467883945996) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 16980549861)) (node (node (lf 79724190736521) (lf 95667712540696) (lf 79724190736521) (lf 79724190736521)) (node (lf 16443220153) (lf 747678908379611156) (lf 16443220153) (lf 16443220153)) (node (lf 53332555817045) (lf 11140382756) (lf 53332555817045) (lf 53332555817045)) (lf 114852675792889672658419772)) (node (node (lf 12282159239) (lf 138548935098396) (lf 12282159239) (lf 12282159239)) (node (lf 68723570860061) (lf 14093639762) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443547845) (lf 1062942977796309034) (lf 16443547845) (lf 16443547845)) (lf 3285391)) (node (node (lf 846763051944411276) (lf 8265105217603160948794) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1486246156383641610) (lf 666607514057605128) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 16175194287) (lf 9002893914660080746552) (lf 16175194287) (lf 16175194287)) (lf 3522881))) (node (node (node (lf 2885787659) (lf 3506553) (lf 2885787659) (lf 2885787659)) (node (lf 102266259726474) (lf 8043744299713359953998) (lf 102266259726474) (lf 102266259726474)) (node (lf 16443416787) (lf 828739303424589836) (lf 16443416787) (lf 16443416787)) (lf 16577650871)) (node (node (lf 5570207763) (lf 131951596797976) (lf 5570207763) (lf 5570207763)) (node (lf 100617327796375) (lf 93464864047140) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826911) (lf 15838576676) (lf 1826911) (lf 1826911)) (lf 1153060609204256956)) (node (node (lf 10268893321) (lf 116559910174766) (lf 10268893321) (lf 10268893321)) (node (lf 532543) (lf 936849883938816056) (lf 532543) (lf 532543)) (node (lf 15503777959) (lf 114361826410556) (lf 15503777959) (lf 15503777959)) (lf 3326229)) (node (node (lf 1269911) (lf 113262583201856) (lf 1269911) (lf 1269911)) (node (lf 131405666967755) (lf 93467615510536) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192074449) (lf 9003074060844199149628) (lf 132507192074449) (lf 132507192074449)) (lf 3244363)))) (node (node (node (node (lf 1089541) (lf 3424599) (lf 1089541) (lf 1089541)) (node (lf 10805813393) (lf 2031736) (lf 10805813393) (lf 10805813393)) (node (lf 132506252353743) (lf 7748569334452799012872) (lf 132506252353743) (lf 132506252353743)) (node (lf 16443662515) (lf 1099008059235991644) (lf 16443662515) (lf 16443662515))) (node (node (lf 702640716170477700) (lf 9150269686876188377104) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11142328850567594819598) (lf 9127583752) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9076798001593970114710) (lf 909808493555646484) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141303956185273)) (node (node (lf 86321931657363) (lf 9297942725255005323292) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953526425) (lf 945847187588923430) (lf 12953526425) (lf 12953526425)) (node (lf 942181) (lf 1062963868517138468) (lf 942181) (lf 942181)) (lf 9445859000902036996286)) (node (node (lf 14698127515) (lf 136351656640566) (lf 14698127515) (lf 14698127515)) (node (lf 178126521409540) (lf 1062958376529264710) (lf 178126521409540) (lf 178126521409540)) (node (lf 16846266603) (lf 127556905664586) (lf 16846266603) (lf 16846266603)) (lf 3375405))) (node (node (node (lf 13221666949) (lf 3162467) (lf 13221666949) (lf 13221666949)) (node (lf 12282355879) (lf 138553095848026) (lf 12282355879) (lf 12282355879)) (node (lf 12470512453668972421138) (lf 9395535884) (lf 12470512453668972421138) (lf 12470512453668972421138)) (lf 136905641320661)) (node (node (lf 11745222791) (lf 136349106503696) (lf 11745222791) (lf 11745222791)) (node (lf 16308986035) (lf 882810539720867852) (lf 16308986035) (lf 16308986035)) (node (lf 136354475966616) (lf 129752305074196) (lf 136354475966616) (lf 136354475966616)) (lf 16846250203)) (node (node (lf 7822122132367603810436) (lf 1277980) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 138001260044443) (lf 12819300408) (lf 138001260044443) (lf 138001260044443)) (node (lf 7047258149) (lf 1062940778773053478) (lf 7047258149) (lf 7047258149)) (lf 17249018097)) (node (node (lf 85837127663781805736230924) (lf 8265006138411358617658) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1468229559387742214) (lf 127550328922204) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 131957302051044) (lf 134155988795496) (lf 131957302051044) (lf 131957302051044)) (lf 3359035))) (node (node (node (lf 1122313) (lf 3457393) (lf 1122313) (lf 1122313)) (node (lf 15570616456) (lf 138552827412566) (lf 15570616456) (lf 15570616456)) (node (lf 51132995625029) (lf 107761535320076) (lf 51132995625029) (lf 51132995625029)) (lf 2023543)) (node (node (lf 114908697043081) (lf 8043618169236979400728) (lf 114908697043081) (lf 114908697043081)) (node (lf 134153036562610) (lf 9932890132) (lf 134153036562610) (lf 134153036562610)) (node (lf 51133398294557) (lf 882798990016725028) (lf 51133398294557) (lf 51133398294557)) (lf 139105067245805)) (node (node (lf 1253401) (lf 9150666010240467468316) (lf 1253401) (lf 1253401)) (node (lf 8389107741) (lf 15570821224) (lf 8389107741) (lf 8389107741)) (node (lf 7986815079) (lf 127555295051826) (lf 7986815079) (lf 7986815079)) (lf 3211529)) (node (node (lf 270351) (lf 9150593969139103825978) (lf 270351) (lf 270351)) (node (lf 120410416439435) (lf 7674512142180183867400) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911023) (lf 8707809059874974351416) (lf 16040911023) (lf 16040911023)) (lf 3227973))) (node (node (node (lf 9597722763) (lf 3375485) (lf 9597722763) (lf 9597722763)) (node (lf 1053944579064422538) (lf 9150666041026793046100) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 16443416773) (lf 9002857861673805905932) (lf 16443416773) (lf 16443416773)) (lf 66528440295481)) (node (node (lf 10403094675) (lf 116558433779736) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 107758515421220) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778319) (lf 1062950674377408548) (lf 778319) (lf 778319)) (lf 1007727)) (node (node (lf 101715094446217) (lf 123156980039726) (lf 101715094446217) (lf 101715094446217)) (node (lf 1581247) (lf 103360267542588) (lf 1581247) (lf 1581247)) (node (lf 66528037642341) (lf 129754989428796) (lf 66528037642341) (lf 66528037642341)) (lf 3391773)) (node (node (lf 1237135) (lf 131954281152576) (lf 1237135) (lf 1237135)) (node (lf 131405666967695) (lf 9002776794681489833992) (lf 131405666967695) (lf 131405666967695)) (node (lf 141303419314385) (lf 1062958370959097926) (lf 141303419314385) (lf 141303419314385)) (lf 3457359))))) (node (node (node (node (node (lf 155653) (lf 3293521) (lf 155653) (lf 155653)) (node (lf 2214830105) (lf 9298113881832055013440) (lf 2214830105) (lf 2214830105)) (node (lf 8781650092566125297806) (lf 129751499767816) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1153054011731804368) (lf 8560235120479169036368) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 13624270987) (lf 3383707) (lf 13624270987) (lf 13624270987)) (node (lf 7315365931) (lf 9298276025712291807322) (lf 7315365931) (lf 7315365931)) (node (lf 1761367) (lf 8560235083095773691916) (lf 1761367) (lf 1761367)) (lf 13872528070710259417144)) (node (node (lf 12013756563) (lf 138548666662936) (lf 12013756563) (lf 12013756563)) (node (lf 35737953558553) (lf 115455096930340) (lf 35737953558553) (lf 35737953558553)) (node (lf 1843297) (lf 1062952873400696868) (lf 1843297) (lf 1843297)) (lf 2105583)) (node (node (lf 12416458905) (lf 8043618185729653817398) (lf 12416458905) (lf 12416458905)) (node (lf 11806208975238779568160) (lf 107758515617860) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16712016103) (lf 13154091076) (lf 16712016103) (lf 16712016103)) (lf 3490079))) (node (node (node (lf 1409392645) (lf 3277149) (lf 1409392645) (lf 1409392645)) (node (lf 15100813465) (lf 117661971955796) (lf 15100813465) (lf 15100813465)) (node (lf 123159329751184) (lf 1062924286098636808) (lf 123159329751184) (lf 123159329751184)) (lf 16309182643)) (node (node (lf 1171471) (lf 9150404794865009737744) (lf 1171471) (lf 1171471)) (node (lf 1071961176664260774) (lf 936823495659749384) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15101255833) (lf 1098959680723779604) (lf 15101255833) (lf 15101255833)) (lf 8389615731)) (node (node (lf 14295408787) (lf 9150404801462079504412) (lf 14295408787) (lf 14295408787)) (node (lf 12953526425) (lf 882810541734133802) (lf 12953526425) (lf 12953526425)) (node (lf 1892581) (lf 127550328897572) (lf 1892581) (lf 1892581)) (lf 8658067521)) (node (node (lf 14698373275) (lf 131953610063926) (lf 14698373275) (lf 14698373275)) (node (lf 15302557893) (lf 1044946171204460618) (lf 15302557893) (lf 15302557893)) (node (lf 16846250187) (lf 127557308317776) (lf 16846250187) (lf 16846250187)) (lf 3408175))) (node (node (node (lf 4765048839) (lf 3342691) (lf 4765048839) (lf 4765048839)) (node (lf 15503515783) (lf 138554572243056) (lf 15503515783) (lf 15503515783)) (node (lf 120410819158163) (lf 945832893064970252) (lf 120410819158163) (lf 120410819158163)) (lf 139104933028069)) (node (node (lf 44531361898509) (lf 7084252369413516525592) (lf 44531361898509) (lf 44531361898509)) (node (lf 12685090995) (lf 945832893937762316) (lf 12685090995) (lf 12685090995)) (node (lf 138003407855771) (lf 8707773011286746021908) (lf 138003407855771) (lf 138003407855771)) (lf 68727732084845)) (node (node (lf 5838921751) (lf 136349911810076) (lf 5838921751) (lf 5838921751)) (node (lf 9224227823600260169882) (lf 13154115652) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852564517) (lf 111062083518506) (lf 7852564517) (lf 7852564517)) (lf 17248821441)) (node (node (lf 103914654638229) (lf 131953878499386) (lf 103914654638229) (lf 103914654638229)) (node (lf 127008023044231) (lf 1099008064269221996) (lf 127008023044231) (lf 127008023044231)) (node (lf 7584211023) (lf 8707809056576439468082) (lf 7584211023) (lf 7584211023)) (lf 3522875))) (node (node (node (lf 9731907719) (lf 3277173) (lf 9731907719) (lf 9731907719)) (node (lf 3959808043) (lf 138553498501216) (lf 3959808043) (lf 3959808043)) (node (lf 64327135158293) (lf 9395994636) (lf 64327135158293) (lf 64327135158293)) (lf 16712130791)) (node (node (lf 936828446616682632) (lf 8265006119719660945432) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339772796967) (lf 936830092729516052) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718556701) (lf 13153894436) (lf 68725718556701) (lf 68725718556701)) (lf 141304224653501)) (node (node (lf 10330428896601853558792) (lf 105564793733166) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 139100906021021) (lf 16375513183) (lf 139100906021021) (lf 139100906021021)) (node (lf 16577798375) (lf 114361557975096) (lf 16577798375) (lf 16577798375)) (lf 3375377)) (node (node (lf 778263) (lf 116561118134336) (lf 778263) (lf 778263)) (node (lf 128657491845258) (lf 9127100424) (lf 128657491845258) (lf 128657491845258)) (node (lf 62129722695761) (lf 936852082760745020) (lf 62129722695761) (lf 62129722695761)) (lf 3211591)))) (node (node (node (node (lf 1106053) (lf 3227987) (lf 1106053) (lf 1106053)) (node (lf 2214797329) (lf 9298276011418640646208) (lf 2214797329) (lf 2214797329)) (node (lf 62128917192783) (lf 8707709954294892953608) (lf 62128917192783) (lf 62128917192783)) (node (lf 8255348851) (lf 1098992666073071696) (lf 8255348851) (lf 8255348851))) (node (node (lf 7453250302387237781643) (lf 3539327) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7315169293) (lf 1564767) (lf 7315169293) (lf 7315169293)) (node (lf 14430134471) (lf 1062926485121892364) (lf 14430134471) (lf 14430134471)) (lf 136905775456441)) (node (node (lf 1220629) (lf 9298140881439586730008) (lf 1220629) (lf 1220629)) (node (lf 1515703) (lf 127550328922148) (lf 1515703) (lf 1515703)) (node (lf 12987084341976450695200) (lf 1062957271447273508) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 2056431)) (node (node (lf 3959660571) (lf 105565330604086) (lf 3959660571) (lf 3959660571)) (node (lf 141300197728441) (lf 1062957271447494724) (lf 141300197728441) (lf 141300197728441)) (node (lf 1117024664621465828) (lf 114362497499206) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3227941))) (node (node (node (lf 4630683653) (lf 3375457) (lf 4630683653) (lf 4630683653)) (node (lf 8265006124671490523280) (lf 136353669906516) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 131956429430928) (lf 81373255860236) (lf 131956429430928) (lf 131956429430928)) (lf 68727597867093)) (node (node (lf 5301985295) (lf 7822284257551779889168) (lf 5301985295) (lf 5301985295)) (node (lf 1466419) (lf 1062954524547579912) (lf 1466419) (lf 1466419)) (node (lf 16711852185) (lf 107762072190996) (lf 16711852185) (lf 16711852185)) (lf 8255135803)) (node (node (lf 10268876933) (lf 9150422815860589019164) (lf 10268876933) (lf 10268876933)) (node (lf 94905178124558541550600218) (lf 945849386612178986) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990887) (lf 1099005860212703268) (lf 1990887) (lf 1990887)) (lf 8657969249)) (node (node (lf 51129237020685) (lf 8265123229802647207990) (lf 51129237020685) (lf 51129237020685)) (node (lf 125358554259588) (lf 114355585384528) (lf 125358554259588) (lf 125358554259588)) (node (lf 1941613) (lf 127557442535506) (lf 1941613) (lf 1941613)) (lf 3162419))) (node (node (node (lf 13355786375) (lf 3342697) (lf 13355786375) (lf 13355786375)) (node (lf 1035927981531652230) (lf 136353267253326) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 133605092909203) (lf 1098955282677268492) (lf 133605092909203) (lf 133605092909203)) (lf 16712114405)) (node (node (lf 10035389081661512728588) (lf 8264843990133075312664) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 16443220147) (lf 1062926485121916940) (lf 16443220147) (lf 16443220147)) (node (lf 1126021967331868826) (lf 8707809040083765051412) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 68727329366077)) (node (node (lf 14429659287) (lf 123155772080156) (lf 14429659287) (lf 14429659287)) (node (lf 68723839311931) (lf 13960208464) (lf 68723839311931) (lf 68723839311931)) (node (lf 15638241477) (lf 127554758180906) (lf 15638241477) (lf 15638241477)) (lf 3195139)) (node (node (lf 720662262378037388) (lf 131953878499386) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 126458200121478) (lf 6936606350433440595976) (lf 126458200121478) (lf 126458200121478)) (node (lf 16175194347) (lf 846777891189915704) (lf 16175194347) (lf 16175194347)) (lf 3440961))) (node (node (node (lf 10268844169) (lf 3375481) (lf 10268844169) (lf 10268844169)) (node (lf 102816082649227) (lf 7896161339924160348238) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327135043605) (lf 7748434228663000907788) (lf 64327135043605) (lf 64327135043605)) (lf 16577880247)) (node (node (lf 1204243) (lf 116558433779736) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 1062930883168428052) (lf 101717107957927) (lf 101717107957927)) (node (lf 12839492374438441861148) (lf 14093533220) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 1153060609606975676)) (node (node (lf 101715094462613) (lf 9298023799943902789678) (lf 101715094462613) (lf 101715094462613)) (node (lf 16980091037) (lf 105015306584114) (lf 16980091037) (lf 16980091037)) (node (lf 16040911015) (lf 107764756545596) (lf 16040911015) (lf 16040911015)) (lf 3195157)) (node (node (lf 1319055) (lf 131954281152576) (lf 1319055) (lf 1319055)) (node (lf 100949364644900102929465358) (lf 74772964999176) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577380161132323209296) (lf 1062952873400959036) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3342663)))) (node (node (node (node (lf 1204359) (lf 3490133) (lf 1204359) (lf 1204359)) (node (lf 6509830161) (lf 1785946) (lf 6509830161) (lf 6509830161)) (node (lf 1513271053890756686) (lf 8560199052099731406856) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16577896691) (lf 8707908153360427843666) (lf 16577896691) (lf 16577896691))) (node (node (lf 86321394720907) (lf 83572547584016) (lf 86321394720907) (lf 86321394720907)) (node (lf 11142112669538808283150) (lf 74773166325768) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14430036119) (lf 9003074034455920082956) (lf 14430036119) (lf 14430036119)) (lf 16712114409)) (node (node (lf 10182981044251920580612) (lf 9298275989428408090648) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12416639129) (lf 12819152934) (lf 12416639129) (lf 12416639129)) (node (lf 15101206689) (lf 1062960569982205988) (lf 15101206689) (lf 15101206689)) (lf 2023615)) (node (node (lf 10537361555) (lf 116560447045686) (lf 10537361555) (lf 10537361555)) (node (lf 1153027620231151776) (lf 945864779774967878) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 8255266891) (lf 129755660517446) (lf 8255266891) (lf 8255266891)) (lf 3162407))) (node (node (node (lf 13221568645) (lf 3490145) (lf 13221568645) (lf 13221568645)) (node (lf 56628540203047) (lf 131955757547606) (lf 56628540203047) (lf 56628540203047)) (node (lf 12470404365078758055954) (lf 7748299120674179547148) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 13724936101522781798484)) (node (node (lf 13892722831) (lf 113259361976336) (lf 13892722831) (lf 13892722831)) (node (lf 12282388627) (lf 765688908842614796) (lf 12282388627) (lf 12282388627)) (node (lf 1117015867253227672) (lf 115458653700116) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 16980598971)) (node (node (lf 117108525670533) (lf 7822284264148849655836) (lf 117108525670533) (lf 117108525670533)) (node (lf 102816351084699) (lf 1062954526829281322) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315726437) (lf 108862791794726) (lf 7315726437) (lf 7315726437)) (lf 17249050865)) (node (node (lf 85837127663781805736280084) (lf 9298276005921082507318) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1468229559387799623) (lf 115455097012306) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 139104396091621) (lf 15838576732) (lf 139104396091621) (lf 139104396091621)) (lf 3359031))) (node (node (node (lf 13355901063) (lf 3260781) (lf 13355901063) (lf 13355901063)) (node (lf 15637880969) (lf 136353669906516) (lf 15637880969) (lf 15637880969)) (node (lf 1089990970819895442) (lf 7231889365801174908940) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 16980549845)) (node (node (lf 114908697059469) (lf 95667712540696) (lf 114908697059469) (lf 114908697059469)) (node (lf 16443187349) (lf 860280997248581652) (lf 16443187349) (lf 16443187349)) (node (lf 68725987057755) (lf 91265639432228) (lf 68725987057755) (lf 68725987057755)) (lf 114852675792889672658288700)) (node (node (lf 14429642887) (lf 9298113862040845713436) (lf 14429642887) (lf 14429642887)) (node (lf 4362575901) (lf 1564764) (lf 4362575901) (lf 4362575901)) (node (lf 1099008067021611204) (lf 107764085456946) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3293443)) (node (node (lf 846764701413179532) (lf 8855419042361449857082) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1486246157188947978) (lf 6272559592575707807752) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 16040943823) (lf 7748569360841078079544) (lf 16040943823) (lf 16040943823)) (lf 3547567))) (node (node (node (lf 5033271307) (lf 3539321) (lf 5033271307) (lf 5033271307)) (node (lf 128655344124075) (lf 8265105228598277226574) (lf 128655344124075) (lf 128655344124075)) (node (lf 14295916693) (lf 7674692288364302270476) (lf 14295916693) (lf 14295916693)) (lf 9150697582724241866934)) (node (node (lf 5570224147) (lf 136349643374616) (lf 5570224147) (lf 5570224147)) (node (lf 135801968418983) (lf 1564708) (lf 135801968418983) (lf 135801968418983)) (node (lf 794719) (lf 16375513124) (lf 794719) (lf 794719)) (lf 1056879)) (node (node (lf 12416393367) (lf 123156980039726) (lf 12416393367) (lf 12416393367)) (node (lf 516155) (lf 105015709237304) (lf 516155) (lf 516155)) (node (lf 9076870068535266164902) (lf 115461338054716) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408153)) (node (node (lf 1269903) (lf 116561118134336) (lf 1269903) (lf 1269903)) (node (lf 114912858300559) (lf 7231889363602151653384) (lf 114912858300559) (lf 114912858300559)) (node (lf 141303419347177) (lf 9003056050843736145988) (lf 141303419347177) (lf 141303419347177)) (lf 3260747)))) (node (node (node (node (lf 872488965) (lf 3473751) (lf 872488965) (lf 872488965)) (node (lf 12953329821) (lf 2064508) (lf 12953329821) (lf 12953329821)) (node (lf 123709085573265) (lf 936823495458422792) (lf 123709085573265) (lf 123709085573265)) (lf 16577880275)) (node (node (lf 79174300680324) (lf 85771570872336) (lf 79174300680324) (lf 79174300680324)) (node (lf 96218744414351) (lf 846751503112175624) (lf 96218744414351) (lf 96218744414351)) (node (lf 15101255893) (lf 936830091722522644) (lf 15101255893) (lf 15101255893)) (lf 17249018041)) (node (node (lf 10268876947) (lf 7084369465202851627036) (lf 10268876947) (lf 10268876947)) (node (lf 16711688377) (lf 1044926379995160614) (lf 16711688377) (lf 16711688377)) (node (lf 876647) (lf 115454895603748) (lf 876647) (lf 876647)) (lf 2105473)) (node (node (lf 12550627475) (lf 138550679928886) (lf 12550627475) (lf 12550627475)) (node (lf 178127595151364) (lf 1062958370959122502) (lf 178127595151364) (lf 178127595151364)) (node (lf 15906726091) (lf 129755928952906) (lf 15906726091) (lf 15906726091)) (lf 3440941))) (node (node (node (lf 882786900221427845) (lf 3195235) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 11745419399) (lf 131956428636256) (lf 11745419399) (lf 11745419399)) (node (lf 120410953392339) (lf 846753699786424332) (lf 120410953392339) (lf 120410953392339)) (lf 16712114419)) (node (node (lf 13892706439) (lf 138548129792016) (lf 13892706439) (lf 13892706439)) (node (lf 16308920467) (lf 882782499154460684) (lf 16308920467) (lf 16308920467)) (node (lf 1794139) (lf 134150351650836) (lf 1794139) (lf 1794139)) (lf 16846250171)) (node (node (lf 1237015) (lf 113260167282716) (lf 1237015) (lf 1237015)) (node (lf 7010609527555859234970) (lf 12348809272) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852630117) (lf 101166478721066) (lf 7852630117) (lf 7852630117)) (lf 17249018081)) (node (node (lf 86322065875085) (lf 1523770) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027736550504854511622) (lf 129749620613212) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 138554573168874) (lf 134156257230956) (lf 138554573168874) (lf 138554573168874)) (lf 3391803))) (node (node (node (lf 1188959098322862084) (lf 3482023) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 127555698213000) (lf 123159932829786) (lf 127555698213000) (lf 127555698213000)) (node (lf 64327672045651) (lf 108861046964236) (lf 64327672045651) (lf 64327672045651)) (lf 8121147479)) (node (node (lf 114909770817677) (lf 9150422813661565763608) (lf 114909770817677) (lf 114909770817677)) (node (lf 134152768077972) (lf 801722103908155412) (lf 134152768077972) (lf 134152768077972)) (node (lf 68725718605853) (lf 945849385739436068) (lf 68725718605853) (lf 68725718605853)) (lf 139105067245757)) (node (node (lf 13745439023113) (lf 9298275991627431346204) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559227) (lf 15570108511) (lf 12953559227) (lf 12953559227)) (node (lf 7047274567) (lf 129754318340146) (lf 7047274567) (lf 7047274567)) (lf 3293449)) (node (node (lf 778273) (lf 9150666026733141884986) (lf 778273) (lf 778273)) (node (lf 129206509461643) (lf 666607517815701512) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040714415) (lf 9002956965054864048184) (lf 16040714415) (lf 16040714415)) (lf 3260741))) (node (node (node (lf 10403029131) (lf 3391869) (lf 10403029131) (lf 10403029131)) (node (lf 4093992997) (lf 9298276022413756923988) (lf 4093992997) (lf 4093992997)) (node (lf 14295802005) (lf 909804096717406220) (lf 14295802005) (lf 14295802005)) (lf 70926621122665)) (node (node (lf 12013707411) (lf 119856968712216) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 108864469516324) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843423) (lf 909830483788398628) (lf 1843423) (lf 1843423)) (lf 974943)) (node (node (lf 10268876937) (lf 136351119769646) (lf 10268876937) (lf 10268876937)) (node (lf 1564859) (lf 891820484734795844) (lf 1564859) (lf 1564859)) (node (lf 1621357445551800420) (lf 134153036005436) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3440925)) (node (node (lf 1564823) (lf 136352327729216) (lf 1564823) (lf 1564823)) (node (lf 131405532717255) (lf 103363220307976) (lf 131405532717255) (lf 131405532717255)) (node (lf 9445818464107210014928) (lf 9002947967751213940810) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3490127))))) (node (node (node (node (node (lf 155655) (lf 3342673) (lf 155655) (lf 155655)) (node (lf 2214830097) (lf 8855446067257749012544) (lf 2214830097) (lf 2214830097)) (node (lf 8781650092566125265038) (lf 801715506637062152) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1153054011597586640) (lf 8707809073069113884752) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 11476885643) (lf 3408255) (lf 11476885643) (lf 11476885643)) (node (lf 7315218445) (lf 9150666047623862812768) (lf 7315218445) (lf 7315218445)) (node (lf 12617996332616565440534) (lf 8707809035685718540300) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 136905775554793)) (node (node (lf 14161240211) (lf 7822347312344609701912) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023607) (lf 12818546724) (lf 66524816023607) (lf 66524816023607)) (node (lf 70925010313297) (lf 945863679390810148) (lf 70925010313297) (lf 70925010313297)) (lf 2105567)) (node (node (lf 12416393353) (lf 9150422830154240180278) (lf 12416393353) (lf 12416393353)) (node (lf 96718788228421268288241696) (lf 1044942878508122180) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16175145189) (lf 127556503011396) (lf 16175145189) (lf 16175145189)) (lf 3522847))) (node (node (node (lf 2483134469) (lf 3293533) (lf 2483134469) (lf 2483134469)) (node (lf 12953329809) (lf 119860995244116) (lf 12953329809) (lf 12953329809)) (node (lf 131955422773392) (lf 1098953083654471688) (lf 131955422773392) (lf 131955422773392)) (lf 9224480056519836713138)) (node (node (lf 3154255887) (lf 102264245534736) (lf 3154255887) (lf 3154255887)) (node (lf 1071961176664260750) (lf 945830694914506760) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16711868569) (lf 93468420816916) (lf 16711868569) (lf 16711868569)) (lf 8389615723)) (node (node (lf 86321931657349) (lf 9297978754052024352796) (lf 86321931657349) (lf 86321931657349)) (node (lf 16711622809) (lf 882798991828877354) (lf 16711622809) (lf 16711622809)) (node (lf 1925349) (lf 129749620588580) (lf 1925349) (lf 1925349)) (lf 8658034801)) (node (node (lf 8043618171440365453450) (lf 136351656640566) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14228693124) (lf 1062960575552520266) (lf 14228693124) (lf 14228693124)) (node (lf 16846250155) (lf 129756331606096) (lf 16846250155) (lf 16846250155)) (lf 3457327))) (node (node (node (lf 9597689991) (lf 3178857) (lf 9597689991) (lf 9597689991)) (node (lf 100617059360903) (lf 138555109113976) (lf 100617059360903) (lf 100617059360903)) (node (lf 133604958691475) (lf 76971988254732) (lf 133604958691475) (lf 133604958691475)) (lf 139104933028053)) (node (node (lf 44531361882121) (lf 85772107743256) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416606357) (lf 76971988475916) (lf 12416606357) (lf 12416606357)) (node (lf 138003407790235) (lf 7748569341049868779540) (lf 138003407790235) (lf 138003407790235)) (lf 68727732084829)) (node (node (lf 10268893331) (lf 138548935098396) (lf 10268893331) (lf 10268893331)) (node (lf 1548349) (lf 13288333382) (lf 1548349) (lf 1548349)) (node (lf 6778560549) (lf 114360618450986) (lf 6778560549) (lf 6778560549)) (lf 9482761497348356702400)) (node (node (lf 103914654638221) (lf 136351925076026) (lf 103914654638221) (lf 103914654638221)) (node (lf 126458200178887) (lf 5460866824533992112136) (lf 126458200178887) (lf 126458200178887)) (node (lf 7584210991) (lf 7231970454783723536440) (lf 7584210991) (lf 7584210991)) (lf 3350935))) (node (node (node (lf 10268778631) (lf 3309941) (lf 10268778631) (lf 10268778631)) (node (lf 3154468875) (lf 136355548954736) (lf 3154468875) (lf 3154468875)) (node (lf 64327672045637) (lf 127552744914956) (lf 64327672045637) (lf 64327672045637)) (lf 16712130775)) (node (node (lf 936836693155233932) (lf 9298023787849274884120) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 93696104730989123407855638) (lf 945837291984273428) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12839492374438441861204) (lf 13288128548) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 139104664527037)) (node (node (lf 10330428900450345598984) (lf 105564793733166) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12953559197) (lf 882803389875388466) (lf 12953559197) (lf 12953559197)) (node (lf 15638257863) (lf 127555697705016) (lf 15638257863) (lf 15638257863)) (lf 3457297)) (node (node (lf 86441664369572614215221262) (lf 117660629778496) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1053962173398212746) (lf 909801896485879816) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 111225898279995991999184976) (lf 9002947960054632546364) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3227975)))) (node (node (node (node (lf 1138821) (lf 3277139) (lf 1138821) (lf 1138821)) (node (lf 4362346521) (lf 1687630) (lf 4362346521) (lf 4362346521)) (node (lf 53331750412305) (lf 9002857859474782650376) (lf 53331750412305) (lf 53331750412305)) (node (lf 7852679251) (lf 9003056057440805912656) (lf 7852679251) (lf 7852679251))) (node (node (lf 1155085) (lf 5756068777307456864272) (lf 1155085) (lf 1155085)) (node (lf 7315365901) (lf 630578720997998600) (lf 7315365901) (lf 7315365901)) (node (lf 16577650899) (lf 1098955282677727244) (lf 16577650899) (lf 16577650899)) (lf 16712130745)) (node (node (lf 46731190542357) (lf 8855446045267516456984) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639129) (lf 129755190755364) (lf 12416639129) (lf 12416639129)) (node (lf 106390194929471084095471648) (lf 1098986069003108388) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 2056415)) (node (node (lf 6107144219) (lf 9298023804341949300790) (lf 6107144219) (lf 6107144219)) (node (lf 869299194305118368) (lf 1098986074036666436) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1925227) (lf 115462009143366) (lf 1925227) (lf 1925227)) (lf 3260709))) (node (node (node (lf 4630814725) (lf 3408225) (lf 4630814725) (lf 4630814725)) (node (lf 160535408844804) (lf 138552693194836) (lf 160535408844804) (lf 160535408844804)) (node (lf 1728595) (lf 6789068428839538032652) (lf 1728595) (lf 1728595)) (lf 112434676557187077582389332)) (node (node (lf 9731956875) (lf 8265006115321614434320) (lf 9731956875) (lf 9731956875)) (node (lf 1378164161762451474) (lf 1062924286098661384) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 16711950489) (lf 108861583835156) (lf 16711950489) (lf 16711950489)) (lf 16980599027)) (node (node (lf 117108257235077) (lf 9297996768450533867548) (lf 117108257235077) (lf 117108257235077)) (node (lf 103916399648939) (lf 105014769713194) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990891) (lf 1099008059235991588) (lf 1990891) (lf 1990891)) (lf 8657969217)) (node (node (lf 51131384569877) (lf 9298140897932261146678) (lf 51131384569877) (lf 51131384569877)) (node (lf 1630279) (lf 1044949469739343952) (lf 1630279) (lf 1630279)) (node (lf 8389533805) (lf 129756465823826) (lf 8389533805) (lf 8389533805)) (lf 3195187))) (node (node (node (lf 11208351879) (lf 3178861) (lf 11208351879) (lf 11208351879)) (node (lf 12416508041) (lf 119860995244116) (lf 12416508041) (lf 12416508041)) (node (lf 1089990970954121427) (lf 91268860657676) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 16712114389)) (node (node (lf 10035389081661512728584) (lf 9150287705672744402968) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 16443138197) (lf 105013292859412) (lf 16443138197) (lf 16443138197)) (node (lf 1126021967331803290) (lf 1062930883168403476) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 68727329235005)) (node (node (lf 12282159251) (lf 131951865233436) (lf 12282159251) (lf 12282159251)) (node (lf 4094124061) (lf 13959422032) (lf 4094124061) (lf 4094124061)) (node (lf 16443613413) (lf 129753781469226) (lf 16443613413) (lf 16443613413)) (lf 3219847)) (node (node (lf 846764701413228692) (lf 136351925076026) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1486246157188972619) (lf 7748263089678137262088) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16175194343) (lf 7748515317645549535288) (lf 16175194343) (lf 16175194343)) (lf 3473729))) (node (node (node (lf 684626317392527492) (lf 3424633) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 129205167055019) (lf 8043735292514105196622) (lf 129205167055019) (lf 129205167055019)) (node (lf 12544308438262509879316) (lf 6936804511016068513804) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16577781975)) (node (node (lf 1543675923) (lf 117657945423896) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 91265840758820) (lf 101717107859607) (lf 101717107859607)) (node (lf 12839492372788973043740) (lf 753700) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 1153060609606910140)) (node (node (lf 10268893333) (lf 1425454) (lf 10268893333) (lf 10268893333)) (node (lf 1135012671898730652) (lf 97862910967858) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16577781959) (lf 108864268189756) (lf 16577781959) (lf 16577781959)) (lf 3277077)) (node (node (lf 1564833) (lf 136352327729216) (lf 1564833) (lf 1564833)) (node (lf 100949364644900102929432590) (lf 1062924286098178056) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192107241) (lf 1098981670956793916) (lf 132507192107241) (lf 132507192107241)) (lf 3162443)))) (node (node (node (node (lf 1204363) (lf 3359063) (lf 1204363) (lf 1204363)) (node (lf 6510092321) (lf 1835104) (lf 6510092321) (lf 6510092321)) (node (lf 1513262256791076880) (lf 8707773004689676255240) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16846332147) (lf 9003074072938827055186) (lf 16846332147) (lf 16846332147))) (node (node (lf 86321394720901) (lf 83572547584016) (lf 86321394720901) (lf 86321394720901)) (node (lf 11142328850567594852390) (lf 860280996443275272) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16577650839) (lf 9932406804) (lf 16577650839) (lf 16577650839)) (lf 16712114361)) (node (node (lf 10182981046450943836164) (lf 95667980976156) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16711622839) (lf 882796792805621798) (lf 16711622839) (lf 16711622839)) (node (lf 1153045214564843680) (lf 945870276460675108) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 1958111)) (node (node (lf 10537361547) (lf 123157516910646) (lf 10537361547) (lf 10537361547)) (node (lf 1153027620231119008) (lf 108858027245638) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7181262891) (lf 114362765934666) (lf 7181262891) (lf 7181262891)) (lf 3211559))) (node (node (node (lf 10000375941) (lf 3514795) (lf 10000375941) (lf 10000375941)) (node (lf 1324114368627269638) (lf 123159932829786) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 12470512451469814947858) (lf 666609716838957068) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 13724936103172250566740)) (node (node (lf 11745222795) (lf 123154966773776) (lf 11745222795) (lf 11745222795)) (node (lf 16308953267) (lf 12818939916) (lf 16308953267) (lf 16308953267)) (node (lf 136353804877976) (lf 9932865556) (lf 136353804877976) (lf 136353804877976)) (lf 16846315739)) (node (node (lf 14295474325) (lf 8265006121918684200988) (lf 14295474325) (lf 14295474325)) (node (lf 138001260109995) (lf 1098983323848310826) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852597349) (lf 114360350015526) (lf 7852597349) (lf 7852597349)) (lf 17249050849)) (node (node (lf 85837127663781805736280076) (lf 105565599039546) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1468220762757849094) (lf 1044950569250971730) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1135039063399416036) (lf 16375513180) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3424567))) (node (node (node (lf 13356032135) (lf 3285391) (lf 13356032135) (lf 13356032135)) (node (lf 12349390984) (lf 138552693194836) (lf 12349390984) (lf 12349390984)) (node (lf 1089990970954113170) (lf 101164465455116) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 16443547861)) (node (node (lf 114908697059465) (lf 100065759117336) (lf 114908697059465) (lf 114908697059465)) (node (lf 16443220117) (lf 765693306889125908) (lf 16443220117) (lf 16443220117)) (node (lf 53332555816989) (lf 1062940778772611108) (lf 53332555816989) (lf 53332555816989)) (lf 114852675792889672121417788)) (node (node (lf 14429905047) (lf 9150566931048665137180) (lf 14429905047) (lf 14429905047)) (node (lf 8389140541) (lf 778332) (lf 8389140541) (lf 8389140541)) (node (lf 1892455) (lf 114361155321906) (lf 1892455) (lf 1892455)) (lf 3318163)) (node (node (lf 270363) (lf 9150566947541339553850) (lf 270363) (lf 270363)) (node (lf 12175328519692063694858) (lf 81372987424776) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16040943791) (lf 9002947957855609290808) (lf 16040943791) (lf 16040943791)) (lf 3178821))) (node (node (node (lf 2885902347) (lf 3187075) (lf 2885902347) (lf 2885902347)) (node (lf 128654538793098) (lf 8265123242996786741326) (lf 128654538793098) (lf 128654538793098)) (node (lf 117112149942421) (lf 7748479264659274694668) (lf 117112149942421) (lf 117112149942421)) (lf 2039929)) (node (node (lf 5570453523) (lf 138548666662936) (lf 5570453523) (lf 5570453523)) (node (lf 135801968320663) (lf 778276) (lf 135801968320663) (lf 135801968320663)) (node (lf 778331) (lf 909828284765110308) (lf 778331) (lf 778331)) (lf 1056863)) (node (node (lf 88520954912905) (lf 131953073193006) (lf 88520954912905) (lf 88520954912905)) (node (lf 516151) (lf 882810542942093372) (lf 516151) (lf 516151)) (node (lf 1908841) (lf 12617220156) (lf 1908841) (lf 1908841)) (lf 3424537)) (node (node (lf 1564827) (lf 119859653066816) (lf 1564827) (lf 1564827)) (node (lf 131405666967751) (lf 765686709618032648) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507057856721) (lf 9003074065242245660740) (lf 132507057856721) (lf 132507057856721)) (lf 3293515)))) (node (node (node (node (lf 1409359877) (lf 3490135) (lf 1409359877) (lf 1409359877)) (node (lf 15100813469) (lf 116562057658446) (lf 15100813469) (lf 15100813469)) (node (lf 132505178595473) (lf 9002947931467330224136) (lf 132505178595473) (lf 132505178595473)) (lf 16577880243)) (node (node (lf 85771571798154) (lf 95667175669776) (lf 85771571798154) (lf 85771571798154)) (node (lf 131403384971431) (lf 882780300131205128) (lf 131403384971431) (lf 131403384971431)) (node (lf 16711868629) (lf 945837291111481364) (lf 16711868629) (lf 16711868629)) (lf 16712016057)) (node (node (lf 117108257235091) (lf 100066027552796) (lf 117108257235091) (lf 117108257235091)) (node (lf 1515673) (lf 1062940778773078054) (lf 1515673) (lf 1515673)) (node (lf 942183) (lf 1044950569250865188) (lf 942183) (lf 942183)) (lf 8658067577)) (node (node (lf 14698111123) (lf 116560447045686) (lf 14698111123) (lf 14698111123)) (node (lf 1459221260487139332) (lf 936859779543466058) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 15906726059) (lf 134153975529546) (lf 15906726059) (lf 15906726059)) (lf 3457325))) (node (node (node (lf 1105927) (lf 3228003) (lf 1105927) (lf 1105927)) (node (lf 15503581351) (lf 136354475212896) (lf 15503581351) (lf 15503581351)) (node (lf 133605092925651) (lf 882782497342259212) (lf 133605092925651) (lf 133605092925651)) (lf 139104664576213)) (node (node (lf 13892968591) (lf 136349106503696) (lf 13892968591) (lf 13892968591)) (node (lf 102816619585683) (lf 891789698409218060) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133398278219) (lf 6936804515414115024916) (lf 51133398278219) (lf 51133398278219)) (lf 16846119099)) (node (node (lf 1677910023) (lf 116558702215196) (lf 1677910023) (lf 1677910023)) (node (lf 9224227824150620029098) (lf 12819333180) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7315693637) (lf 103365502009386) (lf 7315693637) (lf 7315693637)) (lf 17249018049)) (node (node (lf 103914386186389) (lf 116560715481146) (lf 103914386186389) (lf 103914386186389)) (node (lf 127008023109831) (lf 134153237332060) (lf 127008023109831) (lf 127008023109831)) (node (lf 138554371817700) (lf 7748515314347014651954) (lf 138554371817700) (lf 138554371817700)) (lf 3440955))) (node (node (node (lf 1188963496369373188) (lf 3506545) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 127555698213000) (lf 138553095848026) (lf 127555698213000) (lf 127555698213000)) (node (lf 51132995624981) (lf 111060070252556) (lf 51132995624981) (lf 51132995624981)) (lf 8121147447)) (node (node (lf 114909770817673) (lf 9297996766251510611992) (lf 114909770817673) (lf 114909770817673)) (node (lf 134153036513428) (lf 882786897200971796) (lf 134153036513428) (lf 134153036513428)) (node (lf 68725987057749) (lf 11945787428) (lf 68725987057749) (lf 68725987057749)) (lf 139105067180221)) (node (node (lf 31337759285257) (lf 100067235512366) (lf 31337759285257) (lf 31337759285257)) (node (lf 139101174472891) (lf 15839256684) (lf 139101174472891) (lf 139101174472891)) (node (lf 7047274535) (lf 103366441533496) (lf 7047274535) (lf 7047274535)) (lf 3326217)) (node (node (lf 221207) (lf 9298276008120105762874) (lf 221207) (lf 221207)) (node (lf 128657491869899) (lf 8707529810309797806088) (lf 128657491869899) (lf 128657491869899)) (node (lf 8855513644349823500462) (lf 1098979471933538360) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3293509))) (node (node (node (lf 11476770955) (lf 3416479) (lf 11476770955) (lf 11476770955)) (node (lf 2885984269) (lf 8265123247394833252438) (lf 2885984269) (lf 2885984269)) (node (lf 16443416725) (lf 936825694481678348) (lf 16443416725) (lf 16443416725)) (lf 66528306077753)) (node (node (lf 14161191059) (lf 123155503644696) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 108858027065380) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827035) (lf 936852081955274788) (lf 1827035) (lf 1827035)) (lf 115457138689183988937637950)) (node (node (lf 12416393365) (lf 138550143057966) (lf 12416393365) (lf 12416393365)) (node (lf 1564855) (lf 909834883244310596) (lf 1564855) (lf 1564855)) (node (lf 1621361843598311524) (lf 108864805060676) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3490077)) (node (node (lf 1564815) (lf 138551351017536) (lf 1564815) (lf 1564815)) (node (lf 113813078204559) (lf 107761266884616) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153054011731837160) (lf 1062960569982353482) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3178833))))))
set_option maxRecDepth 524288 in
private def p31228 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x148a3c3c8450a451e16421852283cf1e140f347838f0e079a3aac78303cd002e3aa800a8ea31d44005474d8e9a002a3a4c74900150cae1ba832a865b0dd4196448989f21222243c4f9090d122e27c848a87df13ec1f7450d89ea1432285c4f50a153d0627f8f409e77085c79d4f2d86fa3cb2731c4ff1cc50e4e1bd8392872f08ac1cb4f0986fa3c22754c7311d513d8e1138edc9d9f18947674f61809a3a2a73cc0391cf13ac627f8eb09ccf0e047334f5f80720ea2723c54d1c8d396e1be8e5a9c9300ec72442a587020a92204c5030811132627f84c88807140c20144018a061002203c503080d0bee1bf82fa85ff0dfc17f430186fe0c021a2c37d06890cfe1be833e867b0df419e4e31810638c224dc50109350be61bf82f885fb0dfc17e439186f60e421c7c37b071d134627f84d0899b13fc26644cb89fe132a267c4ff099d145e27e85169db7087476d4e7f86fe39fa7aec0390fed120601d84809eb7174c3024f5990621dde43887769eaf137c7904f55805a0e7a7a9c7b9103f20dc40f47b790e21eda7a8c04f04013d3e2e985fe9e9b08840744f4b873e1f7c4334f4981e23ca27a3c77110cd3d162b885690d410eb62a883ac9e8716cc2da85309e83068c7314f3f8d6a1abc1614f3d817602dc00c4f3b89ea1cc42864f39996e35dc0d58c649e6f1acc3764f3586aa13847904f33870202cc7334f31834602bc10047818faa1e02790c2171e413cbe11081889e5b1ad419f451189ea14425eec03507552f662e785cd0a612f361bf814b05f121be438886e978f2f345ec81af03622f1a5eccbdd03562f425e6cbd9179a06b46054f2b8e061c2c3744f29805a0454793cee9073d3c8e3128f229e4b362c65e84631b613c8e08484529e4313d4398850d1d560e2278fc5a90a610d061be83409e3b07a40f981889e373c3c10c81f3039d3c6607f84549e2f140427e84b49e2b0b0c00c826d03420d0a789c4ff0a02113a788c5710ada1c6a787c21903113c361478c3a9e1703fc2294f098d6a0d02783c9fd12a20d2c4e74ea38e6a3a8a1c9c73907253c16425875d90561d72728c56707951e8e72887a29e07029c14d434386fa0d0a780c37d0d6a0d0a77fc19903a13bf62d4808b04f10aa61c082a89df70dec10e838e9df314e42bf4ef7854a3bd62ed85d70a613bce459809112750e5e3a283969de314e41cf4eef8e421b52776c0291dd714fc1d047df90561f7a3b8c82b0ee13ba63f087738f8e1dca773c52b0a5a1b02772c5270a521b02771c5490ad23afa770c37b0e8a08ac1c94edf8e8a08ac1ca4edd8166039a76dc36b1db31ce41ca4ed78b8e16bc2f54ed58e4a0e1a769c22707293b4629f839c94cb3afc399871a8d3708a4051468d8d1a1a6c38d42ab8556021405f83e28f5b21dc3d640eb8b5e2992072c0eb03da03926fbc0b501c5343668685450a8237da686cd0d0a7a343a767c10908ad0b9e1bb82e69d9b1d6c3ec4ea986e63aa2765c02307393b2604083e09d8f066c0cb83e09d8b14042e08019032a0802761c8850f453b06417877b90fe1dea75fc6b11d7b1abc2984ebb844e028e05980e8813f027c00780a29d7302041f14eb786f60e5a75ac6b30ddd101628180bf08093ace04083e49d631adc22184cc9d5f15242ce85ba9d5b13d410b8ea90a1e3aae3e88835906e20d2754c21707153a9e01b8e5900313a961be86bd1d47173438d4ea189fe0df435f871a9d3f00ec1d44e9d84560e5a0eac0b3044e03820e9c1d303d2075274dc46d01e2045a74cc53b045d3a5e2b0804507753a5602e8e938f161d6e43c875a9d23174c3014e8f8e6a1ba2746c74b0fad3a2e29283ca9d131b2c23586349d0f02640de81c304013a1619882009d071f6c429c86b10a53a060e380d901311d4e3a988650c6939fe339815705f91fbe3f788770fad39f6009800f00f6036c037817702d6080273dc543005a11b41d04e798a520eb273bc5f50bde1c6a73ac46501e6045a739c60f1ce303cc21c4e6f8f1e1dbe42b876e9cdb1a1c348871a9cd71de441b88729cd317443014e678ba60aa2732c7b5110a21b2731c6b30999398603f80989cbf1634303c68b0d321c6a300c6010e0a181a72ec5a901160f8a72dc6bd067d147628e857c9cb303ec07c82009caf24f448b84058bba1012153c381054d1bce28185dd08111bc637887010de539560a5830f0311394e28184048fd720ac3f54e51910a21623f1c8770fdd1d2e3a587e29c9f1f8c43b88469c9b1f943f84e4b829a0802407c753101d21262ae83b88e9f1d3c42447e58e9e1f92724c47d074d1e5e43c87968903154c24047f78a9a0ea2240c48107550a8e1c082a28eaf1d5c3fb4e4788fa0eaa3cac8770f293916419876790ba1d9a2e0c15102aa00622dec5c10a4e16f2721c153029e0062720c149028e00621cac37b072938fe359819b099938f605380ce9c77180c2a4860487130dcc1c44e3980ca01a400c4e378122032271acc53051a353a719cc3b19e60a1c66c4e31853a09ca717c28d18d538b60f581f303a138ae0cb819b07c938a60f681f503a13776233845b1bb9389e384870103320d02712cd7b0bca35e2711ca19142e104c4594e21809e014c1004e1f80720eb25e4cbc91c3e00740108c2a9c3f2f245e98027178d2f2600f802500562f22142c2850516336270ec217070d) (ReplayFast.packedGroup 6 0x1eec0b0832d021e1ab453e89d5110a11141388e3885d70844175892d12b61aac2d785111de220b426a87bb12ae0cb40c584ce85d70844271850f106220b441787770f6e1eec4328fc313ba261c2d786d9028205847788629021a1be416e82ad05d541a618490678282197c174506598ce0a34678501d98ae0a3467040eb81d629824eacefd09a2021c4e2c19f003127064e089c513aa40744a149c18b5e40ec36b86ab1381418e2d78ef08db316bc36c506182ae126a82fc4d511a141761088166a0b733d47178dbca0b319743414fb382823eca82bc1070206080282ac43d097140760c6832c910b3bf413c8017010e221480e84d0a0a7241427188c8a0a31244241504f826e072a826c9050b5e2402825c1d11dfe065c13c49a18282050c4d04fb38e5208447d949d58d561aa44ea5049854e0c64823c7051d6d411681386d6a0870da476c5041801a004c0504eef83320d840e544d98d521364777503f86fa06641004a8583320d0a356c6ad0d562a1281ec7010d721af471d8530a0771cb42d786a909aa1b5a7fbc2770baa3fda81cc5dd017e101a81bc27f15e940d66718c5904fe34fa80bc145202d40ce19683890f7a1f2a818c07f1fb7167c13b479b86ca3f6a37ac26506920a443cd879f1d861f3c14c86f5071140260c686ad09ae0cb480481b69fbb21047ee4e458a1e3914066412f879a102208fc11f025e0062817c031013140b60208238a057109c80dc5dd203540a62d38278a04f298c2718950a04b00cc0375023829e0be2810c45709053bc63918ef0a03f3cf4154501d887a056280dc0bf055140660cc81cea02f19841734775880a3bf479841b38eea06ca80ac19f0401404e3a28516a0231c04382900f899e40360fa8e52a0170c4c75b90078e061c1480350098efe1f0a3c0c18d0d561e040db4e898082157c7444e61806e3982803c23b055207ec17f4f31817e3cc2802c74f0fb1400e10f8fbea00300e41d64fd586fa3f527ffc0331d36006276bced70a193ff60fa80e89ff700d41d34ff98eee1f341c54ff78b52394a7fac055092a15bc1e64ff3881603927f8c77b036d3dd610b8f749fdf206c4184fed871206dc3bf87d09f5b3eb41cf4feb8e6e3e3a123c247057e0062769c7431da53fa60ca81971c713f9e04b8ec49f8306347e04fe5832a065c00c4fe3833a08027e0c3531f813f860a081669db3089c76c4fdf833607427eec8590bd53f6e0cc8f009fb31c0c38586ee9faf19ac38d4fd58d720d0430fc61f0e353f4e10e874307293f462e582989f9f15fc3c2c74f0f151d5e3ab87849f9b01340374fcb8d7a0d0a7e4c3590e4a0e227e3c0a70199143e27187230a1d3f1638683429f8706347e0c6ab06593efe3a085169f7b167c13a4fbb8aa60eaa7dcc2170e621442725c5011c953ede3a18604824f21943e5411b824e046c00c4fb584ca0cb27d9c5111eb2059a7d8c039074d220639788809f5f0a8c15485d704f13eb63c987e08ecb3b0c3b24fab80da08847d28fa983f606221f7c3871ed2059a192c0ad07dd088e11183251d6d3e9e330814509153e96036822101c13e8e0a582fc9f4300dc04d4f9f87123df40664f9d816203a27cdc5c711033e0c7b685ea8f031b5c3c088809f33064c356832c9f2f052c17f4ef19de2143a7cac55107493e4e7be83889f23050c0b34f8f843e145a7c6c19b099d3e2e2b983cc9f1307d4071412b843204ac0e64f6b9ed617aa7c3c6ab0e42171c1328f6790b23b0c3dd8f6705313e160d286bf099d3e0e1048f7e9ef33de47c0c7d1106a14427bfc72f07113df63b487d09ef702cc1534f798e620e22760cec1036d3dde0598f649eeb1cc41c48eab0a1d3dce42d85ec9ee306340db4f6f810202827b6c7d310c11dd63bd87749ed7217c2884f698ef21f427b3c1e10659217e41a885e9ecb174c1534f318bba0a9a786c5cb05353c0e2a683a49def203c3ee4ef18dae3b5e432882e9dab219436b4ead86f60e5a751c7d1106a3cea74ec21d1d6d3a6e023804904013a2600587849d0f17442034e818ba217f273ecce50a8633d241cc46119591f163e288389c6f00dc7434e1d87023bda446c07d1cf91c863908ed6911714f4744488986e63ab2443c2071c6d221627f8f3090ff008c778487d8d623a8a43cc28b1e1921de1bc8f0290e30dcc76a486b8e86180a42ec7411d3920de0188e80905700b474d438b86e60e2a14cc379053120561098e3c8a1f13d428742e986ee0ba214dc37905350a561bc829485d70ddc175429786f20a5a3eac3731c390e1e1b98386870b0dcc1c243ed89f60fb23c1c7d50f051f4e3ea87d28f8b1f543e247ab8faa1eaa0f3c83703cd1ff641b88148eff20dc3bf47c7906e1ff23b4c8370ed11de641b87788f271f1c3c947638f8e1d8a3afc7c70ebd1ece3e387b2801720ac00548279056209a402c82b10091d864158760902320ac408485b90ba216a3fdc85d0ff51e9e42e87a68f3f21743cf481b90e2206a432c87f10f91ef643f87bc908322144204755910a1d5240bc885102d1eee44287ba8f6b22143da485790ae2192412c8571049208e43588228fe721ac3f9480190f2200241dc87710751d2643b8748901321dc40446ff911a1bfa441c8870dfd211644586fe9087222437f484191061bfa291c8410a4520fe41f8522907b20f4291483b9076)) (q (ReplayFast.packedGroup 6 0x42a457a47559f921d543e450a994fa2b642348b549fdb08247f64f279e4e045a53ec547178108d653e8116846703dc309843880e3064c1be8381046a08cc3c387490b1e01c413d50a78b3a16fa852c7110e121bba851c72b21431a0c1c590918fa621d25c7c72b07152e2e293852f0cb12c9625f8438959f159c8244abb95ea42442a385450a822aec5c78b8b059a2b3c592509f805e08ba84ec0170022027284dc013013941ce0189072a133004400b809aa12f06a404f5091a1222b645a1900b1782118c5a85095802e02827a4c5491e9142468488b42a1272ddc4345091859e402c5e08b6308c22d42847c4610c652b3e1be83810b3e2b3a846c4bf07a9422e2ae857ca113012c59750879c9a0f4a58ac61908a52bc62a5847b07552a4e0798e750c6a137421c4193962a064c57882531686421c01780231525421e57a854704a608bc3c887df1d962a62842c3050616266a841c1c9014141fe34a858ca0f315242fb85ba9f5b008c1cf8ecd00b93d262fb858c970f11cc2294b0b86fa0dfc1c08af984ea41e41394af183262bc4585853b0a722be2585cb870a8e2c2a735c04b04992f1629585b6903b0c8435047fb8ff620725e0c02f15a92dde3c9822e964b2c9413e8b76974f03dc3a44b9b8a9e196429785b695e3064c5784b6b8a4a2cde29585ba966b03f41614b3181b62cbe019817d00dd2ca67358162931326243d188769627167475c4b0f8a5616fa583c46d1e912bf6021805e91bf00ac0af88de95e32d0c5568af495ab3eb41174aad805e2ab41174acf80fe09ea556c7910fbe0e7254bc5a9011609ea4fec7e10f263a622c9c0211d31064e58a907d032614cc2a685530aa20e041bf8525049a012c1be8527002609ec2948015058627f401f800d074e2a5c2c98afd17360a045944a9796162f041408b308b270df41c0827b0b262bc459b8b3508fa008454b8ad5165e3a644da888a8b2715745b58b13161e2a5c23e859310762b3c5568b0696d700845b5828117892dae2ae8a971d321e243a5883b1092165c2c983e907c62e9a556c86311152a5e308860f08e22daa4fecaad15260a0454b47858f0a15f24d3c00d0751224e2cb83d28f53240c4fe89a686e314ac1f14193a1062c5483e837d0e3207fc1b881ef03ee0dfc1c0837b1d3e3d7c1d483a5001a003c83f824d039a14ac1f2840913c226f44b78991142a24ec5078145032608242e580ad11261ea414d5083a1060e924fec305061227f2841cb1520fa07f438a84710936284a7e7c53b1f9e3a62449c4fb015a079a448c891060e224a840c8110f2141fe38881f708e2133283ec37f070241ee2b980570499395e015815f1cad41e629590778026093283ac59d1d6541ce03790718026026a837c48d079941b609484baa0d70c8412c50638aba0ed2824c48d208b01341e6503b8aa60e923dcc6e706dd1de63dc877902c5404e30c8658a0170df41bf9009821218941614fc38b3a16da7d9c54d135d3e7e2a68e1e9c8f00ec72347ab8f561bfa7bec41f01d13c661be83811d4d3b061be83811f793a9e03f82729caf04547378e988777157402183ba951300ac08a8a7d9cde08ba51dc48d1e15277e24689dd8ace0f324edc61301ee10da4eac55308f62f724e0c633136b215c3c749af806a0ea24d6c6191e3126262e385ea930f107c743437586ea1aac42047b58f6a1f224c2c2131f3d260e29683cb089a126a4aec7430445256639d858b0bfd187e311861e8daf1aac36b4957857a042c30c82dc925b154c7af49278e8208a4210851692431c0c38985fe922b19740a1848a922700842a288df80be3a4c11748dd834a1afc26648db815e02c400c4887910e22167be838a845708ac80948318cc2051417447c3844e1e020eac2270166075482447bf828619742444781863a1cfc75b450d86a61e021cbce4300320ad417e42eb80fe3a9a138c07f0141075611383191d6e0e3c1bd81d50e8602cc38282a9047e0d7413887070e0201fc13c85271cbe0982138c22706323adc38080b30e0a0aa411e81d500620e3c1ae837b0e0e01fc71c905713aa036c8058367068e1d0c39f871d072e023c8218293143601b402d8efd04c609c44e18a410d5625040c68fc30f7e1f0c3dd87770efe21ec17586d7036e16bc102890e84e309c42868e570d5b10344a1450d84161ab451d84e30a1a20b441787bb10ca2702356c20b031e135c760850c84e31ab410886d90a2220b441787bb0ef621944188885135e09c44c4488589c63f0c0db818f130920c649389212076248a356c6ad118e082c271850f105a20bc3dd877b1f8606dc0c788da8d5b243446888df04e3082c80441d5a08602cc113837b1ec60754205805b20920c648058fa51d6e0e5c1c7871d0e021c14383873f0e860d1c1b3835d055208c412982710d5a290447b86d913391ab620586ad12823e9402d88c708161b6448f46ad9f4a016c35689c31306236436cc3091f651ab67d282630d563f0c3df87bb0eee21ec35684e305d51ab636b86d5203a19fc83242eb80b61374175890b135a08141848fe085d73bf4034806513aa133c82b80871c7109c6131827113b62a1c54489590d563f0c2d787bb10f64112138c27111ba233c48989150d56082c271906284e33bf4034806504c6016c10882eb12ba26d44ef8141031a1444418882d0eee) (ReplayFast.packedGroup 6 0x1f328aac21722a9455e0fd80e09e7702d42ef47d59e763aac3ea51558e623e043ea4f059e0a01728a9c2271d6d454682b8456a29f197c342514b8046452a8a6c04d1ca1452e02e91499d9a3b2a8a3c1990681451605982a28bcf20cc42d85e6a2870a7c2ef5141816644fe10d80e8a27b01fc04e513b802601ba89cc1e903ea0382542c343150a0684050513781b644d6018809ca2670fcc75c5131809a0f2a158c61101e20ac25bbcb77073944be059912d8436038286ac0f121a944ae04382769f170a7c13a4be388ca3e2a1d9cbe30765221e1098886a07b1c3481e50df88be437a317c53d0c5d26262e38988a0cb41946dc4f9b8e5e3e6a7c3c3511f0d0aae1c082aaa21b158c8865129805608ba592c45f16493d5629c8f54a24f00a41d04fc784263f1a891c5472245441e3a18eb6a0c3054c8834fdf8ce641827c1c3551f052e1e0a58b869c7f11d451d49ad843e3f7a287c20b0a1d21761bd885c8fab1cc43ea447988f226b24c3c0b5130d13fe27f8e3ea24b0c641b75123805e0e72890c1e903ea039a88fc5391d95447601c8f6ea1d71194875511b8ac6159438d42e78cbe0b9a88cc07f00f60a9a88bc43d222b066c26651138e261c343138bd8a22301541e4510f83e607ac0e64983802a05444c1510d8b321524298510b8ad60f2a884c0510401441e12082fea20b086c0588200a20703c411a5101858e0b140e745038a0602d410050ff841e058a87ec5731d7d41862399060911f0824109820f111d43ee411880ca1f3175429850f78a2e07a40f684cf0e1a394a444c731111143d630d8658a1e701fc13c50f18e0a1c34374501589fe4052877c2290842039a876c2191f5601b404b80951c82062282cc72920b1292e1f58a4aa1d700ac7c550d58c220aba592c0f3164921b60e48e60846b00ac11a4817902e21b2604c4bf21aa3022874c7eb0f21439e2a98e1e91bf14ec72b800711bd43960e48fa0a1c7119431950e1854e093286fc1af0d9e3e2a86ec17d04c1436e29785290b7d436603f8276a1af1d7c3f650cf88b6433a869c8470e963a5a802c137013d2f8e2398be29df3401477c462f8d9618ba862c0f705610ee61f583b8a16b167c13c50b188c221fa751c2170e623a8c1c5508d830e12e282fc4fd142d0eb601d83ac90bf217c2f543b9808a15841dc4f8b8c1e303c73a4f8989fe28523a8c80f0ea13dce35084b89e8f184431a4f13897e1b2c52f4ecf8b2212fc1e74c27897e28523a9c7530fb92c3e2928b0e983315447af4c1788e22f7260ac52f08ad304e85887e0982321bc3424127824e1b4a607cf470c69244637782d30dd1243617e82ff056e242e12185309197232c488890b09c62432488c4d709ba2442606c36d0dd9301e0568fd097f73b3c2414bf990be17b25fbcf730f9d2fc61e483c7001a14941d44be38c323c4a5f0c0ff08a12f5e2ce83de97ab01341e44bd38d7e06941a14bc780ae3e2a49ec3631e111ab6356893c9197232c82f88cc970f0c5417f4b77a00a15f21d9d057170d0ec60f48f888467434411983b1076600d401d8bd301e6183c22c801b001e2f1c5f383e5097a10e4409877316ed2f1e01a803b17a6116400d8bf096ef39d40d68bec87670a3413f8bd500360ecc11990d108b22ddc14483b10c1e334401c80350076003c5eb8be10ee239d45fb8279065e2f1a5f0c54510ce18d436185bf17c6434c6064bd580360ecc119854521a211645bb83b10c1e334401a800f051a09fc5ea8bd7851a151430781ad218a045c2df87710d86219c31a4bd588b2301c5fb827906520ac43d688630c6a1b0c2df8c24846f011411b4b77806a00ec5eb43b3807600d40798bd6876300d401d83b101e60eca1d8c03500760ec41d9cbd3051a2f7c13f859f17a90ec611990d116ee2fec2a2803517f22f84295858f0c1e116400d800d102621a43c384370c66121433b83cd181e15741d983b1045e14ac3c48749141e01d42ea8401182e3d2460a4c0f801a14ac24283cd17c2116401a801b1822435c6094b7780362fec2a28b7697f700d45f0858f0c1e2f9c5fd880d0fe62fb4604c07521192fee22c8035087212fc5f64bf980362f8422c8035051a2f9c5f8d0d717d92f865f080350b3a16a45f1c28d04fe2fe25f0c0350b5216745f7828717c508ce01a8bf104660a346144233806a309c60c8bf121a21164007859d07ca12f45f08809046630241448bfb181d2f86868803500762f84079801b0ed6116485a4c27806a00ec5f090d108b2006c61390d780ea03cc0d684bf022e1dac3f1880907aa4356290843897f70a3413f8c2917f6167c869481190121daa3d8c8110f61434e1978278a1a333441d250cf897e293a866c59f0b7d432e2cf85baa19319bc29850c78b3a0f8a862c4650c1e03cc0d68e750ed6202421c84bd097e09fc60b8bf9218716a41f24cd1807200ec2a985510746334450850c1864212ea668ccd108ca117c6db50bf897642f439d871a830b06140ba820099a3334461650bd8976199c2594cd1a17a334422e8ccea17b0a3464b50bb80ea16441e950b98aba010c1dc502d8abe40b22bfc55d0afd42de20e83caa16b045c0d68c26a167204c858c773022942be3399060a15b149c29283f1079642ae00983e295ab151c0178ad4a153151c84f4ad588b22b52848c72b070e42443414fc99686))) (q (q (ReplayFast.packedGroup 6 0x256e1c2838b0e5e0d544ad5291841e0824463528fa4d6083c10488cc924b12ec22084b8919f249418288ce9f83083c10488ce8f8b143c3e28fc0a4d3102c30043df8b420fcc1ef427b8e321c5c2d1827b24d2020c1004045808a08e2946c13703a528263958a08a45748ac4ff528b84c20bbc12d5213829605cc909521d8e1a1c1490e528984c209640259244a50f468400c4f518e321c5c9378f5104994a1612c803123a94a0e0848454a473492c24d519d82523c3a458c2b324720d02452c65f060e4562450c0452339226e018806e9123226c448830b0612228244dc8b111360c14452528183d2145a02cc3c100b1431630890c4a44f0c3491348c3918a0c1c4614a098e3e2822475c8eb11e146364fd894f139a26941a5918c8daf138c36b51a18e321c5c08091a0a32306848c8527f845202d420e80e6a4fb0bf41278300a4d3021c934527b82ae12e293cc1051c710e1e3958386a4ef135c4fb5027a04e29aa93ac0ff02750d361a68928a4e702d42014a078e521cac50351598e564562938c0b100b149be0299244a4db27b4521830b11e549ae10b820b04222312830d061072d49a62d1827aa4cf152c90352658a9a481a931c56b078d455e0f59156a4b3149492c4a03802600341208e4300b106ce4cc81410f6a06cc0878a02a2ab45544cb88f10f6a28fa8f3d1e7097148660f59218a3cf1c4c8f38bd891cb23941028936a4c31cac3978a42a4bf27b44f5840d13e549762a49206a4b71c6438687170e0a446c90392598a4e177a4ebc18f031a275a92bc4dd14b9495629f914aa4a71c343898627088e0062909c14902ea484a922c7190e1a1c5c3829244a4a316841f15213a486484a927c7190e2e493603e807b04013ebe38c8717053e0a847d74e858e321c5c916896b1d09492e02883caa493168c13b5247810e0802922cf110499488e72092230031490e2b1856d04bd490610c8129063e3c6c0e7806b00ce3f9290ac31f0b9a173c2e88713044201b490a8fa3229e41840a591f31ca2062424d923f826212c290ac06d063e173c2e992150be6098291ec1bd01414856036831f1e9a02c490a4ffd83d23ff291dc2b3127a48e60f982fca46f168475c5235a0820932919c037014248c600b813aa42f07ac90b522f86320e42916c5a304e92ca640f87d08d0b2ca4342522b89ba27da914c04902b123ae20688eaa3cf479c24d514786c20aec8a352278e26418473f8157221647cc24d51678ad6459a8a7c31504c13996732914ea44b04b40505223823a06228f4c30f23d1488610a840f0a21487e296852f0bbd21c61b38ede82c7043c107835909ca21c43e687d10eee1dfc0b151d18282197c8e8521d8caa1bb2895c33f22560d0290dc1a104ed48660fd80e8a42f07ec073439583d20e5290ac24d04ad484e126825ea4230534258520f821e4742906c5990b71482e0cc836105660d02904c65521e106d62d190d882c706d40b152078ac61632902c5990b7543e62ec90f8a4070aec1a052018e3e18b43414f599eb205828ffc7190e2e396409d51fd833224f28fac30d047647d28fdc70d0e2610fc3218626a3f3110c26451f7806e04ea8fac2b705f547ae3828713064247aa8f9c6250a6147c618c8369072147be15b82fca3db0c3c7d151eb8c7a1a828f4c2b71f45479e21f84ba92db1974342496992d225b28f2c19b0399478e18f8260a3c3473430051df818208024b5c08304ed25a64b5862d12d13b5e11882588daf3b5c36b51dd8972475c25d51db81e608d28ecc4710935475e21e90aea3ab012c037515f8642457a8e9c30d238d217618c885ca3a32ca434151cf865e09d28e6c5d10849472e0488918a393005c00a80c0a38f0acc73f51c586ce3f4a8e1c05b04b5435e02183bb21ae01728e0c35d05860b728dfc3690b7946f68cf80a09ea71efc7a99068a377086c28147d589c60d643ea51b9861a0b828dbc2110bcd20763898705103946d611d830d04b146ce159893c85cf0504173474d80ba1d6c3a64f7184160d3c7b851b1899e13240cf8452a35f1cb428851ad864209820d9c2050366058a8d5c31922a53ebe7d782009f9f15747e751a9805e0e82782c0431e0a422a8d3c2dd05720dba8d2ce5902b1468e32f83090d09179e39685e70a2146860828200a33f02d403e80810a0645e42015055a0aa12ea8cec5610779466e0d2819d08a945d618b824c97eb055c17f423788e20e9a0efc01500dd0766010802f17e906ee2b08236837303848ba80e482d306e40eb81ba82cb05a40ec8164836b077c0da5199879602ec151519791d227848cac30b1435464e29385251e773b7479d5191833a38e28c7c32f05b94636395814107dd462e39583ee9e773cec07343ef841e0fba8b5c07d22d54626040809ca30f00d403751858092126a529ca530b5e295a8c1c5af13fd46062d78a1ca2ff0c34126517d834a0d128bdc03922c93b3676680628f6b1cac10787b49f5f07d47d782a2a2f3015424a83cca2ef086c21180e8a2eb08a4211517388aa126a8b8c72922df08442885071801a41c28b6c1c9013d45ae0e08098a2d300348b2516787ee015c1e5516580fa0704050513b801e44ea8b1c0431f5945861658e7e8f6b41a43da8386a2bf1c14389864d0b121a828aec7990fd63a5a7d7c331010e3eba8adc33104f145661c38c119822) (ReplayFast.packedGroup 6 0x15b48a14e958a76010c74a492b9c660a0471a44878286121a488c92b12213db64408f7e99b7496490248eb91d623ca1c3c387143122067b68880912701e44494c3f99b60a0c61f4f419e82431a957cc3b192e06b467752ad844e0da41c952ab8aa24812954cd1d1942119469452a78a8634b2794c0f308c63ca2950c2e105da0b7a94dc5451b794a4e17982d8a52336f42368cbaa4eb11d493a4e7d9cfa15142a38d8aa51f339c8b18ce4a5074a0c7925289996232dc65690cf19694a0e232846d1b0542560089094a4d7183c31a524f8fde0f4a921cc0517ca0a045f952279b4e0a046a3521d8caa48726cdcd9307d6366a912cd4d1af209f4678521d8c9212ea90ad2191ffa03a4281924aa42712ec258814d0935479e329864117b147662ea8eb324e5464e79681a6a31b010474a514f853e492274ac0211d2a08ba766cecb00463b327b5c043008234d2312c625250526ee2a0822e926f14fc6864911937624da0c5c9111ed6174c0c5914f0b0e479a7b5c58b1ed5062e0c5870d0e0a464c493891183161c3438291d9231a01b4488514f80da0c7c921822104be484c8a7919d244a44e47a851fb99d60a34630518da31a47ec32986411de948462f28a18a3430a148d04911831624428e8ccf11a9a0a046dc49118e1a1c14374891123a146360c5918d0e1a1c148ec52099a820a0467251ff99ce0a046a1518da3f6499c0c592090e1a1c1425b86ef12220b3473f9288937346344dc8930a3f71c14386818b0dd1476632486e8850b0a146a7827d19e54746933826091cb4a3c47251a19a7e35ec1408ce2a327464c25d49118e1a1c1448851938caa1ba25fcc72d17f126ee1a789ba949f135c527518d86aa0d244945155841222927e0d21103113de608788fc9ea70d8c1a14a838976275e8ec84b8919f0c248e848c39186233a472d26b11c926e61a789b88e2f1c6438b89b3a0ae1142461c30b118526ae10b895b841e23c2430c545035a43aa0c5c8610ba61774059818b00da3d348f18423095e49720c5c59910c2174c94d818a92471cbc1c541b3893612e20c5c8610b32174c2dd8549236a457c0c580b30bba1c148d581b913c2286c94981b3053e093c41841b38b3221842e985bb22be17740c580b3037206cc38291ab00b615248da85ad0b8627849478a1b2526285c395838b0f9e216c3298259231a22041c3c40d141d06ce43085d30bba062c05981b900d201942cc85bb0a9246d4329915f0a521c148d585ad0452464c20581b306c60e1c14f824f232e20c2463cc670cfe31aa418cc571a7a09fc67043878ba6177405981b900b6170c8a2825906063ebc09e88c713c106ce386921d23fe0b7c8d08f14831721842e985990b763de406d88610ba61774211840b01661c148d585ad0b86457c32985510a9246d4130825b060608c40c5921d068e0b4424e8483085e06cc4f788e113163d4c4f341b383663f044ad87cd0f9e1edc42d8881150620c44d941b3a5221cac1c387cd0f9e206c42d85eb11e61ed43df89aa8317037420585991d72023c2d6870d0b864a941a38363031607cc26781b303ae275c4f083850f9e216c49149d793ae2512491c72b0bd62862440c72f0bd5062e04787190e2e170c100818b036727840d98a43110225120d9d2910e560e1c3e7885b0bd623cc3da81b312453de643085d30e0a46ac2cc8f7900d203648aa85bb00b6457c2a480a1236a493c4f0813d14364a3c39592930716285c3e688e90eee41728aacf7901b21c1428b4f798b32218405985d30e0a46ac34d80e9040616ec2ee85d322be194c2a4826104b646d41818231254a0d1c4f08a1b070a1f348aa87b711d241a44cb8993933210344c9486190c217bc2da8f6b1ef2479e49392149ef33de48f388610be23fac2f78f6b0975479e1b6921c9ef321842f78f6b0b6a17c42e885cf1ef244c495091fb242e479a8fdd2a110c217442e78f790b6a01a403285ef1ed6166406c80a1002e493c5ec92a7097647ec25c9227251147ee18682c523f60562953c5b517b21904952c70d0e0a1bb2951c35507094a8643085f10e0a4a7e1148516907320e465a4f7990c217bc2f88f7890c31664430806d23c648ee2a485ba90c321841b685990e1a1c1491d85ba9f033e0475448c7918e25445338f071101231e395929107161f343e7877710b6059c2f5890090c3231c38291ab0b3216ec92c915f083a21844f048c78b32231c94dc5bb06da1c34382923b8ca61bb2463c599118e457c2dd51bd81fa04ea463c8c70e0a46ac4f048c78b3216ec2a48f7900d2016c92c85250e0a46ac2e18713237a4a3c50d929b2512096491d8231118e1f24761896f137a4a761328296a537286c395928f06060c341c587cd0eee4a6c4c888e9028241728c6c3030e1a1c143768363231a23ca94dc72b07161f343bb88f11fc2265a8dec71924fe08a48de4f7984b60984072830d208249127b5c7050e260c8494c485f8e5a3daa285c85f0a151df640d877c919b085c3988f7890c3102c2d685c3251e286c39588611f02231e395838b07120c2c1aa88c690c31cac53085eb10c21f4c1c5838906160d54466492b86aa0d2449552998c921a8294bcf6d1efd47be93a8626921b0c34486490b861a055c5fa91ef12154a564ba826513854a4e185830711ad486e796921b1e1148960c4924f2449)) (q (ReplayFast.packedGroup 6 0x14dc9a688010fb24d2a3f8c4f709f228c220bd331035a1fd441284e88007000c3f88416a27f166c2ce84c8958b164c58447ff8b3a14c23f8c7f108b23e523f8c4f514224d1c24e8a16882f000c6688b65177a4d443f8841710261e4c2c98b108fe3116423583ab00762bb220bcb65267a2ee42388a1080072d140018b60879f00a499887ef0739000e6688b6509f613d4205935b0006105c20a80c30bc216ec2c7852f0b3a1fc404f8ef3079d1fc627b84f51fd64b0452e43cf8a6e13ec27b8ac1079e1fc43f187e50fae4d12001c53709f613dc3ff88010e961f8c3ec9063073a3b2c73d83990036000c014846708c20f449ae85bb174644fc9a18ac4a27f3dbc0408eb9227e02729a1d343157e2a3c2969048a6bb14bc2ce8ba1172238fc571535b96ca14dc66884fb09ee13d42df85bd0b1e14bc2ce85e1082a1ffc400874b0fc61f6483183cf1cf60e645c88ae308c238fc5d04a8189f613dc03c859707ad274e27c84f513a60d4454053598b7616fc2e887350d661c6c9abc66b21914d461d48f5f135e0e94547823326814c869999321266d4d062388aa6900f179427d84f5100e1052668d34116ca33449a853558e7617f2668c54d0aa233449ab840b0c0217949aa53578aa22d829aac4f909ea28d451e849d1f614d4e00a813aa63b38fc5dc4cd18aa215342058cd11622179427d84f526393346294935326aa0e9c008803519a22a3c56284530b261e243a59063091a2afa9aac551159a13dc27c845926aa202499e8ac5142610f450a53558bca13ec27a87ff08294d4e2a8828d16c14d469a0854d16b92de61458b78a6834d045a24807900e4d3e3c98592a69b13ec27a85e508294d2e891839908ce2c229a4c4fb09f228829a3c4f914254d168318e7b073211849a1533189f613dc9985343958a2ac471f8abea6832ab457b533789ee13d499b533f88c20e7c77b933d89ee13e430784329023204473a533b81b2140a87dc4f709f2183c22e933b21f610ca99dc4f709ea1b2c22e84e6a673020400c53378d96139a99ac07b0102394a999c4fb09ee16441e7475f80ba1d7c403506389f613e4831533180ea0f42997cef726494cb624f8f02a65711641d35329835a4c9487d84e8a64f06b4274532589ee13e40798434a6470f44990c7e310414c7e07f8018a63b28645078a170e823a0298dc043076d46be23e83ac855f184c15743d58b220f527f7d1af1fde122a207c8b3142e103c5075319a45a2a5c729531786fe19a438d42e98cb61c4c174823105514bc62e992cc9eb31d047bb842125e23a4471d869b22323d6486650c38116430a98ac41f0166399c310c0570c414c4e1b686f0a623199c3504e219c420932310c57307951876310861d0e354c3e335871b0c42126a986c3191d59341e22e8d06a617118468e5029866640a2984c55107514c1e8638e5d016e0a9a925ce510ace492c02b8e66a60b185c30a871aa6070d5c1c45221824604d479e4f0d815a3c32727c7cd0fa2206c41a89152442422c7278848a60315242c652ff8cca198c298431d8e7e0c7474e52fd8e763d0c33186390d411a0e0a1865d0e560e2c3e68777103621bc87f87bf08ca1a0a97bcf6912451cb639692f6a5f70f6c20452f98e661ba297bc2150826144297ac30b1d5144fe10d841f016a44fc07352f38436073289fd13f083e02d44c385d11ca61cd4301860520ea159c82484fea27f107c05a913e80c7126402a83cc80c3018c0008060a5e302cc87752ef8a9a0eaa931c3c724c64bb62b7871aa5d7446c2c652e98ad2095a973cbc70552177493152e580323cf402582a88f47084c1c445eb8b8e17ac3d1829a8f5713ec1bc85cb0f560a6a442c885019939be0a58188822300ac1178e6f0221255e4ab8018a5af4b5c20052e38c32113a970cd811b4611a465952df84ae15a42c652dd8a5a16327c9cf9301a14b6e296924aa56f4adc6c28db708da32da96cc4691b052f162928bc4a5af0f340288e52a5ab36b46c3846319713046608838aa5a736146d58463196d4b4601d83a6a0671c3438085fe9f031cac3d2c2171f010cb638687010c05075e1a482650e5e171c0eb829903b6078481941d78f4a3b0c3de87c9065a075c7bf52cf8b06161c75f52cd8b161cec30241198a8e118c0798a88822704640028112a20f441c0f68e669b7f03cc0788dbea597158c83f52c9835a06c465552c78aa216da505c72d0e46282a6a6ca4113d60d644a04c6798ce09fc6a650eb8a8a43aa8a1c5a322854aae2f892aaa58b1cdc28b49378b5a24da504c72914113d4e35a8f52940f1c9c50352c38d66133a92ec5ef24b947c639c91f0a3eb19b48fa42e786120b9a192c5cb06493e2e2d18f8a930719ac4c151e98cda47a28a3c6b9228d4b063598f8c97eb19cc5fa51338b4244ca8c2c04d23093d6601880db1eb12fe65fc91aea57f0fdc88552bd85b21b9c16e4f599fd6028271ac2111eb138ce06d8600925738cc4958e3504fe31a24e7c04d221525464e7834f12a14aee2a889aea573059c7b48384a507139c3edc8230fb5315604484c3034d2ab62a38aac987f30fc13e828918a93d2e0d681170012024a792c543005a11b47a5863690734a0c41c8f24a56f4adc65e846719594ade23584691b154ad62f980e4a56717c407252b181660382285c72d0a1522064408922a287) (q (ReplayFast.packedGroup 6 0x1a9c352883ca7bb1ad490553db8e161bb29ecc20f12454f5e1838ea8a7ab1f443b48814a7a7062c9bc53d18ba217fa9e7cd3d19c20a046b453cd828643fa9e5c0b326e53a763a18e9ca0330d8480c53c98e82108430153c78d6a1bb2847c423085a3fb605a84089dc309dc49545ed8e5e17b218dc31b1dc121a60488fec8f6707e438d42af8a86184415787b310d2423a3d7c66905f51d4e1728753055d1e5e3ca80448ea71ebc3cb804487331d4c1cc443b89f213dc21d53c583163dea9b3c2b305f60be43859366a293452402f40458ac201127acc6550de10e4e2e98f5886d708741b5839290bf171442f43958e720d7c1ca8f08a78707cc0f581cea783174420046f3817e1bca9dfc2190252073a2c0c5250a5a160482c53bd832a04840e753bb9f624b440e6518fa31e0b829dcc219207d479610c91e4a217406c88582a8a76f1c6c26093b2a76b0fc486353b38c3a11529d4d3a905fd4ec622c84baa75f107c30053ad8e6a2c3a9d5c48d09054ea62b7867320894e9e36f8b0ea74b02d420f80e69de3138c1058ef0a747169c13b53a18ade199c822539f8db616da9cec4c10905273e2e889cea73716642cd871aa3bf49348ef53838ba64e0a7f1c29d1fc642d29cccef50a62167c15353979fca086c10080e7012a390a9cac5990b3e3dea9c9c61908a90f7605c83dc8c8b18e43228530a72308a4073538fa03639729c6c02907394e2e39d900ca6fb167c9be5389a1ea0b6277dc02d07390d9e1b38efaa70f02d405783e2a70b14e42af8b76a7071cd43025381a23202829bfc7030e2618129bed0b504ea020c15443dd87ba394a9bdcee902254de605982a8a1a343441d347fb816a174420f8e528913167c87943ed8cba050c20885c501520fb43fd848890f321e4679828918d13be677c911ea6ef0fc431053758a5a14a42c64371a15a0fc41d4800d001e0dc41e5537384760aa27c9c21306aa02447c95371860a220298cc5d10782101a416c27301724c62195c18d105a20bc3dd877b1ee20a1c1954fe1860a3f829b7c5490bee16da7ebc467224d14062808fd6a6db187c161536b8a5216da9b4c54f0b75067e0cf844509954976129925d05514c7e10d81ce81a300cc98f40cb8196076c068478386ee05043c1536783e60d029b2c725031e13747f653638e860e42901c6b92405491e3a19152871f0d7418c838e9ff309cc041924682cb05941078ff8855f03dc15753618b3a0f92341c20f0d054d7e2c285890a6146968d28200a6bb1c2c24d535b8c5a377a9acc35706922742953c539254d493e1f5924ea6a314941e6534d8a56149c2c6534b87021d042e9871aa69319a417e5343856a0be282ecfe5039541665ec85fe9c9f0fc48a6472d8f9a21bc40d87770616085c3968729122a050c4b6905920ba14dc0218e4ea5934b2461681af18b14ce64a48a5709c62942039c0730e914a062fb85bca49f493c89150938a8a424c9355083806e420a907c0f308ca43de3078438a14315447e150118e8617fa396c72d1d56248a325c19b043e073a31dc64b0c7614c2806cbd90c0927161668e7e8e8b159c1e341e5834627120eec0312671000e27a8a170006079439e8745268e129431486fd03ba1bdc50d89e1232e42826fbc227071d1a16342840683cb079499f4cd1931a14c41ec84ce83cb4d1c24e81e5142130462a785be94df069435f834083cb07949a34a498ace4112518c54f0a9617f20f2d33f1462000c25184a508163e3c31486fd03ba079437b822b232e24ec90788e89463128c50d49f78a9619623ffc54f0ffd214610d8df689e726bc0724003800613dc27a84f3146d1a160fd849a8a4307d426844f38a421a1400189f7146233442798850946313e427a840b0802123451949f78a421a1420584c909961c3480649f38ace126a290c0030a4123f627b84f5146d13ce22490f88007000c27b84f914621a1420584f3202243da279d3490007128c3428cd1081627cc39b800313ee13cc94092c289e713ec27b84f3149210047298493077e07fc75f871a800723f4668849d000629bc5b249f7a4ba43c24f9c8fd09462d9450d862d1439263635b86bb0a6123f625184a5093a000c205822b11f9240e2e88e5291fb28b437e81dd0dee23b460889e48d0b4d1c99f849d094a128c205822b19a20e940018b65142248c447e8685143523f627d84f709e623f447c890307b218b448287370d66145c37481ef26b11a1627d84f70d0a0c2418589f313ee26341ec890aa67f13d450b4c1186163042918c46d08d62e12485c67312151a1637e81dd03ca1bdc3424a77816a101a537cbbb08ce11ac5c48aeb144700ec1d548558a864cfa428c4f909ea28ca403c08907c9201627d84f709ea29dc24e8a6e9007003c91848018aca19ac29847d989ea28a2290c4fb09ea288a28ec49d146d10560768a888007147400185e516ca13ec27a85210fb211642388bb5267a202c40084148fb31474290800319a22f749a18aa88a43000c2f28b6519a213ec27a8521100e10544018825266e116423583ab00762b42290ccd116ca148422c846b17ba0eac01d8a908a432d9429b80030bca1b2c99b8825104e215443385b10a4218d228ecb6500061f645c28b6500061b2c2f2853709f613d420a8801100a2144425851d0b614d1601c808101354d0e4038b088fb3) (ReplayFast.packedGroup 6 0x7bc0ff80e6a8a7263426454518e061c4c301544f802a042c0a3889aa89b04040ac544ba89601240a5806ea897452417f85650b19512638884cea3ff47fc6ca4d4b99de352c1408db4a88f1514894501da03a35a293cd2791c7204041005445992e30b41468cba9c5f339c1468c5c80130a347178c5f18c60024632542b83160dba604cc6119d609fc6a344c5898a1eca41fc33b04f11dae4c684ce8a4703cc0d6802518121dac08b41a199ea33a46798cef19da002629e8591097e183c41f85230fe6203c00441778342067400c416b806e05ac0bb911b2856026c0de8e9aa88742fc820544189e618047ae8fb301c913ce60c855109e550fe20f8e689f5307b47d4543d86fe052c100543b8e76162c7a7529d8b8e4a72755d1711d564bd2a1cc11d025a3cf2290c3d90d7614842045437861e46727e2c26d03423f1415354358aa24e62a15d11b006e046c04d51a98a8e46a2029c053009e0802a14c1f51d8e38ac2ea8406a83700940d68e74a7d30cd41004ee988da29f2415c46d10563ba49f353bf837a08021afc6b506be1bb29dcc9491d454ede36f85bea767021c1005181a3022862830c30d20c10f861f183e10b4a13329cdc0dd05d5185e32c92dd0c2a185c2f985fb0e354b7696e865883e307c4a15405583e201529cbc1f1285115ae0f8856aa6db07c4a0d52ed83e24bb2850c1f1214138de0f88e36a62f07c49f4469383e21a4a7f1c1f11fc5477e0f891dea61f07c49cd530583e24eda975c1f1276549de0f893b8a4c707c49cb51a583e24692303c1f10c0d06160f881849ff307c47fc525783e24db24d9c1f1136549360f8930ea2a307c4975511b83e2493230ec1f10c3944160f89304a1ef07c49314e2183e23882870c1f1262d42fe0f89104a0bf07c488d505783e242fa30fc1f10c3d40fe0f8903e85d707c41754fff83e2415a7eac1f11ffd3e260f88fd49d3707c474d487d83e221f2788c1f11e211a360f8868c94cb07c45324e6d83e239b273bc1f11ced3a960f88ea4911b07c44464e5f83e2397a72cc1f11cb11c6e0f8871a840307c4100475f83e218748a8441987d6010c3af84189e8f07c402a83ca9e2f0cbc15990e0982b0fac5074b078a862c1a609c317062a12e25acc01704f107c60f88b5898131f8c4048c0894bf008484943e7982a0f9a1eac02d022e3ba41cd400987aa002487b49a38a8a3d1a1a6c34d128d1c3e73d802d18251c1e18289a283e3417c0f8870e83f349dc49941f19e2e07c40fc8a5f0e0e50ba26aca1d09aa285278bc70f03f24efc52fca1d09aa3e22387c93b09ae3e22383c70f0e0e0db409b86ed0c923c5a527d257129325244a984d51295252626b84e314bd134e26984e1149d134e4a584d3129150ce29785290b7550c62a885baa85f0db40e7509b801a426a8e1c4550c321abc37644fd86fa13f439b86b50ad53a2e1d383a5001a3a2a7e8c0a91fa1229610787b5114a0504118857723863d421a6c34d1261271616989c4a85b193431e8530a8570dec3a1861c823f02e405e811ea85300c444d801901b24932a13c0f308c610daa12c4711e05508e16182c517a550863c489ba9f6b0a6437d8fb49c8b0244722541f82824ae2884c31f00dd015602a9108a83b02444c2541b9ffe0732a0ccfe50399505e04585a904ed50560cc8365263d504e1a488cca82341d41f285a50ddd503e10c8f1d039550366e68dcb08b6371aa05c0bd003150261aa8f74a14316742a885670752003400783cb079a0f941fe8801131a39dc38d858d0e664282000c001000e0452a03c037247b01f491e54058e261c1435052ed8a6221f42c6515da2ba01122b5c56b25d94ae610792b8a8071c3430247b383ee1eca36bc20b0dad17b62e385eca6cb0d649b252cb8d661ba27d7c54b25953a167d78e84a63302f498c53738ba64dca7ebc5431fad4a9e2a392a6a80314ec89453ff88f640ea9a5c4fd26954d0e0a7934294171cc450551d980fe40a21eec5d507b92b960018ae4969f000c5a74b8180062e02552c00315492ebe0018bae975b000c5d64b1980062c625b4c00316d12dce0018b729657000c5954b0380062c0a561c00315852ec60018bb0973f000c5cf4bab80062eaa5c9c00317253d2e0128f4a8daf1c8c36b518ba3b229da461c38311853a162d18e849ea30c2c8c543b38c320eca2b6c56d1ea11ed618287b4a44f489c67553fd8a7e16c29fdc0b51ca54fe620d8feaa7ef314c13e8c3aa7eb089428b53f38e4614429dfc36d277d4fc624983cca7df02d41bf81570ce649f4281927900fa039a7b3c21f0399298e13285c71ece17a2526ca63149a1034533518d8a8e46329f6c48d178d0cf61a0833d0b4e43627bec0b51ef9205e4b6881712291a4e34486930e354fae0408fa09c6f2cc406d888d0092011c71b53e98be217e498252579482495c4a052c988d2118c6ec4f398a8e14e46784dc39c12184c6e14cc3a5923ce263acc751bca06b466152f78e7617fa457c20b0412081c457488f911e0e1287fc5490b6d427e10792f721fd270630789c1213d4f9e2a1839e8f4b1cc43d24bf797ee0e229f2c73b0b161a829f1c73d0a2d4f8698884b2a7bf171c9ef52998e664a62449c7e311254f7e118829a8eab0dcc0c78754a29319a417f483d80464522353c6b50e6e0d948fe821f03321bb416781ce8d4b))))) (q (q (q (ReplayFast.packedGroup 6 0x5636a9f95891ced562e12893791d4e3d742c3956105a60b44967873525963f24a1f871b1d933b242d58800ab132004339824d04de3dda862c12500311ec686287b113b54ede73b930f276d402638a837d03fa126c23a900908e60b72ac3d4e12a6953b6a768ff8ab0b3f6ca778ec1015e0802335c7350cd61c6a735c2591cfe39aaac1c2c506895606302871b01be53d41005535aa6a0802a6fc37d00d201b430280df01ae107c21084b92aee4644046820117ae53d4750464d8c7612ca31ec73b0c9a18f432494df20b155fe7f481cc9e8b3d143508669049955f604a8fe68a0712e4113837b2242485ca40850311b644c4492849aaae3169cab8557b812a533aabcd009090555de8c885c1040145f635f917caa2f071ca8b5575a2360282ab6c37f03e607ec90b9263206255b2a7cc01329f155ce24984b88cd715ac1e6866b1e8555c61998274aadf1874229556d868a0dbaab5c5c1097155a633893a70795559e0f781ff01c15596ab08b0f2a7e0d12ab1c36304b62c3caab824caac30dbc8929246a8071c04a01555f892a554aaaec0550799556e8ec83312aa95566aa9911b034d555e1868260aaab3c44710554f961607b4aa7555381ba035410054f18e8e53c2aa8cb0b227244b410d954f92d614ac710543983da50e472a554d8cda1c6aa59c0132965552e1b7832f23d9552601e8018aa8f49ec10055458cd20c4494c55438e664382aa0c673097154fe2cd953d8d7214c2a7dd0b5001e01bc06f94faa9670034a5950c98a024322a9dcf172a315416294854f2a094f869f084baaa730e4c97884baa3df23a4842d08513c1283616b91ee91cf239c5065537a17a120c24784b8aa6b53d438d5067931627bc83388e0a1830c7c86055338aa24332a98c6271ffe10fc0ac552f8a020d8ca7d552d8a2a1274a7b552b896e145424b8200aa531b7c1999124888f18742414441870209b419980190e36042c22084470ce9549e35e8530aa4b14aca8555238c3a54867ff8452aa3f0cc40e0836e8ce315ac1e5466d8ce219b4298551d931a546e0f284ceaa3309e429782c2aa2f427404e8159223545be2d2871a9c6b38d48b75515a9e612e2a89c26f0a61544603480a084e300e4138550f924a042aa86cfe721e6542e2978674aa130e0413783310a6208042808158aa0f50b42cd8692a92f0a741369496aa0b0b7478b82c3002e42d2a81c6750e350a969be82a4aa03167c29854ff8a0212e2a7ecf7b016608f411f826d1e2e38e409282dca9f70e0414e94ef216a0804a7cc01702b153de10084b7234a05647ff8482a9eb125c25c54f3870209e42e094eca9e30ccc38d54ef8662021c85a54ed8662080234ec6df0dca1c6a347c68f0d3a1c6aa75d2cf0ddd451e2fd80d501ba1c6c05086750b8240fa2ebc5d71dea451c13c54e983164832a73c1ef03fe03a2a60d30f0b72062ca6054e5a43a12ec49281250905030604180c0a9c72fd425c54e183e646447fc54dfa61e16faa6ed2990b79536e71c88db011951be74d946f00dd536638487190bfd535e10f94d6a7574eac25c54d789724eac25d4c0f981e045aa6ad1910685534e01185391e093af675e85bea9a34d644f041b3924a06caa67cfe70971533639d942d25fe1a82a65c091126153260b781790401531e09088daa98b1bb438585751d7d52dea5b870b25310cf603f833d04e5530e04490c6931f50144ac48e7931e0c2447354c1a93216e21eac46907a952fe11881930c3e0bd4a5ed30f0a613b1e04083e3014214ac76394b8a9770c144d254b98462064c1008e431c4152de32487330dd552d628a8e9aa967005497254b183ea07b40e754afa89a0b7aa46c70b0e021a8291ed119291a24c288cc35706aa251a7f1c0b31fc64e624aac09d2282028249ac93506ae0d544aa4fe38ba63ddc7fe8f890911281606e923c848f02cc1c08097033247f481f824700a61704720944c926b28141ad8934833b174c88c803125ca0e042448fe3033a040412983410e021812a56ce591e2952ae0268621221552a688294278c3e0b7a77bcef7284d529e2dd93830b7d48f601b939b247a014aa52c46314f9528e0ac8200a943153ca3485bea93f14047a154698b6a1cd498b86db28d152762a885be96ef15745bb549b87020a7c2b4858d29334bfc53254979c8249daa4ac6e122094d3e29d908b269e2132a49c039013952461268e2103324102a47c01f21bd52361ad89f0a91712541e44b778a722ddaa44c55f0a7615f442687932151521e186907aa90b2c3c8985483961e093276cced90b79520611380e6a8ff0bb483d547d8062012c15f547ba276224e0b9818304010afe86c807f0a560afc139475992ca234c185897880bb008c02e88930eb151e62fa80d900624534524849509261fec281930f1c563dbaa3bd43d1c412b5656a84baa07b40f41a154758b36397a59bc549166e1632a39cf11049951c699a809ca8df05cca36d11b013951ae35a8f111e8551a67888530857f0064126819d057e0cf2a33c00d006e39bc12654659fca0802648c6cb0da235f2624cc91189614d46244c918a76150464854638e66518675f86e8a8bb148ca2e945e8a4733a46778ced0a4630eaa2fcdb51b3a31a42918daea8bb15041468a8901e6318a8fdd1fb1b4d516e0f284cca8b333ac63082891ae5515e0c58a64a8ab) (ReplayFast.packedGroup 6 0x39ac0ab8673249a42bca5f82010e363d0c82a91911dc91e761188193049a4e9ca394779801209541299247124e0954ae288308883002449543938a7214d46c4438591b644b2174cd3d1ad20a1c62b4291a3de2822046c06900ca3fa40468ec480130d1c13180090b5a3b04a778441011e40c48ec829101663ccc1c9823b0f3a1e843cf87b7106a1f3c3bc88cb030a3ccc181823101660d1c1748ebb01d2080c1c2906685d3174c1c980b3081617e4aa9871b027a0ba446b899722e2266a465c009088240c41c987790166232c7a689d78bee0982465c441001240c41c9877904c2110400490311e660e4c11e823f09123b042c3958d09711de681880b300fe167c036806901b25452220c0090b3e53bc465877913ae03948ab92b3084217e471d80b31e6608fc11d823d225a54a416882c51d225274892803d088212ea748c5f91d823a16a7f8f429c7703942fc85f71d823f6cab88013061a313ea39825a93af00242cf88cb0ef2093c799896b04aa275ca40805b061a313a717c02d192d313e181834714132644474941f13c1275e2cf896b21de55c4a778ec10bf217c4ac048cb80da08847d29157016656123bcc8cb04c2232c004859f00ca1de40598f330ba64dcc11f89d72706039c10d956104da529c71c9505024a54e24ebc0090ef2174c2cf8f331d82528406f85f9047e02cc9b9839300ca232c4eb90cd2a0a3964504813727c1282679985d300d25584a7e813a93af174c76086df2a5e3d0a3bcc0651196002412c859f239e55c476082f7242e1de44aac24d275a51ca3bcc2fd0ef21c0c3898e3a85ef55c476085f90be2037ca39871b05ee5612465c0090b3e3b042c385831e9217d42f7853101ca3eac12993792ae225ac28090ef097100264aa831f00123ccc4aa82510c020e04465823d0166037403f823f0726533c9b985d320220b1416983810bfe1cd4a8f820112424764892938104de00e42aa85312a62415a4aac0091e66232c4eb826100123ccc46589d723b208f411f80b326e6174c1c983810b0e25541108f4d05d63d7c2fd8fc12b761c6a4aac0091e66161c46589d723b201fc11f8a091d22450439a956104de0cbc29885d307260e044aa803705ba190c82b4a099196476403f80091e6608f411f80b326e6174c1c080dd0bf61c6c50483612a1928262fd80090702232c799823d01664e6c06e858726e6476403f823f0ba60e4c84a95092a76558490e82dc93af094c71948cb80123ccc11e80b30ba60e4c7d288cb04a2093c30089210bfe455c89c912d09764c5439a912505a20b1413689d72a1e5522465d247001202cc7d293730f5347bc80e4009ab5200243d4831f1d4e0cbc86c852b1e32088403688cb1242097c7d1949091973a9c1b0836306624364293852b1e32088403682572a961c0caad47a980120c7c7d5400980121804210840b0f520c0c8324561890a016c06b80df040204f42488c4f204e25244658a0907de27e2004c7a90606505cab88009036a3a9c9e4833106c20d8c2b04d598a824a6a3d8ccdf19da1ec467a4c4f9ab236dc3d88daa8ac3133c4f093b9142d00263d4825504a255c40729567256a10842fd871b05a20b4c25c8493091e12ec22c9417288a148ca2f8e2f051a00242b08c4e8f533a143d48e3304c141964f087a5142d1ea6742860108425364a0b8261203a12ec06b80df08b2538410087a90972055c2489445210a51723d4c601084212ec83284b908fe055c82d867f0f51544e06c95aa9d0b544cabb95c721de08a49e481fb1d09571eabb901d04a6571625c95c397ea47baabbc0691e3206d403f8ea701b2034c9e495770971544ea8995c1a32e4072a89c2570b06161c0da8ea727920cc41b095130971556e58581b51d4e0cc4301953d01ba554c17b955aa1cb446c87250698b0617bc2fb85490a62103c2ce8e528ef319b417e414182821de483455bf8a9216fa25ac5310a02111c25a41f186f607c48828482ab6f05f4adb515b810e456aadecf1d1cde5682387c46d0e1d3c5e16e8f1706dd56ee2508675088f441422355b985a654daadbc17f04ad56d618f8fa8ab67161c2c1870b259e54f41b755b183de07f40c4554baa960c7cad08256ab07560c1b755af8072120aad6c08704f156ae0698e591c7156a63a191aa926f150c2a389371a5d569e24a8408aa4f0d1435c9526ab4b020420455a382de55d2ad0c5691c413eae03682211f4a02bc0588fab244704b49115477863e0884036921929ce446c7a690831f51519e06a831f04ae08c4a33819322ca51daacfc31f04ae3884a338396ab3b4c3c2dd559b8a924c045e286e50dbe454208cc15f023156669a690d8ab2f4364913559585660dbaac9c3452855564614f8256ab1f03447e48ffeaacb19cc830549f8d721af49af53b7a1e229929cbc9270382072404a80972432510c25d8019124a042c1668482a01317dc84a85870b06162c771825304aa38e45fa93352262249c8209095097640242fa939729ea4eda771c5f50bee41042c3858329ce3ff4771937904ae40c4162949f2ac954f61be871b1d4a54f2a89c23103264104a898f7b049a055caa986030e6a471cab05513897608c40c9904123b201fc05080372a261cd4301871b29ea554aa89d561065e471c16e824d0c86544aa4fd2cf293d3b8e2fa85870b065634ab08ee3293d)) (q (ReplayFast.packedGroup 6 0x40c412a808d00121e7c41a8ed300da47ba41acce104fa34f23d8cceb04fa351a3cfcc191ae62cfc6718d311ada42a43c4874b0f3e45345898d6f077235c23cfd479130d0c9e1298f33052201b4004957723410a46148830d001201b476991970f3d0a4600487a1011a01b41938255049e0a423d0d03505074fdc144828319b10a46799877905ee167c4b580e704360a42326c523192d0a4602d8ed3247a0a422b0c62305b50c9e004806d0f3e3b4c8f7408d8012036c17b832708420c3404644219d8220d2046c0091da601b4193824f1e660c0c06d84210c9a02342b084bb206a1e8491e456181b60bdc2cd85bf0a9e14cc95d80d701be019403694e11fb63ef4100801706521afc19b8159090a12ec827849108b21ec42b082891782316a046c70b064e093c181800901b60bdc95d85f10bee035c06f8421083e102c0368ed30b6a3afc35a86b30aea4df45eb8bd5097640d4046895108b230fc4888f8114fa07e4677464d80123b4c0368327049e3ccc06d82f70bf217c406b80df08421934a6a84bb206a26e43d0c0df01b63fa4827464d80da561a193c00901b60bdc2fc85f10bee035c06f842100d2019403682590462064c1938f77272a08fc11d94a10c9a16fc29482e105b6199c72c833724ad1e7e6af8c5705123382333c2e1295a0b6a326c5f90be216d475f8e84864f002406d82f70bee09641188193083e18842fc85f1084201940368ed3064e090c31e864d261e1c6c2df86670976537c25c91d71dc9199e12c82310326035c06f806d29c2551a326c06d2a8118f62d985b51d7e5532193c23103260934a398b0f0d6a3ef4189d1ef10610bde43c8ce318b20a346bd40098012162c17b806d064e098217bc0090b1646b400482f70f86016c03480d901b6034c96687190c7a0c0c1a39165040204f447492b913c10bde004858b235a0bdc41a800906264b34190863d8e26162c31e94048627019417b88351eee0c4c00483210a071cec2c582591e8a1a2498794a085ef0c4c004873b0b16167c17b80e5242e3d6c9668065239e1c4c2e7927d049a41aa17bc0090b160bdc8d6443fa25e554217bc3130be253bc76080090e76019406f80d704020bdc18b824f1e6655c47ed871b002e0cb6333815885ef0c4c760800900ca17c4210859f0e76162c12c82f729424f8411d931129fa53ea189c0090e76162c49589591e9e173c9248013062609848ba825a862700242c589591256180421085a30e763d3c8e7832112b2173c39d858b1e9e263c735864c80130cb403691e3065a0c4c2c180091e9251da004c32d00da10fc7a680b10626539c110921922363ff42c180091eee3674381959e887f160c196806d04420c4c0048f7728cd0cb621f831300123ddc196826104b6140c7fe92190c021de4118819328862c3c8bf4503887e0cb412d831300123ddc21080d501ba140c2fc85f10f3e2c3c3d082612082558c892479f8462064c3cf4503887e0cb412d841f0c420c4c06e842100123ddc25c84bb0a0624941188193012a070404b85c12aa524961309125058a45f42b6ca4f1a95140e39a85ff0a0649148b4856c8a073f7c878432d865a0c4c60c843f1412539c9cb832d124e10fc18985ef1dc612e2196c43f1412140c2c1831300120cb490c94e71ffa367438187410e861cd425c95830436025c07492150936249446d4d9da4323ff4a739443065a489ca1f86030ce217348ff8eb9141e0fac6a28d9d050233a2504c5030626002421084b909760c6450485fb1eba17cc20f85f705a20b4c1628fc91c76070424184912aa538ee2c18587224a56cc8be8ec92a7928262f985f706da0d8cac545038a06491ca2091970881140e21f8257248e160c2c3831300123ddc2fb841f0842035406e85f30bf612e428195b30f4302540e080972971140e11881930e36200433985ab28e60034763443f80120c4c21f8503063201a41899165001210fc28180db2806034c06c8065124e1e8430287090e6a55ecac147a1924e034c06c805b0e32080493d87a0919701e42cb924e8f430d1c148450381b6034c06c806900ca491c12c82310326500c3008f7722ca08042818735161e0934179956c8a0708c40c994030c023ddc302879d24c60bccac9443f924e10fa220cce1155a358221fc25504a6538c034831322ca11042f785f504aa491c2c380d301b210fc2df859b2a6a47bc59d443f888217bc1898c190b061b9c25c84bb2012072421f444184aa00241298927279e491cae2431380123ddc220831300da3e9407280b10bee17e412d8261062a1e72189c4410a0603942fc84210bee559c959913900123ddc12d82610f3e2c3c3d08227062638823d0c0e508160d1c4f088cd142d1e7e36f8f111d091de639a818b0c09140e493879f0ef201a43d08fb70e26173c28147a180121e843bc879f2806448446585d1274a181410d87352b05232e3d080090f3e1de4a0188cb0881265e39a85b52019232e90b912105a20b14a87912100d2536c5eb905509991e860048831248e465a3cfc4410bf2107c0328009106a55a43cf92bb01be17c421087790f4120d65909037156d1e8616982d1049e1e8441a94df224920d625d84b9087e56e42ba47a185a255fa21fcf43087e120a3cfc0d701be11042f885f90842107c3bc806500123ddc12c82310c42064c3ce82430972) (ReplayFast.packedGroup 6 0x6e2434c35510d13b4e23990129d9b325c653827f18593b26160834099b333946c4828d18b50ee66738ce919a633ac1dc8cd89d8f20e45084ebb8be617ec3d94e6793fe138c49942498492399a748ca4711ee0c2c4f84e859eba098247fc70711fd041608282009cd705542594e438e761a8271dc4e314390d0e7fe83429c670aec19f4e27aaf20b7a6cec52f0b4e067438d49c98c3a514a1a5c34b139135e610888e292a714144a94d6f9ffe4baa4a9d33909be13844a94949a3f225226a2cf4d015e02c49118fa8931f16d439a8f431d7e140243ec1fd093519160c595428b03162c332873529b224842c0898f10fa19126a1ce51229a3e7269fc0df01ae0802046c7350462064c0464d31a1921c6a36bc3530dad3166a039138987f186416f4c11812a025c00c4bfd82aa55f25e0c20907152d7e38686ee95ab04840998018824f049c1c4412d825a047400c4ab7897219cc54145cd9fca1732332d2fd0cca4a62504c1931e21261e2b5955c92b311c488949558e021c342fe40e38452038a4a8c1d103a600cc7f2494d83ca132a493c1f72891249600b80890f3d0ce619c8105058524469ce907486030dfc721801904020414180480783ca201a3d5c0ad0f55232e1d892f2906b1cec9bf938b0a9e1a823fdce5902751e7e74d94a289b70acc8f644d389a6297452884db12991a0e18586828cdf441432c45758cde15d21ccd2a707311de60a18f508ccf31ac67a827f1aa118f662d8ce504fe35021a2c36f05660d1230dd23d033253422e6c17706dd165e292852d0cb10ee62cb83b887d70dbc162917c877301e41f59087077116662d382748acb169c38d45039abe33841458d68887f1cec2c089210bfe1a842e6942c883f154c1d4441980aa522c100433d956e2d7c1468af4864f04c496842bf942e287449d84e3142e3dd44f0427d98ae35a41478d5e83b348246c441b596422d7c1408af4833b159433a408d848618f202ec12921d9002604680090b1646b2004c1b500ba0c9c046825b0462064c0ce80091da6030c2f08c1904fa3ff490c9403057e0d0c4dc81d9043615cc90a42bfa8063b4c244903106824e0c281427d833a01741938c19036a023412d80090186178420f8621057e0766912833d04fa076215fc08d00ba0674193825b0bf2037406a85f1036a08c40c982bf00123b4c2cf84892062281418694a1047a106411f94271e85106603f8231032648f404b8ec5207e525ca5741d9a44a07646a18bf30a763c120dac05d064e023412d819d0012030c2f08ce3036a30643108d6d016a107c7be8f4d04522b52193c08d04b6067400480c30bc218049d791a101aa0374310807f229e17fc0da83271ebe00e429380a121b243cc11e903f1c4e040400c4327864e33c419ecbe519ce534c6724327851630146dc934f1b2906d66718d7917fa35bc29d80211e09017615f819d011a002476980c30bc2160c1288f33036a17dc60c90311ffa539c81e83270f6226e410d8f7d242a2c4c19e8cd317ca33646738ce919ca01041f5805c867b09f46a28d4317e6076420c432799c634c45fe918d1ad906d615f82511e66067404680091da646840da8ea7064e3ff490c8603067a1cd421f8503a47a0ae410d809711b640fa21fc0c31a6235ec5fe804124aa3d746b64327857e094479980092342067486c85a70a5e06d49e48ea700fe3c642c1808d01863d742fd8ea5064e10fc18a9540887f17ec7699147012e1bbc91e43279a6235ec5fe8d6d0082495215fc19d011a0024769826104ae161c2c1823103260afc2fb85f50bde3f8c7fe9031207a0c9c21f863d29a110fe28189b8864f306449242bf811a09842c38257033a002476991a100fe453c19386030e6a10fc2cc824104760afc04b923c8b3310fc8d0807f229e180c39a8ed3247a140e7fe82310326086c8a095a0887f338c7af8910864f023412b80092342067403f914f279208c40c982610b06161c06a80dd0bf628141938e6f048208ec86c8ea71d4a562425c4327811a06741308f5d04ae030c00491a10462064c06a8a05064e160c2c382310326035450285fb01ba01fc8a78ed305c20b6488285310b4e1c6c33a843f1fce025c00a9147058510fe820958913710c9e6718d5f1af62ff46b68cab0a82057c766419d811a002407282f70bee0984186808d00121e8417b80e50bee096c21f85e10186002404680e505ee17dc20f825b0c420674ab385f922723b4c148c9b9247a480ca35419d99c631646bc8d6f17fa14ec00e8f04811b02340ce83210b1638cc06d92cd0b32173ca0292fd18210676046832100120bdc046858b00ca09640ce92cd25e2485ca0292452692153c30d938a833b02342c5825900120bdc3d0859f08421cec034806501be035ca508503291a1a8411d86630ccd0236004808d05220c9c0ce824f0c023ccc818922518323b4c2f087790f3e27841ab8a1c8f3f338c69894891ad90676148808d064e180460c940301a60364034806500123b4c12c823103260674a6a879f24c63dbc3fd8621137235cc6718d6d1a7e35c44658d6e8f3f3ddc11881930c02500c4aa419d833a51f2193c29101a60364046806900ca01b40048ed30b0609541298f33064e40c460c879f06fe498caba81f3207a249441a8f0711d20c2c4f0492599c624465568d6c8f3f0c9c14882531e66))) (q (q (ReplayFast.packedGroup 6 0x115a637ccbf1b9a06b46374dd39bba374a90dc59f24363ef2a7ecf3f1e2929bea678a6f210d1e6e84e809f0f360b0aa7dcb590e351ec63d88d72a9df1cdc79b538fa71e505a150c2a112d53d4e7a982c2a9d736dc33f8db2921b052c336c66d121948ae20084030e0a53aa499d22b1265519e0ff87191ca527260f69466924f14b449389c8a9d3394c20185d90799510625483a4a5b7502c87c8e52a54f4a9c012802b18854a9e64e80271865314e5f98c53018e351a63ad4e918e945f66d58cb708ca36da5f0cbe103364b6a687c69d178907160e281bf1d35342e28987469a0f09ec204417b806605ec03741df8022077a52ad185096d27d668392a71a1e14dc685499f8922123c8be48fb94aa23ec4fa88a5133d356ea058406960f361c65c8dbb160e356a892c0872881253e36d9124923f42640ee4919892a12e21c6c38d0e8d232648f89331192253c7838918a5cf387483d519988ce29f25fdc49d17f538767988e1c81774b9c05d80bf0791387670e86210a4a4662810c49d204153ae0f68516a9d306bc0d88c32a9c71b6c3709150a9c307d420454df9c42096a5fdce271f0a2feaa6dd1391c4153661638a6ea9ab360c6c5845d1b09534e80d9379084d533e79890c30de5532e94492d9a5a6117c96c5499847e0a7ca4c54bf817a0932a57cf31016606e296dcf0b17c214b43b54e1d9e62188470e92db05450d6611d825a869b08c40c9434b869a0d2c1ac832906a60d32a56c04f0811529e2e388449beb37d438d540b8172502a4dac9b50c61528e0278406a92f101c05c9360a917040492b4bfb97f60b7a7cdca1913c224ec7cd896ea7b71c0c9ed4f419e822f5aa44c3bf0ae937d63aa85de9a133afc3764d07a54e151429d8df49933342464c8d06a61718747854b2996522452683cd071a1d0d2e1a589f09a1334a49858d08a9033cdc8e1547d8336132a9a9c00d26a531560838c549933119c22d8d22987f340c64c81ad187918963128c3f08a90afe91e82bea8f3169475c547782363c3aa35c1c328d920fe043883e96b3169c19b8b5924ad4f4639a800927a1519e0fa81ff130d517691f8f1ca7a34f442124e45842a39127bac9a91eea4ae2925d01b24953d1e1fc8f46a89b43648d05449844a39ba375cebf0dd5510602a820101060062a1fc99113c20c1c50d54378e6a53aa9d9c66d1f2d3f2e04193b29f133e247e54fa1a2363e82a13c493253542ae1e383c90a5642aaa0ec4a307914fde23386cb1d054fa69678e8ea60b123c98253e1814e3cea9e4c73b001247868f085fea7730efc25953af813e027400995169353532c454490593fe26a4182890491ff23fc4fc41278e4a049a360c3370d814eb66be8d7b0d9635da0aac5a11d6501660aa80588ac3158459a53a7893e111c81051cd80f65692741ce831dd524e6675891d94fa360202cc0bd00b1159678c856521e5231630091cd2021024604888c391862474462830912714e9604283e4a73f0f6c00c48e786b60d54473522183da48840e6539ba89a4fa2222c44522293a0e74193fc8ca318fc3288530a72f23a44c889e10f6a286a9c5c61d089d4dc688289f6966b0b6c59a82e0a03f174c80f536b801a0f329a7cf1f1f123bf247cc901112e104447c46c18b4e1b022b7c6210add3fd67fa8408a673159c20453158012109297ec5672ab94bce16582f699bb337462282871a4145f68be8200a5e3417c298456f97ea0f1c888856f05fd4b362e0944ca593002404f4fcb9f9614c295cc8b70122250295aca7d17c94ace1ae9362a5371c6c2b58674979730145f2828d179549f62d185a71cd9460e8c189faa4f70404161524f9cb247da31bd18f21e518c631b851b0c61431609c90c4a48f02cc4b54a07a1f21002491c9230716281c5435215942e3a8c4f05209a4120f3242fcf3f0dd90d3e0a1834e881b103442f52099dce15aa8fcc6e10db643ba4e5c9f514a2504c4e544d183ca1342180c6690601475e2f28db4a39f071c0e08200a0470d840e74abb86fe04048114105957604060808104a37b00242de51ad9f4a16f28c6c54f261e4e7a8bfccad08b632d28bec4c51add34d62af8d34a2df16841f2432f92560cbc17b45a18b4245ba8bbc0b5290145d687c8a76a2e33f8c8b4c02d005230b28a3cbd5208a17649fd512f86fe19a498751258caa34c425b51138e661bb2877c37f2a9943b66f28c7f03563322864d0e91d2d421e7988efd0de50e5e33483969fbf00bc7ef508585c2565416e506b8e1a062cac15067a18629bc54b50578e1a189c87c5055a82e24aa1c3c387142d413e2219452a07b35ac654846d1ac12f762a8847d17b91ab6356894086b30d644db4a0da37a283281bcd61259232a281ac4210d3a1e82804c52d08ad3f9e77a82a89fc7316c0128cac9fbf00a461d4fc585e60b727d5c0d10c4d1f564a789fb14c21f545344fa58a9e1b84ace47978f2e1f5a7cecd811aae36a44158cb29f0320ac66f4f7d8a5e4daa7bbc18b0d393d46010822e9e9b03549cd4f3b86aa50721a7c209069d3c1e1078f0680bb0c7c02e4f33853a553a788c00929d120ae016882a9c671ae471945218baa148205bc0b71f8928260a5943686bf1ce41af46238e6e4a7a19cc62306711d561188a08869f13dc3aa432b869e0caa783c5c726e13c160048f3a9dc700248bb41b98012) (ReplayFast.packedGroup 6 0x3a2c24e8bf082b329ac2d78a66816f0c6412d83a3061a02dca43815905be037406a92e701760cd4aaf4159a90e148c02b8573216e037406a80bb22ce55f402e868e816f030ca818bbf0746037406a815905be0404186825b00723d7c2948c91058608f405b801882b3540c18683a304b6030c0ac8245177f4adc6fd424581ba2efa0acc1590746091469a4dfbaa724ad49478a7d1d2a35fa6a2d16303b134d60048423210e0d8c95b9542848b002412284228ebf45946088019270201fc8354245a10e1bcc1b0911c82b30c8418683a301ba035412d800902b21d7c7af92b71e7228448c0836303161cdc753824509050566190830d0746096c004823d047e148c0ac92b71e72460439b86e882b300e48b280390752554c2948fb101ba017400480c30a26127437481590cea425438d90231f16474492191ff1d2a46046794c918a4a14a4a4882c28ebf14942aa917b1c41091630e8fff093a1d7c9658d3507d609146084bbf9ebe00e429291651c412ece365926a95f3301474a8d948d1f1254246868f2aea56bc25d45238e1a47647bd43a385ee096c1908af9047a4ac411480b3225a0b145e491572272017400490c10972543c22c892b20b6511414f83a326ee124c246852329e20dba291c6c30a46517c8498b75851a318a1d1c05d09720024a578423053e421c1b1826f04da0ccc3a380191a620e8c01e4af9861a2be411480e104b63ccc4954af984b6521c186913901862be41b0836312564154ab884cf149e33bc6fd8b6d851a319257ccaf9125526fe004838691df1244a90474d81e2131a360c68f2ae515ae3678c911b7914d66da86cd1b6d134e30f86c10e35131e021874c894f14f429a8dba828b2684477814511ad01b67fe94de80bb017403642e58ad60f32157c1930e2207dc26684d316ea2db45d98bbf05ca0aba191c4090112131c3d94221816a0c8a036c06d04410c8e0048422844308848aa8d45094e03a4a7392190646392a253cd451f82161434c868b1e5e455425784a70442095c118819323822f1c1108009137e108c2ee92fd1d42421a7e0c2611e5f0c8c6a24e4b9f5200dcaba4d4584420c7c6a2915501aa0c7c8c7822104ae08c40c98f2f1d5a12c47e094071c953cbe18f82570462064c8aa82211e5e470601b95a29e5f478c004831f04ae15a42c6854b22aa463c7cf857704423cbc72a82e105ba05341a38f23107224fa6b8cd751aee35b48678d70a2ab088407080b1015e455c18f9223031142ce3d9833b0ac924fe4f28995127e4554516430793ca26541838a2c9a1b47041704937926e3432739d0b31ce5386602b80189bf730946938dfb1d2a3862517d1eb22be43e21f1c08907c526fe11881931cde3c7471044c7898e0f924b9c973137e28ac7c38a2eaa970b34a9351b18d6646c2a8ccebf22250cd60438101066a5462aa4d35709354bf605d94cea31f01b4098831f1e5e4864098831f095a12ac2508f1d2b62088497e918ea2c7458c8ff551581b607748a3518f80120884211826104ae15a4a8a858d1e62421c2a5918eaa8f096c80d9598aa87460479c5541a82e062c1b1840904ea14ac8bc553ba2f210228c6ca4f1b450f9e08383e689871c2c380918c87cf022426183e6a5fb4bf45e3825c9a5b49dc16281cf032a0c3c1614d2baa4a34ac29e8d2caa4b14ec29b85351a5d540e6ac8cf30a6a33c235dc8dd1dfa09e435d84c8825f15442dd920516d64c242ce800d025d434e2de8b6b1a113d4e2de943321963d4a415cd891b7a35744158cba9e73362453e8cf29b27065c715952522dd34e60fd810b281534d621e898d2a05212e79c8ce50a76361a3f5c7eb109642a43c4878b0e961d3c69a8d931d2e34e2425d0d319e11fae6bf8d331d2e1fac425908b1b0d432669b8d8119d6363486490a898cf319c67850d399ce434c669553999e229f46c350d3a1a6422aa9ad21b0f4134d62be908b1a693dae7b58facaa5b0064a968098a60f54d46c252b5a56a2ffa83bd3070b3a41dc1f1546b813e00dca354f819f02339465691031aa93e0653e8f8119e954d653e8ceeaa630f84265552f88ce116c6d854bda95219d4a5e4cbf997e120aa13c59b284e4c3a7c0ca7d1f02325aa5fd4bf081137d69878df494eb13d427c84fb14e931d63aa824c919331d446453899b5611846db4a7ba7120b82484ce990a761e1202fc75d000e017a483c9071212104444c4a7194e223042088a7aaa5b3f94085551584a65452a34c5b328d1510ea21909a923f41c448f439786220e5aa95c7370dd93d462a28f50a9131764a4453038e4a4c0a19ec42106793cce0fa8f328543168c1504291868e0a42a94c4a92a59547e38195baa9830024a6043998c520e62a8bd52b2179535e10c94d6a9e70374aac4b0ba9e609da502cb0b1409091e04a8246a9230df4a48526386fe498a4a4c94912a536762d18d9c906b20d43005515ab6256f2834c00920d107c63a181f08baf175c92446178a96185aa08c0812821265e4cb8600a83f0c14a0f4be190ae18c2473cbe10a523c2a461c8e711855436952920c985f31bc0d881af185d542661b8c8f08ca320a784c2a9054a07d4784550599d62ab46c04cdf99be2ab46b6828918b5337e6718ce519ea33bc66f86cf08ce18441cc54ff9fca0742876c1350246006263acc7521d932fe0e781950336)) (q (ReplayFast.packedGroup 6 0x12e42f882c705a20c3418c825b045a3ccc148824b08490a4670c84952249092e2048a6f20cd09260bf82c705a20a443d085f90dda1abc7a186b10d6a14542f88e492096486c13c937d2b5a38c4124824b2a52200a148c321140a149c168817f058e0c3412d87a10be22c3c20d907721b614542fc8e491e66412c14884b70cea1c6c41f833b8a2a014ca9442919e663b7c24e899f100642d435d82910682186c6b8429186760a446b84a0585a22c3c86d95010f4126968ab80e101663fe249ed2911b111d7e6778b6d1b690e16190803c85e302cc9bc92531fcd00f601e8009166e1d7a02cc71b05e251ca01ec03d00b224f40908133070924f63af803d058e0b4402c805d001216f44d288032a6a062c9ca8f7b227224f413c49a580121d7c2de803d058e0b4402c9535024a04e446d800916d650cca1a8cde92fb086c0e8475f807a016419ac2d105ed01660048335166e016219ac335007a25f410d875e92fb00f401b830d00b200242de818b00122dac12d93812469016601e833500b200dc3af821b014201fc8d0475f806e486407494c72ae90cd601e8009066a1d7c59b825a8ebf037406a830d0012501c50285bd16d64f147104335866a01644be82510ebd25f619a803d01aa037472c830d006e002412d9407140a554c02980190102108c9738f3124de102219ac03d061a501caa9803700ba26944be8334934b025409b85c1096d25f67ae940701aa037472c803700ba04ec8209528866b501c06a80dd1cb200dc02e825b00a6006460891a5093a200a02cc2d1007b00f434f803d00122cdc19a805905ed24fe05a901b00d91d7e004893e866b0c6402c803d066a3ff498f90950ebe00249a6923b0de24dd4128830d05be0b0c4be9547066e0e1c75c84cf231925f6004934d247646823afd2191ffa00249a693751eba0174114838d253e350c75c87030e02133c3af902122e50cd602c803d00124d3491d8251066a24fe211954723410cd601e8009269a0e3475c80dd01aa016491d86f126ea3d7402e830d05be040416190191f0a41048d083352736554c95b9021092224d46b8475fa04212da3a3cd452485016601e874704a20c8402c818b26f20d8c004934d2b3609d449547478e8e00f4128832100b23d740c5805d0012188c25c8485074629dc1c390c88e8f00f41288321063201647ae818b26f20d8c753836d061a0d1c02e80090186566c49b87470976076492184591ed601741d1474781aa410484a857700ba1cdc95b86e90d6653cc0f99529127d0e3611480b5083a03a202cc009007a0c849a690ff0632094402e805901ca1d1c05a841d203644b41c6836f1256415425d833308b23e148a88a4f0a9a4c1a3a3c009269a43fc0dc80b30d3725ac4954059801200f4190934d21fe0b1418c82511eba24dc02c8ffd2432510c3af874721b2551c34d83872a091d7e0d492b71f011d1e7fe8f5d001243fc1f5906b1d664fec7289181077215b65568d8880b3002406a80dd0e8e108c0048321007a0944aa3934d21fe0c6402e84b900b255f41f5856c8e8f00f47ae800906424d3487f9375058a0c643a392b714211d1e22c841d1d72037406a8937093a120c7ff84571f0a0dbc347c1a91f01148e4be8961114a235225ad351075101b603f8ff6807b00f403680e4816f0d5492f406d80da02dc291868f1832017406183a3096901b601e80b70a461a3c186806c8d1f0b14378406d80122dac114869b00d9148e05b803d0a4600242de82c5061a096c0728ffd2432510c126852b2899148e162831906420c0c02e800904b603947fe91410d3608fc3a385bd0d1e1d7c29187d5a232497a291cd4d0a46368a3afc0090b7a35cc71287d48d1f101479885dd223a15549a7457193da250c51c93651489148e73390531d56409a1d1c3212756430205bc0b7007a0e8c16f44b5a56e27d46fd426f84de36921d1c25b290e48647fe80e5061a0024a219245049a15c453b852b1d72436400480c3244e47448ff9243096a179474a8a4b19d102de16f803d01ca00241d180b6896b2be4679426f99d6300474a8d8c816f096c11e823f046200f434d914101ca0b7c1a3831906420c3402e8009212a1d7c01c8555016e0d8c3ba92b72a723ce4a828a4d0bca23ac92f87b5134902de07285230d3645047fe805d00120dbcac1874704de0a7c25a403d816e00245b5943304b62efc0c58a6705be0c343478423007a521c1268fed002600549b09417284500f605b80092866096c5428bbf0316299c16f830d047a3dec5f8803d29fa005c15c90b497e32efc0c58f7b04b608f43478009084602d405b8a6705be0c3402e80dd09120cd49cd9553150a1a3c82890c0950b299c16f830d016e00242a894310b3600248658b6b2866096c9ca824d001a00541618f53150a44e25dfd1bd016d299e18680b714ce002412d8571001a41ec98489f501862efa533c0b7001216f49ca94310d1e0c847bb805d2a6d15c6922824d0ae2343a347c009016e10743478a6719b616f439b8b6b04520c3416f8bf129b6096a5f8c0d504b65244a454a67816e002434780b304520d642de82df02023cfca95468f816e002420e85bd0dca1b7c5b582290d1e4ac4004825b227237d41788e208d1f02dc00485bd04b61a3c372830d06da41043ce468f816e00241d1c5bd06c6062c2448f7a848b) (q (ReplayFast.packedGroup 6 0x4d3491d82550d1e571480e468f80ba094c00482e30846406c06f80d701b64d3491d825506f637dc9568eb70e0a1a3c6348cf304fe353ca0b94ed12323fb2347c00923010b8e004868f0f3a4d3491d82e28f3b0954347841d0b0a16243ce84a31cba3ecc06b80db04a60194034800921960bdc19e8ead04520174004869509521a2ca8e93b71366173440192b72512294ca2f480385961ebc8d247eb80ba23a23cec68f01b61074129892b0d16451400485bd19b640d2347c2290012145c311873d0b7a1a3a3cbc6950d37152c96e468f845200240348255269a0174347869b01a612dc3cb93cf0a0601fc585479784a6095402e869b096e2fd475691ee8d370b8c004934d0d1e0954756805d0d36465c9e7469b893a034c1148fb3001201940348255269a094c02e8f1900fe4364879801926f2464455d926729ed1a3e11493911dba1a6a171c2551d5a3ecc129805d01b610748a68cd9203a3f7c8f782e317ea12dc22c8a7d19ce33cc66987971dd51a0e3828b5e8c3700cc8ea457d88b646a2291c46914f913f652a806e87d7027c3d0437d8d2a185a141c17b05060df471185bd18c23bcc1b6945886fb0df40bd8283061a096c1f585d10c0a1cd458790db08aa3cc481c8775080a430c3ff857d05a2536222ad07b294609321f5c40f2a090a0e0bd82830b7a3fac7798c5b155a30ea1dcca1911661044507428386fa0c64190830d063e05eca01937f0e824d2c12d823128e6004c7ed8283272d0df61dc837d049e0c7c89d817b1c460fac80d8fdb18110fae0bd83ea86fb1784127831f22760c64190817b08aa4e0c39a8fdb06fa181222ac31f00b60c64186899111d2278450e8357283d0ee618c832102f60ee4127805b060616f47f5893b07d6406c50d88b313c225bc053872b110d0fae50795051166104450c43b9849e0c7c89d8319064205ec2f0940326fe1d049a5871b1fb60df62e889cf10961fac8638a1b11d227841dc863d0d0629f20bdc17b02730df484d8139032608c418f889b04b50df609c819304620df495d825a86fb04e41be82d11f910df609c82ef86fa07bc0fb837b03a226e459f4139827205ee2fb8321166d04e6092817b024a04e416982ef049e061c89d901b09f904e609c812507d610941278187064212e4a44842d0be2263a1f5c12502720bbc22a92bb030e44ec127901b1fb6430422c89f509fa0b1434790c108b20c641f58a4f260d13f67ed87a088ab061c89d824f20363f6c27e42ef884a04e6092813902f700c484d9108827304940c385130a2a077c89d832102724db40cd817b06da4a340e98951238612dc16a93db230905ee190830d05de04e409292bb030e077c89d851526da066c18c8321061a05ec0e9834721b6408422a883911f505ee09c8125030e077c89d851526da066485a84fc82730494127817b0a46406c09c82d3059254d209cc125030e44ec127852320363f6c18c813902f6077c28a8513061a16b430d82a5068e102c7cd461b85a20b1c7ea94ef2325148e09c8426854b217c16f417b8b7a04e609281870642144c20585f1083605ec2da85b3129e093c09c82a506ef0d8c9e34139830e44ec18c8321049e0c3402d83031fb604e4a62834713c2148c1bb93d5111d05ee190830d02f60bbe16982d505dd05ee20d81252576061c2f890db2276431c18c832103be093c186817b203e0a940198f852042115441c861a82f7106c09292bb030e436c89d90c706320c840ef830d1fb613f495b817b0c3724d447d44fd85a21e820bdcbfb07d6408209cd13b03be0c3402691310ce255a427e817b0d66069c09c4575891a15d21bbc8a3112e229445f4341a136153c21385bd16d63e9490293f1081104960928341063e0c34860921d0c86096c21685f90be2153c58785bf084a54043ff859b1e624b9ca569472868304942a782d505a61a5c289831f061a0bbc32a86410db612dc12d94690eaa481421385bb1f4a1ffca13848f06ed0bbe289854f06824c5c2f88659161e0bba1a0c54f173648345e282ef893a52f2092c2ef2136027c401842d084a17e4092836109123cc412d830d0f39049618682ef013e0494401842d0be217e421282df29520c7c190825b218212e430d834120622d6488b94ce900704941778c19013e06a419c82c5256e27d47c04339813e145480c8513213a073c16f830d05860ce437690da8c37426c798879b290515f618f83a286ef1bcc20481f503da07ec9ae9554868351fc70e849329f50c8e53e8c3a85df096c1188125063e0c34190831904660d1c9cb423383a608ca125d489131d09261bb8373131508ce661893a82db30841198bd0828306b4631413985be52a41618f891e022c3a092c125006e44f4168810d28d6027404f9189213607ec0b68137200204e42fc85f102821094ad384b2828307ec7b291c50bc2050418884a329f105064fa81fb03d60c0c25b8157133e096c118824d0aae48942be884d0f2609244ca89e511da083c0a08a2c8493326485494d4827307ec21385bd16d64a94a9d4125824a10b4168851302721bb42cd93db254a092428a8125061a109c5b5825b1e624b9c1268e21009e0c8a124c5130a2a39240bf82c705a2167c8258139254a1bb490d86b52b5a09e40098803010654a410082ef1e1104e62de812585a21e84190824902fe12ec09c8125026e) (ReplayFast.packedGroup 6 0x1c4460644ff82663fac23c859d1c5604dc28a820111de13fc2f381d186da0742336c8ef040111e639b93130cda11e41b68eb48cdb04cc39b84ff0cda0724a08466d89fe04cc7f585150e6e0db40e890a51fb2065c8b746638fb60e822f6d4d52a5e4e222f3d07503921bc21b5cf3107f6016207cc0f92aa504ce094836d026e04cc1b586f10bbf192425b436b825204dc099836d1fd60dac25b864922265234358907888470db439b8009096e1924889948d26261524869436b826e04a419084b682674b041b68feb0a2a4ef42f381330e6e177c1b582d50bda4c4c37693db21a6107446d87110d1e126c1008f6118b10dae2ef84a325820db47f58515277a179c09b8133025239241b5866d083a236c331868708461c5443e44238d1e40fc8f78423069326f41a489e08d233fac28a8fd9214a126c347cbfd1c591a1e1b68feb0a2a4ef446d841d09461cdc24a86870de21bbc852865304023afc1e28fe48d0f18843478b6b22620972336c36d0bbe19b425181331fd614549de8427281610241df849507822cbca7f946b214a41f4980825e8cdb1c4c38c92a51f4a1a0a2efd2c106da3fac28a93bd0bce00249fc85ed0cc60dac2ef46638ade42ba2efc0090bda128c1b681290bbe47bc28145df801217b41b681331fd6145409487370be216cc2da85f726ae1a9c33181d103ee1ecc2ef85608cc7002404e913b04c117b67f582d502f64c4a2f3c73708ea11e4a4045df88fe1b6c6988693096d16de39692f4818b078406281b68b4707ec7fa4337966a0b6c15c83371e29168639a854b0db616cc2f7949525e1134e2a5871b259e19ba211cdc91b9637348678dc6872f177420290c3054d0dfe20d8e68865b4384196432fa62a108a180c23105290bc618a823b26e64d0ca1c806b1e790b8e2d985b50cd90ade30880f1181d0a4e20d8e80842f083c32e830b214504162ce936881fb01a414985890752017414987c305c6094c2bb800901fa036c06b80df020a0adc10b837f072e0c0421189fb11c6406c178892b067a0bdc8c1954129d90c0607e82b701b624ac171829304a609545fa80fd1492035c032806901be0c043d782b701b6022c004842320363fb4197922c872f0dfc14987c305c627e21bfc39705c600245308397042e0adc07e80db08160b8c129857709a625ec9bc85c306fd134e20585c706fd113694b85ec872f0adc07e80db081621e4466437f8e5e21e45fb421780ba0a4c3e182e3042d0ade02e82930f860b8c15b8217842e256c4fc4217842e35e215bc5ad01fa102c1298577056e0dfc1cb805d001224021bfc37f020a0a4c3e18009089a27ec00494ba889b0dfc15b85ad020a03f414987c305c6094c2bb80090846406c178c40b0bce0bc42e3830512c10dfe07e82930b121614171825304aa2fd4524866906fe00242118f1128ae3f0c7f643978bce01742e185c726f22352178c40b236e170c2e3937912cd0ade149825304aa0bc43d78699225e0adc9af42f1820a017414987c305c623fa15ed20d28ea43fa082c0fd04aa0a4c2c48104855f0bc4259410581b6002441890cb203903f617182550012041407e83871ac903f612a825305c60a4c08280fd242e45243e182af1812017400488eb24be0c144c9805d00121c1c47542af855e0a4c07e94550b12161400495010cc6515c7be42af80ba095412982e30526041407e82af242e45243e1892b1cba23fc345829300ba0b8c8a6921700120e1c34c825504a64524a2a85890f86161402d945714160af438685a7131a4d7c269924d05ba23a44d0810d1c690af614985890b0a5154a2b82e3242e00241c391210f86019403482550c0e168c782935f0bbe086c15e826d129253441b78de4857b00644ab82bd1f550abea2a85850d0e1a44a16927d261e24aa07ec2930d2a03f408282930b1216141718255137e0e5c157807f1f921a2c34c94c1244d0e5e4df805d00d249d402e80d301b22d3492784590cee39f46d48ceb1b0227046d042af81b2034c7e4927905b903f61498255055e025406c80d300ca01a402e839701fa420c0e08fc905ba4b3410040fd85c20b6c07e8e3887bb26d4a2342af8d2a0a4a082c2930d2a0f740328105055e0774a3342af852616141ee810501b2467c71c410587ba036404780b5020a02d403283dd01b2005cac7829300d216242268a771492170424f93a127f60abc7f4812102150abe149869900ca02d406c80172b1e19dc17182550b420abc5a145a180ca036403482010b42201a226c713250e415a1eec2930b120b8c032806907ba005c34a85b721f2113415e9252889b43e4389805d0966113415e90568b6f0a4ca2a83dd002e4fec2db852f0c0e1adc1f245b7a8aa4fec9af85a50c0d0f7612a82930b0a162471c83dd26be16dc3ce86951c720f7497f87c300d202d4073821b00ba0bdc1b782bb0d72189c93a82dc8f3b38e41ee92ff28aa515a2dbc3dd25fe515400494570b6d1a3e9a68549260220044f942939f6600249a682e304a6019491d868f0f3a0a4c80d80b322160e1c6c68da719d634dc6c081bb005e1e54a10479d8d1e00249a6923b05c60174129806500d209543ce8387016a200c49593cf234206d406c9165040212e45fa85c123de411c99a4803816a0174a0b893f29d240748bb95c28f3b565c8fd468f80ba094c00482e301b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17d40fc8da303fe14c4a808f430b3a54745278b4d261e30243d8807b038e072447591ce83ff17dc2f781f1001e15241d485830e5a07e486d85f50a5e43bc101858b169a263c73b84b9096204c4a8f41f9801215242c1872d03e2003c00b8013040617bc2fb840f03fe4cd46ad90db084219aa0f8c2030b0615242f785f70bea0024280872d04461e7429790db068a0d1c0f883e503f2103c1898e5327824d5c4e441f9a1b6002404f85ef0bee17d46d1833d1812318430f90b525720e5446681f883e317d42a485830f3a14bc11190db068a1404101858b0bde17dc4938eb1112e110c46e83eb03ea07dc20390a103e11e760048501013e15242c1872d040617dca8081ff1811088e2a485830e5a140410182232a021e740ffd06903fe22fa3cec009013e1ee2111c0090a02027c29782228a03080c2c585830a9217bc2fa872d0f3a12c478188011f92140446a48018406162c836879d826e1e7440088d491d7125ca7a81731caa067246ac2030a92160c3968fc9117e17dca8248bf9cee00242c185490a6216742fb85f520d2103c0fa81ed0bbe4f02400c5490b0654041018c19100241a4451c1f503da0732400cc190f7317dc604479d8a92160c2fa852f21b6196e1b6834487d711d44c68897099a22fc0fa9357080e12e45e395b6862717bc2fb869d07ca519a0f8c1f10f72120a111c3130b061524101858b0bde17d425d84b104462004a9e836f04f240d2189c5830a9217d418985bf068b19443ce43138b061524101858b0bde17d425888012a7a09e43d042038bee400c004809f0bee17bc2fa85170a92160c0f7858b27ea080c25b8313068a34c42cf87a0868b152439643138bea17dc28b81ef0406162c2c193f503d208ac80185ef0bea002425b898f0a920dbca9f953d1a6219cc2cf9583013e0c4a101c58b0bee17d428b81ef11461c2c101834521b6080c00485f72006160c2a4950107d50d162d0952a8407228c24e85f70bea145c0f4822b2006162c2c1854904060d12171cc19200a111a101c8a30bee17d428b83470cb607ac101822b27ea162c2bb82e313c247bc8ac8a1a868b1c2c86d90cd068a19d2451c5f50bee145c0f785ef0e36152445148bf931a1ecc75848a38b061cb244bc52d1d62530c827488fa38e2f1c17d456b8b161a642c28d09057914d690393390b1913f69d6856b0a69054e0a982f8869b1cec7a2425f84be374c6ef425f84be37642308dd084bf377422e8dce82d705ac0fece4916860d3457a8b6323322d520dac0090e321c240da85ff0c0a05ec0c9823104be426c59841b59e3206d42c1858b0012064c11881fd0e3207fc38481ef0e2a00dc7a491892b6e394c28b84bb097211d424d909b1ca10d360c98231069a0b54447834d0d2a11fc16a854b032608c438a803704ae05f443e84fd097604cc809488f81fa095a1a6c2d5069921f601b813b03be03f443e488781fa0d3469f487d81b2034c927834d869a096243dc47d1ff5217e12193b290b300b4793484d809609622d0c54f0b42538a41fc17d03be226c25d91f70092011c10f93be857b15245e282bc902f499c2a5861917b1200e02e800920991b4e89c897c8d1b1d047ad41cba1e656b40e5408381060a849d1868c8d5702ec81c440388020a84201467b870a0982161c10124f60b0c179911a8bd3040492b81770f3d0dd62ce943084d309a441d435182ee3c02001cf87000616bc39385c706a21aac1ba867b14c50dd6355872706ea216443d85e90cfe1b4a3edc60f21c51ebea4b8bd68f3b1cb437685be8e5b166c75e471184ca314a030d40102be0182383c54b20fd1bbe01c8af08dd7183c079876f10ae49ac08a86330e3e057c40b46b988ea3c2a030ce9300c11ade00f909287db15fc84590b907760fb457e46a7806605f493a469182f24702343c08928f51a0e0e38f47239d194e35583531de1189609984ba878b1ccc2c285890dd50b0e00c82410585032610980c883a30b5412b413382660f1435381d106da074c75391a08bcf0db492043c5878a174c7f581d10266145439b836d03a6073c7ec81f521663d9200ac011002a4274a0c43c582660f141b681d289ff0e941d3852526d50f167f583c502660db4325873703a21bbc34194110a2a073c0fa840909fe194c75f83bf2482108a2efc493130d13fe0e89312867343cc19c43c59fd60f1421344238caa177a1e2c1331fd614541b681cf032a1cdc0e886ef0de24f0c0e980db182213fc1e286211fd604cc02e8515039e07d40e88683214a1bc432587370caa108c6b78690878b01749388649078913fe09981d31fd614540e781951822036c02e873703a21bbc37893c30d2e13fc93883c58caa194c25b83c51d7d13fe0e886f10d2e04cc7f58515039e065402e81f50c96188432a86250d2212da23cc5150062036ca3741d186da074219cd15b039907460998feb0a2a074c0e781f7032e44dc0e880090b660ce4a50817b04ad07467f5813303a614540e78197226e07dc23c81d1070a0b820e8c13303a63fac60c8515039e06540e892c10e6e19548e194cb142111e67f58427068304cc7f5851506da073c0fb81f503a610749fc81d106820ce619c82e083a304cc7f585150b3a38aca17413382663fac23c859d1c56145427f8b1303a113fe23c93f9286604cc7f583f527f211e439b810509fe) (ReplayFast.packedGroup 6 0xac74c87890f5a02ac5a8900b16724354158861101e2233c238878f10ae1e4c2af854507020dec4d1823515121b0c1a988a512d21e1c038826b164102ae57a804516b607f456c802b1d321e443b887891012183c23290931ce239d426e8b54808b2bd40fe8ad90a8a00ac4728b3b032615dc12a944715321e243c787951012215c0558b3920162d4430780f308ca424c3ed843715121c7c37581b3008902ae57a81fd15b2511c3c788570f221dc43c488090f5a1e540c988e51676095454c80410aee15140158a8d01e2184486a833d16a211948498ba71ce2276c73a87db15121c7c0c886eb040a1e0c05581ba867b233c2388f9f06792396467830311ca2d6c0c982311f66095a472c1930aee0c0c76b48d580ce01ac00c48cf9f9207f60fe833c8277077c09d48c98c3238fa45fc48d1629225e3978bc0912b0e3404d42b7803e0ada43ac0f31ce51e0e3c18875234522360d781ab191d222e3678cce9003002445947b988aa327400f8be88b47505c7fc8599245a168c38d47b18b8e0a6a3cec31122911ce625d84b71d5a39fc8f747319d723acc7fd8471006a036c1fa93451c564454449903300de52d42164729982e1494824451f877a147c445405f8056511c544805f0f2103e68fb80fb01f24262391c1fd2a251a460fe86908e3307f4a35471583e250da384c1fd1e99196e0fe8e3685d707f4175464783fa223230fc73725950dfe3a0837e8c0700d47e645a38e26168a2fac319256517a605c92fa8bc744f401ec0090079026601b80990bbf070c0fe93be8bb33aa449145b98e2a545a2d9c0fd28951226982956e881b086cabe43a3a06a24aa1cbc1fd1f410e460fe90e486bf002401e8e5b1e5a16e219dc64725f10cde334906085cf18140f886028583482c4db429f9f9609da136c009081d091ea848247197a117c644424788ba11ac61a420da5520834652845f1a45083622e846b193d06ce73282e6807b16f401e93d3036600f410683810b3e48ec33d806500d22dac0599433286a1cdc114824700ba0a7c127823b2702039c19b915b0d3a34fc19d84970ff617a495e41b38b7a09b4160824f007a08ec14f81b301be0194034832f007a0e04106859f28660cdc36f86e522b60d8c34e85df210d0b060d982c1007909b62de826d00790b0680d832e836700f412385bd036601fca88826d870208342cf838504c2095c2a4949a836700f42de8381048e01742cf8f63036609b43ba89bf137235cc36f86e528561c6c0f790bd0aa20abe22c893883670394123805d007a3d8c47291210b7a02cc10685ad036614941579039072e412473142af941e28642068a168367039471c90b500ca01a490b912101660e0402e859f03de0d7ca5581b329320e441608983055d0d7e35a83810bba0e5434e8ec9273100f62de90cb1f7a0d8c01e8551041a3ef41af86b5282e40c412385ad254a486c376873700ba0c3416383a31fda0cbc4df88c8807b149401e859f04ee03f47de80130912486c159824d04b112261b18fbc807b3ef435a820d007a0d8c889403d891208342cf827700263b0491d8b6b049a00f412e4581985e31bc63981ab198112262cf8277010e46cc7de41efa6ae07ba123c21b0b7a091c8188fbd06ca3bfa123c5bd06da02cc2de821b041a167c82592a50912091c154450d91ba2a5c4a6439181663f9a106c54f219506d610681b50b7a1ce491741b5841a3b7c1c8850d041a16047e9809f03690e463a1850d041a05ec1c845818a1a102c20785d103e23eda286c0091db208361068009237d08361b485bd0b5a08341ae89bc841b22cc4ae88e9041a28748e2885d12763bcc50b84e30e4614322bad0f927f5158610c94188a0315448534455804200ac5ed444791e2225420988f28887110c394872b13d5110e51f873113dd1096182909e884317642008567084a0c842ec8401077e108484685d90802159c212c57304b110862ec93fb1ca602e40f68405084244d429585251f7e16ec49544218bb214aca0b896b1ca50fae1b089bc872b406c2b99038868b0104011853f223e157c3eb9385229620f477c87950bc60834467902c868316f4213842d0682027a189c0c711650b8e01891888447123464141f9961e436c2df95010b3a4b9c79894be827300240f8813903f20a0a101c55f121107e638481f883ff07d471594e8811b02342da89af03e20024130817b135e096c13083a9001a1cd4302900d270618fc92282ed12b106d67798c60811b02340da873503e20024141813903f31c6430241efa5fe12e2046c1f103de17c40fc86df0db61ad412c808d0ac107e60f785f10e6a07c4004826104b208c43aa81931e86422422341f78eaa11520f7c1b503de16d42d9873503e200242c08605201a173c31f83451436231c1b68ef283df1cd40f880090c0a359462b85d11de604cc20741b583f206d4004809f03ee07bca1741f98012027c2da85b30e6a07e42e7865a83f3002404f836d03f2002439a809f05c63064802909b0b6a16cc0f881cf296206647f2848900623d940ff91f90db6313a0ffc1cf033214c42418cbf0aea090c71341f998320024802809f213a1cd40e381f90c8e3cdc9d341f98012027c10c81ed0b6616d439a82e31832401409981f1097234c436d891129ae1024212899683e307c400785490026080c2c585830bee)) (q (ReplayFast.packedGroup 6 0x400c257818926ea12940ff844f025204cc781869b1d8d07fe2558189200612bc9ba81290432066c7c78701099a56d43364189a00604a425284ab026608640d4805d0312066c7c791e527761c042668f230b7a460484e8b151055062680180510252129425784ab02b606249ff92e3143228445098a1514364b54218857b1b06300c41e8d8e8313400c09484a5095604cc0d4815b03123c8c228844f00223df41d3882b160e48447ce4189a00604a42558133031246046d790d11d8d062680181330b79051e38b91c908a10146252821900a2051c0fa83f916b5051e25280510c66144c09484ab026608640c48201083201540a383f714c2132c80c8a648313014428984a5026606640cd8189078e3b9c4b3418980a2144c25281330332066c53283f702520864255800d074e25f425781890cde2efa0c4c05107ee144c25281330332066c532804d095e14a47728a0914c5014625284ab04320624028824527760e9c1d281f5032e066c006852707ca53a20c4c129094a086402e818902e601348228bd50a5607fc0e68bc18062100a028c129094a12ac10c805103a607348f281f512fa2e9c169883880a305d410c85170e0a04a425784ab02662f0402a805103822f6c7298e2b0a5e2e2c5eb4bdb89562f0402884a5043201540e08175025212bc09983c70a5a165c5ebcd2d05bd2f0625283c9079a14ac0ff84af095604cc25283cd0b2e14b41e481750432145c380812904020ffc7c6844f177f20e45d3c4ab1421062610c85170e0204a425284ab03123ea478e814922f2443c888852b0a5a53a447784cd1d6525864b08ee718e9221610988848abf1bcc2af4b6d8e8217fa5b1ca0f13c2287445980a90e4a0d5c4c247ad80d6019c3d64b5f87f201343d64b5b80aa0f22041c08301d12d6600c844b28b52d5601e901c96a304cc2594b4d81fa0e12285c5af0a150a8e059823b061a46d49bc82a301fa564259dc98705b11d5628a84188b571d5463a85311dea16aa448d17d167632d422e8cbc812302444484b439a3a06b464f45db8bb60a9a59fc32125312cee8be845f08d636c259cccbd0cfe32e259ac25b290e0982398c3ff1125011602287308b4701142d14b21808a49ea57cc04523751fee02287fa95eb0114a3d4925808a2492161c045058520fe022883e8cf7011433d42bd808a0af22d0c0450b41092e022824a8ad701142b541c5808a0712341c0450d051a1e022868695b301147e5436b808a0daa269c04509a511e602284788d1f01143474125808a04921bec04506f90b9602282e48507011414149a5808a2692148c045052101660228058870b01141c248ef808a23ba360c0450d812a660228d92952f01149d7499f808a267a546c04526152a16022948a891301142444a6f808a4e2a0aac04502a9299e022937094cb01149044a63808a4a6a530c0452add2956022916e82030114080440d808a1032261c0450985294e02291ce949b01148d64a4b808a35ba34ec0450d3929160228f76947301146ce4a2d808a34fa505c0451a6119be022866e8f3f01143cf4419808a1062502c04529e527ee022952893f30114a7b49f5808a55d24f9c0452ad12796022955293b70114a644893808a224a4e4c0452b3519ae022866a8ce301143384053808a014a4e0c0452981185e022861680ab011402a49b5808a4db24d9c04525d91a4e0228692934301148ef4995808a4c3a4c9c04525d5263e02291a4830b01140c2498b808a3fe24c3c04524ad260e022933a92fb01144d9497b808a45424b5c045223525a6022910492cf011487b4961808a38824adc0452029256602290be92af011482f43b3808a0eca4a7c0451ffd25260228fd4927f011474d4935808a2992493c0451d89248e0228e6c9233011472f4911808a396238dc0450e3508060228200884b0114a914413882623320a2c145143227844c8842511d119b6022866c92131a54239869a9203011439a86b320bd23fe6558d771ada148c67148fba5a64c1a41ec04310790d4e23483528c3b011490f861c91db07ec91c48eba396227a472c20f1fc1238e602815f1975233ea2682f68c0f0114303426d84da0e1a07cc04501f122ae02295071c852296103820911c6017445547b38e860b9a3d6c045043251923cac2251ca91e0e2d692688ddf1cd48f043959e3e0e54a0b46eb808a44cc1f88633065e51e420c84930a261eca319c3f12155157e54b8d0688070114a364381aa960dba1bdd039282e100a1a9c46719790cf607e80e4853f011414f42ef80ce0622158c793288d09ae886940483770de4a5341b39b4a15746c64083808a034c05980090366491c0dd826b04ae020c9a6426b801206cc92381bb03f63ccc128826b26924d32135c0b3036602bc79982b304e507f62a0853b1b7106ee0d980d304b6555c79941b381a6490c05880b5018606ec0fe81d90366010c72891fe83fb3d740ddc0452342034c13082d30cf506ce92a914b0a8e33ca0c9d4010f1e215c33f846b0d9618c20c8c78f10ae1f6a055c54500bd01c60af81ad022501160228b63119e275403881930462096a038c8e5167601145b188cf0dde0b4c177404595ea07f456c802b0a8a01145ad8e990f1e215c0558b5120162ce43088071032218ca038c1fd15b201c40c8c46b16a901c633b81fd15b2064c57a804516b6) (ReplayFast.packedGroup 6 0xede1db8b5688ef1a9c0be913b038a0342225c28d1611105e3a5837107bb0eec5ca43b796ca119c2358025168a39241d5c28d15a1009600e8b65076e2e340128bbd08d639245764025803a0edc5c68025173a0dc45d48bbd00ea00745b284fb09ee0f9c1e88aed0fea00ec23e880f07564cf4294931c804b00741ee8bc3076e2e345b284fb177a39245768b11004a06b41eb8bb908e23fec55790b921d2164a1f3c07509f613dc1f343dd803a0edc5c68e4715da00945de81ad07b90f9e991841887bb00747238aed16ca50945dc83d790224cf21dbcb650a8600741db8b9d07ba2ee41e48ba907ae16aa1e4c48d07e20f2453a83e70a2a01521eec01d16ca118499e880f0fba3f5c5de43b7803a0f745e18b6509f613dc27c84f5177a3f5c23387d70fba1d2c41281ff076e13a4557803f035a03f45978aec87bb00a45b2801d06820f5e2338bbc81132c9c5408b7e803b0f745a28b650a8600741e780891571007600e8b6501122b041ee8b7f07ae2b8c5d184f709ea3f5c23387d70fba1d2c4048825267a13a45d081a9082e2e440ff86a71545105e22584671fae1f5c404933d17421b0c86d8e3e87af00745a48b6507ba022400e8ab907ae14dc20b8b44883313dc27a932687af10641eb847715950f5e91883d7174a11de2fb854920f22dac902859b12310f5e1eb85430b550f5e03a8b890bee13ec27b928120f21b0c2c7934d07ae19dc5f087f488332b0c5cf8b810a86105e23685aa87bb00740448b650aa2105c23b83dd08322d940448417003a11dc95585bf161a17dc2bd90788b7f511c2df85f716b916fe3c788570f121f8c7ca84590aa250c42de90cb0d8618c433b934d174a2a0459943dd95862b2c2fb90791e064a04559934d08b21b0c33b83dc88ef11dc8d78ab088ef154474f8ae515d62b442fb90cb04fe2b5a20bd1af15b62d94044801d08ee3e5422c9309001e00342a889af255613dc27a85bf0bf2176c5808417161117e627b84f51546105c55445db89ee164c3c48809241e176c3c487e3266116fe27d8ac115662a3c2c987890e961f8c85c8a81157e2ad42cf90cb04f216fc35a866a88ef15445618419973e2eb427b84f526621fd4407882508322b9423593268833288c23b8459267a2eaa00ecb4f0b3a02245b29079003a15448568418889713dc27a8fd708ce4a0a20ccab916ba2bdc5a28b47004e11e41a0401d8b3a16ec2df8ab90d8617e454d801d168a46bc7ca847115b62bdc22c86b716a5007600e800909ee13e427a8ef310aa04cc5a98a37146610f422584188bf300242fc85f10b3a13e427a819726c2431c359841b141628ca2edc471174116ae99887ef224d15ee2cd8607269910662f885f909110fee246863286834f9c13bce8d20c502265a7808904ee3abc1a080db0cf5022660c8b4516920d0420c8b65011209dc2de86c30af611645918a810fea20941fd8b568af713ec23c87d9083a287a23cc46716ad106660c8b9f17022d9420c8467175910660448b2b15021fd441282770b7a1b0c5d683fb89ee13d427343df88ce11b4574434184ee0d045a74277811200245a78b23013e426c13b80510266106c44d8b0f16262a6c1e58b49168e2a0472681fe84ef13dc27a8a37169e02240048b6504ee2d042fb8b5d0bf213d479b8bd313a605ec59e93110cfe28fa13bc009013e072456d8b5718322d1457b846b14f902265b2803d00fe524c2f18b4515ee00dc7748ada810b4ed41f8808501121d5419741ff89f613e498d4197810a1a1a0c4c0eb119a460a0bad40705c105569ed9298828f255474740518432017409984ab094a04a402881890816144c0ff8147032e106c0aa93ff074e0e949dd800f0a4e06641f286f3112225ca0aac189032e106c099805d043212ac252851303fe051c2058051025212bc0aa81cd033205d454c86f3299625ca0bac12902aa08640e681f5221e1eb43ca4155831208640aa814b12d644dc5044155832e06240aa83fb02ea05cc3d641758312065c02e84af094a014428981ff0832055484d924504ae06240cb841b00ba12bc25280510a2607fc20c82190956051c094815507be4a2496c83fb0266102c0ba927712e505560c481970836017425784a500a2144c0ff8419213604cc2de82190252473489b81550a4a14ac29683e504ee11e44ab85ab04b511e609990191dcd055602e8189095e129428981ff043204a4255814702aa4a2496c8ba682ab3acca858154883302fc37990c31d6605542ed950a832f01740c48427032e106410c84a50a2604a425793731eca11e49209019067111e6293852f0b3e28e482c419788f204a40c48219032e074c0ff805d09561294289814705a6224450844798252065c8878219039a1064227c7ad1e39065e22781c1032e06240949137063e3c6a227c419031207fc09482190a2604cc4498185287a080412b81492032258220cc129031208640fa81cd03f611e418f8f0e828f25f453783fb084e174c0a341ff8312144c09484a50956086402e819b23ca07fc20c8175030a25ac218801514c110c626583f52a6110660c4812923ca07fc25582190336144c25284af0266017423c909d1cde298426684cb11ba51e44c3841b05ba1a6c13041ff8e1a44cc7c64189831205cc10c805d178207fa1e3c29f125507fe0c4806b0252019c2b041898956))) (q (q (ReplayFast.packedGroup 6 0x13dc27a8b57000e00a40d684e91042209440487dd07f63bb47aa8277010a2e6434a82e284ef0f3c5a78b9d07922ee2014d33f169e144c1e7845d076e00743148ae107e24ddc04283e715a62bb4548834515d6152c34a85670e8a163424e84930be6134a003cab9076e0f3c22e8b4f003a09dc0038aeb0d2a0b8c5768eed082e1f5a003cab9076e00a427d84f709f213d40d684e9104220a4412874b0ee61f748938519077a001c08b43e7969e4cfc28983cf003a0fc402692bf17aa3d84a0e867112d2127440286b30cb10eae1db83ab08d22d5a1d5c45d076e2ba422d8ae707ce2b8413b83ab15d5105e3a581ff0af62a441298ad287cf0f3c1e48b4e84ef0edc29c8ab9005209dc1ce43ab803a117455c8459169e1a541be85a1075611e21e7c45d169e2ae41db801d09ee13d41e78ba315c606b4234841709d220943ee8f551dda2e945d486950bee168448443cf88ba2d3c55c83b70052007499887f5104a0f3c22583e7083213ae34a85f70b420af220cc3b7157216ac29c845d1776106457543cf95724cc43f187d708ba0edc22c851f09d62bac29c83ce89d72d3c00e837d0d2a1684275451f88b24cfc5a783b7003a13dc2348463176a14845dd837d0a3e04cc97184a51ef2252a290c3b70a723bea28fc6190a26152c1be869525861acc8d8897b091e3aea276c463264913ae22e83b715722b8c576853f079d11e622e83b715da11a45de445da67e2d3c27d8a0f083a13dc50a8ab9003a3bcc16b89ac887713ec27b84f909ea29fc20d8a7287cf0f9c576441789ee13d45d18ae326522e821f3cbbd07ce2ea21fdc45f26490f5e0cd8f66876f0edc0908adf15720f5c5c283df835a24ea1ebc4f5142e0edc27b821f039a066c50a43b7968a120400e4341a0c607fc55540f78c2603dc21d42e38b3a16849b74121a7fe007206ec2771ea900962cd8922803b009400e8ab8808b06a4276401d81ba0edc5a780dd1eba00745b284f91f6211c40228121176e2ee45da8b052642164c5d084170f1104865b2933d10261e4c1718121158a2eea171c01d1622164c5e14121a1f62d92022c0dd169e3ec42388121003a2d9427b84f5008a2a445768ae715d2036c99e86cb264220341a08ae2808b03745a78fb105c6036c02280dd1f6211c400e8b6509ee13d45828b1116124cf43659321101a2c041a0c823268a06a42754045969e036c06e8fb108e200745b28341177201145da4341805613dc1eb88750352056c8394045969e03747d884711ebe149c7ae801d16ca4c8487d804517410b8e06e801d16ca4d0455790fb1551048672480dd804a00745b280dd02420b8c1a08abd171a2e142358adf15f60f7c3c48f5087bf1f8c1ee933316fd0d061718121169e00745b2846708c22ef45da8b091ea21e243a587e303fe4ccc2fc42e382422d94171854300460d041d087e10f263d421eec03723110d0600e8b651612148458842e381ba009400e8b6509ee13d455e8b8d170a1b2c171882106810b8e0128abd16ca00745c68b850d96037427b84f505c60d0684b84ea85c72d9400e8b8d170a4c845bf8025157a0374413886705c64fac0e4847885c72d94404933d17061d2c5a7801d171a2e149908b7f02422b7c17183fb16f90b8e27d84f90086147a090c0dd004a00745b28121157a2e345c28a9f06824c841718b7e8683048454f8b85004a2af406e8b6508d6117456f83411705048606e8b6507ba0484233846107be2aa45da8341965e1a9c0e1c049008e177a090c3dd01ba00741a08bbd155216fc5748b09005e112c5d1808127d606f40e18121129116fe00e8bbd01ba00b422582e317450d061ee801d16ca16fc0168521155e00745b2802d0a4203741a08bc304a62c7c018810d0a86176c5ce857b0fda1e4c8948b108bb72d3c06e84f709ea393c567804d1492120c4a6806f094a29e21a0c03116ca00b4290801d06822e74026806f02b605cc0c1896b003203b438745bf81ba0f742df801d16ca2c445688a95266e2cbc8448821009a2bbc3a5857b15fd16fe5a7801d16ca00bc2908aed0cb62aba1eecb65004a2b2423385bf005e2aca06ec0dd07ba176c5a740dd81ba2d1223ccb7915f503765b2863108f2008c5a78b650b7e112c06e80d50a422e8c3758b9703fe3a349f345218a861482318c01d16c117e65d183c9172d176e06d8a9a8b7f2d942a18025003a2b3456485218cc64cda044c08100fe0222225d3330fde3baa1eec02515710ede22c8fb0804b009400e8bb1051a2c0a012c3b707ba2d9401280290a7a0e842ed87dc87bb00942fc83dd0a42112c1db8025003a2d9427c84f50d960a341438af3218618cc30f86308a430a3458043dd8bf20edc0128b6507ba2e8499e880d10464cdc5d143dd968a0edc0128b6509f213d41b886870d360f74379832f07b62964197852107ba1c5c99e880d104616fa38bc4a1093e2e542bd8b1b0e2e2edc2a6856926ae26342c68ebb09991c5e2bd8b1b09f613e42ae83bb077a2a9c01f8035049e07948c385c1110d1bce24e934687bb13e47818ffb21a22edc1ee8aa68d371fc486188fd0d360a1c596469b893a4342343c7e9101e209499e9337176918ce52b843d14b518c63188a508bf30edc5b285f9004918c627b84f909ea296421e8a5c8bf313ec85d87f50bb720942dfd337089515ee27d84f91141) (ReplayFast.packedGroup 6 0x1cb430340798186351c6c68d811802008c6cb8079098d0b3e04a8009270e51e47579251269a248c97c41e1838602c40c081e1079615cc069825a83c3070c0698171026607844968c19262507866d28d8d1b0230040118539008601740618fad21ae116424284b28387086c07480951fd21c8c1b6931e8303086c0c04171843604cc0908171030302d407481c30382019405a8095012e086c71c8927129e53a47318180838702543918fe9263d0606759918b0a5641120b8c133137d048607380b5137d04462f88705020e16742e892511d72002428081970bde00241418260820f167400485b505ce17442e985cf24a239741f18eb91e8247cca9388b312de26f40cb8710820722bc7ba940913e222a42878e45105e07847f840f7942e037671d893a8113290445b894113d61c9479d81e110d102164a98a4112821394514406f88e62c52030ca5306dd00760d68cb4802f33b47898cf4800f152c4b48530800b07043414001969e00040b8801d0a96159c34a858d0012001c00b8005131a445404f4005800205c400e854b0ace1a542c685f30bf613dc27a843b0926147426940018002001c00e800500c224b45be4061800200145568afe800b03745d7806f02422e04581853b01122dcc003801d010a2eac464810715ca03b40af80610222030c002408586fa2b9404290a9210203da06ec181020603745ab8b5308b629f20c0c10301ba01bc003801d09f613dc27c8b0d160a2c241be845b15a200dc23f8a1f144a289c1e083f11299040e037805b0112040a083c473117d0376044806f00b604845c280dd1706040e9f6825c81bb04845c4806f15f614ec0448b71013600740908adf08fe2e240378afb0b261e2440480f705c5026e0af80f308be2a22044c0dd01122c0c04d8ae514fa11a45d6409b85aa0072044c01d09f613e434b82d501122eec575846901362edc239848d117e29b425b810707f2061204dcb0d09da203c3ee857c8113007416a869700de005c5a9837d15d2116c1674017800e007427d84f908e6123445f8a21096212dc0088017083a014404d406f803a13dc27a808900de040c54a82d515522a4423491a90fba209427481af05a62a720b8c001168d040e0008b47169e001c06d8341030205c44b5834480df0224000801d00de2a8454a8aa921521e443ef91a90afa11642348aa71522186451d406f800e00c41cf8089000200740e18b93160601341d58ae528021e2440484ed175611cc824848d117e2f54081810708420ffc4c1889300dd0eae003801d08fe05f4597887d012a1c8a0e1c001000e00741d583b715c211fc598817d03864d4a1dbc39f000202241d58aff000e036c01494010f221dc41db8469172d0ede00380db0062026c0d4811302b64a121d5c391000d0e7e0448001000e2e645d78aab161a013406d80310a8e2eec598806f00522bac0ad801908d21052044c001000e00741cf89d517022df457d804d01122cc43fc8adf0f2650045c4439f800e00744968a9e8723036c014834486fb118c997887e868b036c1a08031068902265c0800701b60d040188089068b3904817805116be0cba1a0c04d11350b3e00e887f0fae202407b82c915b909de0e19024804b00948868276804b2f1401242778b421b6c4914025a21a152c98080250a6107fe014809c800b06a484c4001800200145a940dd82422d12002c121000a2d12068c0db008b44dc014c07b00fa2bd2002cb4f005214e4002906280532d3c00080d10fd21f9c3a588250fe61f5c8918b0d01ba448c00e847309ee13d434a837d00521b0c588853f266609dc02281fe84ef448c1ce801b1602001c27d84f50102285c507841d013507fe508801d0c521bf437b846f0ffa21cc3408a1a81bb00b477d839b0a7e11a45dd8029177903460ff857b15362ab4586825315dd001600384f50e961f5c8918ecb1df62a5456886470d4e03440de8a17043e24fa000c007000200e420f801c8003001400e800115be11fc13b400181ba00145c0800709f603cc992881310161dcc3f2857b162e0d040008b8901b642e454f40018af62c5c27d84f906822e24167855d02b600041de43419702094c0148251153e2e345b8815f15f6150454442cf8af62c5c00384fb171242e454f824f25090376002845904ee037422f8b8484ef00145c08007059e03dc409880b101a1e4c3f287f30af6022458b8341068a09dc54f4345800e2e0401b801d09f613e402183bb077a2e242ab854b0d2a0df42c684bb096e1c5400485150b820e421a0c4fb09f205f454f8afb008600841de8519045d0b3e00e82cf16cd0b8e00e80dd059e12045b340dd800e00748738ade800b001422d846305c603dc409880b0f261f9406e42e385c62b6a042c08500390b8e00e82cf16dd02161678b68800b00143eb87e10e9620243c9932501b9001627b84f9010a10d421980050a360e7a042c81310161e4c3f2808501bb418c2bd8007003a0374171869504a603f4569847f107d0b8e0038aeb175e2c7413bc0db211103760ff8341154a00a45578a95005e26ea042c80b0fca07fc409879301ba02145528aab00522abc29f91291529021606e880b0fca15ec0428b1904a62eba042c02d01ba202c3f288130f2602145868547225102162bd825300523bac58f402989d60072003c3ab079e2d3c55c83b7003a)) (q (ReplayFast.packedGroup 6 0x161c2c584d30e6a404a1c0c15f0229069e01581a686ff12dc9fa84b086db122453089930ed6123c2624331997636bc00f82a48647312c61c8c951792069c64342a5912232ec6de81a719e509ce68a81a7198906967ae8e4703e251140d281f127fe3c0c22c8f5d1c8e02445e4942504e633d463581ad1ab2476c6d8427384e633b461d81ad19e61b2c29e8be284e7069c631828d1b5d069ea2387910ee21e244049093241e137473a41a59eba07c43af40c1a49224aa048c1f1018251441298255001202445c382ff054a0692048c009029a02440f882f6812300240d381f10182514412a858b04e606947238b2f08ee07148c29353097211647568091203909ce89d8031113645ac41b893e83ff35846708d6b1dd232a20dfc49b07f223b2060c0c1034f05f40d24153808e294a060c25304aa002489d81f1008a0304004804504a609540a98bf50b1607c43d441538012094c12a858b03e212e47568045203a069417b91ef165e0b2c0a941a59f66094c0f885e1023e00bc495944519b24e3c033905b08da29f46748cf30b224fdc3af41a3a6f63bb208fc009029903ee67594a5196502fe11d91ee81332ab46bf404f88fe02fa011c1f11c8e008c0bc804f013203ec2f985fb065e12942558a8d017e046e2f68a1081f700247df840f23f502fe2c5861705ae1c5204cc1f106fe008c2c58099247e02fc0fa81a50336068c2c185870ba2008c0b780fb18aa0f64aa48057025903ee204848d28a502fe2c1858703e20dfc011858b13b6047c258898d099a1124668409983e20dfc027802302f2162c12885830132276c029811f017e093425892f31cfd02660f8804f004603ec08d809905ee0cc4495411b837e490204cc1a7010e24aa027c023001205bc0bc896b0d220264027811a833b401484c91f6804709440f8800900464074281886d279d008e2c5825103e200240118037200a067489e91a08047391c2c5825104a607c417b8bcb19b2008c0ce845908ea11fc3af905b126e0e6c53e87dd19e633b442b8bb2833b0b2c39c406780ce07c400482f7029b00c40ff406783e2053423f847304aa002434a836d00ce3ab4255901d23de275412a814d08b207c4004847308fe0db4033901d04a6160c255849d06fe44ec82282cd05f207cc1f0864d14fa0f9a033c69504a609540338bf509720b345e64067829a19542a5869500120534239847f06da06742c1825500ce09cc74e91ee84e700242a58255029a160c34a847308fe07c41b680672276067412989d508b2002404880c1a20e17d4139892a812302441918cd880cf11fc239800900d6019c0c1817312ba05c42e682010c860b341c08bd9021634e456c92e501810db6018802922d620dc49f8019059a513a0cec1f104aa40720a6c695029a1d040ce83e314cd06760f8814d04aa0f7430a9451033a0db21eec5830d2a152c32089b2829b053438a83ff059a0fea0a6c2530d2a12ecadb895d00ce01ac258814d04aa160c004854b21ea3b4c5c583fb242629ec92583dc880300a481743dd83060f742e6829f0ac20e021ffc5830d2a152c39a89b309a618644e7921287f7094c34a84bb2b6e060c033806b0962053412a81f100121c0c389849328a2123c53382d906c60f7419790870b4624aa0cec6950bee3f64166825504a61ce45e684a503390f8e2c589f70c12152c80981f107c60b4c16a831f096e12149ff83fb005e0ffc6798ced192e339477b8ed087ff2ab41458d8887f7338c6b68cab294a35d21f1c3fb04ae3ecc1f143fb8b16152c12885d317160fec1f19245001a2bc21fdc90b121a12da1f3cd551b0634cc3a98d7e87c7110434a89f70c2a152c87a873912ba47b4a1f43dd805254b21b6d1e70e6a07c438a80090d2a152c337836d013e40721e7ceb327f50cee25c833b09650f2617a8258877b1eb48ce43b78eea20b21d6cced1aea0a2c6d741bb84b209840258c74800300040dd43ab80023f721cfc0011085079e00081e686fb000437f43458002220a1a0c00110890786000884080f301e432a81e0844332ec2348db483c301e432485e70c4900be0178e2f19c900be017802b195902c60bf90dc80f302c403c836d05c101e6989836d254a0d04058807903c20d1411085490ace546415c422184420d16203840107ba38a2110c25904c2015c59741e180f208840f04341826e08841d68079026610a47118da905cf368c6c0846712710886058807904420b3e12c908904c108860f893e882e308640e6910f03ea113a058c36d016208840e940b1844201e41b6830d016208841b682df061a01e4167803905ce05c47ac42cf859e01e4099931302f6388c49c42e7807244f473c879a859f04cc22c90c0856f32b46c582b71aa90ae60f88b36854b01248124221826604dc86041e1826610b20b8c5e328661e6a058c735213a0a9203ccedb0266002410d80790162025c04a80d506da4ef40b89415263e066c0f086f105be4f6ca19906116410786205865527263eec4e581c3a5b245fc9694181909637ea0b8c0b106da01e40de89e504360354347813700ba2d42073c321296d02c6058912d00f204cc11040b1843601941b6895080f3086c03c80e706da38a203cc1c30166025c46d80791d4e0ae48fe40798386025c0b8818111b603b406980b103c21fdc72882cf00f10b8e5b585492602) (q (ReplayFast.packedGroup 6 0x32040d38c3282ef36a467586cb10c232ca0aec09308fa113c238845901c64ffc1b8845f07d205740bb83d3197a06b449d947d184e367a1e9c459075e14f436580f519d2218465841778b5a0ebc6248177188203d4626417798d616b462483af01ea069c0bb40f58d96183c2c884bf1d9e1fd43f18857101e2094427862f087210cc27384ef0b62197407a820b1fdd05765e485ad075e0f4c6248bd1191630dc6478ac7188e31f42c986b701e6183c2c887890f261b243628a890f0e20240ae85590ab610dc2458341903e0d021e9c5ad051a34ac6928ca117da34a468980f30c1e164403a90bb0fea203c21b8485178e3a2466a409388e2024c641828d1a39024e9ff845908e211f4227843b01c6112c04983d306e20a346884093a7fe038c22c847108fa113c21d844b01260f4e1468d1681274ffc22c847108fa113c21d844b00ea16442d6952517920a346918b430d96117c1f483d30ff21fd43f18763104a213c04984f10186141421685e10b61117e122832e889731146448c35179e1b2c0c9859318e20a2c3c78c7710ae268c1628c6c82ef30cc1b88c3081c7112c22780e302ee1e0c711445d8c0612841c6417781c609b40bb845d089611f422c93ff08be0f047f9803508de24ec2d68489a88a416c3af81ad08f3069c61d446f8436506222fc17708160e34072427b870a0972071c1770896102c24e824504f602d4071838d935e1494822427b889612745e3844f0956180c12d417788ba112c23e85ad27fe00e47af852522f211bc0bb849d048a411425a838d017a41c40d48a5319de36dc65b84fd21d505de205844b089e16b4300846f1ebe14948bc852700724ffc1368e230cf6013422f898301b205dc2ee827b1a9511de3828e5285271d04149446f88ba112c227847d08b24ffc2378cf11972069c6dd445fa2f2102c22f446f8bca112c22785ad24d2286222fc04d208a44c424e8e231306201c9fd445d8896113c238840b0b5a18049088dac88b73d7c29291790a4e00e423893ff009a4114898849d0942180c0698983081a079440393fb21e2293c6d5443b8876347a227c54d0ace1fdc210800d093e2772225cfb1074a0e9c8688f031ff6149400683cd091a2dd46228beb1a3e031c2f28801143110ee1468c84886b4ffc7088e0b086a1164238847d1c0e069c6654435874a0e9c8688525001a41bc703443198462f7c61481a7184910a603c85bc8843001c2c644199a0a069c6f4441799561b344454415a93e181a024c56f140500a60fa9220802f005c4ea8d6a802f18a400b92bb2039005e65482e101b601247ae928502b63ec422c8f5f0a6600d495d8471005205cc255902f00320cbc0e0807914a603b41fa8431151233e467b801719f50ffe2b383d487f71b8438d43e78a4a14ac42f43d5800e1c1a1cdcea713490e062c0893a86db36f433f8db8857f0c0c15f8e9d232d0d4e4e287a0857f0afc18180070a5214bc29694cc857f0d4c15f8079161d0d4e00382bf00120c0c41a85f111561a2433483530e76098417081df07b90d4e181800700120b3a15fc007060610fa0c6c18d04ca3ed213bc00704b9051e003814683a3001c3004147811a051a0dcc03d1ef5017e29b805e8347001c12d41199aca30046598d8102323682089c1a3022603f41c282568347062c05f87052356068c0d2c40b057d068e07e8113070a02fc2b181a3065e086c05a912d012e05d604a94b922ca05d20d1c5dd02d702cc7714153949e1d7a089c0091f5d02fe0048faf0012044c20e870501fa01745a6915302a6496c12b9591017e4f3a0a9c1530012044c07e84a9094605ac06a82a1125505ae20e805d037248dc50892b70bda239c9194153801249942a6944082271c14389899524750126838804902a503fe39d80090946478204dc7651fa1011e023840881231c6c4c68a54804705ac13b9072800f07c4048809b0046001c07f94450ebe2f2c80e846914fa057c6798c3b035a068a07fc00701fe07c4027c2d305ed001e003802381fe024401181d0800f07c40d2800728a2044c04d81c307f629f464b804f11f5044e07f858b102e11cc1cd404f81360024079909707a9001e07f809b034a02442c3858b03e2160c2f085fb0be6013c003802f0b1e044c1a98be519e6325c29f846907423a0c3f086c30da21dcc7698ce319da0b4c079838119c10d4e2f081f10b16026c07f804f0b0617cc2fd80070b1e25a48548a7d0f1a1164110885313ee1b0c9fe41138b1e33bc6da90a90f1a214c47d93fd0d863b4a07fc09b034a07c400480ff0ebe352c6778db5051635dc43692b714f903fe04d81a50b0e162c2c1811306a617cc53e92b70bda008cadb80fe86a7044c0f8809b06a6466482d43538226026c004809f20060ffc1a98a7c856f36f41408d50822707c49f48cf319ea1b2c50e40ff88ea03fc25d874106d9026e20a810d034a02442c3858b03e2002466c809f1b0a33946c48bff035201e42a0828b1ada07040e382b704a235840af912901361e446c187711da64adc08942b799ca15040d48bff021a095c15b8ed3059a070c6df83e6856f33942a081a91b0a362c95b86cb22020ada20ac1a503e2002466c81d9195a00dc89e43ff8b16002401195b7200a12ea1fdcd8314fa33b21f3c23510b233921f1cde51bce378c0d38cfe87bb0b741b089868737) (ReplayFast.packedGroup 6 0x14c06980d91ebe3fa443d81cf000a036c7fd84710082149c75980951c7203b401c806524c6249c02e81a90a66116495d841f1eba21c494f870506c20aa475391ff23a215740d082350289014e0a6801380263a12020c4cd09961c340408a7707c1004e0098039083e0e12009cf5d00820014a49807d00f60614009928b062e2ada009c07b00fe004c7ae825b18323d7c292824d1eca10b471192268083027c0208fb11eba096c0e381c100a601440e4803908e2127454b928b06b20bb4529810b28162682020c09f043e00e420f8f5d1c923d7c12d93c3296214a481f82c305bd007650a893b09ba2872002c01d1ebe14948bc8fb100720014026838d08ba0364069840d13e900169ff809300ea007460c8073000a33cc30084350cf6388a002c041003a3d7c29285331f62116460c803900ea3924071809327fe0e4422f83f907ee00140788e1b197a37cc0d780f481e303c40a0816d02ba328c0d78d2682db2f7c0d78c2482bb03c40a0802106b6424a0a0c14119462f7c20b8a5e8283476c693948f17dd03d669791db197901ce00e8f5f0a4a3ec424e8245079a01cc20e909a81e337b420c8caa80e7091400e8f5f0a4a3ec424e83cd017a004c1c691790a4e00e4724889514a6087c32585171d6611da020c0e30126007460c8dae803b01d4020855125760ea4006801d00e654cc70e8b34818f2c3c1e640738dca1b7c172867109261a742e8920480e3167c866808d0b75007600e80411c924aec5e48f9508b201d4071809327fe01c403980c701e21b3c84940f1997a223407981170ede1e3c74c82891925031e9ff8e4900ea010495d801d0126038c03880731f2a116465580f3018e31ec6f881ad0a7608d2063c459034d01ce0e98073187e24ea039c073185606c449d4073835e24ea038c1d30aa20ea47ca845902da01c46238d03194206ac49d407197920ebc0388cab1bde37ac07994472126183c2a287890f1e2a244048857241e10dc3ed86a9122a19f476a881880e301c41448c8e80e32f24039807105121dbc645878f0b2501ce1448c3680e339d41ad86b6803b038c6d5801d01c6318a00ec0e31c9201c400e893a80e301c402080e300f254cc13f8d4880e3038c67640419c92038c04993ff00e601046438e171a42333423580711846511c3c887710ec23fec22e80c31e9501d62278f0280e334842a28c87199a11ac0d69447046a1e4407887711b8a01c46ed893b058a074a020c07301c6024c9ff90d108b211f422780f5178e0e345e483230282328c5f78d2f19ae183c02080751a2a0dc40638d1a80eb03cc03a875116490506868847d08b2024c9ff807301ea0e3407183310861031e063827b116503d6868847d08b201cc071809327fe050419193ff0126038c03990d108b211f42428141031e2f2424e8177032612fc07a815d28fa285207ac4bf00ea183c07a8433101a1fcc1e883e904da0cbc665419384e638020bbd3ff012601cc868845908fa12140a0818f03262f7c0bb8c2883270dc486884590326057470888cb0625064e65d80f58c1e03cc07a418f9896328c697817781e6183c21b88130ee6506a0a0d0d108fa1164039809327fe00d4026845d08de05740a08c4b07be328a0aecc9507be32f20a0c1a7197501ce071809327fe32346938e1b1c264344307845908fa333c0798073090a03d621b82b1102501ce0798d27004e2f1c1c68d3b184a0104a238789101201cc3a4920f1aa601d425e90c31bfd038e246847109fd024e04989af1ff611741c68495009a00d443d93ff0b5a038c2938525079612740a0846f01ea1164244893a828302d402680350722260c206880703ca4fec878918c81eb024c7fd845d0e5221ec2d680f50722116a07ac04d006a11bc49d8dab028232d2049c0931f620e941d390d10a4a00341e6848d02ba318c7d890d1051a03d20aed3ff01263ec486883a50a4a0e9c00683cd091a0574007852725a216b40bb8c45041a2d0c68e893b0d96295c66e836504f105de9ff80931f62434478183a50a4a0e9c00683cd091a4b441468c850446091c225415d9a460a3464440f5988a0a3c6804093a7fe057467a815d19de0574071809306e233aa049c15d01c633ac04980391ebe149407a844f0b5a117c1fc83f7000903d6238809302ba33b47af853308fa116407183af02ee117c1f480f517ce326ca478cfc82ef1ee464e90df19fd05760498f5f0a4a00e4227847d08e2116407185ad27fe057422f83f907ee05dc002d16522f200144f2820120e214541e6842d202212841164177a7fe038c22c847108fa113c0498f5f02ba0dc42998177031e064c0d3828b1955064e1458d7c831f11641d7818f051637ba0c7c60f051632ac6058de11bd62dec07985930b221adc3c4878f10761b24362880910ae15642ad8437073e206c54489150fb505de2d683ac82bb05746638e091836380c70286cb0b26064c3c78dd510ae268c6e082c505160f8a0aec4551ebe149c299808f075e05740bb8cbd1c1e307c0798e571bae08bc11a8789035e20246f382c51b862c947388dfd097a3aca0bbc3af011e3d7c299815d08aa1b2c849415d88aa30747068cc9045e1adc30780f3046a1e243c786cd151208144048857241e10dc3ed818f122a1df40db409388fa116407193ff012605740bb8d19051a31fa0bbc1771886))))) (q (q (q (ReplayFast.packedGroup 6 0x9b401041859c4600820bbc42d004105b60a3802082cb001c13040918cd2162449a404787e6024200dd1691fc62f247fd91691fc62f244ea8321095a12a40b69405003645a47f18bc9000a05dc1978fed008e461a00dc49f095212b48b48fe3179205944ea832102da523419d940508e2006c4d7852702ee0cbc1fa818525ee10b20c2c0df0f860194a0c945b07ca42144924177a2d23f8c03992a682db45a47f18fb31791059e53b89be82cb2f248b492bb1fc5057676187bb0319051e2058e232782103a022c0451061050603c893a827f42f459f411f8b522c2a08cc699082a1a2c2b24117882a0dba070c91105d638e407040e78c920f14073411586420c3433a4113895603ee426918681e70644a23407b8a961082023c04d008d017e2e380a71c7a1d9414c402180f600846d4805f04c2001c34a854b25bd017e07d811f004236a407984730229008617380fb196633aca23878b0e9e1e243a585451b4611ac03d8c01003e03cc2178b4b0226363408b8da50042017c7e783bb2172422c306860b0cfa1efc2e28340822f50940794113800a0b9a07dc0fb01e601ec130825b05aa0b1c9f68da91aae184401040fb80f6001c07d8da90d2a152c16a92de81f7391c173402180f630046d28ceb0b261e2c3a787910eba1e243a5853b004203cc2178b4b1b1a06cc137857f2172422c41d83ed0cf219f42e485910b2a0eaa079c0f3022636a423f847b01f5044e079811319d6045c23e94471965045e15780f282271e443ef80f308b201ec6008ceb0042151408983a11b01044e2a2807b180200843c788570f221dc43c488091b42183c079845908fa32cc5498da281e7368403d8c01022636a43078ceb0042151408c8cb301e6119409f87890f221e3c404877110ae39c408b926b09ba368a09fc119196633ac08994471b51046603d8c0119d604646d28593023236940898da91b4201ec60087910fbe39248588d80823336840898da91c8e36042308e471271044e0898cb3028e12046c0411380f63004675802102263594086815f02323c0c6d294010f221d7457e80051b19044e0898da105aa32cc2318d81022b154c1698e1f28b1044e0898cb3090224e2089cda101e601ec600801f027e35940af81150eda1dbc3ad878f022636942c98cea822701ec1ff8113180104fe6d081411b0204fc7818da4827f05046c08ceb0aa614ec8ed8e1f027d01ee03d893900f636040b2818702ba32cc22c846d1b521a5c25b816519d60574659802b04aa369403d8d811d321e243a584631b42093c69b8485091a3a5c6c6407b806a4cac01a823702ba275403d4165aa0a3ecca8289d51b5233ac2a2815d1966359401a8da5280219fc3c788570fb608dc6d0415d90f654120a3caad19d5047e08f8cb2828329f4675413f98c206ac1698d7281f7368407d8d80823f33ac08692e11239044e57e8d8c81df1b6c1fd400b863203f4186832100b60c0c0778113007a12ec22c95391e72002c2f288f10f4a2382005c113007a0c0c02d8321061a03bc12780fd2a723ce400585af0bca4f4c4ce8a470db22902089c0fd061a0c8402d830301de044c9d8953881df27b447980ef1331044e07e884b049e451418682490642110c181800b11ae23c447088f511a6197c9eb8ea3135615e42e390a30f92078425d860d0d8e11641cc86351a8209a4431400b861a0c8402d8303001627bc4cd80ef935617647b488e480170c84186805b060615e44f08443135605942ec810d0f9a1f2401787771d86059c47281e3027e03bc4af87b10b8e08e414c879904ce002a049c0090a92481404941019c72034c0804025804a4dd431c8f7c82174ba498040f58ad21082078c69d0b7903b629585270841038e773895680eb001c03a40938c0e255c21040758a9a0e9403a84a900ea16142168113065e15341d4800f001a024c1e68fed0d321a2c0484093a65a01d203ec72b0e4a2a2a03ac07d0a9a3d7474f83a50752003c34f800727fe2d3421684270126116477980748127108429583d71ece0f940fa853481030f9426086bb055501f62a689af25bd01d603a847b1e0501d66358f031c8e11c46168c6308f23192039c47b08e201cc004804104da1274255822b20063efc3a081e900ea051c50788e9127628544f088b314262874054834e80eb54c4266800f0e1a1fdc1d485510bf901060398471000a01d4003804080eb001403985d1080e4f049d2852b0a4e169403a8607084101d60398005278217443d7860080e701d40398e2280eb01cc136800514ee1c4c02e803900ea00e4238800500e609b49398a770e261c14386807d08f6207203ecfb30fee0ec400784cd14a901d690b8a8280e700e424e84ab095208ac0398075253e188c38e919711d2284c4f0923d02860fbc02d80e480eb00141dc922b00720dec1ba892a80e711f401c80051ece50a491583b903ea4e42029c7010a2d01063009403099213340fa8e87298500e6002808f00723d7420f801310f64aec7fd8f5f08e2149c039804100a6002406d927300ca253403a826d0456188c00e857123ae36ca03acda308b201d203dcda300eb36846d48ceb034e32ca020c91f1d66036c020806503c901ce009811f002621ec01c841f00a6036406980951c72040416e801300a60364069809500720194493807306424232039c013049e) (ReplayFast.packedGroup 6 0x3bfc80c804b826e012c09484b7013a1a5c04a872307090276094804b006e027438c831129f1012e0e481bd0362012c04a895915a906c6190803905aa04a438c9005096e124408d419f84ca0a520cdd40b065d065e15b8cf482cf014404f41538d3e0ae48d0869f01da054c0b38b4d04a240aa0b3c2511f5e0094a69869f01da233a0a9d0d905ed053e16882d309050526205816682770c7c1de413581fa10b2090c40b024104be0a482ee809707ac025412b840a2292091c31507cd041e0fd954081d312ac4fd40dd8672072a063c32d0e35031638986c081030acc4474055840e0312025c1fb0d1d011602695148067267c212402382fa011401181c52049008e0be8023006604ea011c475008a0b2c16b802300aa2cbc0258259000e152415e868b0b0a1b7c49a862704d501560228023165e012c12c800713910116011804501020152022d089018e01143538023006605f412c8b2f03be04ec2a485b3057a11fc9ed82db0ad6461479f952b0971031e0be861b0046023e0038258808b05f4812813700f2008c025804504b2001c3cb4045826e01e4011817d008a12ec85e93e50b790116011807902fa16f415f80452005008e5ee825500460a0a040c0811fb6174c8a7901b05421c34389803302fa09640c88faf0a924974886950d0bae12a4506408182fa44ea02ac17d165e44eca598fda80830acc17c40318aba1e14a00400f8cca003c86385d10496023413b84b10306106c7df400f8012065c12b4001825e003c02e80310d661fac82189e100020c148cb86451321000600780090a0a04bc00a8031000224ec82189e114321fac136840b112e1f3440d818b0caa29dc1d78055021a0104217843d090e284a020c04109050156097850504da102c0078031002a00043f580091276410c4f0818b27f60f6c53b86551432225c3e68777279a284c21e83c100824314241403181ba000600780150a0a09b405a812f0816066c10d803107b6000453b870d088a023c03280e88003102c282826d025e003c05a8031002a141c00040319ca61c347c640018012286410d819b00aa0ebc1368af908160f6c1ec83fd018e023c5e38a13088a053c351899101023e9c330896f103e000200ac00f025e1414136840b002a066c0188a7727f60f6c10d805500ba031c259408f9822023a063caf9016a0544206808e80631414097800f002a066c02e870d222a00c422484b2811f086c4da88508063086c13680b511de2be200ac93b09c22842007c12f0a0a09b42058e23001e005450884e10281005635985d1201e00541ec863f0ca224044cb40158e6a041c374400f8a0a09b471185d1025e141c284840b1166287427184df127628440a98a13001e00541d7803110d60c0c4f0838b0f9a206c7d38991061e023a018c3af0606054c0cd85d1036a27841c587cd10363e9c4c88031011e51c4095408f91d216dc18b8a1a806300340634015881609b4711819b0ba240e420385e912de02940f680bd21da52c40e6808f03a216b40da89e10dea0faa007c40b04da388c0a9819b0ba2048c00792d70356101c0f680bd002a07340ee8164801f102c1368e2302a6048c0cd85d1001e101c0a385e903da07ec05e81cd002a077412b9477161e15a49aa84b8801f14940a9812303362f1c1e18257001e067c39881de801f016c0cd8eb1026a003c018910f136a074c09593a9043a0d1c4748991283e278209ad39f25b5048e2e88123026a502c6ad890303560f0c1ed90ec802b07b400a41aba08a2f1c12b41538336174498c843d222e132c385870107b61a1487683bf131a28c4002939c825f135450a84d7028104961ad820b09c616bc28586fb1de101ce04180e4804f1074311401786aa104a009c013002e00840398ffb23c5004e01380170026005c01ac02100e63fea00bce4904c2005c013805900724ffc01a8ffb030605cc23884ab085a40cc74782ef2832516c0a9402781f6098200bc26100b24ffca818039006a3fec00b80df08e20194a0c893b255e009c4638b39035a53aa013c02718c631ac0798c2c804f009c1468daf054a36d2008c011003701d47818073004100469ff801b1c92016400884ad0082285c16e82ad291a4be41708347119a23a450e89e104224fcc18e835d127626f4271832b0dad0106205804104d900469ff801b1c920e941d3852900220492038c40b00e209b2092ca11142e0b841a381250e661cfc50e8f5713c104961708a11142e5234a0290e11a1a0f7449d8f3513c1006e25484a3074e00441d2852908a63c0c9ff90d11ff600e4724801b000a19dc02c812f024a38547e78df8825f08345084125851a31c46428bcf048e237c61a407194ee388a02cc1ab257601d402c8009024a059202cc1ab27fe01d495d867b235e06ac2a8803904660ea41d292bb001a01d421684270a261274130825b00e23cc409792c7241a166c02c412f884e15441d4800d0dbe0dac09741af84063142009c01301c906ae010855100e60e920d4c9bf0041069e0188f6f0802036c0d481a701fa036c9398da51b36283a0d4c0d9228e00c424a89f4834f100401c81a70352036c004856d0b7a062c9fd8623070d06a606d8020834f036c00492110041068600484288327029c109872f0f4611343e485771d864f7c12e407d87123dfc03e4191885606120c7c32f031b)) (q (ReplayFast.packedGroup 6 0x18c19780dd00ca035c06f80fd00ba00148bc84950ae64ee4241898f18260962031c0dd00ca01a406b80df01fa0174004894f1c72021c56c84910f3e12e46099405291a423ca8d806309324022083c03d01ba037c37883631dfa05ec4c59571020e1ba439b832e82f7037401e86f106c6062c06b80df01fa0024a6991b5047e093c0bd873728c22a142aa8e4905b905ee07e803d01ba3cac59f818b00d2037c02e8009211e12e400294e5052105c606e80d701fa0174385870d0552093c7b940dd81ba036c077c2d300160bda06ec06500d2036c06b80df00ba03bc0b880dd05ae25443fd40dd82f6061407781711716037c0d180dd03aa0e3c13a40dd81ba03f412c81a301de06140b8817b00ca01a406d80d700ba002417b836f0b9a12ec68585b9066610748a1871a81bb068c0bd818501de05c45c580db01be3bbc06e41a381de063606d892a830b03bc0bd806901ae037c07e805d00f219543fd8185031a4f1425d84b70e6e39fc16c86dd0375063607780df00d2035c32a81851f76019403c805d0caa1fec0c582d906c61b743718efd2a36292c0e18a10830b036c16682f681df019403480d701be03f401e91bd03161b9c370835101de06141e48a84830b037c8de807900d2035c02e86550ff64af20bdc17b0c9246f20bdc6490f8603f406d80df001224ac12c82f705ae05ec34985a7066603741b7417b945e450a0b8c17101b611fc119417185a60174166864f02e239fc25c82d300ba193c06d8ead2b8105c6169864f01b601740b88ead0f5105c607e82d300ba0964321864f0cae036c80e832f21f205c47f6907b03aa47ba0b8c32f00ca01a402e817107b60794ab58a2c82e30cbc1f880db299e41520a9c12902e1038e005826100e3001c0e5406780160982029c1f503da014c266402587fe0f542b180e3001203f40128067004201c4114807280cf038c004817b00ce054a0bdc0e307aa03f497440678d2a019a071c69501c6019e16980670a96011c96f40e387aa15a407182d500ce05ce023825681c7038c04f823281c70f5434a80ed07fe152c0bd807927863b4caa480e3248212e2071c69507aa01e42b180ed02f6074c0b983ff0c96087c75990190812038c3a081ce82f711fc09486250b2d05ce0fd8e290e3252c2033c3d50ad2019a0b6c009243e062c32c41679326128422b406780ce095a09cc05b289104563248376820b1ddc40d886f018307147c88043018103163998649026a1bb2060c72506e625b448a82170cba14dc845855d0c56211c3a7874b10761a9442485c906f900a661e81af18f1002e0148039018201e458780c500160024082831f061a04e444d824d034504160058009213600a2062c0c50182002c003800902f604e4a01868d020a3cc420286ab0b3e3acc88b90c0820b002c004817b000e1a340c640c5983200a600581390aa2269c0058009063e04e48c381a30aa20c340608079161e436c7ca90cd049a2f6401482a68183002c060808d1f2a0312060c00b001205ec06040c582724b2400540c18016002404f800b0272002c003937f01821d044ca949c81830c3428085510016002495d90cd03464b9c0b6400b822a002c0c2800b022a10b2005c0c10a9e002c08a832f016a017408284c3149a481406284088183002c01e805d022a0e1495d80db0b7a0c840c587a107460b44a9b400b80160e14060825b0a9e00f408a830d1e224b9c03880208017017408a84f3001502761b0809c822b059c2de8133022a027c2a88549050504560b3854f0b7a1544294852502e60454522417382ce153c2de8385031600f411492c527b6036c1d14167839a05cc2de816705920d7c90285bb16d61cb48658737253e017438d81330846125c247913f016e1e820e6c1670b7a04cc04f90cb0f4105ce2de81670e6e434a0b3c5bd0b76481439b859d02ce188c28b81ed1ca607320b3c5bd0e6e16ec4ca82d316d650cc0bd8385257604561688115093a123c76341358d621abc9af948c825f04a410c812f281e01ac82e41038d2e0e1207bd23d01ee022408188891261045e02e81668183001c012404784a603f40e581e1026a011c25780ed039e406c0b98225078d011e07e81cf04a6406c0608117008d030609a80fd227607840e584a30181045e07e913b03c2072c2958ee0808f094c80d80fd227604d40f081cb008e12a4060c0ed1dc1011e1ea8253203603f489d813504aa3ab402381e1039612dc2c4946305ee030408b404783c2072c09a80fd04a6078c39e85890b0a128c3458a4903d6406c028913b03be087c1018047136a0304a70420386f624aa0f5c4271f1d078e09a805101fa44ec12981e1039603b4770901b039d078609a80fd013e426c028889a839f109c0e6c3b90041072e2a4920505c504d607e8e23026a00820e3cbf5038e3e5c17f84b3096e07ac9f141c78e0619a41bf41c5841e2ca45c741c183821784483841114e20c2c50041c19182226418588ac836f29041858ea300023aaa0d9c5270a5e167450341a983a60e0205bd0951409024e05b86ac804f017438587030126124c4b380270971024e38581b70e0606cc0d48093007a098406d883083531c4c3118a77035106de32a8f2a836706cc98681b6837b290c18589ec836f01748cb41b58b8e3db20d9c05d0e0612e4339915323dd06c61e780e4813b) (q (ReplayFast.packedGroup 6 0x32b46578b77197100c6018809919cd00c60188b771b66148c67840319096361c0188ce4815f199c33f8c66813b151407940919ff6098203bc703091e2982024c00b0215007e4f08087003e00de01b8a16803f278402e88e9041e002450c8f7f0f923b0c93f8a0f012207ec05980af12de3c34118801f00b601a40248a1b0ef2284ca0f95651321012602e88e9041e002450c8f7f0f9a1ddc2518a13283e3e444c883032291007e93f8a0f13c20174474820f001228647bf87c91d860244059896f1e1a08c460381fb014a01243e687b710361f441b980c3013a284c0a181e700ee02dc3ce8991028a0c14a0f90171f4e007c3a640b793c201744748a1b042e18a413d409d801a278402e88e9041e002450c8f7f012207d411487cb10ca128c50d849d1422145c3118701143a133c50a862d09b102460069390810f00340104049801a0cf201bc0011e4100ce00680e4803317749e5400d803200cc024800d006e01f62059064809301748cb8037a3e2006603e8037063237dc00c8227071e07541cd804900ba021c04880b711a2246c4978211013902de11381d5071e024418c8df70fd62744105897f013b171c132801908162fcc69e815f194e2fe416b85770cf502460048a68810f021c49d840b013a0244329409d80122732048c50f105e1dec2718f71050e1f12043c40b024a24ea03ec009006e0064113838f03aa0e6c048800d00fa27642d785bd010d01f601b822706321e040ea838f00320e6c6fb8091001a002404e8d3d0b7a099403e8d68813b00344ba800d0032102c02e80091f0e09944878a8717e60c240af84b9136245846534091801a2902043cd4f001a4a5201bc0370093012410d809d0092002c10d801901220e6c043409785a64682048c091003202d4896901b210e02ec02b840c8123003400c816b043600641cd804900160064043d1a105a60e1203ec5af1301012603c91bd0436006402486d306c22694495404986ce01740248079001a102c0048097012a021c03e809100ba012400680190fd6238c09b94070e1239ac4f2408780320174043409186ce012400c805d050a021e0438d7b0392238c474408780f200342058009031101f6075880323063aac1ab8159066e2412024c00d081600240d0807906ce35a407587a5230500de00681a480670064019825b0316181c34f8649026900ce0c5864900661a7c09a8606806700cc00c80c3006e116424f8bc7030100de006805d027d00ce019801927fe0e12019c07500910036205930d001a00dc019896f083a283c2e580ad00fa002450c89e100ba4604099873712763e0c1aa87c91d86057460389bd04c620c408a919680fb002450c89e10e5e0174474820f1e0e17ac4408f6d132208c48cb834726ce03149ac40498032098201bc033261a107400c840b070a18a434b830300ba0024474896f141e278450c80371436083c9ec848521461f443e4865f0f8e3b0c192915d1e1900de02e88e91426278410b8321143500ce006822900324ac2006c0d504520024019807d017e00dc00694d31ef615a411e82eb023203b403d8636806f01f400481ca801b00cc00c825700fa02fc019930d0ad201240068037012e0934043873d0b120244870949f131a02dc1b79292810f01f42b48049001a093401b807b237201f42b4807b009200341268097006e02fc01980d5261a3c5c30f8fc506c602da024c07d0ad21074310801900663a14114805d0186012429985270a964364043904113ea093417982dd01f211643a34087809201f42a58569006603541148174809301f42b480bf003200cc06a8229261a107400492df0e7a021c04a94b9280e45947f281950332012459d40878ad2017484a904113ea0284063807f1d7e527c1b791a080fb0064130803381aa08a4986841d003201740618385004a24b412d862100fa0b54019823d05a623fc0c08459038612dc30c866d233610344dc403380320e1416a851300fa1074012825b0c4224b406a82290012030c0c08459038600cc92c816c80fb006408140638a9a03d2013c6910339006606b801901ba03f40138321280a0a9ca4680632a8a1ccc0dd40638032036c00485bd1255009e00480270b7a00640c64027803201a406d80d701be017403c818b007a24ac03187fb00fa009c34e407d81b600643d0406381ba0b8400c93c5031603f434e86df0dca096495e82f5037500f6005892a8033037400c806501be035c0a8806301c2021c724803d083a397406d81070bda284407484a900ba23a456c813d021a01a44a6930d00b60c3409b893b025605843bb87cd00fa13f413e89ff061629aa03ec009068e01f4499875e82a3037c06b80690032107472e851300ca0174004894f1c722b64248922902a2115c8fa861c82a33e14a8d870d0b4e4f2c13a40638032107472e806900ca2534034806501b611bc083803d003a1d7a00cc06500d2018c04590c30b52201c06b806900ca006406f895b02a2253c28684cd0e0205c2031c32f01ba019406b80df00c605ec0f99191010e157c0708005034720e40c2c483142105ee004817b211e0cbc07e8a2f00ca0cbc004817b211e01a4031870d09a20fa4083803d01ba036c07e805d097606145278d911b6a36646db8db318ca36ac2ae84a70b2242ec3078756830b019403480db01be04dca0c417b945a) (ReplayFast.packedGroup 6 0x195c50881c3162a03fc02a40578c32070c3218a10809300240038041016e1d040248005011a001c81981ba8093002400382cf0012012444d8007008200142aa87411d5a023c121805728c24212024c00704820962020c00900ea044c7fd401d800a00244598a0f13c225bc174881504c6026a00bc0050b79005600a8a168007278400b8003287e465c0a5804900ba02240078303003a4984091804112c64f844534041a4c208241aa83890f9e216c15982d905ba0d8c03d826100b63e4c45c889f0e4222f200bc003287e465c0a5804900ba0184044800f060601ac00b801d24c2017c4a1889d12520acc02082d904620d8c4c485af128d017e00b805100f2482c4e194d11199005e1608930800750fc8cb814b0092022400783290692005c035805f13de27b4498800300f227c202fc089232e003c02e943f029601241948349002e01ac132801d119a02643ca805100b6250c44e821300bd026600e800f060622dc51e81930426016c02f406b922e01440358974802f0174007943f060602644bb8965113e00749308f93002e016ca24897481330174007809913da22e400e926127c102664f085c704ca0c0c00e82091f0611343e485771d8609641188296810300343114061811250fc181870b0d461c3403087590132471c15986b501020bf417d8e9103f608c405485af014a27bc47a801d041e0d5c0da40a9801e49b2052c71f0b5e029400e83570bd6076c0da40a58b8e0de44f3865d0f560eac4f1840b080d02663ac83790d46003ca1f830301320d2405681bd0616171c39389b704ca000c74886b313d23e643e087bd0f4e0d1494e865d04622fd44f3406181121c2ca1f84db0b32003c1818fa300c2130c16691a080c3003c04486a30e1650fc26d80ad029601242cc8349014a0c0c7d182b51f2e47a40ad870d0e024a84054892b032e19fc8e8825300c63ea49218e7d03b201842368f290d6602ac0b38cec815b27bc521897903ae271a054c70b1f2e4a8438680f0814b1c2c3868cab192e329c14080f11975026647088f303ae2362024d19702f20224007805d02520c0c1cb817d04c203b402483c681130c0ca1f823b001e05cc8da943e80d701aca1f823b0a0a003c151901b032101ae3ac8965003a23341a3924112ca0d5448b400fa87e0c0c0028055232e003c044806b015202b44b2801d000a02b44b28215029600247dc88cd106602643b3805b019e032c052813b11d502b600390071e9d02a6035800f232e50fc178897480d702240078443287e465c0a580090606029c01880a904263cec056805b00d638f43b388330f9e0e241a380b30432100c09740b39f722502056c089001e110c01880a70606002402a9197287e052c0548f3b233a250404c88cc8153110c4f582150a2220cc3b380cf019a016c8ce89a88133052c8ce945d247a46cc4dc4089801e0024a1f88a9116e0074466941306ae0d5445388bd27ba2272007d43f232e052c003800500120c0c028874105260234044800f115222ec44e88b50e5608241aa80ad0b960e243e48ec302ba0a6c45382310081003e0288007001e029c0288005001218044908b6d08163e5c2e18ef3046203343b2829a8113022444f408d800e3d3a044c96512f2245c4b888eb003a1cac1aa80a91309021600391b480ab465c25289e1000e0014300801d060650fc02a8007000a12849e8801d001248f404288cd011101565fa824302ae19cc73f8051233a01ac3d68021037e04240cd4053800a180200ec01d00a601740188e2280a746543f5801d081600a4223401da32e286ca1f808d00ba22cc028830312760154028822502960174205801d27ea3efc25581c70e061c141dc84a5178e0bf42038f2300a50156028923d04261cac028805d06060e243e8877f0ed2015477981690192043409c408d8e6e102c9fa91968063102c014c00503a1003e10382131261001600380310816003c3a080290c0a0024779809f006200142e88c5d0222305462f4029801e00c42059002801f00c420580050012002c13681470ba206cc81c84070f5e02f400790db161e56fc3ff802901660232014c02900120014018840b04da174420381fb001646740948099114500a600480050062102c13681b3001e56fc86d8147161e1ffc2e88407017a02e481c8059013e3bcc05f8029049a04b4018840b0f66002c84240298062102c00485e10016095c59787b311aa45c491e91a7005102fe00790db001200c40028147161e1ffc205826d036656fc2e88407017a1ebc81c800b04b202ce126834d23b9003e018840b000a09b42e88009028e1ebc0d9800b0b6a1cd435980b303e21c6c00781ee816f0b3c0ff40b3800a40e40d985d10b6a1acc87781f6806302cc00280090bc2001c95d802101a2008c8b880308167008400589d680af054c15f404d814e02a44b84005801601343108257009a0014a42404d8ba2015c0598bc70ae60014004814d21b601342a781f92a020d4a026c00900ae02cc95d93ed009a2cbc0d140b3800e0236005825880af001c0334005801616d400285d1011a095c02b90fd0cd5023600285d10e6a16d4005804d000e0234335866521fa092c258841b06fd001600287350012002c3108257229a01340a68665165e27cc04686710ade2f549b186db091a06a441c830681334cd489a40318062)))) (q (q (ReplayFast.packedGroup 6 0x1c4c03b40418176421a01ec0050001009e0258026806f01e400440018002010201ac00101f500ce00081c0804f000401340238002008a018c00122d900be00082ce8053000447c401f80020ee200ec001250900660008e608023000489d400d8002109a004c09f00030064004800d23020002006c01914390006000801d001a286c02e88e9041e0044181801f06ae0e1431481270df24242006c05d11d20044181800d0e7a12a47c78a1102c624ea00ec0110632278200cc0810003285c00883190606021c00092148023004400c83470039006600f800d044e4ab400c4011803e0034008821b00f2006600b8072802300646fb8011005200cc0014029802237dc001864901ce1ccc2c4858527b6270200cc0191bee007600e8028803337dc00e80870012024c6fb834b0022003402e802f0062012438993fb118600641599417067d00c66fb834b003e003438686bd0d7e06c2017c011005e37dc1a5801d00ba00c438587010d7a527c350942d0c9e4ee2018c01f0062162413040319bee0d2c01a800d002200bc01893fb003e0d0c0068394806b007c006852f24060aec0f480a3225500c6006870d07fa17542ee915f22560aec2ba402f9bee0d2c006805d005e29dc1bd87130e1a38cc024915f006900be6fb801d010e00243ea40118882004400f826104ae018c2204029810e00dc4f0401d805e007c022800d0452020a00ac0050b75003e0878140800f00c402986c30052013c1c1800f000e001400485e1007a0a4c07b801511d20c7c00e8164807b014c02783830e4a1b0c0028009031e1d0404688b3009a3cec49d80510079014e014804f0706003c00380050012014c3a08293011a01540188ef31166084c0268885019a1cac3b389450f9e4a8a02ac1331439014e014804f0706003c00380530816015496480790f4a290202ac007000a013c014800900aa0c7c3778061148d0156014804f07060152030c1b711ed013e4f0885d0012001c3a1800523c100f600485e1143a27844748b631de6005600a8a190053001c0028321087d005600a8a190706003c10793030f9a21bc40d87770fa60d5c50d89910182197c50992011422127401b9064802b083c98187c91d8628640048015061a021400e88b312de095c05382650601005650c838302b6083c00a800f137a286c01e91d31425005650c800726061f2c43287c91d861f443b48005001250ec18b86690052390c12b82310486013c00a82bf1ad100563148a190e760d5c3928005001222cc4b789bd10ee029c78682951d4a1bec50782870c761b5414980151f8d013e98187c91d8622cc4b780a7033d01067118176807b083c5c787cd0fa6041201ac00d22e900ce3248154805f00cc00fc0410016007c027800d0082008401789bf049e406c05a806d003e002c04b402f803e010416a801f008203bc00f8035125a00ba01ac229003e010404a82d3277a38e2017c0fd0082002c127800d004200bc0d3803c803f007c006803480bf362449e8a7c807b33c46698cf319ca17949c2401f80ba010403280690016007c06c80d3007a0c3419091a105a2459495b82011422053c24889f8807b007c06980d900ca0bac03f92b71c72253c0c2401f8082002c18c824f007a21e49c7801e8083003401080610082017c07e89bf145e0522030c04101fa00249d094dd00c20bdc03080fd00820194034805f001a036401089bf145e4fec99a81dd277a0282030c00901fa01049d094dd00d2017c006806101b2034c8b28021040226fc51793350b822f1c12c4061868e01043e1806500d2003400f892b282e022c81490c31cba2d64355405f801a010411493e2808b0034004805e808301040068009008a017e31185bc808b01140208ead000600248c08d68808b0204020c05f008a01e402081a719c1017e02292ad00050116043804502921c1400689bf24e6017c07e806500d202d41f4805d2356000c6b084b91ac6359c29c84850aba0ed43a587d7271a315c2068f6e808b01940348087137e02d4006805d00d6498c03d822700c24fbc5e38abb008901ee001923d0972357c8e3836e80d701a404389bf016a03f4006806b044e01846fb91530e0a4fec99a8259178e047c973406b80d2021c4df805d000612e405a80fd001a0964020907b25ce036420285dd037201fc2d48b0b0a0501861138ead0241017e02d805f044e003402e802122a63ab40328705097226fc09080b527f6103488e405f81fa021c02e80090006017c60c80d91ad2359c67082590bca08c452188f313da4f3c14587b500fe1de44cc81011cfe28d202fc00300832d54418401d80820074014895d001d015e16b9444803b00240a68029030600740c7802900be257402b807d06f5017e014817d0052015c02f81ab0a5601840f981fb1125018605d829e80bf00740c7802909420efc7fd9049206e284202bc00505d100a6003802900ae0024003928500a9015e0048007000a00744624055800a003c80e4049868e0d2c45888c28083001c014c01d000a4f2200ec029003a05f4255804114224adc020801d095605f42528a1100922c540e140498e82106c28a8041003a12ac0be84a514220014004808d23920ecc0e1401d8836102c7568741000a016c0468049003a0024003928480930124004800703be01047568741000a17fc167805717b2) (ReplayFast.packedGroup 4 0x340104017805a005c00d4007800e00a2016c00723010036003800c805701d40094001800e12ac0004027800e0002012c007006628aa00fc007003d006e0138dbd0036009416a802e804f33cc0138c05003621ec0168d88804f016c0158261004e0cd400d40278056016c00d802704c100ae679802b1b1200946de802da33236d2015ce47003700ac6dc8cf30036009402f402b803600ac60280490089006e65d8db5007231a40d682f7003600b401a846b05a636f201accf303fa00b40258cba805b00ac6b48cf304c200ac6028cbb02be00946de89130156119401f80431b5e277c6ca402b800e011c65d8db919e600ac4fe8db9197600b46c482211ea900b667981fd005a32ec4ea8035007236f46da82f718d211ac0d6804ba2060b146ae402d809636246798547197644a43c887df0059012e65d8fb319e6061c6b489d51b7a0db404e8daf08e20242016cd89197600b473d8dbd004a36e41c9839c80931e443ef911f1b11011665d8cf31b12164c6dc80251dd236f200ac17f21ba009400a83270262046a00ac4a5095e04c4791811d008a47b400a8ead287d0056257811d02621294028893b14220124228806f0d7214bc29480150c3e287450d84e526b5012609883271422014449d825f05ae0c6c4f08355281900160028b9a808b)) (q (ReplayFast.packedGroup 3 0x3e2578026801b0a7414f4009805a006a003c01d002201e401480790012007c169864906c60da4009800d002224aca22901d004600841db8007001e0092011c01f05a600ac00e401f80260074006801100721d7ca22905b08d62842009c01d001a004403c923300760bdc16892ef002500760068011006e0bdc3af8cd91422119c234805720b50036006849d004d003601380110caa1cdc37486b11eb20d8c03c8009125609d4020801f0019004600880230c92168403386e700160074119401180e2008c02c800b0d86019c00e801105c207fc1b190b51d9a199c31e80af1e49008e01180e28053468413882f6801b) (q (ReplayFast.packedGroup 2 0x44004944514221d7c234903b19b1000e007800d00061b9c0024003801600f4756800f00b2284400480032079004608b8026801b009c006811705ed00360048233022e00f2004c1290012003417b8019234100260188009001b005401e400982f205bc004892b016203b4adb915b001a276a004c009000e) (ReplayFast.packedGroup 0 0x400380168003000400880091422000ca22800520b611ac3af40058006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31228 : (runProg 6 (evenMask 217) (s31228,get4 s31228 0) p31228).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 45] [30] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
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
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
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
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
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
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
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
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h38 h82 h84 h86 h88 h90 h100 h102 h108 h110
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4553 u36 36) u38 38) u100 100) u102 102)
  have u81 := (R (R (R (R Z4554 u36 36) u38 38) u100 100) u102 102)
  have u33 := (R (R (R (R Z4555 u36 36) u38 38) u100 100) u102 102)
  have u97 := (R (R (R (R Z4556 u36 36) u38 38) u100 100) u102 102)
  have u22 := (R (R (R (R (R Z5373 u36 36) u38 38) u86 86) u100 100) u102 102)
  have good : Claims4 f s31228 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3690,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z757 79),Z5725,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2024,(R (R Z6799 u24 24) u88 88),Z2024,Z2024⟩,⟨(R Z2908 u88 88),Z7817,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u65 Z227 65),Z3879,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u22 Z1083 22),Z5859,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2182,Z7021,Z2182,Z2182⟩,(R Z3092 u44 44)⟩,⟨⟨(R u65 Z446 65),(R (R Z5026 u38 38) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1393,(R Z6203 u82 82),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7242 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3248 127)⟩,⟨⟨Z608,Z5503,Z608,Z608⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6543,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2678,(R (R Z7524 u24 24) u88 88),Z2678,Z2678⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3742,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u79 Z789 79),(R (R Z5762 u36 36) u100 100),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2076,(R Z6870 u110 110),Z2076,Z2076⟩,(R u113 Z2955 113)⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4827,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1171,Z5995,Z1171,Z1171⟩,⟨(R u108 Z2272 108),(R (R Z7049 u82 82) u110 110),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3119⟩,⟨⟨(R u90 Z491 90),Z5122,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 (R u84 Z1435 84) 90),(R (R Z6294 u24 24) u88 88),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u49 Z2518 49),(R Z7281 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z658 79),(R (R Z5619 u38 38) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1737 u33 33) u38 38),Z6607,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u113 Z2738 113),(R (R Z7546 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3771,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z951 84),(R (R Z5785 u36 36) u100 100),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2113,(R Z6909 u82 82),Z2113,Z2113⟩,(R u90 Z2998 90)⟩,⟨⟨Z349,Z4887,Z349,Z349⟩,⟨Z1280,Z6071,Z1280,Z1280⟩,⟨Z2338,(R Z7114 u110 110),Z2338,Z2338⟩,Z3175⟩,⟨⟨(R u15 Z518 15),(R (R Z5153 u36 36) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1496,(R (R Z6359 u24 24) u88 88),Z1496,Z1496⟩,⟨(R u49 Z2548 49),(R (R Z7401 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,(R u127 Z3298 127)⟩,⟨⟨Z705,(R (R Z5667 u36 36) u100 100),Z705,Z705⟩,⟨Z1809,Z6702,Z1809,Z1809⟩,⟨(R (R Z2805 u86 86) u102 102),Z7612,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3594⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3832,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R u84 (R Z1022 u82 82) 84) u88 88),(R (R Z5811 u38 38) u102 102),(R (R u84 (R Z1022 u82 82) 84) u88 88),(R (R u84 (R Z1022 u82 82) 84) u88 88)⟩,⟨Z2144,(R (R Z6952 u24 24) u88 88),Z2144,Z2144⟩,(R u63 Z3037 63)⟩,⟨⟨(R Z400 u88 88),(R (R Z5002 u36 36) u100 100),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 (R Z1340 u82 82) 90),Z6135,(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨Z2361,(R (R (R Z7203 u24 24) u82 82) u88 88),Z2361,Z2361⟩,Z3214⟩,⟨⟨(R Z587 u44 44),(R (R Z5434 u38 38) u102 102),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u90 Z1532 90),(R (R Z6395 u24 24) u88 88),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2610 49),(R (R Z7502 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3378⟩,⟨⟨(R u15 Z732 15),(R (R (R (R Z5708 u36 36) u38 38) u100 100) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1919 u97 97) u102 102),Z6747,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨Z2859,(R Z7708 u110 110),Z2859,Z2859⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3697,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z761 15),Z5749,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2029,Z6817,Z2029,Z2029⟩,⟨Z2912,Z7822,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z238 65),Z3883,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u22 Z1093 22),Z5871,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R Z2212 u44 44),Z7026,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u108 Z3100 108)⟩,⟨⟨(R u65 Z452 65),Z5039,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1404,(R (R Z6219 u82 82) u110 110),Z1404,Z1404⟩,⟨Z2469,(R (R Z7253 u82 82) u110 110),Z2469,Z2469⟩,(R u127 Z3252 127)⟩,⟨⟨Z612,Z5597,Z612,Z612⟩,⟨(R Z1630 u24 24),Z6559,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u84 Z2688 84),(R (R Z7529 u24 24) u88 88),(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3749,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 Z793 79),(R (R Z5770 u36 36) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2080 u102 102),Z6883,(R Z2080 u102 102),(R Z2080 u102 102)⟩,Z2965⟩,⟨⟨(R u15 Z309 15),(R (R Z4849 u36 36) u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1180 u88 88),(R Z6015 u110 110),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2280 108),(R (R Z7083 u24 24) u88 88),(R u108 Z2280 108),(R u108 Z2280 108)⟩,(R u63 Z3127 63)⟩,⟨⟨(R u90 Z497 90),(R (R Z5128 u36 36) u100 100),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1447,Z6314,Z1447,Z1447⟩,⟨(R u113 Z2527 113),(R (R Z7289 u82 82) u110 110),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u63 Z3270 63)⟩,⟨⟨Z671,(R (R Z5624 u38 38) u102 102),Z671,Z671⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),Z6623,(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,⟨(R u113 Z2745 113),(R (R Z7551 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3794,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z961,(R (R Z5791 u38 38) u102 102),Z961,Z961⟩,⟨Z2121,(R Z6914 u82 82),Z2121,Z2121⟩,(R u90 Z3004 90)⟩,⟨⟨(R Z374 u24 24),(R (R Z4912 u38 38) u102 102),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u90 Z1318 90),(R Z6087 u110 110),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R Z2342 u110 110),(R Z7154 u110 110),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3188⟩,⟨⟨(R u79 Z543 79),(R (R Z5158 u38 38) u102 102),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u22 Z1502 22),(R (R Z6371 u24 24) u88 88),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2568 113),(R (R Z7405 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3317⟩,⟨⟨Z714,(R (R Z5671 u36 36) u100 100),Z714,Z714⟩,⟨(R (R Z1813 u97 97) u100 100),(R Z6714 u82 82),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u63 Z2820 63),Z7635,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3614⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3849,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u22 Z1027 22),(R (R Z5815 u38 38) u102 102),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z2154,(R (R Z6957 u24 24) u88 88),Z2154,Z2154⟩,(R u127 Z3051 127)⟩,⟨⟨(R Z404 u88 88),(R (R (R (R Z5012 u36 36) u38 38) u100 100) u102 102),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1366,(R Z6155 u110 110),Z1366,Z1366⟩,⟨(R Z2370 u38 38),(R (R (R Z7207 u24 24) u82 82) u88 88),(R Z2370 u38 38),(R Z2370 u38 38)⟩,(R Z3224 u110 110)⟩,⟨⟨(R Z591 u44 44),Z5457,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u90 Z1539 90),Z6423,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2624 113),(R (R Z7510 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3397⟩,⟨⟨(R u79 Z742 79),(R (R Z5712 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1977,(R Z6757 u82 82),Z1977,Z1977⟩,⟨(R Z2881 u24 24),Z7721,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3704,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z765 15),(R (R (R (R Z5754 u36 36) u38 38) u100 100) u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2040,Z6848,Z2040,Z2040⟩,⟨(R u49 Z2921 49),Z7832,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u22 Z261 22),Z4738,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R (R u22 Z1100 22) u24 24),Z5959,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R u108 Z2219 108),Z7034,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3108⟩,⟨⟨(R Z480 u26 26),Z5053,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 Z1424 90),(R Z6227 u82 82),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2479 u44 44),(R Z7266 u82 82),(R Z2479 u44 44),(R Z2479 u44 44)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u15 Z633 15),(R (R (R (R Z5608 u36 36) u38 38) u100 100) u102 102),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z1654 u88 88),Z6571,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2706 49),(R (R (R Z7535 u24 24) u88 88) u110 110),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3760,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z917,(R (R Z5774 u36 36) u100 100),Z917,Z917⟩,⟨Z2084,Z6893,Z2084,Z2084⟩,(R Z2988 u26 26)⟩,⟨⟨(R u79 Z331 79),Z4857,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1260 u17 17) u26 26),Z6031,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R (R Z7087 u24 24) u88 88),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u90 Z501 90),(R (R Z5138 u36 36) u100 100),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1481,Z6338,Z1481,Z1481⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R (R Z7309 u24 24) u88 88),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,(R u63 Z3274 63)⟩,⟨⟨Z691,Z5647,Z691,Z691⟩,⟨Z1782,Z6647,Z1782,Z1782⟩,⟨(R Z2774 u38 38),(R (R Z7556 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3811,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1005 84),(R (R Z5798 u38 38) u102 102),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R Z2131 u97 97),Z6921,(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3008⟩,⟨⟨(R Z379 u24 24),Z4920,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u90 Z1326 90),(R Z6103 u82 82),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2347,Z7172,Z2347,Z2347⟩,Z3197⟩,⟨⟨(R u79 Z551 79),(R (R Z5163 u38 38) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u22 Z1509 22),(R (R Z6378 u24 24) u88 88),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2573 113),(R (R Z7410 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3323⟩,⟨⟨(R Z721 u110 110),(R (R Z5679 u38 38) u102 102),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R (R Z1893 u33 33) u38 38),(R Z6727 u110 110),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R u127 Z2840 127),(R Z7648 u110 110),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3618⟩⟩,⟨⟨⟨Z194,Z3861,Z194,Z194⟩,⟨Z1065,Z5821,Z1065,Z1065⟩,⟨(R u108 Z2164 108),Z6976,(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R u127 Z3062 127)⟩,⟨⟨(R u1 Z414 1),(R (R Z5017 u36 36) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1376,(R Z6174 u82 82),Z1376,Z1376⟩,⟨(R Z2374 u38 38),(R (R (R Z7212 u24 24) u82 82) u88 88),(R Z2374 u38 38),(R Z2374 u38 38)⟩,(R Z3228 u110 110)⟩,⟨⟨Z599,(R (R Z5465 u36 36) u100 100),Z599,Z599⟩,⟨Z1553,Z6455,Z1553,Z1553⟩,⟨(R u113 Z2635 113),(R (R Z7514 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3418⟩,⟨⟨(R u79 Z746 79),(R (R Z5716 u36 36) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2004,(R Z6763 u82 82),Z2004,Z2004⟩,⟨Z2888,Z7731,Z2888,Z2888⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3718,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u79 Z785 79),(R (R (R (R Z5758 u36 36) u38 38) u100 100) u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6862,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u113 Z2946 113),(R Z7849 u110 110),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z294 u86 86),Z4744,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1153 u24 24),(R (R Z5974 u24 24) u88 88),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2230,(R Z7042 u82 82),Z2230,Z2230⟩,(R u108 Z3114 108)⟩,⟨⟨(R Z485 u26 26),(R (R Z5093 u38 38) u102 102),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u90 (R u84 Z1431 84) 90),Z6267,(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨(R u49 Z2509 49),(R (R Z7274 u82 82) u110 110),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z647 79),(R (R Z5614 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),Z6591,(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,⟨(R u113 Z2727 113),(R (R (R Z7542 u24 24) u88 88) u110 110),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3764,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z941 u17 17) u20 20),(R (R Z5780 u36 36) u100 100),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R Z2108 u33 33),Z6899,(R Z2108 u33 33),(R Z2108 u33 33)⟩,Z2992⟩,⟨⟨(R u79 Z341 79),(R (R Z4865 u36 36) u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1267 90),(R (R Z6047 u24 24) u88 88),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u108 (R Z2293 u100 100) 108),(R (R Z7092 u24 24) u88 88),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u90 Z505 90),Z5146,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1492,(R (R Z6350 u24 24) u88 88),Z1492,Z1492⟩,⟨(R u49 Z2544 49),(R (R Z7317 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u127 Z3294 127)⟩,⟨⟨Z696,(R (R Z5654 u38 38) u102 102),Z696,Z696⟩,⟨(R (R Z1788 u33 33) u36 36),Z6667,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R Z2801 u86 86),(R (R Z7564 u24 24) u88 88),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3578⟩⟩,⟨⟨⟨Z139,Z3826,Z139,Z139⟩,⟨(R (R u84 (R Z1018 u82 82) 84) u88 88),(R (R Z5803 u38 38) u102 102),(R (R u84 (R Z1018 u82 82) 84) u88 88),(R (R u84 (R Z1018 u82 82) 84) u88 88)⟩,⟨Z2136,(R (R Z6948 u24 24) u88 88),Z2136,Z2136⟩,Z3012⟩,⟨⟨Z390,(R (R Z4992 u36 36) u100 100),Z390,Z390⟩,⟨(R u90 (R Z1335 u82 82) 90),(R (R Z6114 u24 24) u88 88),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2354,(R (R (R Z7188 u24 24) u82 82) u88 88),Z2354,Z2354⟩,Z3203⟩,⟨⟨Z562,Z5188,Z562,Z562⟩,⟨Z1516,(R (R (R Z6388 u24 24) u88 88) u110 110),Z1516,Z1516⟩,⟨(R u49 Z2595 49),(R (R (R Z7497 u24 24) u88 88) u110 110),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3351⟩,⟨⟨(R u15 Z727 15),Z5702,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1911,Z6737,Z1911,Z1911⟩,⟨(R u127 Z2849 127),(R Z7674 u110 110),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3868,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1074 u81 81) u86 86),Z5843,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2172,Z6989,Z2172,Z2172⟩,Z3073⟩,⟨⟨(R u65 Z434 65),(R (R Z5021 u38 38) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1388,(R Z6194 u82 82),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7234 u82 82) u110 110),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u108 Z604 108),(R (R Z5471 u36 36) u100 100),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6495,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2652,(R (R Z7519 u24 24) u88 88),Z2652,Z2652⟩,Z3437⟩,⟨⟨(R u79 Z750 79),(R (R Z5721 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2010,Z6791,Z2010,Z2010⟩,⟨Z2899,Z7785,Z2899,Z2899⟩,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3692,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z758,Z5735,Z758,Z758⟩,⟨Z2025,(R (R Z6800 u24 24) u88 88),Z2025,Z2025⟩,⟨(R Z2909 u88 88),(R Z7819 u110 110),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u65 Z232 65),Z3880,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u22 Z1084 22),Z5860,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R Z2187 u110 110),(R Z7023 u110 110),(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R Z3094 u44 44)⟩,⟨⟨(R u65 Z447 65),(R (R Z5027 u38 38) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,(R Z6207 u82 82),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7244 u82 82) u110 110),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u108 Z609 108),(R (R Z5588 u36 36) u100 100),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1606,Z6547,Z1606,Z1606⟩,⟨(R u84 Z2680 84),(R (R Z7525 u24 24) u88 88),(R u84 Z2680 84),(R u84 Z2680 84)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3745,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z790 79),(R (R Z5764 u36 36) u100 100),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R Z2077 u100 100) u102 102),Z6872,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,(R u113 Z2956 113)⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z4829 u38 38) u102 102),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1176 u88 88),Z5999,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2274 108),(R Z7051 u82 82),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3124⟩,⟨⟨Z492,Z5124,Z492,Z492⟩,⟨(R u90 Z1436 90),(R (R Z6295 u24 24) u88 88),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R Z7282 u82 82),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z659 79),(R (R Z5621 u38 38) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1758,(R Z6615 u110 110),Z1758,Z1758⟩,⟨(R u113 Z2739 113),(R (R (R Z7548 u24 24) u88 88) u110 110),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3773,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z952 84),(R (R Z5786 u36 36) u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2115,(R Z6910 u82 82),Z2115,Z2115⟩,(R u90 Z3001 90)⟩,⟨⟨Z353,Z4908,Z353,Z353⟩,⟨(R Z1287 u81 81),Z6075,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2339,Z7121,Z2339,Z2339⟩,Z3177⟩,⟨⟨(R u15 Z519 15),(R (R Z5154 u36 36) u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1497,(R (R Z6362 u24 24) u88 88),Z1497,Z1497⟩,⟨(R u49 Z2549 49),(R (R Z7402 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u127 Z3299 127)⟩,⟨⟨Z708,(R (R Z5668 u36 36) u100 100),Z708,Z708⟩,⟨Z1810,Z6703,Z1810,Z1810⟩,⟨Z2806,Z7617,Z2806,Z2806⟩,Z3595⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3842,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1023,(R (R Z5812 u38 38) u102 102),Z1023,Z1023⟩,⟨Z2145,(R (R Z6953 u24 24) u88 88),Z2145,Z2145⟩,(R u127 Z3045 127)⟩,⟨⟨Z401,(R (R Z5003 u38 38) u102 102),Z401,Z401⟩,⟨Z1341,Z6139,Z1341,Z1341⟩,⟨Z2364,(R (R (R Z7204 u24 24) u82 82) u88 88),Z2364,Z2364⟩,Z3216⟩,⟨⟨(R Z588 u44 44),(R (R Z5444 u36 36) u100 100),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u90 Z1533 90),(R (R Z6398 u24 24) u88 88),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2621 113),(R (R Z7503 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3380⟩,⟨⟨(R u15 Z735 15),(R (R Z5709 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z6749 u82 82),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨Z2870,Z7712,Z2870,Z2870⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3699,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u15 Z762 15),Z5751,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2030,(R Z6835 u110 110),Z2030,Z2030⟩,⟨(R u49 Z2914 49),(R Z7828 u110 110),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3885,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u22 Z1094 22),Z5872,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R Z2214 u44 44),(R Z7031 u110 110),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u108 Z3105 108)⟩,⟨⟨Z455,Z5047,Z455,Z455⟩,⟨Z1413,(R Z6222 u82 82),Z1413,Z1413⟩,⟨(R Z2476 u44 44),(R Z7254 u82 82),(R Z2476 u44 44),(R Z2476 u44 44)⟩,(R u127 Z3253 127)⟩,⟨⟨Z618,(R (R Z5598 u36 36) u100 100),Z618,Z618⟩,⟨(R Z1631 u24 24),Z6562,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u84 Z2691 84),(R (R Z7530 u24 24) u88 88),(R u84 Z2691 84),(R u84 Z2691 84)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u79 Z794 79),(R (R Z5771 u36 36) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2081 u100 100),(R Z6884 u82 82),(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z2966⟩,⟨⟨(R u15 Z314 15),(R (R Z4850 u38 38) u102 102),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1181,Z6019,Z1181,Z1181⟩,⟨(R u108 Z2281 108),(R (R Z7084 u24 24) u88 88),(R u108 Z2281 108),(R u108 Z2281 108)⟩,(R u63 Z3128 63)⟩,⟨⟨Z498,Z5134,Z498,Z498⟩,⟨Z1468,Z6323,Z1468,Z1468⟩,⟨(R u113 Z2530 113),(R Z7290 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u63 Z3271 63)⟩,⟨⟨Z688,Z5640,Z688,Z688⟩,⟨(R (R Z1762 u97 97) u100 100),Z6631,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨Z2750,(R (R (R Z7553 u24 24) u88 88) u110 110),Z2750,Z2750⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3799,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z962,(R (R Z5793 u38 38) u102 102),Z962,Z962⟩,⟨Z2122,(R Z6915 u82 82),Z2122,Z2122⟩,Z3005⟩,⟨⟨(R Z376 u24 24),Z4916,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u90 Z1320 90),Z6091,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2343 u110 110),Z7156,(R Z2343 u110 110),(R Z2343 u110 110)⟩,Z3194⟩,⟨⟨(R u79 Z544 79),(R (R Z5160 u38 38) u102 102),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1503,(R (R Z6373 u24 24) u88 88),Z1503,Z1503⟩,⟨(R u113 Z2569 113),(R (R (R Z7407 u24 24) u88 88) u110 110),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3318⟩,⟨⟨Z718,(R (R Z5673 u38 38) u102 102),Z718,Z718⟩,⟨(R (R Z1814 u97 97) u100 100),(R (R Z6717 u24 24) u88 88),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u63 Z2826 63),Z7637,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3615⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3854,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1038,(R (R Z5816 u38 38) u102 102),Z1038,Z1038⟩,⟨Z2155,(R (R Z6958 u24 24) u88 88),Z2155,Z2155⟩,(R u127 Z3056 127)⟩,⟨⟨(R Z405 u88 88),(R (R Z5013 u36 36) u100 100),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1367,Z6159,Z1367,Z1367⟩,⟨Z2371,(R (R (R Z7208 u24 24) u82 82) u88 88),Z2371,Z2371⟩,Z3225⟩,⟨⟨Z593,Z5462,Z593,Z593⟩,⟨Z1542,Z6426,Z1542,Z1542⟩,⟨(R u113 Z2632 113),(R (R Z7511 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3412⟩,⟨⟨(R u79 Z743 79),(R (R Z5713 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1978,(R Z6758 u82 82),Z1978,Z1978⟩,⟨(R Z2883 u24 24),(R Z7727 u110 110),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3706,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z766 15),(R (R (R (R Z5755 u36 36) u38 38) u100 100) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2050,(R Z6852 u110 110),Z2050,Z2050⟩,⟨(R u49 Z2932 49),(R Z7838 u110 110),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z269 u38 38),Z4740,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1129,(R Z5962 u82 82),Z1129,Z1129⟩,⟨(R u108 Z2223 108),Z7035,(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u108 Z3109 108)⟩,⟨⟨(R Z482 u26 26),Z5054,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u84 Z1425 84),(R Z6230 u82 82),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u108 Z2497 108),(R (R Z7268 u82 82) u110 110),(R u108 Z2497 108),(R u108 Z2497 108)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z634 15),(R (R Z5609 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1655,Z6575,Z1655,Z1655⟩,⟨(R u49 Z2707 49),(R (R Z7536 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3761,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z934,(R (R Z5775 u36 36) u100 100),Z934,Z934⟩,⟨(R Z2104 u33 33),Z6894,(R Z2104 u33 33),(R Z2104 u33 33)⟩,(R Z2989 u26 26)⟩,⟨⟨(R u79 Z334 79),(R (R (R (R Z4859 u36 36) u38 38) u100 100) u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1262 90),(R Z6035 u82 82),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u108 (R Z2290 u100 100) 108),(R (R Z7088 u24 24) u88 88),(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u90 Z502 90),(R (R Z5139 u38 38) u102 102),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1482,Z6339,Z1482,Z1482⟩,⟨Z2541,(R (R Z7310 u24 24) u88 88),Z2541,Z2541⟩,(R u127 Z3291 127)⟩,⟨⟨Z692,Z5650,Z692,Z692⟩,⟨Z1785,(R Z6658 u110 110),Z1785,Z1785⟩,⟨Z2781,(R (R (R Z7561 u24 24) u88 88) u110 110),Z2781,Z2781⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3813,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1006 84),(R (R Z5799 u38 38) u102 102),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z2133 u97 97),(R (R Z6932 u24 24) u88 88),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u90 Z3009 90)⟩,⟨⟨Z380,(R (R Z4956 u36 36) u100 100),Z380,Z380⟩,⟨(R u90 Z1327 90),Z6107,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2349,(R (R (R Z7174 u24 24) u82 82) u88 88),Z2349,Z2349⟩,Z3199⟩,⟨⟨(R u79 Z555 79),(R (R Z5164 u38 38) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1510,(R (R Z6379 u24 24) u88 88),Z1510,Z1510⟩,⟨(R u113 Z2575 113),(R Z7484 u110 110),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3324⟩,⟨⟨(R Z722 u110 110),Z5694,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R (R Z1894 u33 33) u38 38),(R Z6731 u82 82),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R u127 Z2841 127),Z7651,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3863,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1070 u81 81) u86 86),Z5823,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u108 Z2165 108),(R Z6978 u110 110),(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R u127 Z3063 127)⟩,⟨⟨(R u1 Z415 1),(R (R Z5018 u36 36) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1381,(R Z6175 u82 82),Z1381,Z1381⟩,⟨Z2401,(R (R (R Z7213 u24 24) u82 82) u88 88),Z2401,Z2401⟩,(R Z3229 u110 110)⟩,⟨⟨(R u108 Z600 108),(R (R Z5466 u36 36) u100 100),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6467,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2636 113),(R (R Z7515 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3420⟩,⟨⟨(R u79 Z747 79),(R (R Z5717 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2006,(R (R Z6779 u24 24) u88 88),Z2006,Z2006⟩,⟨Z2891,Z7732,Z2891,Z2891⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨Z35,Z3719,Z35,Z35⟩,⟨(R u79 Z786 79),(R (R (R (R Z5759 u36 36) u38 38) u100 100) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2064,Z6863,Z2064,Z2064⟩,⟨(R u113 Z2947 113),(R Z7851 u110 110),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z295 u102 102),Z4749,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1154 u24 24),(R (R Z5975 u24 24) u88 88),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2241,(R Z7045 u82 82),Z2241,Z2241⟩,Z3115⟩,⟨⟨Z486,Z5101,Z486,Z486⟩,⟨(R u90 Z1432 90),Z6271,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u49 Z2511 49),(R Z7276 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z648 79),(R (R Z5615 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),Z6594,(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,⟨(R u113 Z2731 113),(R (R Z7543 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3765,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z948 84),(R (R Z5782 u36 36) u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z2109 u33 33),(R (R (R Z6903 u24 24) u82 82) u88 88),(R Z2109 u33 33),(R Z2109 u33 33)⟩,Z2994⟩,⟨⟨(R u79 Z343 79),(R (R Z4866 u36 36) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1268 90),Z6062,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u108 (R Z2294 u100 100) 108),(R (R Z7093 u24 24) u88 88),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,(R u127 Z3164 127)⟩,⟨⟨Z507,(R (R (R (R Z5148 u36 36) u38 38) u100 100) u102 102),Z507,Z507⟩,⟨Z1493,(R (R Z6354 u24 24) u88 88),Z1493,Z1493⟩,⟨(R u49 Z2545 49),(R Z7393 u110 110),(R u49 Z2545 49),(R u49 Z2545 49)⟩,(R u127 Z3295 127)⟩,⟨⟨Z697,Z5659,Z697,Z697⟩,⟨(R (R Z1789 u33 33) u36 36),(R Z6691 u110 110),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R (R Z2802 u86 86) u102 102),(R (R Z7565 u24 24) u88 88),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3589⟩⟩,⟨⟨⟨Z141,Z3829,Z141,Z141⟩,⟨(R (R u84 (R Z1019 u82 82) 84) u88 88),(R (R Z5806 u38 38) u102 102),(R (R u84 (R Z1019 u82 82) 84) u88 88),(R (R u84 (R Z1019 u82 82) 84) u88 88)⟩,⟨Z2141,(R (R Z6949 u24 24) u88 88),Z2141,Z2141⟩,Z3018⟩,⟨⟨Z392,Z4997,Z392,Z392⟩,⟨(R u90 (R Z1336 u82 82) 90),(R (R Z6115 u24 24) u88 88),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2355,(R Z7192 u82 82),Z2355,Z2355⟩,Z3208⟩,⟨⟨Z565,Z5190,Z565,Z565⟩,⟨(R u22 Z1520 22),(R (R Z6390 u24 24) u88 88),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2596 49),(R (R Z7498 u24 24) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3352⟩,⟨⟨(R u15 Z728 15),Z5703,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1912,Z6741,Z1912,Z1912⟩,⟨(R u127 Z2850 127),Z7676,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3873,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1075 u81 81),Z5850,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u108 Z2176 108),Z6991,(R u108 Z2176 108),(R u108 Z2176 108)⟩,Z3080⟩,⟨⟨(R u65 Z437 65),(R (R Z5022 u38 38) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1389,(R Z6195 u82 82),Z1389,Z1389⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7236 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3238 63)⟩,⟨⟨Z605,(R (R Z5477 u38 38) u102 102),Z605,Z605⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6517 u110 110),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2658,(R (R Z7520 u24 24) u88 88),Z2658,Z2658⟩,Z3452⟩,⟨⟨(R u79 Z751 79),(R (R Z5722 u38 38) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2013,Z6792,Z2013,Z2013⟩,⟨Z2902,(R Z7792 u110 110),Z2902,Z2902⟩,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3694,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z759 15),Z5737,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2027,(R (R Z6804 u24 24) u88 88),Z2027,Z2027⟩,⟨(R Z2910 u88 88),Z7820,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u65 Z233 65),Z3881,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u22 Z1085 22),Z5868,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2189,Z7024,Z2189,Z2189⟩,(R Z3096 u44 44)⟩,⟨⟨(R u65 Z449 65),(R (R Z5028 u38 38) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1400,(R Z6211 u82 82),Z1400,Z1400⟩,⟨Z2454,(R Z7246 u82 82),Z2454,Z2454⟩,(R u127 Z3250 127)⟩,⟨⟨(R u108 Z610 108),Z5593,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1627 u24 24),(R Z6555 u110 110),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u84 Z2682 84),(R (R (R Z7527 u24 24) u88 88) u110 110),(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3746,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z791 79),(R (R Z5768 u36 36) u100 100),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z6879 u110 110),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,(R u113 Z2958 113)⟩,⟨⟨Z300,Z4836,Z300,Z300⟩,⟨(R Z1177 u88 88),Z6003,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2275 108),(R Z7052 u82 82),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u63 Z3125 63)⟩,⟨⟨(R u90 Z495 90),Z5125,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u84 Z1437 84),Z6310,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u113 Z2525 113),(R (R Z7287 u82 82) u110 110),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z660 79),(R (R Z5622 u38 38) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),Z6619,(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,⟨(R u113 Z2743 113),(R (R Z7549 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3774,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z953 84),(R (R Z5787 u36 36) u100 100),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z2116,(R Z6911 u82 82),Z2116,Z2116⟩,Z3002⟩,⟨⟨Z357,Z4910,Z357,Z357⟩,⟨(R u90 Z1315 90),Z6079,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2340,Z7150,Z2340,Z2340⟩,Z3182⟩,⟨⟨(R u15 Z531 15),(R (R Z5155 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1499,(R (R Z6363 u24 24) u88 88),Z1499,Z1499⟩,⟨(R u49 Z2550 49),(R (R Z7403 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,(R u127 Z3300 127)⟩,⟨⟨Z709,(R (R Z5669 u36 36) u100 100),Z709,Z709⟩,⟨Z1811,Z6710,Z1811,Z1811⟩,⟨(R u63 Z2814 63),Z7621,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3596⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3847,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u22 Z1025 22),(R (R Z5813 u38 38) u102 102),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2146,(R (R (R Z6955 u24 24) u88 88) u110 110),Z2146,Z2146⟩,(R u127 Z3049 127)⟩,⟨⟨(R Z402 u88 88),Z5008,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1343,Z6143,Z1343,Z1343⟩,⟨Z2367,(R (R (R Z7205 u24 24) u82 82) u88 88),Z2367,Z2367⟩,Z3218⟩,⟨⟨(R Z589 u44 44),(R (R Z5454 u36 36) u100 100),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1536,(R (R Z6399 u24 24) u88 88),Z1536,Z1536⟩,⟨(R u113 Z2622 113),(R (R Z7505 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3392⟩,⟨⟨(R u15 Z737 15),(R (R Z5710 u36 36) u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1922 u97 97) u102 102),(R (R (R Z6750 u24 24) u82 82) u88 88),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨Z2871,(R Z7714 u110 110),Z2871,Z2871⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3701,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z763 15),Z5752,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2038,Z6837,Z2038,Z2038⟩,⟨(R u49 Z2917 49),(R Z7829 u110 110),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z244,Z3886,Z244,Z244⟩,⟨(R u22 Z1095 22),(R (R Z5899 u24 24) u88 88),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u108 Z2217 108),(R Z7032 u110 110),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3106⟩,⟨⟨Z459,Z5050,Z459,Z459⟩,⟨(R u90 (R u84 Z1422 84) 90),(R Z6223 u82 82),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R Z2477 u44 44),(R Z7255 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z621 15),(R (R Z5599 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1645,Z6563,Z1645,Z1645⟩,⟨(R Z2694 u100 100),(R (R Z7532 u24 24) u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z810,(R (R Z5772 u36 36) u100 100),Z810,Z810⟩,⟨(R (R Z2082 u100 100) u102 102),(R (R Z6887 u24 24) u88 88),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,Z2977⟩,⟨⟨(R u15 Z320 15),Z4852,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1235,Z6022,Z1235,Z1235⟩,⟨(R u108 Z2284 108),(R (R Z7085 u24 24) u88 88),(R u108 Z2284 108),(R u108 Z2284 108)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u90 Z499 90),Z5136,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1471,Z6327,Z1471,Z1471⟩,⟨(R u113 Z2531 113),(R Z7291 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u63 Z3272 63)⟩,⟨⟨Z689,Z5643,Z689,Z689⟩,⟨(R (R Z1763 u97 97) u102 102),(R Z6639 u110 110),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨Z2753,(R (R Z7554 u24 24) u88 88),Z2753,Z2753⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3800,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z969 u81 81),(R (R Z5794 u38 38) u102 102),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2125,(R Z6916 u82 82),Z2125,Z2125⟩,(R u90 Z3006 90)⟩,⟨⟨(R Z377 u24 24),Z4917,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u90 Z1321 90),Z6095,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R Z2344 u110 110),Z7161,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3195⟩,⟨⟨(R u79 Z545 79),(R (R Z5161 u38 38) u102 102),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1504,(R (R Z6374 u24 24) u88 88),Z1504,Z1504⟩,⟨(R u113 Z2570 113),(R (R Z7408 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3319⟩,⟨⟨(R Z719 u110 110),(R (R Z5677 u38 38) u102 102),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6720,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u127 Z2834 127),(R Z7639 u110 110),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3616⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3858,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1063,Z5817,Z1063,Z1063⟩,⟨Z2156,Z6965,Z2156,Z2156⟩,(R u127 Z3057 127)⟩,⟨⟨Z406,(R (R Z5014 u36 36) u100 100),Z406,Z406⟩,⟨Z1369,Z6163,Z1369,Z1369⟩,⟨(R Z2372 u38 38),(R (R (R Z7209 u24 24) u82 82) u88 88),(R Z2372 u38 38),(R Z2372 u38 38)⟩,(R Z3226 u110 110)⟩,⟨⟨Z594,Z5463,Z594,Z594⟩,⟨(R u90 Z1545 90),(R Z6434 u110 110),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2633 113),(R (R Z7512 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3413⟩,⟨⟨(R u79 Z744 79),(R (R Z5714 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2001,(R (R Z6760 u82 82) u110 110),Z2001,Z2001⟩,⟨(R Z2884 u24 24),(R Z7728 u110 110),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3713,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z767 15),(R (R (R (R Z5756 u36 36) u38 38) u100 100) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6860,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u113 Z2940 113),Z7840,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z275,(R (R Z4741 u36 36) u100 100),Z275,Z275⟩,⟨(R Z1150 u24 24),(R Z5963 u82 82),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u108 Z2224 108),Z7036,(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u108 Z3111 108)⟩,⟨⟨(R Z483 u26 26),Z5056,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u84 Z1428 84),(R (R Z6238 u24 24) u88 88),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u108 Z2498 108),(R Z7270 u82 82),(R u108 Z2498 108),(R u108 Z2498 108)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z645 79),(R (R Z5610 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1656 u88 88),Z6579,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2717 49),(R (R Z7537 u24 24) u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3762,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z935,(R (R Z5776 u36 36) u100 100),Z935,Z935⟩,⟨(R Z2105 u33 33),Z6895,(R Z2105 u33 33),(R Z2105 u33 33)⟩,(R Z2990 u26 26)⟩,⟨⟨(R u79 Z335 79),(R (R Z4860 u36 36) u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1264 90),Z6043,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u108 Z2291 108),(R (R Z7089 u24 24) u88 88),(R u108 Z2291 108),(R u108 Z2291 108)⟩,(R u127 Z3154 127)⟩,⟨⟨Z503,Z5141,Z503,Z503⟩,⟨Z1490,Z6342,Z1490,Z1490⟩,⟨(R u49 Z2542 49),(R (R Z7311 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u127 Z3292 127)⟩,⟨⟨Z694,Z5652,Z694,Z694⟩,⟨(R (R Z1786 u33 33) u36 36),(R Z6659 u110 110),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨Z2790,(R (R (R Z7562 u24 24) u88 88) u110 110),Z2790,Z2790⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3814,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1016 84),(R (R Z5800 u38 38) u102 102),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z2134 u97 97),Z6936,(R Z2134 u97 97),(R Z2134 u97 97)⟩,(R u90 Z3010 90)⟩,⟨⟨Z383,(R (R Z4957 u38 38) u102 102),Z383,Z383⟩,⟨(R u90 Z1330 90),Z6110,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2351,(R (R Z7184 u82 82) u110 110),Z2351,Z2351⟩,Z3200⟩,⟨⟨(R u79 Z556 79),Z5177,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u22 Z1514 22),(R (R (R Z6386 u24 24) u88 88) u110 110),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R Z2593 u82 82),(R (R Z7491 u24 24) u88 88),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3325⟩,⟨⟨(R Z723 u110 110),Z5699,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R (R Z1896 u33 33) u38 38),Z6733,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R u127 Z2846 127),Z7667,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3864,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1071 u81 81) u86 86),Z5824,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u108 Z2166 108),Z6985,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3068⟩,⟨⟨(R u1 Z421 1),(R (R Z5019 u36 36) u100 100),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1382,(R (R (R Z6178 u24 24) u82 82) u88 88),Z1382,Z1382⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u108 Z601 108),(R (R Z5469 u36 36) u100 100),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6478 u110 110),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2645,(R (R Z7516 u24 24) u88 88),Z2645,Z2645⟩,Z3433⟩,⟨⟨(R u79 Z748 79),(R (R Z5718 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2007,Z6783,Z2007,Z2007⟩,⟨Z2896,Z7767,Z2896,Z2896⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3721,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z787 79),(R (R (R (R Z5760 u36 36) u38 38) u100 100) u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2065,(R Z6865 u110 110),Z2065,Z2065⟩,(R u113 Z2952 113)⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4758 u36 36) u100 100),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1167,Z5987,Z1167,Z1167⟩,⟨(R u108 Z2269 108),(R Z7046 u82 82),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u108 Z3116 108)⟩,⟨⟨(R u90 Z488 90),Z5116,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1433 90),Z6283,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u49 Z2514 49),(R (R Z7279 u82 82) u110 110),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3264⟩,⟨⟨(R u79 Z656 79),(R (R Z5616 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),Z6595,(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨(R u113 Z2732 113),(R (R Z7544 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3530⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3767,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u84 Z949 84),(R (R Z5783 u36 36) u100 100),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2110,(R Z6906 u82 82),Z2110,Z2110⟩,(R u90 Z2995 90)⟩,⟨⟨(R u79 Z344 79),(R (R Z4867 u36 36) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1271 90),Z6063,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2295,(R (R Z7094 u24 24) u88 88),Z2295,Z2295⟩,(R u127 Z3165 127)⟩,⟨⟨Z512,(R (R Z5149 u36 36) u100 100),Z512,Z512⟩,⟨Z1494,(R (R Z6355 u24 24) u88 88),Z1494,Z1494⟩,⟨(R u49 Z2546 49),(R (R Z7399 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u127 Z3296 127)⟩,⟨⟨Z702,(R (R (R (R Z5663 u36 36) u38 38) u100 100) u102 102),Z702,Z702⟩,⟨(R Z1791 u33 33),(R Z6695 u110 110),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R (R Z2803 u86 86) u102 102),(R (R Z7566 u24 24) u88 88),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3591⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3830,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R (R Z5807 u38 38) u102 102),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z2142,(R (R Z6950 u24 24) u88 88),Z2142,Z2142⟩,(R u63 Z3024 63)⟩,⟨⟨Z394,Z5000,Z394,Z394⟩,⟨(R u90 (R Z1338 u82 82) 90),Z6119,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2358,(R Z7196 u82 82),Z2358,Z2358⟩,Z3210⟩,⟨⟨Z567,Z5192,Z567,Z567⟩,⟨(R u90 Z1527 90),(R (R Z6391 u24 24) u88 88),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2597 49),(R (R Z7499 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3357⟩,⟨⟨(R u15 Z730 15),Z5705,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1913,(R Z6744 u110 110),Z1913,Z1913⟩,⟨(R u127 Z2852 127),Z7677,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3874,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u22 Z1081 22),Z5852,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u108 Z2177 108),(R Z7012 u110 110),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3082⟩,⟨⟨(R u65 Z440 65),(R (R Z5024 u38 38) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1390,(R Z6198 u82 82),Z1390,Z1390⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7240 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u63 Z3242 63)⟩,⟨⟨(R u108 Z606 108),(R (R Z5479 u38 38) u102 102),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6535,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R Z7521 u24 24) u88 88),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3454⟩,⟨⟨(R u79 Z752 79),(R (R Z5723 u38 38) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2015,(R (R Z6795 u24 24) u88 88),Z2015,Z2015⟩,⟨Z2906,Z7802,Z2906,Z2906⟩,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3696,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z760 15),Z5747,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2028,(R Z6814 u110 110),Z2028,Z2028⟩,⟨(R Z2911 u88 88),Z7821,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u65 Z237 65),Z3882,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u22 Z1086 22),Z5869,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R Z2211 u44 44),Z7025,(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3099⟩,⟨⟨(R u65 Z450 65),Z5029,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1401,(R (R Z6218 u82 82) u110 110),Z1401,Z1401⟩,⟨Z2468,(R Z7251 u82 82),Z2468,Z2468⟩,(R u127 Z3251 127)⟩,⟨⟨(R u108 Z611 108),Z5596,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1629,Z6558,Z1629,Z1629⟩,⟨(R u84 Z2686 84),(R (R Z7528 u24 24) u88 88),(R u84 Z2686 84),(R u84 Z2686 84)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3747,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u79 Z792 79),(R (R Z5769 u36 36) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6880 u110 110),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,Z2961⟩,⟨⟨(R u15 Z308 15),(R (R Z4839 u36 36) u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1179 u88 88),Z6007,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2278 108),(R (R Z7068 u24 24) u88 88),(R u108 Z2278 108),(R u108 Z2278 108)⟩,(R u63 Z3126 63)⟩,⟨⟨Z496,Z5126,Z496,Z496⟩,⟨(R u84 Z1440 84),Z6311,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2526 113),(R (R Z7288 u82 82) u110 110),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u63 Z3269 63)⟩,⟨⟨Z669,(R (R Z5623 u38 38) u102 102),Z669,Z669⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),Z6622,(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩,⟨(R u113 Z2744 113),(R (R Z7550 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3793,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z960,(R (R Z5788 u36 36) u100 100),Z960,Z960⟩,⟨Z2119,(R (R Z6913 u82 82) u110 110),Z2119,Z2119⟩,Z3003⟩,⟨⟨Z366,(R (R Z4911 u36 36) u100 100),Z366,Z366⟩,⟨(R u90 Z1317 90),(R Z6085 u110 110),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2341,Z7152,Z2341,Z2341⟩,Z3183⟩,⟨⟨(R u79 Z539 79),(R (R Z5156 u36 36) u100 100),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1500,(R (R Z6367 u24 24) u88 88),Z1500,Z1500⟩,⟨(R u49 Z2551 49),(R (R Z7404 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3316⟩,⟨⟨Z711,(R (R Z5670 u36 36) u100 100),Z711,Z711⟩,⟨(R (R Z1812 u97 97) u100 100),Z6713,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R u63 Z2815 63),Z7633,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3613⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3848,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u22 Z1026 22),(R (R Z5814 u38 38) u102 102),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨Z2153,(R (R Z6956 u24 24) u88 88),Z2153,Z2153⟩,(R u127 Z3050 127)⟩,⟨⟨(R Z403 u88 88),Z5011,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1364,Z6147,Z1364,Z1364⟩,⟨(R Z2369 u38 38),(R (R (R Z7206 u24 24) u82 82) u88 88),(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3221⟩,⟨⟨(R Z590 u44 44),(R (R Z5455 u38 38) u102 102),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u90 Z1538 90),Z6411,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2623 113),(R (R Z7509 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3395⟩,⟨⟨(R u15 Z741 15),(R (R Z5711 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1923 u97 97),(R Z6756 u82 82),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2880,Z7717,Z2880,Z2880⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3703,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z764 15),(R (R (R (R Z5753 u36 36) u38 38) u100 100) u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2039,Z6838,Z2039,Z2039⟩,⟨(R u49 Z2920 49),Z7831,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z247,Z4733,Z247,Z247⟩,⟨(R u22 Z1096 22),Z5955,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u108 Z2218 108),(R Z7033 u110 110),(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R u108 Z3107 108)⟩,⟨⟨Z472,Z5051,Z472,Z472⟩,⟨(R u90 Z1423 90),(R Z6226 u82 82),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2478,(R Z7256 u82 82),Z2478,Z2478⟩,(R u127 Z3255 127)⟩,⟨⟨(R u15 Z622 15),Z5607,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1653 u88 88),Z6566,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2700,(R (R Z7533 u24 24) u88 88),Z2700,Z2700⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z888 u17 17) u20 20) u26 26),(R (R Z5773 u36 36) u100 100),(R (R (R Z888 u17 17) u20 20) u26 26),(R (R (R Z888 u17 17) u20 20) u26 26)⟩,⟨Z2083,Z6889,Z2083,Z2083⟩,Z2986⟩,⟨⟨(R u79 Z328 79),Z4855,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1259 u17 17) u26 26),Z6023,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R u108 Z2287 108),(R (R Z7086 u24 24) u88 88),(R u108 Z2287 108),(R u108 Z2287 108)⟩,(R u127 Z3151 127)⟩,⟨⟨Z500,Z5137,Z500,Z500⟩,⟨Z1478,(R Z6334 u110 110),Z1478,Z1478⟩,⟨(R u113 Z2534 113),(R Z7292 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u63 Z3273 63)⟩,⟨⟨Z690,Z5646,Z690,Z690⟩,⟨Z1765,Z6643,Z1765,Z1765⟩,⟨(R u22 Z2768 22),(R (R Z7555 u24 24) u88 88),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3810,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1004 84),(R (R Z5797 u38 38) u102 102),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z2130 u97 97),(R (R Z6918 u24 24) u88 88),(R Z2130 u97 97),(R Z2130 u97 97)⟩,(R u90 Z3007 90)⟩,⟨⟨(R Z378 u24 24),Z4919,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u90 Z1324 90),(R Z6102 u82 82),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2345 u110 110),(R Z7168 u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3196⟩,⟨⟨(R u79 Z550 79),(R (R Z5162 u38 38) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u22 Z1508 22),(R (R Z6375 u24 24) u88 88),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2572 113),(R (R Z7409 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3320⟩,⟨⟨(R Z720 u110 110),(R (R Z5678 u38 38) u102 102),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R (R Z1892 u33 33) u38 38),Z6725,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R u127 Z2837 127),Z7646,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3617⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3860,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1064,Z5818,Z1064,Z1064⟩,⟨(R Z2159 u44 44),Z6971,(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u127 Z3061 127)⟩,⟨⟨(R u1 Z408 1),(R (R Z5015 u36 36) u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1375,(R Z6171 u82 82),Z1375,Z1375⟩,⟨(R Z2373 u38 38),(R (R (R (R Z7211 u24 24) u82 82) u88 88) u110 110),(R Z2373 u38 38),(R Z2373 u38 38)⟩,(R Z3227 u110 110)⟩,⟨⟨(R u108 Z595 108),(R (R (R (R Z5464 u36 36) u38 38) u100 100) u102 102),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1550 u86 86),(R Z6435 u110 110),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2634 113),(R (R Z7513 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3417⟩,⟨⟨(R u79 Z745 79),(R (R Z5715 u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2002,(R Z6762 u82 82),Z2002,Z2002⟩,⟨Z2886,(R Z7729 u110 110),Z2886,Z2886⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3716,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z768 15),(R (R (R (R Z5757 u36 36) u38 38) u100 100) u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6861,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u113 Z2943 113),Z7842,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z284,(R (R Z4742 u38 38) u102 102),Z284,Z284⟩,⟨(R Z1151 u24 24),Z5970,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u108 Z2225 108),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u108 Z3113 108)⟩,⟨⟨(R Z484 u26 26),(R (R Z5092 u36 36) u100 100),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u84 Z1429 84),Z6255,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2504 u110 110),(R Z7272 u82 82),(R Z2504 u110 110),(R Z2504 u110 110)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z646 79),(R (R Z5613 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1657 u88 88),(R Z6587 u110 110),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2719 49),(R (R Z7539 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z940 u17 17) u20 20),(R (R Z5779 u36 36) u100 100),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R Z2107 u33 33),(R Z6897 u110 110),(R Z2107 u33 33),(R Z2107 u33 33)⟩,(R Z2991 u26 26)⟩,⟨⟨(R u79 Z340 79),(R (R Z4864 u36 36) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1265 90),(R (R Z6046 u24 24) u88 88),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u108 (R Z2292 u100 100) 108),(R (R (R Z7091 u24 24) u88 88) u110 110),(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u90 Z504 90),Z5144,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1491,Z6346,Z1491,Z1491⟩,⟨(R u49 Z2543 49),(R (R Z7313 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u127 Z3293 127)⟩,⟨⟨Z695,(R (R Z5653 u36 36) u100 100),Z695,Z695⟩,⟨(R (R Z1787 u33 33) u36 36),Z6663,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R Z2800 u102 102),(R (R (R Z7563 u24 24) u88 88) u110 110),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u84 (R Z1017 u82 82) 84) u88 88),(R (R Z5801 u38 38) u102 102),(R (R u84 (R Z1017 u82 82) 84) u88 88),(R (R u84 (R Z1017 u82 82) 84) u88 88)⟩,⟨(R Z2135 u97 97),(R (R Z6947 u24 24) u88 88),(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u90 Z3011 90)⟩,⟨⟨Z386,(R (R Z4981 u36 36) u100 100),Z386,Z386⟩,⟨(R u90 Z1333 90),Z6111,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2352,(R Z7186 u82 82),Z2352,Z2352⟩,Z3201⟩,⟨⟨(R u79 Z557 79),Z5185,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u22 Z1515 22),(R (R (R Z6387 u24 24) u88 88) u110 110),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2594,(R (R Z7494 u24 24) u88 88),Z2594,Z2594⟩,Z3326⟩,⟨⟨(R u15 Z726 15),Z5700,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1897 u33 33),(R (R Z6734 u24 24) u88 88),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u127 Z2847 127),Z7672,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3866,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z1072 u81 81) u86 86),Z5828,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2171,Z6986,Z2171,Z2171⟩,Z3071⟩,⟨⟨(R u1 Z426 1),(R (R Z5020 u36 36) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1387,(R (R (R Z6179 u24 24) u82 82) u88 88),Z1387,Z1387⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7230 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3235 63)⟩,⟨⟨Z602,(R (R Z5470 u36 36) u100 100),Z602,Z602⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6494,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2647,(R (R (R Z7518 u24 24) u88 88) u110 110),Z2647,Z2647⟩,Z3434⟩,⟨⟨(R u79 Z749 79),(R (R Z5720 u38 38) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2009,(R Z6789 u110 110),Z2009,Z2009⟩,⟨Z2897,Z7768,Z2897,Z2897⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3722,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z788 79),(R (R Z5761 u36 36) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2066,Z6868,Z2066,Z2066⟩,(R u113 Z2953 113)⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z4803 u36 36) u100 100),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1168,Z5991,Z1168,Z1168⟩,⟨(R u108 Z2271 108),(R Z7047 u82 82),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u108 Z3117 108)⟩,⟨⟨Z489,(R (R Z5118 u38 38) u102 102),Z489,Z489⟩,⟨(R u90 (R u84 Z1434 84) 90),Z6287,(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨(R u49 Z2515 49),(R Z7280 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z657 79),(R (R Z5618 u38 38) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1736 u33 33) u36 36),Z6603,(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨(R u113 Z2733 113),(R (R Z7545 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3531⟩⟩,⟨⟨⟨Z88,Z3769,Z88,Z88⟩,⟨(R u84 Z950 84),(R (R Z5784 u36 36) u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2112,(R Z6907 u82 82),Z2112,Z2112⟩,Z2997⟩,⟨⟨(R u79 Z346 79),(R (R Z4874 u38 38) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1273,Z6067,Z1273,Z1273⟩,⟨Z2300,Z7107,Z2300,Z2300⟩,(R u127 Z3166 127)⟩,⟨⟨(R u15 Z517 15),(R (R Z5150 u36 36) u100 100),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1495,(R (R Z6358 u24 24) u88 88),Z1495,Z1495⟩,⟨(R u49 Z2547 49),(R (R Z7400 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u127 Z3297 127)⟩,⟨⟨Z703,(R (R Z5665 u36 36) u100 100),Z703,Z703⟩,⟨Z1808,(R Z6698 u110 110),Z1808,Z1808⟩,⟨(R (R Z2804 u86 86) u102 102),Z7591,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3593⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3831,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R u84 Z1021 84) u88 88),(R (R Z5810 u38 38) u102 102),(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z2143,(R (R Z6951 u24 24) u88 88),Z2143,Z2143⟩,(R u63 Z3025 63)⟩,⟨⟨Z397,Z5001,Z397,Z397⟩,⟨(R u90 (R Z1339 u82 82) 90),Z6131,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2360,(R (R (R Z7202 u24 24) u82 82) u88 88),Z2360,Z2360⟩,Z3212⟩,⟨⟨Z579,(R (R Z5433 u36 36) u100 100),Z579,Z579⟩,⟨Z1530,(R (R Z6394 u24 24) u88 88),Z1530,Z1530⟩,⟨(R u49 Z2598 49),(R (R Z7501 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3359⟩,⟨⟨(R u15 Z731 15),Z5707,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1918 u97 97) u102 102),Z6746,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨Z2855,(R Z7684 u110 110),Z2855,Z2855⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3875,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u22 Z1082 22),Z5853,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u108 Z2178 108),(R Z7018 u110 110),(R u108 Z2178 108),(R u108 Z2178 108)⟩,Z3086⟩,⟨⟨(R u65 Z441 65),(R (R Z5025 u38 38) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1392,(R Z6199 u82 82),Z1392,Z1392⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7241 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u108 Z607 108),(R (R Z5480 u38 38) u102 102),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6539,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2671 u20 20) u36 36),(R (R Z7522 u24 24) u88 88),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3456⟩,⟨⟨(R u79 Z754 79),(R (R Z5724 u38 38) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2016,(R (R Z6796 u24 24) u88 88),Z2016,Z2016⟩,⟨(R Z2907 u88 88),(R Z7813 u110 110),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3689⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31228 ok31228)
