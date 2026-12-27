import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit003356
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
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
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

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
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

end Q7.Orbit003356
namespace Cert003356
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
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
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
end Cert003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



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
private def s23915 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819754099167117364) (lf 57349) (lf 57349)) (node (lf 11068532865973856059404) (lf 9298122879135705120814) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 65426915254295) (lf 792723704437309462) (lf 65426915254295) (lf 65426915254295)) (lf 16577880279)) (node (node (lf 1188989886728839174) (lf 116561319559252) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 1098977826827436180) (lf 1080981565829988416) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1892547) (lf 9076843009546522525732) (lf 1892547) (lf 1892547)) (lf 3260681)) (node (node (lf 14295670933) (lf 116553870213150) (lf 14295670933) (lf 14295670933)) (node (lf 4362592287) (lf 1044925283906158628) (lf 4362592287) (lf 4362592287)) (node (lf 136905372803241) (lf 140750776483896) (lf 136905372803241) (lf 136905372803241)) (lf 3547567)) (node (node (lf 8412526040113556504708) (lf 783720899605282860) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166948361) (lf 96766150770696) (lf 48933166948361) (lf 48933166948361)) (lf 132507192107241) (lf 3473789))) (node (node (node (lf 7158066364012550996100) (lf 100059853537315) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026049777679) (lf 1135006070465888308) (lf 61026049777679) (lf 61026049777679)) (node (lf 1549287205854937160) (lf 140747555340310) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 1024123)) (node (node (lf 3020005381) (lf 16644333664) (lf 3020005381) (lf 3020005381)) (node (lf 135802505322663) (lf 136352864403528) (lf 135802505322663) (lf 135802505322663)) (node (lf 15906709733) (lf 1062940778772758566) (lf 15906709733) (lf 15906709733)) (lf 3375389)) (node (node (lf 14429905047) (lf 1135023662652096542) (lf 14429905047) (lf 14429905047)) (node (lf 680003) (lf 129754184507500) (lf 680003) (lf 680003)) (node (lf 68727060930667) (lf 140750642348100) (lf 68727060930667) (lf 68727060930667)) (lf 3391829)) (node (node (lf 6715398561535624495238) (lf 94564442964012) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1486246156182241290) (lf 891787498916200456) (lf 1486246156182241290) (lf 1486246156182241290)) (lf 16577896691) (lf 109964249595934))) (node (node (node (lf 11074117765) (lf 116553870237760) (lf 11074117765) (lf 11074117765)) (node (lf 11879702697) (lf 900819985864589366) (lf 11879702697) (lf 11879702697)) (node (lf 8389369941) (lf 1044931881579905060) (lf 8389369941) (lf 8389369941)) (lf 17249001711)) (node (node (lf 11745222791) (lf 94562295316510) (lf 11745222791) (lf 11745222791)) (node (lf 516139) (lf 1135024762163822678) (lf 516139) (lf 516139)) (node (lf 7449927751) (lf 11811881016) (lf 7449927751) (lf 7449927751)) (lf 3326245)) (node (node (lf 1288081174635470862) (lf 7379508369780556333096) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 15369674949) (lf 129752774836312) (lf 15369674949) (lf 15369674949)) (node (lf 139104396091565) (lf 140753863868496) (lf 139104396091565) (lf 139104396091565)) (lf 3514795)) (node (node (lf 10920940896786378440740) (lf 136350985355308) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 184724396580936) (lf 738667310071709708) (lf 184724396580936) (lf 184724396580936)) (lf 136905641320629) (lf 783718705078321192))) (node (node (node (lf 4765048839) (lf 954873083104755784) (lf 4765048839) (lf 4765048839)) (node (lf 16308920467) (lf 136351656443958) (lf 16308920467) (lf 16308920467)) (node (lf 1585320401323098192) (lf 882795692824231972) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3219847)) (node (node (lf 10134659219) (lf 136351119163422) (lf 10134659219) (lf 10134659219)) (node (lf 4362575925) (lf 140746616168456) (lf 4362575925) (lf 4362575925)) (node (lf 62129453998121) (lf 127555160834128) (lf 62129453998121) (lf 62129453998121)) (lf 3359031)) (node (node (lf 88253503491431971867082756) (lf 1117002670025539624) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486466154191170060422) (lf 738665111048454152) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1974511) (lf 3539315)) (node (node (lf 3154485291) (lf 95663954591790) (lf 3154485291) (lf 3154485291)) (node (lf 102762974726248130400632900) (lf 9076536752677232869390) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 9150688575524852891828) (lf 94568939257900)))) (node (node (node (node (lf 155655) (lf 900827139937992756) (lf 155655) (lf 155655)) (node (lf 130304812916909) (lf 1135043457217167406) (lf 130304812916909) (lf 130304812916909)) (node (lf 135804116164807) (lf 8560027923010472411158) (lf 135804116164807) (lf 135804116164807)) (lf 16577650871)) (node (node (lf 1122437) (lf 136353669611587) (lf 1122437) (lf 1122437)) (node (lf 31339772796967) (lf 16643784768) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990819) (lf 96768163774502) (lf 1990819) (lf 1990819)) (lf 3195149)) (node (node (lf 30238650327059) (lf 16643522590) (lf 30238650327059) (lf 30238650327059)) (node (lf 12819292335) (lf 96768164323366) (lf 12819292335) (lf 12819292335)) (node (lf 9150666052579048063144) (lf 135247849783352) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3260741)) (node (node (lf 56628003282983) (lf 7379508371979579588652) (lf 56628003282983) (lf 56628003282983)) (node (lf 57729796874249) (lf 882780298319167496) (lf 57729796874249) (lf 57729796874249)) (lf 141303419347177) (lf 92369916026920))) (node (node (node (lf 2483101701) (lf 954863182198366262) (lf 2483101701) (lf 2483101701)) (node (lf 11142328850567594852366) (lf 7896161325630509187124) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1007709) (lf 7231871364596804927524) (lf 1007709) (lf 1007709)) (lf 14020088513050675347516)) (node (node (lf 11610988683) (lf 138555109433468) (lf 11610988683) (lf 11610988683)) (node (lf 1107989974220161174) (lf 1135043458961997896) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16443613413) (lf 1153029267886997542) (lf 16443613413) (lf 16443613413)) (lf 3490077)) (node (node (lf 1237129) (lf 1135024762163740702) (lf 1237129) (lf 1237129)) (node (lf 1613893) (lf 135251742384246) (lf 1613893) (lf 1613893)) (node (lf 13429734148749317144620) (lf 1153052359644790852) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3178841)) (node (node (lf 8486322024707295297670) (lf 900814489917128748) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14765555852) (lf 74772696924168) (lf 14765555852) (lf 14765555852)) (lf 2007157) (lf 116561319460894))) (node (node (node (lf 13221798021) (lf 6442975267) (lf 13221798021) (lf 13221798021)) (node (lf 16174686381) (lf 136351656181814) (lf 16174686381) (lf 16174686381)) (node (lf 16980353237) (lf 1107982276363206692) (lf 16980353237) (lf 16980353237)) (lf 140753999085758)) (node (node (lf 1171597) (lf 94564442800158) (lf 1171597) (lf 1171597)) (node (lf 1564861) (lf 1135039055815114848) (lf 1564861) (lf 1564861)) (node (lf 6912794663) (lf 134152230699064) (lf 6912794663) (lf 6912794663)) (lf 3326247)) (node (node (lf 319523) (lf 7379517376979811090472) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 1062977065811017832) (lf 1630279) (lf 1630279)) (node (lf 15906676909) (lf 1153055660864077932) (lf 15906676909) (lf 15906676909)) (lf 3342691)) (node (node (lf 128104984289447) (lf 1135043457082949676) (lf 128104984289447) (lf 128104984289447)) (node (lf 16309199059) (lf 1153030365653811212) (lf 16309199059) (lf 16309199059)) (lf 139104933028053) (lf 900812295390167080))) (node (node (node (lf 13355786375) (lf 109962102308936) (lf 13355786375) (lf 13355786375)) (node (lf 29140480991253) (lf 954873077803057216) (lf 29140480991253) (lf 29140480991253)) (node (lf 827427) (lf 891802892078989348) (lf 827427) (lf 827427)) (lf 3293443)) (node (node (lf 1220629) (lf 954862082686615582) (lf 1220629) (lf 1220629)) (node (lf 4094074925) (lf 738668412469018638) (lf 4094074925) (lf 4094074925)) (node (lf 13282160193960348811304) (lf 135251742343248) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3309881)) (node (node (lf 99517413531813) (lf 8855401018067335692328) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259987013) (lf 9002749773083725561864) (lf 57729259987013) (lf 57729259987013)) (lf 16040943791) (lf 3342709)) (node (node (lf 11745468587) (lf 7822320302841473335342) (lf 11745468587) (lf 11745468587)) (node (lf 117112149942421) (lf 1153029266276384782) (lf 117112149942421) (lf 117112149942421)) (lf 1684411689229664342) (lf 94564442800163)))) (node (node (node (node (lf 1106053) (lf 963877534721294388) (lf 1106053) (lf 1106053)) (node (lf 8707709976289488486564) (lf 8855256909476329340980) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 118211594469526) (lf 891809493309505558) (lf 118211594469526) (lf 118211594469526)) (lf 141303956300009)) (node (node (lf 13490266249) (lf 117654187327555) (lf 13490266249) (lf 13490266249)) (node (lf 31339772698647) (lf 138555109113920) (lf 31339772698647) (lf 31339772698647)) (node (lf 7852597349) (lf 96768164036646) (lf 7852597349) (lf 7852597349)) (lf 3244303)) (node (node (lf 47832447049751) (lf 109957605818398) (lf 47832447049751) (lf 47832447049751)) (node (lf 1441187619047702584) (lf 1062940781927301158) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 9150666052578913616040) (lf 140753461166136) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3211591)) (node (node (lf 56628003266567) (lf 9297969755648862617644) (lf 56628003266567) (lf 56628003266567)) (node (lf 128106595147913) (lf 1062924286098341896) (lf 128106595147913) (lf 128106595147913)) (lf 1153054011731837160) (lf 92369915805726))) (node (node (node (lf 4630618117) (lf 1135007172595253302) (lf 4630618117) (lf 4630618117)) (node (lf 131403519221927) (lf 9298113875234985246772) (lf 131403519221927) (lf 131403519221927)) (node (lf 1810643) (lf 8707610890496253411364) (lf 1810643) (lf 1810643)) (lf 141304224719085)) (node (node (lf 11610988677) (lf 92363272028190) (lf 11610988677) (lf 11610988677)) (node (lf 35737953558581) (lf 1080980466318442580) (lf 35737953558581) (lf 35737953558581)) (node (lf 16443547813) (lf 1044926379995103270) (lf 16443547813) (lf 16443547813)) (lf 3440927)) (node (node (lf 1269899) (lf 136355548889118) (lf 1269899) (lf 1269899)) (node (lf 11953940559313576148996) (lf 17181139000) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 132507057873069) (lf 140750776565830) (lf 132507057873069) (lf 132507057873069)) (lf 3359067)) (node (node (lf 57727112241189) (lf 954857685445673004) (lf 57727112241189) (lf 57727112241189)) (node (lf 16040648847) (lf 1044909887320686600) (lf 16040648847) (lf 16040648847)) (lf 68727329169461) (lf 13087014942))) (node (node (node (lf 1543577607) (lf 16643522595) (lf 1543577607) (lf 1543577607)) (node (lf 3691421747) (lf 8855337975369133785142) (lf 3691421747) (lf 3691421747)) (node (lf 6376054815) (lf 90165859516452) (lf 6376054815) (lf 6376054815)) (lf 17249050873)) (node (node (lf 1450127) (lf 810743593928343582) (lf 1450127) (lf 1450127)) (node (lf 1564851) (lf 17181139067) (lf 1564851) (lf 1564851)) (node (lf 15638257831) (lf 107763951337540) (lf 15638257831) (lf 15638257831)) (lf 3375405)) (node (node (lf 1368227) (lf 900812289283194920) (lf 1368227) (lf 1368227)) (node (lf 98531217821732469624815622) (lf 1108015261108060268) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 62129856929839) (lf 3309929)) (node (node (lf 128104984289417) (lf 9297969756748374245422) (lf 128104984289417) (lf 128104984289417)) (node (lf 16309182611) (lf 6125057700878335901710) (lf 16309182611) (lf 16309182611)) (lf 136905641074869) (lf 1080956280485314600))) (node (node (node (lf 11208417415) (lf 136352864206915) (lf 11208417415) (lf 11208417415)) (node (lf 64325255864357) (lf 136352864206912) (lf 64325255864357) (lf 64325255864357)) (node (lf 942147) (lf 1062939679261327396) (lf 942147) (lf 942147)) (lf 3416479)) (node (node (lf 5704425477) (lf 136351521865758) (lf 5704425477) (lf 5704425477)) (node (lf 8389107757) (lf 96767426330644) (lf 8389107757) (lf 8389107757)) (node (lf 136904835915945) (lf 1062977067220303976) (lf 136904835915945) (lf 136904835915945)) (lf 3522875)) (node (node (lf 125906229469349) (lf 1117024660258422824) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535120453641) (lf 747672310840082440) (lf 44535120453641) (lf 44535120453641)) (lf 1958063) (lf 3342711)) (node (node (lf 15772016811) (lf 7896161322331974303790) (lf 15772016811) (lf 15772016811)) (node (lf 1098999269653364932) (lf 738671706507608084) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 136905775538391) (lf 819750793317302307)))) (node (node (node (node (lf 1335431) (lf 136351522775092) (lf 1335431) (lf 1335431)) (node (lf 8707709976289488437388) (lf 963869282075672628) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53332287348821) (lf 82469278122006) (lf 53332287348821) (lf 53332287348821)) (lf 140754200477940)) (node (node (lf 5033271307) (lf 1135024762163740739) (lf 5033271307) (lf 5033271307)) (node (lf 65424633258007) (lf 9298113886230101524552) (lf 65424633258007) (lf 65424633258007)) (node (lf 7315693637) (lf 140749300875302) (lf 7315693637) (lf 7315693637)) (lf 3162391)) (node (node (lf 12282159251) (lf 963886874261880862) (lf 12282159251) (lf 12282159251)) (node (lf 175926223011896) (lf 108863463579718) (lf 175926223011896) (lf 175926223011896)) (node (lf 16040960235) (lf 8560181070686570725444) (lf 16040960235) (lf 16040960235)) (lf 3162443)) (node (node (lf 96218610196615) (lf 9297978762848117375020) (lf 96218610196615) (lf 96218610196615)) (node (lf 1044945627757707400) (lf 882780299661443080) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1153054011597586608) (lf 98960543219742))) (node (node (node (lf 10000343173) (lf 109962102112320) (lf 10000343173) (lf 10000343173)) (node (lf 8781505959783715651726) (lf 136351522226228) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1810525) (lf 882802294994272292) (lf 1810525) (lf 1810525)) (lf 1153060609204256956)) (node (node (lf 1215988393071165446) (lf 92365419511838) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 1405154423445291048) (lf 9298239993616737894484) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 7449944167) (lf 1153055656166457382) (lf 7449944167) (lf 7449944167)) (lf 3178789)) (node (node (lf 52228882882575) (lf 774711501327269928) (lf 52228882882575) (lf 52228882882575)) (node (lf 15369576645) (lf 1062958374113345606) (lf 15369576645) (lf 15369576645)) (node (lf 139104396091621) (lf 1153055658313941062) (lf 139104396091621) (lf 139104396091621)) (lf 3318163)) (node (node (lf 31338833158153) (lf 8855401020266358947884) (lf 31338833158153) (lf 31338833158153)) (node (lf 1949838) (lf 1153052355618258952) (lf 1949838) (lf 1949838)) (lf 13724904574675183108148) (lf 138549404860446))) (node (node (node (lf 2617368583) (lf 138549404860480) (lf 2617368583) (lf 2617368583)) (node (lf 12148170899) (lf 8855392018564662329398) (lf 12148170899) (lf 12148170899)) (node (lf 12986944728738600517712) (lf 1107975676205924388) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141304157634800)) (node (node (lf 1450121) (lf 954858784151683102) (lf 1450121) (lf 1450121)) (node (lf 1466523) (lf 85221278416904) (lf 1466523) (lf 1466523)) (node (lf 16577781959) (lf 108863463030854) (lf 16577781959) (lf 16577781959)) (lf 3408175)) (node (node (lf 29140078370853) (lf 7822320299542938452008) (lf 29140078370853) (lf 29140078370853)) (node (lf 13490512007) (lf 1153003977105915912) (lf 13490512007) (lf 13490512007)) (lf 132507192090799) (lf 3285391)) (node (node (lf 1044928033423917192) (lf 9297978763947629002798) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 64327403610181) (lf 7305649321597894688782) (lf 64327403610181) (lf 64327403610181)) (lf 134705544077493) (lf 783720896249823267))) (node (node (node (lf 1188972292462395396) (lf 963886879429279828) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 134702322458773) (lf 1080980466318344256) (lf 134702322458773) (lf 134702322458773)) (node (lf 1876163) (lf 140748494864420) (lf 1876163) (lf 1876163)) (lf 3383707)) (node (node (lf 14295408787) (lf 963870381587218462) (lf 14295408787) (lf 14295408787)) (node (lf 16980091053) (lf 747687708499165220) (lf 16980091053) (lf 16980091053)) (node (lf 136904835899593) (lf 140753998577782) (lf 136904835899593) (lf 136904835899593)) (lf 3440961)) (node (node (lf 6641602578041397330052) (lf 783720897457799212) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 48933703852101) (lf 1153012773199069192) (lf 48933703852101) (lf 48933703852101)) (lf 62129856913489) (lf 3375485)) (node (node (lf 59926403964941) (lf 9298113871936450363438) (lf 59926403964941) (lf 59926403964941)) (node (lf 1098999269653250196) (lf 96766955814932) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 16712130743) (lf 954858784151683107))))) (node (node (node (node (node (lf 90117) (lf 98966985769012) (lf 90117) (lf 90117)) (node (lf 97318390292645) (lf 1080959575597514798) (lf 97318390292645) (lf 97318390292645)) (node (lf 65426780905495) (lf 738672806019235862) (lf 65426780905495) (lf 65426780905495)) (lf 16577880247)) (node (node (lf 1188989886728839172) (lf 1080980466318344227) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 9002857884217955877012) (lf 136353803845696) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1892515) (lf 1153049058962374692) (lf 1892515) (lf 1892515)) (lf 3293449)) (node (node (lf 117110136283269) (lf 117653516058654) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228309039) (lf 1062939682415673380) (lf 4228309039) (lf 4228309039)) (node (lf 132506789159081) (lf 5906235448) (lf 132506789159081) (lf 132506789159081)) (lf 3178821)) (node (node (lf 1368103) (lf 8855220876281263800364) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 1044931879700856840) (lf 57729259970569) (lf 57729259970569)) (lf 132507192107185) (lf 3506557))) (node (node (node (lf 1089541) (lf 100066497396790) (lf 1089541) (lf 1089541)) (node (lf 11142112669538808283150) (lf 7822320306140008218676) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1549291054346977352) (lf 140747555405846) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 1007731)) (node (node (lf 1206988890263601156) (lf 16643784771) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 135801968320663) (lf 1135017065582428232) (lf 135801968320663) (lf 135801968320663)) (node (lf 16443580645) (lf 1098969576328593446) (lf 16443580645) (lf 16443580645)) (lf 3391773)) (node (node (lf 963870385950048390) (lf 117654187327518) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1614019) (lf 130853696135278) (lf 1614019) (lf 1614019)) (node (lf 68727060930661) (lf 1044942872669519940) (lf 68727060930661) (lf 68727060930661)) (lf 3424597)) (node (node (lf 8486322024707362447522) (lf 136350985093164) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15906611397) (lf 8560181037701221892104) (lf 15906611397) (lf 15906611397)) (lf 16443662547) (lf 116553869975582))) (node (node (node (lf 13221601413) (lf 116561319460928) (lf 13221601413) (lf 13221601413)) (node (lf 16174686383) (lf 954863182198341686) (lf 16174686383) (lf 16174686383)) (node (lf 761941) (lf 1062946280089419812) (lf 761941) (lf 761941)) (lf 17249001663)) (node (node (lf 1171591) (lf 900814488306286622) (lf 1171591) (lf 1171591)) (node (lf 1007679) (lf 1117024663345430614) (lf 1007679) (lf 1007679)) (node (lf 7449927719) (lf 127555160834104) (lf 7449927719) (lf 7449927719)) (lf 3162407)) (node (node (lf 10551960982613777367054) (lf 810740298346299432) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 14295801989) (lf 134148673929304) (lf 14295801989) (lf 14295801989)) (node (lf 16175177901) (lf 140753326932056) (lf 16175177901) (lf 16175177901)) (lf 3539297)) (node (node (lf 10920940896786378424328) (lf 1135001672419639340) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 184725470322760) (lf 1153011673955860492) (lf 184725470322760) (lf 184725470322760)) (lf 139104664576213) (lf 810740302842593320))) (node (node (node (lf 9597689991) (lf 954873085252239432) (lf 9597689991) (lf 9597689991)) (node (lf 1482805) (lf 1135007169977778230) (lf 1482805) (lf 1482805)) (node (lf 843877) (lf 8560172045895129923620) (lf 843877) (lf 843877)) (lf 3227907)) (node (node (lf 14161191059) (lf 1135002771930857502) (lf 14161191059) (lf 14161191059)) (node (lf 4362575917) (lf 96767426265100) (lf 4362575917) (lf 4362575917)) (node (lf 13282160193960349040712) (lf 129754184122448) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3424567)) (node (node (lf 88255274378863047984037892) (lf 9298059825442386935848) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1646665) (lf 738665111585325064) (lf 1646665) (lf 1646665)) (lf 16175194287) (lf 3195253)) (node (node (lf 3154468875) (lf 1080959575597252654) (lf 3154468875) (lf 3154468875)) (node (lf 102762089264516544363790356) (lf 1153011674090078222) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 9298262528114529304756) (lf 900814488306286627)))) (node (node (node (node (lf 548871) (lf 954862087988478004) (lf 548871) (lf 548871)) (node (lf 130304812884133) (lf 7379517383576880857140) (lf 130304812884133) (lf 130304812884133)) (node (lf 118211661586583) (lf 9076536757075279380502) (lf 118211661586583) (lf 118211661586583)) (lf 9150697582724241866934)) (node (node (lf 11342520453) (lf 1135023665269669972) (lf 11342520453) (lf 11342520453)) (node (lf 31339772796951) (lf 138546787385408) (lf 31339772796951) (lf 31339772796951)) (node (lf 8929278100447367282850) (lf 882802295128490022) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326221)) (node (node (lf 47830836371475) (lf 138546787123230) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564855) (lf 91269867438118) (lf 1564855) (lf 1564855)) (node (lf 8855486620552901755048) (lf 17180590136) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3293509)) (node (node (lf 56628540153895) (lf 7822230229749414133804) (lf 56628540153895) (lf 56628540153895)) (node (lf 57730333745161) (lf 74772159856648) (lf 57730333745161) (lf 57730333745161)) (lf 132507057856689) (lf 94568939282476))) (node (node (node (lf 4630585349) (lf 1080963977066709046) (lf 4630585349) (lf 4630585349)) (node (lf 11142328850567594819598) (lf 954862083492184116) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 778323) (lf 747687703466000420) (lf 778323) (lf 778323)) (lf 14020088513050675216444)) (node (node (lf 11610988677) (lf 138555109113923) (lf 11610988677) (lf 11610988677)) (node (lf 1107986125593821334) (lf 963886874932985940) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15906676933) (lf 1153030367398641702) (lf 15906676933) (lf 15906676933)) (lf 3522845)) (node (node (lf 1220745) (lf 131948912312350) (lf 1220745) (lf 1220745)) (node (lf 46734143692805) (lf 17181311131) (lf 46734143692805) (lf 46734143692805)) (node (lf 13429788191944845590572) (lf 1153055658179723332) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3211609)) (node (node (lf 1384489) (lf 8855337969871575646252) (lf 1384489) (lf 1384489)) (node (lf 15839297676) (lf 1044909887320621064) (lf 15839297676) (lf 15839297676)) (lf 68727329415253) (lf 117653516083230))) (node (node (node (lf 7231862348606289805445) (lf 6442999872) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16174686377) (lf 1135007169977516086) (lf 16174686377) (lf 16174686377)) (node (lf 2072797) (lf 140749300858916) (lf 2072797) (lf 2072797)) (lf 17181884606)) (node (node (lf 11879440525) (lf 1080958476085461022) (lf 11879440525) (lf 11879440525)) (node (lf 1548467) (lf 138555109113952) (lf 1548467) (lf 1548467)) (node (lf 16040927463) (lf 135251742343224) (lf 16040927463) (lf 16040927463)) (lf 3457321)) (node (node (lf 352291) (lf 819747497601056808) (lf 352291) (lf 352291)) (node (lf 12027736550504451858498) (lf 140753058881640) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 16980484269) (lf 3178857)) (node (node (lf 128104447402121) (lf 810743594733699118) (lf 128104447402121) (lf 128104447402121)) (node (lf 14295916691) (lf 140746884251660) (lf 14295916691) (lf 14295916691)) (lf 139104933028021) (lf 954855490918711336))) (node (node (node (lf 10134610055) (lf 109964249792584) (lf 10134610055) (lf 10134610055)) (node (lf 64324987412517) (lf 963880277192015936) (lf 64324987412517) (lf 64324987412517)) (node (lf 942183) (lf 1153030367264423972) (lf 942183) (lf 942183)) (lf 3318163)) (node (node (lf 3556941843) (lf 963869282075574302) (lf 3556941843) (lf 3556941843)) (node (lf 499765) (lf 747682759824424974) (lf 499765) (lf 499765)) (node (lf 13282160193960214593576) (lf 17181311056) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3359035)) (node (node (lf 95119098552453) (lf 1080956277062631464) (lf 95119098552453) (lf 95119098552453)) (node (lf 40136939708425) (lf 1153011673687425032) (lf 40136939708425) (lf 40136939708425)) (lf 16040943791) (lf 3211639)) (node (node (lf 11611234443) (lf 900815589428756526) (lf 11611234443) (lf 11611234443)) (node (lf 134705007206597) (lf 140747018469390) (lf 134705007206597) (lf 134705007206597)) (lf 1684411689229664310) (lf 94564442988588)))) (node (node (node (node (lf 1204357) (lf 98962489376803) (lf 1204357) (lf 1204357)) (node (lf 8707655931444491223180) (lf 1116992775226048564) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 135254360342678) (lf 96767090294806) (lf 135254360342678) (lf 135254360342678)) (lf 141303956283625)) (node (node (lf 13490266249) (lf 117660831187030) (lf 13490266249) (lf 13490266249)) (node (lf 65424767508519) (lf 7896161336625625464904) (lf 65424767508519) (lf 65424767508519)) (node (lf 7047258181) (lf 1044931881714122790) (lf 7047258181) (lf 7047258181)) (lf 3178773)) (node (node (lf 10256632915856606773254) (lf 1080973869248479262) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1441187619047702584) (lf 140748629696550) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449976939) (lf 140753863868472) (lf 7449976939) (lf 7449976939)) (lf 3227975)) (node (node (lf 88859811084653856798556166) (lf 819749694476828716) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128106595131529) (lf 140746615619592) (lf 128106595131529) (lf 128106595131529)) (lf 1085498367919587504) (lf 95668450738206))) (node (node (node (lf 2483200005) (lf 1135007169977540662) (lf 2483200005) (lf 2483200005)) (node (lf 131403384938639) (lf 963869282746941492) (lf 131403384938639) (lf 131403384938639)) (node (lf 1810587) (lf 9076545771971115532324) (lf 1810587) (lf 1810587)) (lf 141304224719069)) (node (node (lf 1171471) (lf 900812289282998302) (lf 1171471) (lf 1171471)) (node (lf 31339772813353) (lf 136353669709908) (lf 31339772813353) (lf 31339772813353)) (node (lf 15369543845) (lf 140748629147686) (lf 15369543845) (lf 15369543845)) (lf 3473695)) (node (node (lf 156134677839884) (lf 1135039055815114782) (lf 156134677839884) (lf 156134677839884)) (node (lf 97926681115941660810297348) (lf 1062957274601717828) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16980484331) (lf 1044943972181147718) (lf 16980484331) (lf 16980484331)) (lf 3391835)) (node (node (lf 31338833174537) (lf 1117009267363840044) (lf 31338833174537) (lf 31338833174537)) (node (lf 1949894) (lf 140746615881736) (lf 1949894) (lf 1949894)) (lf 13724936101522781798484) (lf 131948912074782))) (node (node (node (lf 2617319431) (lf 16644333632) (lf 2617319431) (lf 2617319431)) (node (lf 3557187603) (lf 1117002670965063734) (lf 3557187603) (lf 3557187603)) (node (lf 53332690018385) (lf 1044925280483213348) (lf 53332690018385) (lf 53332690018385)) (lf 17249050865)) (node (node (lf 1155209) (lf 819750793317302302) (lf 1155209) (lf 1155209)) (node (lf 1564843) (lf 738675560167014408) (lf 1564843) (lf 1564843)) (node (lf 16577847527) (lf 107763951403076) (lf 16577847527) (lf 16577847527)) (lf 3391789)) (node (node (lf 1400995) (lf 954855485616947240) (lf 1400995) (lf 1400995)) (node (lf 12027736550504384708614) (lf 140753864188020) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 62129856897071) (lf 3342697)) (node (node (lf 792726454291169416) (lf 819750793988456494) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8929188018558074372242) (lf 792723703900438542) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 139104664461525) (lf 136350717468712))) (node (node (node (lf 13355901063) (lf 136352865214536) (lf 13355901063) (lf 13355901063)) (node (lf 64325255864341) (lf 1135017065582231616) (lf 64325255864341) (lf 64325255864341)) (node (lf 106994141370981130044981282) (lf 1071946878650286116) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3482023)) (node (node (lf 5704687637) (lf 1135006070465789982) (lf 5704687637) (lf 5704687637)) (node (lf 1024061) (lf 96767426347030) (lf 1024061) (lf 1024061)) (node (lf 136905372803301) (lf 1071984266475061352) (lf 136905372803301) (lf 136905372803301)) (lf 3350935)) (node (node (lf 125905424130181) (lf 9298239969427482083368) (lf 125905424130181) (lf 125905424130181)) (node (lf 57730333745223) (lf 8560036922513145774088) (lf 57730333745223) (lf 57730333745223)) (lf 1974385) (lf 3449251)) (node (node (lf 8633859947400709554314) (lf 954858784957300782) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 990909030104334484) (lf 738671708118220820) (lf 990909030104334484) (lf 990909030104334484)) (lf 136905775538359) (lf 95661806960675)))) (node (node (node (node (lf 1597575) (lf 1135006073083625524) (lf 1597575) (lf 1597575)) (node (lf 1433647) (lf 98962489475124) (lf 1433647) (lf 1433647)) (node (lf 48934106603593) (lf 140747555143702) (lf 48934106603593) (lf 48934106603593)) (lf 136905708437736)) (node (node (lf 765696608578928779) (lf 1135024766928781398) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 65424633159703) (lf 963880277863219272) (lf 65424633159703) (lf 65424633159703)) (node (lf 7852564549) (lf 882796790993584166) (lf 7852564549) (lf 7852564549)) (lf 3277079)) (node (node (lf 14429642899) (lf 116554675683358) (lf 14429642899) (lf 14429642899)) (node (lf 565315) (lf 11812429904) (lf 565315) (lf 565315)) (node (lf 16040943787) (lf 1153030369411907652) (lf 16040943787) (lf 16040943787)) (lf 3178833)) (node (node (lf 127005338443943) (lf 900814488306450476) (lf 127005338443943) (lf 127005338443943)) (node (lf 1044945627757707400) (lf 8560172030501967134728) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1990771) (lf 100060054863902))) (node (node (node (lf 11074084997) (lf 109964249595968) (lf 11074084997) (lf 11074084997)) (node (lf 8781505959233624260750) (lf 1135006070466150452) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510321749) (lf 891809494249029668) (lf 6510321749) (lf 6510321749)) (lf 1153060609204125884)) (node (node (lf 1215997189164187654) (lf 136350716461086) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 516157) (lf 1135043459767304276) (lf 516157) (lf 516157)) (node (lf 7986815079) (lf 107763951239224) (lf 7986815079) (lf 7986815079)) (lf 3195173)) (node (node (lf 1288063580368977934) (lf 7822203205952626606120) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 13490495621) (lf 140750776918086) (lf 13490495621) (lf 13490495621)) (node (lf 16175177957) (lf 127550328864848) (lf 16175177957) (lf 16175177957)) (lf 3375457)) (node (node (lf 57728185999397) (lf 1117010366875484204) (lf 57728185999397) (lf 57728185999397)) (node (lf 15973531790) (lf 1153055654153191432) (lf 15973531790) (lf 15973531790)) (lf 13724936101521842143284) (lf 138546787147806))) (node (node (node (lf 4764852231) (lf 138546787147840) (lf 4764852231) (lf 4764852231)) (node (lf 16308936883) (lf 1117009268034928694) (lf 16308936883) (lf 16308936883)) (node (lf 1585320401457348696) (lf 140748494667812) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3162371)) (node (node (lf 96766553849992) (lf 963865983540641822) (lf 96766553849992) (lf 96766553849992)) (node (lf 1400987) (lf 1044920334828765192) (lf 1400987) (lf 1400987)) (node (lf 16577781927) (lf 1107994371796418630) (lf 16577781927) (lf 16577781927)) (lf 3457327)) (node (node (lf 24741763391493) (lf 7896107275837910876200) (lf 24741763391493) (lf 24741763391493)) (node (lf 118210990497927) (lf 6125057697579801018376) (lf 118210990497927) (lf 118210990497927)) (lf 16175194343) (lf 3408241)) (node (node (lf 1044931881915957384) (lf 900815587818078254) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 48933972254741) (lf 738668409583337486) (lf 48933972254741) (lf 48933972254741)) (lf 9298276040563618513108) (lf 810742494416699427))) (node (node (node (lf 1188989884648439812) (lf 963886881576763476) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 846776247694688404) (lf 136353669611584) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1876131) (lf 1044925280483475492) (lf 1876131) (lf 1876131)) (lf 3178761)) (node (node (lf 117110136283283) (lf 100062001020958) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564735) (lf 96768030367780) (lf 1564735) (lf 1564735)) (node (lf 136904835899561) (lf 891820483057057848) (lf 136904835899561) (lf 136904835899561)) (lf 3473729)) (node (node (lf 8412526040113757855906) (lf 7379481350381815316524) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729796874309) (lf 96766150508552) (lf 57729796874309) (lf 57729796874309)) (lf 62129722695761) (lf 3391869)) (node (node (lf 59926403915789) (lf 963865984212058158) (lf 59926403915789) (lf 59926403915789)) (node (lf 1761367) (lf 140747420925972) (lf 1761367) (lf 1761367)) (lf 136905775440087) (lf 95663954616366))))) (node (node (node (node (node (lf 155653) (lf 900818886352863267) (lf 155653) (lf 155653)) (node (lf 97318390243469) (lf 136351119573038) (lf 97318390243469) (lf 97318390243469)) (node (lf 103367511432038939215151174) (lf 7231862349700968775702) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16577781975)) (node (node (lf 1122439) (lf 136353669611555) (lf 1122439) (lf 1122439)) (node (lf 1098981675319459988) (lf 1135024762163740736) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1990891) (lf 1153051257985663012) (lf 1990891) (lf 1990891)) (lf 3326217)) (node (node (lf 954862087049461892) (lf 6442975262) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4228309023) (lf 140748495478820) (lf 4228309023) (lf 4228309023)) (node (lf 136904835670185) (lf 129749620490296) (lf 136904835670185) (lf 136904835670185)) (lf 3195205)) (node (node (lf 30239724216359) (lf 9297942734051098345516) (lf 30239724216359) (lf 30239724216359)) (node (lf 57730333810761) (lf 1098975075229401096) (lf 57730333810761) (lf 57730333810761)) (lf 141303419363561) (lf 3539325))) (node (node (node (lf 872488965) (lf 900819991971561526) (lf 872488965) (lf 872488965)) (node (lf 11142328850567594852390) (lf 8855337974269622157364) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1549291054346960968) (lf 792724804888477732) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 1007723)) (node (node (lf 11610988683) (lf 138549404860512) (lf 11610988683) (lf 11610988683)) (node (lf 855784546461073558) (lf 1117024662405906504) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15638241477) (lf 1107976775717552166) (lf 15638241477) (lf 15638241477)) (lf 3440925)) (node (node (lf 1237141) (lf 1080981565829988382) (lf 1237141) (lf 1237141)) (node (lf 1630403) (lf 134152231018612) (lf 1630403) (lf 1630403)) (node (lf 62129722662957) (lf 140750642413636) (lf 62129722662957) (lf 62129722662957)) (lf 3359063)) (node (node (lf 8486285992611741450374) (lf 1135001672419377196) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15906414733) (lf 9002902895471056437256) (lf 15906414733) (lf 15906414733)) (lf 16577880275) (lf 116559171977246))) (node (node (node (lf 11074183301) (lf 117653516058659) (lf 11074183301) (lf 11074183301)) (node (lf 11879686313) (lf 100062001102902) (lf 11879686313) (lf 11879686313)) (node (lf 1024093) (lf 1071953479344177188) (lf 1024093) (lf 1024093)) (lf 17248936127)) (node (node (lf 1433743) (lf 954857684640038942) (lf 1433743) (lf 1433743)) (node (lf 417835) (lf 9298239994716249522262) (lf 417835) (lf 417835)) (node (lf 7986798663) (lf 129754184122424) (lf 7986798663) (lf 7986798663)) (lf 3260711)) (node (node (lf 1335331) (lf 8855247895680004816936) (lf 1335331) (lf 1335331)) (node (lf 15369543813) (lf 17181139032) (lf 15369543813) (lf 15369543813)) (node (lf 16980484325) (lf 140753461166168) (lf 16980484325) (lf 16980484325)) (lf 3162467)) (node (node (lf 128104447402149) (lf 1117024660526858284) (lf 128104447402149) (lf 128104447402149)) (node (lf 5839167571) (lf 140746884055052) (lf 5839167571) (lf 5839167571)) (lf 139104664576181) (lf 819747502097350696))) (node (node (node (lf 10134560903) (lf 963880277192015907) (lf 10134560903) (lf 10134560903)) (node (lf 31339638579237) (lf 9298239977124063477814) (lf 31339638579237) (lf 31339638579237)) (node (lf 942181) (lf 1153029267752779812) (lf 942181) (lf 942181)) (lf 3260675)) (node (node (lf 14161207443) (lf 98960341893150) (lf 14161207443) (lf 14161207443)) (node (lf 532541) (lf 85221546852364) (lf 532541) (lf 532541)) (node (lf 108807456308923179341512744) (lf 130853695766608) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3178809)) (node (node (lf 88255274414891845003001860) (lf 954855486422417448) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535120453701) (lf 8560027915313891016712) (lf 44535120453701) (lf 44535120453701)) (lf 16175194287) (lf 3277173)) (node (node (lf 7181033515) (lf 136351119310894) (lf 7181033515) (lf 7181033515)) (node (lf 102762974726248130400632852) (lf 96766553161742) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9298276040562678857908) (lf 900814494413422636)))) (node (node (node (node (lf 548883) (lf 963869282075574307) (lf 548883) (lf 548883)) (node (lf 130303739076749) (lf 7822239241346715402292) (lf 130303739076749) (lf 130303739076749)) (node (lf 135804116066455) (lf 792724803948953622) (lf 135804116066455) (lf 135804116066455)) (lf 141303956300021)) (node (node (lf 1384585) (lf 1135023662652096579) (lf 1384585) (lf 1384585)) (node (lf 65424767508531) (lf 136355548889152) (lf 65424767508531) (lf 65424767508531)) (node (lf 1876069) (lf 891809494383247398) (lf 1876069) (lf 1876069)) (lf 3162383)) (node (node (lf 30238650327047) (lf 954873077803057182) (lf 30238650327047) (lf 30238650327047)) (node (lf 1564847) (lf 91269867700262) (lf 1564847) (lf 1564847)) (node (lf 9150634525732254580904) (lf 140753058463800) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3342661)) (node (node (lf 30239724199943) (lf 7896017206044386557996) (lf 30239724199943) (lf 30239724199943)) (node (lf 128106595147973) (lf 74772696727560) (lf 128106595147973) (lf 128106595147973)) (lf 141303419347121) (lf 98966985793588))) (node (node (node (lf 1409392645) (lf 136351656992822) (lf 1409392645) (lf 1409392645)) (node (lf 91277957943849737030778894) (lf 8855392017465150701620) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1007711) (lf 747687704002871332) (lf 1007711) (lf 1007711)) (lf 14020088513050138345532)) (node (node (lf 1155205) (lf 138555109695612) (lf 1155205) (lf 1155205)) (node (lf 1107989974220062870) (lf 8855401042256591503444) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15906676901) (lf 91265371340838) (lf 15906676901) (lf 15906676901)) (lf 3359007)) (node (node (lf 10067542152) (lf 16643784734) (lf 10067542152) (lf 10067542152)) (node (lf 11953940565910847266882) (lf 127553751547960) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 139104396091627) (lf 108857557385286) (lf 139104396091627) (lf 139104396091627)) (lf 3277145)) (node (node (lf 31338833174565) (lf 1117002670293975084) (lf 31338833174565) (lf 31338833174565)) (node (lf 15839494284) (lf 1062924286098538504) (lf 15839494284) (lf 15839494284)) (lf 68727329415221) (lf 117660831105054))) (node (node (node (lf 1105927) (lf 13087014976) (lf 1105927) (lf 1105927)) (node (lf 1080961229026328744) (lf 7896107283534492270646) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 6510338135) (lf 882795691481956388) (lf 6510338135) (lf 6510338135)) (lf 17181819070)) (node (node (lf 1171593) (lf 136350984929310) (lf 1171593) (lf 1171593)) (node (lf 1548459) (lf 1135043461646352496) (lf 1548459) (lf 1548459)) (node (lf 16577798375) (lf 17181311032) (lf 16577798375) (lf 16577798375)) (lf 3162411)) (node (node (lf 417827) (lf 8855256902879259574312) (lf 417827) (lf 417827)) (node (lf 12027664485213765386246) (lf 1071986464089030764) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 9298240007368016167084) (lf 3211625)) (node (node (lf 128104984289445) (lf 810743596881182766) (lf 128104984289445) (lf 128104984289445)) (node (lf 16309215443) (lf 6051198666989325418510) (lf 16309215443) (lf 16309215443)) (lf 136905641205973) (lf 963862690173468712))) (node (node (node (lf 11208351879) (lf 136352864206883) (lf 11208351879) (lf 11208351879)) (node (lf 64324987412501) (lf 109957605818432) (lf 64324987412501) (lf 64324987412501)) (node (lf 843843) (lf 90165859713060) (lf 843843) (lf 843843)) (lf 3326211)) (node (node (lf 5704425491) (lf 98962489376798) (lf 5704425491) (lf 5704425491)) (node (lf 8389107765) (lf 96767426281486) (lf 8389107765) (lf 8389107765)) (node (lf 136905372803303) (lf 135251742343256) (lf 136905372803303) (lf 136905372803303)) (lf 3391803)) (node (node (lf 125905692598437) (lf 136350716919848) (lf 125905692598437) (lf 125905692598437)) (node (lf 48933703852103) (lf 792724803009429512) (lf 48933703852103) (lf 48933703852103)) (lf 1958119) (lf 3252619)) (node (node (lf 15772000427) (lf 1117002670428192814) (lf 15772000427) (lf 15772000427)) (node (lf 121510330671253) (lf 6125057704176870785044) (lf 121510330671253) (lf 121510330671253)) (lf 13798700558169410289718) (lf 1135001672419213347)))) (node (node (node (node (lf 1335429) (lf 98966986031156) (lf 1335429) (lf 1335429)) (node (lf 8707709976289488486540) (lf 900818886352961588) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 135254360244374) (lf 1107982275423682582) (lf 135254360244374) (lf 135254360244374)) (lf 1153058410315284712)) (node (node (lf 1006739467) (lf 136353803845699) (lf 1006739467) (lf 1006739467)) (node (lf 65424767508503) (lf 954873078608461896) (lf 65424767508503) (lf 65424767508503)) (node (lf 7047258149) (lf 1098975077242667046) (lf 7047258149) (lf 7047258149)) (lf 3195157)) (node (node (lf 10256777031044682629126) (lf 136352864206878) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 175926223028284) (lf 11812429880) (lf 175926223028284) (lf 175926223028284)) (node (lf 7315742763) (lf 891820483728162884) (lf 7315742763) (lf 7315742763)) (lf 3260743)) (node (node (lf 88859811120682653817520134) (lf 7822239236948668891180) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127556839325892) (lf 7305793433487435923464) (lf 127556839325892) (lf 127556839325892)) (lf 1153054011731837104) (lf 95662008287262))) (node (node (node (lf 4630683653) (lf 1135014320695902262) (lf 4630683653) (lf 4630683653)) (node (lf 7010555477762724118670) (lf 8855401024664405458996) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1728667) (lf 1153012775078117412) (lf 1728667) (lf 1728667)) (lf 141304224653501)) (node (node (lf 25840603750411) (lf 954855485616750622) (lf 25840603750411) (lf 25840603750411)) (node (lf 35737953558569) (lf 1135023662652194900) (lf 35737953558569) (lf 35737953558569)) (node (lf 9003074085041038983332) (lf 1153049059096592422) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3490079)) (node (node (lf 156136825651220) (lf 138555109113886) (lf 156136825651220) (lf 156136825651220)) (node (lf 11953940565910645915652) (lf 1107993268728021060) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104127639725) (lf 140750776631366) (lf 139104127639725) (lf 139104127639725)) (lf 3490139)) (node (node (lf 57728185999399) (lf 9298113870836938735660) (lf 57728185999399) (lf 57728185999399)) (node (lf 1622158) (lf 1153049057083326472) (lf 1622158) (lf 1622158)) (lf 13724936101522781798452) (lf 16644333598))) (node (node (node (lf 4764803079) (lf 16643547200) (lf 4764803079) (lf 4764803079)) (node (lf 7717953587) (lf 9298059833138968330294) (lf 7717953587) (lf 7717953587)) (node (lf 53332555800657) (lf 1062939679261130788) (lf 53332555800657) (lf 53332555800657)) (lf 17249018097)) (node (node (lf 11879424137) (lf 95661806960670) (lf 11879424137) (lf 11879424137)) (node (lf 1564827) (lf 747682759421771784) (lf 1564827) (lf 1564827)) (node (lf 16040911047) (lf 140750643134532) (lf 16040911047) (lf 16040911047)) (lf 3457325)) (node (node (lf 1466531) (lf 92365419708456) (lf 1466531) (lf 1466531)) (node (lf 14430052551) (lf 140753863925876) (lf 14430052551) (lf 14430052551)) (lf 16175194347) (lf 3178861)) (node (node (lf 1044931881915957412) (lf 7822239238048180518958) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1744981) (lf 738668407972724750) (lf 1744981) (lf 1744981)) (lf 139104664461493) (lf 1134999476013858856))) (node (node (node (lf 13356032135) (lf 1135017065582231619) (lf 13356032135) (lf 13356032135)) (node (lf 64324987297813) (lf 963886874261880896) (lf 64324987297813) (lf 64324987297813)) (node (lf 1892581) (lf 1098968476817162276) (lf 1892581) (lf 1892581)) (lf 3514795)) (node (node (lf 10182981059645083369476) (lf 100059853537310) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12685058221) (lf 1062934734277804054) (lf 12685058221) (lf 12685058221)) (node (lf 132506789388489) (lf 1071986465498316908) (lf 132506789388489) (lf 132506789388489)) (lf 3375425)) (node (node (lf 99517413499013) (lf 1135043456814514216) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166964745) (lf 8707610875103090622472) (lf 48933166964745) (lf 48933166964745)) (lf 62129856946281) (lf 3187075)) (node (node (lf 1417261) (lf 8855392014166615818286) (lf 1417261) (lf 1417261)) (node (lf 1098999269653364884) (lf 792724803814735892) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16712130791) (lf 95668450885678)))) (node (node (node (node (lf 1204363) (lf 1135006070465912884) (lf 1204363) (lf 1204363)) (node (lf 25841409253391) (lf 1080962874132135988) (lf 25841409253391) (lf 25841409253391)) (node (lf 53332287348809) (lf 882787995705966614) (lf 53332287348809) (lf 53332287348809)) (lf 140754200477928)) (node (node (lf 1155085) (lf 131948912312387) (lf 1155085) (lf 1155085)) (node (lf 93694038668630720082395158) (lf 1117010368754532424) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7852564517) (lf 91265371144230) (lf 7852564517) (lf 7852564517)) (lf 3293463)) (node (node (lf 12282159239) (lf 1080980466318344222) (lf 12282159239) (lf 12282159239)) (node (lf 581699) (lf 11812429912) (lf 581699) (lf 581699)) (node (lf 130857723322538) (lf 107758045757508) (lf 130857723322538) (lf 130857723322538)) (lf 3244369)) (node (node (lf 100616656707719) (lf 954857684640202796) (lf 100616656707719) (lf 100616656707719)) (node (lf 127556839325832) (lf 1153029265873731592) (lf 127556839325832) (lf 127556839325832)) (lf 7986913395) (lf 4496818206))) (node (node (node (lf 13221568645) (lf 116553870213155) (lf 13221568645) (lf 13221568645)) (node (lf 97318524526761) (lf 1117024661063729204) (lf 97318524526761) (lf 97318524526761)) (node (lf 8389402717) (lf 96768029753380) (lf 8389402717) (lf 8389402717)) (lf 1153060608667254972)) (node (node (lf 11745222795) (lf 783720896249823262) (lf 11745222795) (lf 11745222795)) (node (lf 1007677) (lf 1080981565830070358) (lf 1007677) (lf 1007677)) (node (lf 7047274567) (lf 108863462883384) (lf 7047274567) (lf 7047274567)) (lf 3260709)) (node (node (lf 1288081172555022350) (lf 783718700582027304) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 125908377215173) (lf 129752774836304) (lf 125908377215173) (lf 125908377215173)) (node (lf 132507057823917) (lf 135247849783376) (lf 132507057823917) (lf 132507057823917)) (lf 3408225)) (node (node (lf 57727112224777) (lf 9298122878036193493036) (lf 57727112224777) (lf 57727112224777)) (node (lf 62128917192777) (lf 6051171644292049518604) (lf 62128917192777) (lf 62128917192777)) (lf 139104933028083) (lf 138551552344094))) (node (node (node (lf 2617434119) (lf 138551552344128) (lf 2617434119) (lf 2617434119)) (node (lf 12282388627) (lf 963870382258569270) (lf 12282388627) (lf 12282388627)) (node (lf 1585320401457348688) (lf 7305793448880598712356) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3187075)) (node (node (lf 1204243) (lf 95663954444318) (lf 1204243) (lf 1204243)) (node (lf 855787295240175770) (lf 1062934733338279944) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 15503777959) (lf 140750777352262) (lf 15503777959) (lf 15503777959)) (lf 3506479)) (node (node (lf 29140078338053) (lf 900812290893873192) (lf 29140078338053) (lf 29140078338053)) (node (lf 15503909063) (lf 792723703497785352) (lf 15503909063) (lf 15503909063)) (lf 16175194343) (lf 3457393)) (node (node (lf 1044931881915941000) (lf 954858784151830574) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 64327403610133) (lf 738668410120208398) (lf 64327403610133) (lf 64327403610133)) (lf 9298276040563618513076) (lf 819749701120606252))) (node (node (node (lf 9740205152082650513412) (lf 116559172075604) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1098981675319574692) (lf 1135023662652096576) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1925351) (lf 1107975676206186532) (lf 1925351) (lf 1925351)) (lf 3211529)) (node (node (lf 12147925125) (lf 136351656099870) (lf 12147925125) (lf 12147925125)) (node (lf 4362592311) (lf 90170355810340) (lf 4362592311) (lf 4362592311)) (node (lf 128108474212521) (lf 1098986069003108408) (lf 128108474212521) (lf 128108474212521)) (lf 3506497)) (node (node (lf 8412490009117514285188) (lf 7822203208151649861676) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535120437257) (lf 882802293115224072) (lf 44535120437257) (lf 44535120437257)) (lf 1657386792662171752) (lf 3416479)) (node (node (lf 11068316684945203691532) (lf 8855401021365870575662) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 65426915254343) (lf 140747421188116) (lf 65426915254343) (lf 65426915254343)) (lf 136905775440055) (lf 136351119163427))))) (node (node (node (node (node (lf 548869) (lf 900818892459933748) (lf 548869) (lf 548869)) (node (lf 130304007577765) (lf 1135002771931267118) (lf 130304007577765) (lf 130304007577765)) (node (lf 103366625961301253300994070) (lf 738672807629848598) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 16577781943)) (node (node (lf 11342520455) (lf 136353670258772) (lf 11342520455) (lf 11342520455)) (node (lf 1499191) (lf 131948912312384) (lf 1499191) (lf 1499191)) (node (lf 1925283) (lf 1153055656032239652) (lf 1925283) (lf 1925283)) (lf 3178765)) (node (node (lf 1237015) (lf 131948912050206) (lf 1237015) (lf 1237015)) (node (lf 4228243487) (lf 96768164585510) (lf 4228243487) (lf 4228243487)) (node (lf 9150666052579048063176) (lf 17180524600) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3227973)) (node (node (lf 25841275035655) (lf 810742495222071340) (lf 25841275035655) (lf 25841275035655)) (node (lf 48933703852041) (lf 140749300629512) (lf 48933703852041) (lf 48933703852041)) (lf 132507192074417) (lf 3383707))) (node (node (node (lf 1409359877) (lf 954863187500105782) (lf 1409359877) (lf 1409359877)) (node (lf 11142328842320922066958) (lf 9298059832039456702516) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 778333) (lf 747687701855387684) (lf 778333) (lf 778333)) (lf 2072701)) (node (node (lf 1155211) (lf 138546787385411) (lf 1155211) (lf 1155211)) (node (lf 1107989974220161190) (lf 9298239987019668127816) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15638241445) (lf 140748628885542) (lf 15638241445) (lf 15638241445)) (lf 3473693)) (node (node (lf 10134659209) (lf 136353803845662) (lf 10134659209) (lf 10134659209)) (node (lf 1728707) (lf 135251742646390) (lf 1728707) (lf 1728707)) (node (lf 68727060930605) (lf 1153051260133146692) (lf 68727060930605) (lf 68727060930605)) (lf 3539287)) (node (node (lf 8486322021408760414342) (lf 7896107278036934131756) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15839494340) (lf 1153030365385375752) (lf 15839494340) (lf 15839494340)) (lf 1108019665060905138) (lf 116553870237726))) (node (node (node (lf 13221666949) (lf 117660831105088) (lf 13221666949) (lf 13221666949)) (node (lf 132503030833321) (lf 1080963973643763766) (lf 132503030833321) (lf 132503030833321)) (node (lf 1810645) (lf 1098975077108449316) (lf 1810645) (lf 1810645)) (lf 17181884654)) (node (node (lf 9597722761) (lf 963864884028997662) (lf 9597722761) (lf 9597722761)) (node (lf 11585104751533025017898) (lf 136355548889184) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 7986798631) (lf 130853695766584) (lf 7986798631) (lf 7986798631)) (lf 3309863)) (node (node (lf 303139) (lf 1116991674909098024) (lf 303139) (lf 303139)) (node (lf 8412670170696942895236) (lf 17180876888) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 139104127590573) (lf 140753863868504) (lf 139104127590573) (lf 139104127590573)) (lf 3309923)) (node (node (lf 97318121824393) (lf 9298239971626505338924) (lf 97318121824393) (lf 97318121824393)) (node (lf 14430150867) (lf 1153029266142167052) (lf 14430150867) (lf 14430150867)) (lf 139104933028069) (lf 92369916002344))) (node (node (node (lf 11208302727) (lf 963880284506996808) (lf 11208302727) (lf 11208302727)) (node (lf 64325255864371) (lf 1135043457754038326) (lf 64325255864371) (lf 64325255864371)) (node (lf 827459) (lf 891802891542118436) (lf 827459) (lf 827459)) (lf 3285391)) (node (node (lf 7748434236364146507923) (lf 900818886352863262) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389140541) (lf 1062934733606715404) (lf 8389140541) (lf 8389140541)) (node (lf 13282128667113555558440) (lf 134152230699088) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3211577)) (node (node (lf 88255274414894044026257412) (lf 8855392010868080934952) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 48933166964805) (lf 8707601867903835865096) (lf 48933166964805) (lf 48933166964805)) (lf 1958123) (lf 3309941)) (node (node (lf 90068884478223274941366282) (lf 1135002771931004974) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 134704470319301) (lf 140747018272782) (lf 134704470319301) (lf 134704470319301)) (lf 2023543) (lf 954857684640038947)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963869287243235380) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6936768500368374268044) (lf 819754094670823476) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 135254360342726) (lf 96767090032662) (lf 135254360342726) (lf 135254360342726)) (lf 136905775554793)) (node (node (lf 1646729) (lf 1135023667417153620) (lf 1646729) (lf 1646729)) (node (lf 34638441930775) (lf 1135039055815114816) (lf 34638441930775) (lf 34638441930775)) (node (lf 7315726437) (lf 96768163971110) (lf 7315726437) (lf 7315726437)) (lf 3211535)) (node (node (lf 47830836371463) (lf 963880277192015902) (lf 47830836371463) (lf 47830836371463)) (node (lf 1441187619047702584) (lf 1044926383417786406) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 9150666052579047833768) (lf 140753326932024) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3162439)) (node (node (lf 56628540203047) (lf 810742497369554988) (lf 56628540203047) (lf 56628540203047)) (node (lf 110514274869385) (lf 1044909887320424456) (lf 110514274869385) (lf 110514274869385)) (lf 141303419314353) (lf 116559171977283))) (node (node (node (lf 2483134469) (lf 136351656206390) (lf 2483134469) (lf 2483134469)) (node (lf 97318524477583) (lf 1117009267900710964) (lf 97318524477583) (lf 97318524477583)) (node (lf 12765696389844770111562) (lf 8560036937906308562980) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 114852565098911132447113276)) (node (node (lf 1417357) (lf 783718697226534942) (lf 1417357) (lf 1417357)) (node (lf 9076653868811560468630) (lf 9298122900026426048596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16443547845) (lf 140748629082150) (lf 16443547845) (lf 16443547845)) (lf 3408159)) (node (node (lf 1269907) (lf 138546787385374) (lf 1269907) (lf 1269907)) (node (lf 11953868501719538221060) (lf 129752774836280) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16175177963) (lf 1044943972181082182) (lf 16175177963) (lf 16175177963)) (lf 3342681)) (node (node (lf 22542605918217) (lf 9298059827641410191404) (lf 22542605918217) (lf 22542605918217)) (node (lf 129757137633420) (lf 140746615816200) (lf 129757137633420) (lf 129757137633420)) (lf 68727329300533) (lf 6442999838))) (node (node (node (lf 1006706695) (lf 131952334995520) (lf 1006706695) (lf 1006706695)) (node (lf 1466419) (lf 900819987475267638) (lf 1466419) (lf 1466419)) (node (lf 6510338079) (lf 90165322645540) (lf 6510338079) (lf 6510338079)) (lf 16510730430)) (node (node (lf 11879440521) (lf 1135001672419213342) (lf 11879440521) (lf 11879440521)) (node (lf 1548443) (lf 129752774959212) (lf 1548443) (lf 1548443)) (node (lf 15638257863) (lf 891820490170613828) (lf 15638257863) (lf 15638257863)) (lf 3244331)) (node (node (lf 1351843) (lf 1116992774420742184) (lf 1351843) (lf 1351843)) (node (lf 12027736542807803314182) (lf 1099008061853302892) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1957999) (lf 3228009)) (node (node (lf 128104447385737) (lf 1116991675311751214) (lf 128104447385737) (lf 128104447385737)) (node (lf 14430134419) (lf 6051207674188580175886) (lf 14430134419) (lf 14430134419)) (lf 136905641205941) (lf 92369916264488))) (node (node (node (lf 13355835527) (lf 136352864952392) (lf 13355835527) (lf 13355835527)) (node (lf 31339638464533) (lf 1080973869248479296) (lf 31339638464533) (lf 31339638464533)) (node (lf 942187) (lf 1044925280483409956) (lf 942187) (lf 942187)) (lf 3350935)) (node (node (lf 3556941829) (lf 1080962874132037662) (lf 3556941829) (lf 3556941829)) (node (lf 499757) (lf 1062934733740933134) (lf 499757) (lf 499757)) (node (lf 136904835915977) (lf 17181311064) (lf 136904835915977) (lf 136904835915977)) (lf 3506491)) (node (node (lf 99517145063557) (lf 1134999473396383784) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729796874311) (lf 747672308692598792) (lf 57729796874311) (lf 57729796874311)) (lf 16040911023) (lf 3309943)) (node (node (lf 11745452171) (lf 9298059828740921819182) (lf 11745452171) (lf 11745452171)) (node (lf 134704470204565) (lf 792723704303091732) (lf 134704470204565) (lf 134704470204565)) (lf 16712130803) (lf 810743593928343587)))) (node (node (node (node (lf 1597573) (lf 98962489499700) (lf 1597573) (lf 1597573)) (node (lf 8707709974640019669132) (lf 954862082686713908) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1108003719927611542) (lf 140749300744214) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1153058410315284712)) (node (node (lf 2885787659) (lf 1135024764781297750) (lf 2885787659) (lf 2885787659)) (node (lf 30239992635415) (lf 8855392028460266979400) (lf 30239992635415) (lf 30239992635415)) (node (lf 7852630117) (lf 1107982276497424422) (lf 7852630117) (lf 7852630117)) (lf 3277077)) (node (node (lf 10256777044238822162438) (lf 1135017065582231582) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 175926223028280) (lf 107763951951940) (lf 175926223028280) (lf 175926223028280)) (node (lf 7449960523) (lf 891820484265033796) (lf 7449960523) (lf 7449960523)) (lf 3342663)) (node (node (lf 100617059377319) (lf 819749696624312364) (lf 100617059377319) (lf 100617059377319)) (node (lf 110514207752328) (lf 882780299124572168) (lf 110514207752328) (lf 110514207752328)) (lf 1153054011731804336) (lf 98966985670686))) (node (node (node (lf 4630814725) (lf 109955995140131) (lf 4630814725) (lf 4630814725)) (node (lf 8781505959783715651750) (lf 1080962874132398132) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14765670554) (lf 96768029556772) (lf 14765670554) (lf 14765670554)) (lf 1153060609204256988)) (node (node (lf 25840603750407) (lf 963862685005709342) (lf 25840603750407) (lf 25840603750407)) (node (lf 35737953542185) (lf 1117024663211212884) (lf 35737953542185) (lf 35737953542185)) (node (lf 1892455) (lf 1153051258119880742) (lf 1892455) (lf 1892455)) (lf 3522847)) (node (node (lf 156136825651212) (lf 6641602578033813061672) (lf 156136825651212) (lf 156136825651212)) (node (lf 14295834821) (lf 140750642700356) (lf 14295834821) (lf 14295834821)) (node (lf 15906726061) (lf 1153051260267364422) (lf 15906726061) (lf 15906726061)) (lf 3539291)) (node (node (lf 57727112241161) (lf 963864884700430380) (lf 57727112241161) (lf 57727112241161)) (node (lf 15973531790) (lf 1153051256106614792) (lf 15973531790) (lf 15973531790)) (lf 13724936101522781667380) (lf 16643547166))) (node (node (node (lf 1543626759) (lf 138546787123235) (lf 1543626759) (lf 1543626759)) (node (lf 12282405043) (lf 954863183003811894) (lf 12282405043) (lf 12282405043)) (node (lf 12986944728738600517712) (lf 1098968476816965668) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141304224751857)) (node (node (lf 1450125) (lf 900815587817930782) (lf 1450125) (lf 1450125)) (node (lf 1466539) (lf 96767426232328) (lf 1466539) (lf 1466539)) (node (lf 16040911015) (lf 108863462965318) (lf 16040911015) (lf 16040911015)) (lf 3359023)) (node (node (lf 1351717) (lf 1080956277062369320) (lf 1351717) (lf 1351717)) (node (lf 15503794375) (lf 792714907404632072) (lf 15503794375) (lf 15503794375)) (lf 16175194347) (lf 3244397)) (node (node (lf 8560081976655523119240) (lf 819750796135940142) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 48933972369429) (lf 7231862345302922264590) (lf 48933972369429) (lf 48933972369429)) (lf 139104664330421) (lf 1135014319756378152))) (node (node (node (lf 1122313) (lf 1135017070347386952) (lf 1122313) (lf 1122313)) (node (lf 93089501971846011145191444) (lf 116554675683392) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1990885) (lf 1107975676206120996) (lf 1990885) (lf 1990885)) (lf 3547567)) (node (node (lf 12147925139) (lf 954863182198259742) (lf 12147925139) (lf 12147925139)) (node (lf 16980091061) (lf 140747891458070) (lf 16980091061) (lf 16980091061)) (node (lf 132506789388457) (lf 140753864360052) (lf 132506789388457) (lf 132506789388457)) (lf 3408193)) (node (node (lf 125906229502117) (lf 6715398563727063498796) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259986953) (lf 9002758780282980319240) (lf 57729259986953) (lf 57729259986953)) (lf 62129856946257) (lf 3219847)) (node (node (lf 24741897609229) (lf 1117009267498057774) (lf 24741897609229) (lf 24741897609229)) (node (lf 1098995421161226388) (lf 747678905762365460) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16712130775) (lf 900815593925050414)))) (node (node (node (node (lf 1335443) (lf 1135014320561684532) (lf 1335443) (lf 1335443)) (node (lf 34637770711055) (lf 136351521964084) (lf 34637770711055) (lf 34637770711055)) (node (lf 53332287332425) (lf 1153029266813255702) (lf 53332287332425) (lf 53332287332425)) (lf 140754200461544)) (node (node (lf 3020005387) (lf 16643784739) (lf 3020005387) (lf 3020005387)) (node (lf 93696104730989123407855638) (lf 9298122893429356281928) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6778560549) (lf 1044926379994841126) (lf 6778560549) (lf 6778560549)) (lf 3326231)) (node (node (lf 14429642887) (lf 136353669611550) (lf 14429642887) (lf 14429642887)) (node (lf 614467) (lf 127555161251944) (lf 614467) (lf 614467)) (node (lf 1941613) (lf 1044942872669454404) (lf 1941613) (lf 1941613)) (lf 3293521)) (node (node (lf 100617059360903) (lf 963864884029161516) (lf 100617059360903) (lf 100617059360903)) (node (lf 127556839309448) (lf 891787498379329544) (lf 127556839309448) (lf 127556839309448)) (lf 111830139851395719213236274) (lf 109955995164702))) (node (node (node (lf 10000375941) (lf 116559171977280) (lf 10000375941) (lf 10000375941)) (node (lf 11879702701) (lf 9298239976024551850036) (lf 11879702701) (lf 11879702701)) (node (lf 794717) (lf 96768029818916) (lf 794717) (lf 794717)) (lf 1139544861982818492)) (node (node (lf 1171595) (lf 810742494416699422) (lf 1171595) (lf 1171595)) (node (lf 516147) (lf 136353803927638) (lf 516147) (lf 516147)) (node (lf 7047274535) (lf 11811815480) (lf 7047274535) (lf 7047274535)) (lf 3309861)) (node (node (lf 1288081174635470870) (lf 9297942731852075089960) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 117111478853765) (lf 17181139024) (lf 117111478853765) (lf 117111478853765)) (node (lf 16980517101) (lf 17180590160) (lf 16980517101) (lf 16980517101)) (lf 3490145)) (node (node (lf 57728185999369) (lf 1080958476085887020) (lf 57728185999369) (lf 57728185999369)) (node (lf 1513271053890756680) (lf 792723703766220812) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 136905641320661) (lf 774711505823563816))) (node (node (node (lf 4764917767) (lf 954873077803057187) (lf 4764917767) (lf 4764917767)) (node (lf 16308953267) (lf 1080963973644025910) (lf 16308953267) (lf 16308953267)) (node (lf 1585320401457315920) (lf 882795692287361060) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3195139)) (node (node (lf 1543675923) (lf 1080959575597105182) (lf 1543675923) (lf 1543675923)) (node (lf 1548349) (lf 140747891343368) (lf 1548349) (lf 1548349)) (node (lf 1908841) (lf 11811881040) (lf 1908841) (lf 1908841)) (lf 3424565)) (node (node (lf 55528894341157) (lf 8855337967672552390696) (lf 55528894341157) (lf 55528894341157)) (node (lf 14430036103) (lf 738665109437841416) (lf 14430036103) (lf 14430036103)) (lf 132507192058031) (lf 3482023)) (node (node (lf 1400875) (lf 963865983540789294) (lf 1400875) (lf 1400875)) (node (lf 64327135043605) (lf 8560027918612425900046) (lf 64327135043605) (lf 64327135043605)) (lf 9298276040563618382004) (lf 94562295316515))) (node (node (node (lf 9740205152082650513412) (lf 116554675683395) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1098981675319574676) (lf 117654187327552) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1990887) (lf 140748494929956) (lf 1990887) (lf 1990887)) (lf 3227913)) (node (node (lf 14295408773) (lf 109955995140126) (lf 14295408773) (lf 14295408773)) (node (lf 4362592303) (lf 90170356006948) (lf 4362592303) (lf 4362592303)) (node (lf 136905372803273) (lf 140750642249784) (lf 136905372803273) (lf 136905372803273)) (lf 3522881)) (node (node (lf 8412526037914533249156) (lf 7895990184446622285868) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57730333745221) (lf 96766150705160) (lf 57730333745221) (lf 57730333745221)) (lf 1657386792527921232) (lf 3441021)) (node (node (lf 11068532865973856059428) (lf 1117010367009701934) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 48934106488855) (lf 6125057705276382412822) (lf 48934106488855) (lf 48934106488855)) (lf 136905775308983) (lf 1135002771930857507))))))
set_option maxRecDepth 524288 in
private def p23915 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39461c68506905f162463c434d8c160a8c603433198de0d341988c2b189e014c63684cf064a020433e86830eee1ce438286c7105e39441488293180e31dc2068e569ca305240ca8ce1898e390c63b482f9ca231b402980810cfa1ddc38286830e721b1c3748e53180e20bc1498c77081a397a417c0530292065441782b914a6131c131838d18ee338462f4e5380a6020433e87770e0a1a0c39c867b0eea1a6437486850de61cbc1488e529ca331b402980810cfa1ddc38286830e721b1c3748149099e0a1c72d81950572301c23684c704c631dc72c8e5d19c23942731c40d180d39860a481950986190463943318662313a723c6a30d5d0cc61988e469cbf133c19283610c160e342d08c5f1caa31d2198c4cf1cb6301c1988c5f071a3972198c02b0662020c6f2cde50e093976192812106c1396e1438051010219f434286830cf61ddc37987390eea1c1439786e90d32394e15c82631ca5396626783250bfe395e307836118ea0e3462f8e55805638c2729c05118da01dc7298c5f06630c6c1984e53820e133c192838d06c20fec0968421022e011c1ea80dd0209338601583331c620f5463a84a319c118ce31985da9ca30e3462f434d869a31ba727c4d10392163c2844e4d829213240ca44c5898a3782723c4d102a2391a6f4c149052237a40404e4b863a0524264819506a20a1c1fd860a9c93319c6fbcc6d00aa31dc6fb8e44869b319c1a68c2b00aa020434286f30e2e37ca1a6cc6700aa31b404086850de61c5c7228c7709a205441a68c070546391e71781a69c8b0c7426283fd06a1390e3088c78869b0c741ff834c9c8308c46d24e3f808e04b271ec263057138ee0df8c4e9c730e2c6364e378cf601fa198c02b066138d624784e69c67009c0928bf29c630c6c24d83d9066538be0e48c3c9c5b1a1437987171be138ae3208c789c530c741a64ddb864a0e3c6ed4e27878e104a257c5a1095e122a712c12b17e5388e1ed83329aab0c8c6aa4e2180a2045c002807e9c2f0a6c70b4e1f805200945e04e1d8ea201fc70dc7390d050ab626c806906c10aae15582d1055900ce0a380329c2f052470b4e198eda1a4270bc4bf00ba0652362c14901be0a440ca81170d8a0a163ac869a85030a1416582809c2b0d542074d8180ea3602709c5610c8d36261868d889c23383c51082f1130d383e17382e105c62642706c30b0c95382e2fc8da69c13053c02081788bcb0c042278dc28bbf179423b85de9c0f1e0436ac75f0da938163068c789c0707841144181896606021f4c3e9086d339618482a499c712ac6b84ce18b4217822bacce319ca15d46704dd5858e37543bc4e0182a237fe26d81a88de30b1c38086f08dc71dcc3714dfd8792169a3b1c7770ec537ee0a981eb004137e66f88df79bba02026f0c0551bc137d614981949be713246f8c31d069d37be18e806106a137b635e87658eb21d926f5c15109ae122a6f4c1951bcf354c33d4de58eee19f26f1cd530e951c7e39c871e9bc30c741a78ddf80fa377638787750cf51c8e3b987229bb700f41a34dd98916169421b4dd7899614226eac7870dd5374e0a38d7902cd1dee17f83108ce31dec338873d08b5374618d833086970c741a54dcf8eea1c3a6e6c4330751058e0a381628c5318843144dcb8c420bb43144dc98636124c1bd83308b47168c21b403384de125401981649b8f124c1bf84e68d871b0c3ba86e49b8b175c31d4dc39b72116a6e0c447066e0ea26dfc6090c95365e17f8d969b7b174c2e1848a9b7711746dcc3151b6f1cfc3a086fc9b6b116c1ee81349b67112c31e4db18ace36be32682d30a39198631d863d0b4212a4245465f801e198432f4dad8bde192a6d5c30d0c9d36a624a81629b4f0c2c32443e787ce0fac21b4da582a213440e481a49b4717b423284e69b43111c1d64d9f8ba2186a6cec257054d365e17383148e5b1aec37346678cce1cb42104009801200046cb82b89b370c8c0a78049004136661e384369b2f03d434a86e68ecf111c21b46958eee1a52335c66b0ecd1b0639c870a8d771ddc35d466f8cde1b0204dc131013536563ac872c9af709cc51746ad9af61ab26c9c445087e270a6c6cd8d0d5919e635686790e7611726c8c4db034d363e0a881a89b1b1e1c39d40ff81f203fc0104d8b888e0fca6becd7d08b936262b8864c9b0f054426e81a88d2f1d6434b47578eda1d5a6c2c5a10bb5360e3bb87049b0313740d347258f0e1c926bfc6a30e791b4e3be86d29afb353c39e4d7b8f0e1de26bcc70b0e721afa6bbc505073d35d62108d738e0a1ddc3954d718a321532288c1e9046d143e28784750a2135be18b87829adb027428f8d688ebb040c1a183f88ce719cc3ae4d5d85de35726b5c15302aa0b726b4c1e90429359e17c854b0c7d355e3108d569acb1bdc351c77d0d451b366ac83108cbb197436681e69ac705a417a820e8eb70c9c21b457f8eb615fa6b0c0e90b520fd26afc5270401357622285270c59356e22281349ab3353c37b4d57888a18aa6aac4af068d354e3ba86c28dff0c4433bc6770dfd1d1632e874508e51b6e3af86da8daf1e1c36b4d51878e0fd23adc75b1a9f1df43bd4d4d86020c540a086b58dea1aa63c386ac8ceb1d0435a431985ea084218bc6750d510aee18c82bb062d352e21f82e5026911862278301027d117e230842708bd) (q (ReplayFast.packedGroup 6 0x12640278bdb045e06a4143832500621ba463b84bb09be0d841cf8c4f00120f9e1f384c78ea21ce4341800087cf00c457f84e71c6a12446388c7507461baa004caff07aa002413983e718e912661f68b61098e00c43748c7709761c3c1f6807309ba30f434286f30ea61dc427384650932319e0a8823103520a1c2f54499806231dc25d875309ce11943b884988dd7168c21b80e507a512660a885eb1b561262374c0310e1e0fb426e8b61189e30f46708d7b045e31cc5ed84b9009e177426343ed98da2d846278031180e01443068c7707da30ac25f8de88c1b100437543ed96c20fb400045dd8d061ce437486850de61d4c01884e71c6a12342488c7118ea168463c860d0c62182c63785dc87db1a1437987530062137c3878075064a13741b0839f02a204b45e084b91c5631ca1f4c3ed07d12f0601884e71c6a12342488c7118ea16841f784af0a6638142ed470f96c2319c02a870f180e2f04263470f98ce31b41ff870e8dd70a54375870589761c12199c31b066506560a481949bbf052425f8e2e8e1f00c425e831d16c201541a8870f0eea19ec0004da385ee0b726bdc23119c301c40a882a31bfd31be1438e3c97831a143798717006212f46f847058ea61dc46d146eb8de61a1434f8e208bdb009c03f44c79c6601fa1fcc3ff06a10d1e2b88daa80cb0c94039840d06c100c66378ce1099e0c940328363189e377c615834700d20d841fd8df918da1bac24684a50946317c63a831b07b230f41fc8c770b3a00c426385ed0ed61ddc3828334806300c406a8bc08dd7338463784cf00ca0d8c1a38c79187a07442c7850a8d8b111c1fa43f98dd61b14637834707f212946bd43f999c231bc267806506c60fe41a346c599c231bc267806506c60d1c25183f987f214321a3cddf1856313c670832500ca0d8c6378b6100a606cc6fa801100e6301c1488e4118ee131c6368401070238943628c5f18ea2fcc25283ef068d39066378e431c8137d65b08ddf1856313c6378ce1099e0c94032836315fe0d841fd8df91bea31d47128c77081a1024636838118be12940968047068e0fb421b4df598de37d4720cddf16c231bc670806518da0e0462f8e671c820d3a712c1b300a6131c7124e419cb2074a6efcce118de01d46ef8e411879377e1dc8c6f19c201d46ef4d7b825635ea670cc6700ca31b41ba8e508dd7390c637468d8eea1a32040c7870dd60b1a032cc6f0102019403a8c2b00d22d840398c07009a313c7298ce10d35394e6158c4f0366301c1488c3d0d36131c2618c7718e6161c1a78c5f005601fc34187390d8e398463c434f899e0d3a34dc1b31bd101960328080869b0bd4141406598ce0d340338c2b0992313c0328c0705220c74026869a9c3f1a1437987171c510d365b08c67009a387c0388c2b024a313c0d98bf3004e0d3270fcc67180e2d840268c6d07fe30f4714870f0eea19ec03d80d71c3d35ee6368c5f17e60f6c6278c7505020fdc6bd4d8182a23602712c0830b3a17b438586c88eb317fc15543f983a230f21fbc3f708620fe234dcc6d07fe0d4438a87590d36045c06f8e2481030204728ce4b16c1393e19183469c97036461e4e49806a0f6c06f8333022e1c0c34cc7750d3111a623484631c5f0a440ca40838292020a6fcc2930522398c63b472b8e0a0f6c3bb872b084914a628985289bef037c08b4ddf905e30f26d2c3cb086d20be1178da48d2312041f5c48300410d3e2528e50869b377c6f94331898237c2040cc6f06620d340408c6d189e06cc61584d11cd20d3c633434d8102396c727808188d2118c3488c7701020fac638834d1bee319c41784d1091a38bc285838d18f2317c309849b18e937de6fb86919c860d32319c5ef09150fae1a684971ca50d36234846307d631dc1a680819856014c04086830e721b1c3194499850e06a21f5c46307d631b4234834d1856014c040867d0d061ddc39c87050d8e06541438e5f189e10346f48c06869b0fac267834d091a30f40e4858b0a110fae633805508c637e21a6c48d08d2118c6388497093231d462f834d1cce0fac63b869100a638bc615469181021a0c39c86c71c5e30ac319c1950526313a1f5c4cf06460e341b085071cce2bfc2068409180e01441f58c2b1bd2313a1f5c5a1064605440e484af0aae10dc2ca83eb0c650d36633834d099a39221a6c05518e2125c63a8c6d00021a1437987171c8a31dc2d0846708c61a1434186f30e721c5c36383511c960fec1ff834d18550cc66378691066139761c6850a8e171bcc3b841a782a2069a348c6911cb519ae335870a8d231a4472e8c6d1cd3133c0a881ab034a30f41178bdb009e39ac62f838d094a39a2735c02b00f619f43bb87051c62394a734c4cf1cb2142a732c51d0915397634884cf035631b47338c5f0056393c61580531cba14242518e6518e9393e3488c6d099e393a733c4cf071a12942864e4f82a206ac0d28c3d045e2f6c0278e4f094a128c62f8c75005639967188de500f5393e7278c789cbb396461e4e5b985606cc627434f80aa0c740d581b3185630f40a8834e8d231a446274e598b1e31e272bc005022d1a466338055063a06ac0d98c2b187a0544268834f834a3904117821b18e62f6c260834f0e1e1c4c3ba876d0cf61a4405d800300f5394e63a8df58c2631e2041c4c71be9000604080010105) (ReplayFast.packedGroup 6 0x65412882e9043a087c100c0810da20802604c4b31811146e70d807884f30114258827902fd07ce28d81f298170094027807c9813012472743ef808e0fba602c2711809301e25186130a0d301624e81649807127c6e84bff804a37825f9c10104fd2fc6267850a97db095c154472d8e5a0ae2263c4c70cf52f862618053044201f46f3819297bf07d405144dd89ba06925eec025009e0cc46ee807a97b7196c5ecc68701452f5e02e829103292f5617a8d6897a302bc1d54bcf8236039a337c4a702f909be01b849f179e09bc386866f02c92f3e1ed8332979b0ffc1b68350978312cc0bf4bbd85a608525b0c4b302f9199e1f683ff0cce1c520bcc03b02f12bfe25f81b703252ba626e80c503492a4e2a18592846708cc26b8d8e8ebb08cc3ae411381be044a1f6c05f07d916f62de848a92c3116c367873c90cb15e4622482f84ae09ea3bac4db03491dc612f8dfc8edb07c424547618ebe0ee23a4c61118951cae26584a10b021422363c5871bad1a0e72283fd0d051a7e3518d4a8d071c546ca842289d71bbc35044e98e561b1a02dc08f00b5131e6e7872088c735cc196445581f6039a229cc3f0802312208ac1150175016e069805a851f1db461b41159c32198a02dc05b0252002408a828f17ae2f3c5ee84eb17b20ffc0958bcd07b62a4c156c44707510a3e274828f0769071e0e380670ebd0a3e004805b022a04a403482ad0e8204ac155845300ae11546308c7b18fa30b41478c5088ab015c22a8c81185e0a6c231445588aa31345f88c59184e0c6c249829b098d115622a8c2917da30cc18d8493052a131e2008e4888ab0a440da808d1291114e6048c03180a302c5ff849300b2131a147c493098d04563a480690e7e1dd4630837b18f5016e094805b177a1dc40048bdd022a13a45ef4115979e2ba42758bd9063a017c1ff84bd10ca0d443888715050a3654211845308aa04ac5e68bd501be00b46fb81150cbe0a3c210809902820f5c35b842e89d72f3c03482ad0e822f845e8829b08020aac526405b80b613a63be83b488c7100452643f989d6118c274405b825620bc3b88129076e258402d83f900ce135c04680d9034e0a1c6008c3f07fe38a438a82851bee2fba1fcc08d01b21a0c5ff8c2f185a309c3b083f88d07016c39087170d3e300461b86831881258606c8c3a92b712ac1d643ef87de3552417c0690ee60ee23c3ca9d0222294a3bec0690e7d1dc63be8069010e00f43b884a51c9e111c1db84cb0a1616041d6477d8ee21cfc1da477181b21dc40044777894216042854775870a0de463144e5892613923b9c4d506c11dc661f838518811db66208761836a30923afc2310ebb135c0d247498e9231a41b28c608e930de41b68c5c8e8f1a5c007474189ba0d8239fc4cf06c11ce621f8db48dd71d6c37544c7897e131a39bc2f11abd1cd61498e2488d3017423444af864612ba399c1471b511cc6223875c8c5f18843174167828e059a0b0c14702c105960a38164865b0c6c196432f86360cba19ac31b06690d4618e8350832705240c947018c423572315c6210c550d4e18e83528c5b188431646c786fe1b1a35bc7010d6d1aae38086aa8ddb1d0437646f38e821cfa336c6f30cd91a2e379868a8d0b1bcc34246698e7219a234ec7390d391b2e3af86ca8dbf1dcc36f46cf8efa1b3a332c77d0cc91bbe3c386ee8dc31e1c37041e78eda079a38ec76d0e391a263bb868887431dd41d0465b8eea196a2cfc7610b3d11ce3a484728e331d1c239442f8e6e10ba377c731085d1bb639a842e8d9f1ccc21743a18e320e82163c6ef058d199637682c683cf1b3c0f3400f8cca003a331c663001d196e32d800e8cd319a4007466d8cda003a198c05b06611d4e0308e4c855b0c941564181829e0602390c0611be500ce0dd803281cf04bc07341f382a607ca0d2c1510349068e0a881a282ff053c0bf417b829e05ea0bec14f02f906860a881a086c30c941b043d3864e0f4a0bcc14f02f11c3e1798d56806301c4018406589b20192385c06d105d1c161858dbe8dd301d46c346c98896359a10cc2d705a60a9a004ce4b0011084e10982cd043106a61bf81a88d8f00d40d4469f8de61b22341c1b51bbd183628c848a8bbb1c2c34f44c7836a020c6f184e6806305441518d90801300c45b08e3b16c200c471c800887cf1df439041a98636124c711400980120fec61e8b6100621c3c1f3804d00a601440278c2b180e2f6c0a884dd081a08bc63b81a9050e1c14379868500010f9e2ee8125189e1c3c0188c6d00122d8426f8c070c1a31dc1f3835b00ea30ac0ec8df912c217fc4a443e7801200c46368c4f0e1e2d84603860d18ee1a0c26c85dd064a30f426383e7097212fc6398c2b046218240d443e780620f9c5e08c5e898f131c5b04683989e00c426f8151185607646fc87d30bfe1f122eecc4f0e1e2d84018800907f630f45f985ed0d0a1a0c37987390ea61dc4363812d081a01cc63b84bb01061c142738c2b050e11940a884dd0352319c6d544999aca0c3a1fcc3ff12b50fb618e83f880130fb4092800887cf00ac70e8dc680132d840048c2b00a600c425f870f189e2fcc2f686830e721b1c0418c7709b21772004c70f07da01cc1928b610062137c57f84dd06c20e7c3748c77097600245f983e907cd00261f6870f09ba01cc0a88c3d16c2))) (q (ReplayFast.packedGroup 6 0x19ec6a98e17164e08be3208b2a841b35f4316401b8106006c106421f959e2b5a106cacf0356087c106803315ae390458381b316290836020820c843f2b3c56b8e3b15f5068e5838afb035e2b5a00dc08315aa006c0d18acf15a5068e0d5821f15b201046e6401b835608bc1dc84d10ebe08c400d80710e56068a56cc049043d2b560418acf15aa2b6456e8b0095b32b645738ada95ab2b3c0d5821f15aa06ac008875f15e92b565778adb15aa06d456c4ad395f22b4c56a81ad15b12bd611783b895df2bbc57a4af995fa06e40d98af895fb2c2c0d78afc96032cb40de8afc95bb06fc56e4af5965a06dc5854aef837e06cc5874ae7837606fc5694add95b606e4580420d895a08340be4acf81b2034c04280328ec3031c06780328d37162c2508bf0843f081c6c84083967a38dc57380d31c6e2b9c59c804306462bd4577869b16062b3c56e8029009e2c84599876116822c445978e2b00fa2f8433e867b043e2d3435d8d531692161c6028083069e2d3c3078b50968304bc098815100ea008259cc433074d1d860d58af50d362c0c0d78b21162201d43b0469b825e10cc0988e450d362cce1da8af59c6e2b9c0658b208d3701cc0348add009a38dc573869b1c9a0814590469b95ea2ccc7248b1116722d2425f869b165d2ce60e68b20966738ac599806916720db45a04b339c6e2b9c020814f025e04c46cd8021064a2ccc1b28b389c933924720c06d1c813936020843316c20e9a725c1bf000139260988433025e39166cd83a6845f08bc036875f1bd538ae7158adc9c8706bc03e4e4180ea0ed271bc433013a0eb2715c3871681388e1b1807a9bd713741d94dc7888a0bcc31644dd80ea1372619c6d50df51d2e04287478186036a399c74701e91cae28c82d505b212843958deb0be60aa2348c4a10a1518362fb840e8acb0c941d944b78ca218ea1f6c565046d048e06280da80c3019409640358762036a019ce2b15c6048c58f8b1d162a00d456b8025037e0e2c000867d1c36360c35d875100660c8c1928b17163212f46e3403380662c5c2498e310e66371c1f68b25160e12dc25c8b27095216840a8860d164500ce09781311b3600cc57d8021092a054427384bf160d00d60918b1f163a2c545718691006a053c0a88afb160e07540178495037612fc3e484e70e9a1d2c6c180611ba22c641c78b16806b048c58f8b1d162a1a44619812f026200841918325162e2c64249812b02522bc457983ff006930ce01e803b00722c5c57d8af1037609ba348c38516350fce1a183f287db12ec27340338092011c57d803315e1048e0978433026230cc091802106460ea2091cb1d15c6053c57d802f02a230cc3488e2b024606ac1f683631b9a388c1c98b1915ae01540308e3687db0544583814f15f60b3c16d820f090e128416a843305b239042a685071b9a393c2e48b250c76184458a82a704fa2c9c13882931001048e61986911c5612847218ad702462c641c8850b0b020d4606683b88247048c1b68b1a8247390c56b814f15f605445838123035a2c52091c4330f920e4c1d4406182a22c1c03084c9029e2bec0978d531b9e0fb41a88af307f6048c1438b15035a1d4a721cae3029e2bec0178151160e30cc3488e2b035e014c721836300fa19ec6e68dcf071a1c8458c4691825e04c43484c339b9a38ac024803d15f62b5c71d803d15ae008c58e833b1c8a134426784cd160e2c6459383fd1865391601e8ad700922bec58e802316360e1c000867d0d762cac2c48c07164a301458a4e438942142c720c589165538f61c38b1a9c7706e458a4e3987022c7271acdd31ba138ce1b180008a37146c35f4e2f889e37e2715c4330759389618083129c470e3c1c681d69b8b112417b8dc49c4304040964e1d8a5e14ec2454e05887a31da37cc2fd053a0c4c37186f89bff0cdc1d345d58a7214b424545c58b8a175424545e188fe11d42f04df9828237de6c6845a9ad3030c1af83b6833302341258d6881830b341648199018137d62fb85010c3937ce0cc81d2833b06740e94df18bee192a6f4c11b0825379e32a85f71c2537962fb83469bc7158c6ee4da38c12368a2efc5df19ed377e0cb8219046d3776186864c9b7f1b5c11144db89b6068a6dac3cf01cd36a61af83b48eff01b40d043e587ca1dfa6d1c12105513646256817c98cf03a4633420183c20802368c0810da207fa0bdc4ad02f5361e0c282229af719542b18e0a9aeb159406283b89ad314040ee43e58e460f926b3c0bf0135357e0cf8ce49abb19a438c4d578c06181c298c53d0a62122a6aac2ed0b6218aa63ec16904b209ea055c0ab18f908e60f4823f018a15c4186823899030adc1884c7d814a008263cc4ab1c9d31de1888c759ab218b21fac10107e931ce37186b098e3068c374856d076d31be26b81a2846b0f2c07340c1818208d2636c2f3088a147c3164c69878e1042633c5a904fd115e3c186f308ad318e2a180af0429318670381fe98bf0b5c1084c5984a20202627c4d1034530f60cb82349867014c1ba84c900fe37741a8403587b600d46ba83329857129c614c03b02f91df61c8877c95ff129472e472d980a09c439645ed8bc2176c12b8da283e707cc16e423380da08ca0d4c0270bda37940d4475d80da1d72399c4bf1b8d087e24a8029097e013c33e867b0d76354c399816515fe) (q (ReplayFast.packedGroup 6 0x79e0f386629daf36ac32c8ddc847715c411d4ed588a22bba769c25705492b8e179844515c53b463c2862e9d9f16141db4ecd899a193a765c1071d813b261aa83b49d8f0d541d94ec584f6083e16b820e9d870f4c21b4acf8bea2b3c3264ec181d204b275fcca716f206e461a4ebd84ae3aee2fc82a69d73019c0d344e786c6139a75bc3dd0c553ad61ec8cfe9cc715847314eb3861618247534eb186163a0a0d0c4db0dd2068403884149d5f111c6a84ead8dee365a070c25901c209ea73fce7f14c53aae173862a9d5318243274ea78ac2193a752c6f505753a8e21381349d4335943bd4e3b8ba238ea74fcb0705013a762e881010501157617a855d04f53a6e03b812c9d331944706c5f91c193a5e2e586c89d2b173c0b882809d27150c109451d86ae0e5a0f8c1f10a393a462b3851c9d1f0d541cb4e8d9b2210b40a04e8b88a23532744c16f05013a1e2eb8b208aa307942a882289d0b399c1d54e838ac21932740c53f1b6539fe4b78185140d0d6e08f835b082939f608382a49cf710c41d74e7982aa368a73bc1ed05b939d617a81770b9e09f26c8c6a90dae36440404e7385ce3912738c5271cdf07840ff4e6d9c92356a735c12b050139a60bb85cf0501398e32a8e0a9cc304442288e5f861e397635a813e95e72d845794e5b860e050272cc5a901d2394622282f31ca204d272ac17501fa0a02729ccaf18420a446834be597ca1dfc6444c718efe31c2728cd6f0e1d1a9e36a86a69c9b25b415a8a60834b01c40d24dbf9b7e1bd2725c5db04fd39266b283149c8b1ad418a4e41866e0eaa71ec4f50b2538ee1408b0707ed38e60498e37820e04b2718c2ff06022372716c30b0c9d38ae27c85cf0c35385e282861a9c0b381416b8b009c0b2d3c10a4e0184ae2c0225ac549096937fe0c282b519111db616b82cd05b61db26f4c2d7059a09f26f0c171012607726e8c25b0b4d011613e827f008a05f26e5c62d1b932d243c24dab8bee36aa6d1c259004136662e786169b23088c14b813a9afb1de4354814097ff181c5ff45a589b2182a204c43709b21694204860a8edb35ac3b682dc9aaf0c0417e88fa8cdf01043374c6785fe319a6aac06d034d33966b282ba98f315841858d570c9d319e17e89d688ef11dc23a860a98c715741414c5f86b20e5a61ec2dd1ad607b42454c2b80ce0682603c4410a4e18b2601c56f09152ffe301848a97e3111c6ff4be187920fc25e6c5a916412d862fc834696a30bf43664b4f813a2b925a6c45102812d2633b8314968307b428e4b1d8a062c7259ec1111673114409f4b3381d20fda597c337165b04041fb4b2782e207722acc5f30ab12c96583817d00760e7a591c54f044912d619c84b496430cdc1fb4b1f888a18b22aec2d7042d155e2ab855d09152c761238093163705a40ee455f86aa10522acc5590abe122a585c2e71c0913a61bf84e8893f2c2c24f4b198616368a58bc3cf1bd10676043819c95d30924631405f80be2f32311c07515d1167e311859e8cbb052c32e41e78296079a1d0c31f0741066e11e819a95d70bdc5754ae585e62b92060c24101812c562208d5495ff133c57f4b1187023952587c6cd1b952c2e1928b40960f01245b04741839e30aa288c0750e810606024818083370c342b7819b0a212c0e33b8d9696030bcc22286a31a9e04d4633870e95fb065c67245fd8be617f470e4af985c60c3a4adc95b07512bd66f28af38cb23622578c44d087e116a399c095005a1cca577c0b302812bb61848c3c87eb17441fa4aeb8b9618e2573c2f518be09f2572c445026d17d62b685f50c8d2b8e09b86ab0f0a18b256ec5f70c312b6e0368e0095b3011c1f48c7895af152c6d94acf8ace122a33cc67902811d8618685630c9118ce2fa86328e9b0bf40f0830f058e0a24111472b874610da272c77d094a13161378dda893f12941c680751c9e1cfc137c4471b3108be2e0827e84430cdc1cf421f8b9218ea008c011043d018e03187608353127c01b8220832700dc6014163806e127c0b140838a320b3c2198ad50c821982008c01b0106004458c819304de1314591822f03511316041826f00222c640c9801b09823782137c025159e2b8a110cdd11af2058a0d4c4c5164d064e1b88b1a8023004471e8b1c80232c74110806f00ee036c11082d5064a00445a0806f00322c1c02981a9099e020c250801b159e0e9403f8b170cfa19ec6c18d531c62064c5928b230a32160424583590b42301c3254221864a00445a08b0700a6006c041812f026200cc0108acf074a053c58b8afb1c7201fc33e8d8318050046008803300862c5c71c8011006600fc578804115f6010c58b801b162a09bc58e41a981061cac0d483a5044106a658f8b1b0e562b6c56e8ad9008600fc00d8b1715e21394576804f03522c72272c01b01060ec459184b90af2139456b874c95b31cac56e8adb064a2d0400d8ad900fa013c572807c95b32b640414ae580a603245754add8e562b3c0414adb8e56006c0418b1900aa2b3c03e8ad98cfa2b5e6c183a51636372458b4acf80560e9458b472b8e562b3c58c4ad585aa0b6421a85a70c62192a567c033009a006c58f8377097a2ffc25e83771c5a392c5724221963e0e0c58b41938986064c1108aec8e5700cc037807500e6006c5838aed163e2b8c5798b1b004a0e245f08c0b1646) (ReplayFast.packedGroup 6 0xfae223826f075210dc1b0834307960faa256c4ad1851102612c8bce820708842b080bf018615940b786550766133c733850d08f617641fb81030c4508862b083b3019a05bc11085890caa163c2b080c9081122ee17288b386020c52437c06d171d188e07d80208bb70bd461e416f8ac20ee40618d75076605bc63d80d1019203342ed8f691efe076a2edc5610772033406480d101860ecc0b78f831aea31ec329843f0166159432a84090a3e16242a1853b0c463dd443782e50bb60d8470e83cd0c02193c20982fb020e23f4722813a8bb711fc26c85db0c9e0b4416480448c473ddc45d8b6d16f6330c65f838911651026742859282df15841d983570ca60ee405f80c31aea159432a80d10192033471e8f7d0b1214bc20481dd03b63cac0b786e90042122c12b80f702323cda204c561077203441d980c91efa14bc2a180c3006638f406683570aca188c64f839f164a0e8c204864f05a20b24744827c993f095c18582a70c063b4c0928f7a90df21bc20f888698f73e0c3744c5382a2074a617cd2d1a760ddc5d44b8f98e21dd471648fd926a2c2c45dc90911fa22ea025c0fd00952d96164827a96bf363409f4b5b889e37dc09f447788ee36120dec44d08b506d65b281b516be06c40de8b5a836b2d940df81b516b52d7e5af81b7184d2d965b28b8f035a06e45ad4b8f993e06bc5c74b6598a630bc0d98b6498c7318c63d81b1037a2dc263dcb63036e30b2631cc7b176206bc658404385ea010c0238c629f071584759830b06c2181c3274f8182ee128c5734f7f8b1213dc72783aa97070b9409b4b6d9706322464981bf16d92e0e7bf8b83036a2dea7bfc1b70366330a725ce4b150538f629d8e3c9efb164c1d585031ccd3aae12c8eaa9ef7122c2ed814f05013aae07b80e69b4710f475542dd9ad6368c16e4f799ab20aea6e4c2e71b923aaa7bbce2f1bf20c1c18289d29a9b113c6a64f7594f6107c53848fd856a23f27b9c8af056a234a09ec44f02793dc617f8d971dde233a752c30102821aa47524e4b883229ea6fcc44f060237e2258c4b11c95101622684049c8f3c0c7238b3c8b7716fc2dd4f6f815e36827a1cd651ddd36c62248db10c6e18f46de82c90ada193278fc4491e3d3aa62fa8ea90a6636c2754c5bd1d520b243254f31967a28ca704c5270da1356e70483aa858b050c08382c48d4f39c43538d5a963f0bcc3518d4f15ca2c7c04e8f42833f04740cf82aa9ae312846b84aed832e086457641f380e2363a00ec01d04ba07ca5b7cb6f1296250c15889549bb33cc451d475b8eb637627b6c2b715113dae0ac8c369ed305bc04581d29ecf094414fc305053d3d9622483f095fb046457e4f638ba22fca1d7ce37027d05ee0bd8e0903020eba787c2e903ee09c41328f0e9ec31bd47774f5f880204fa7aec9cd0562275a7adc2e70c593d662f883cd081d3d5e26c8dd89eab078417486648c5f0bb43174f538b62344a314cd4f0c5209ae369866504d607fa7a8c65512d93d3e35a8ef69e0b3c146ad4f4d8a02076a7a5c0a9042d1b26364854b0c8218145a08dbc9e930c2c7a085670c9d3bb629a854717fd0b16162824f1dda088a7a3c5f71c4d3d162fc864e9e87147c1094c59860631627a0c48b17fe15b43274f3f8c12389a79ec6a31a9e1452792ca891e4a298279dc25f054d3ce67978a7687a30f442d346f984a21be279bc3d101cd1be615886f89bfb0b646fe4f358a0a0882799c2e506293c666ad870f01d23c62798c2b114c53cbe7818d6f16293cb66b28f0295af0be456b46ff98e61bfa795c14f02a20752756cc731d59087e224821e9e2b0b141278f149e5305ac05882129e4f09741544f25856228e2791c1f901013aa631985c7889615142e386369b670c2c75445bd889636cc31d85330a8a16f2790c44b0a7e0eb278fc5c90c6d3c7613481fc9e3714140ed4f198b52354278bc251148931ce1798c7295fb097457e4f15854e3c4e0c182249e2303ac077866c9e1f1bc43c286288083084402084a702fd08ae2df8dfc844f08ac16082269e1b17fc090875909ba1052785c51f07553c260908e269e0f128c2f14515878e111c6ad8d610e1d079e28a81e69e0b09d43874f0385d6110c07981349e031bdc77b4d6d85e611143518d4f1ad92cf61828b3c9adb2b946b6862c9dff195451c4bf784ea2fda36fc049178109de35286df04ed31ce3518d4f1ab609cc387429f8222114414f8c73027d3bf61738ed19da20c3a5b7cb6f141e0adc5224b6f85660ad450d45bb8b9a122a2dbc09d088a0bcc5b78ae488cb16ec23285b69df70b8c0ff43af888e0eba77cc1b516f13bde17e830e8c17129c2518280890b121423e860a9deb0cdc6c54ef39c0e18a2601c56b180500fe01f8041050112de17b85cb096d3bc61e784369ddf0b8c18a4eed83060a92744c5a30bb512c613d84b104fd0b1e33a82c6808b09f425680449abb03f4744418d831e06346ae4eeb83c207f2774c5f905513b9e27f861e9dcb194c7404ed19ab21c3a5b9c447074d2c6612b8b188b3314042cc41bb8376324a5b7c6ab1da12d6e5b78b5b03762dca771c7211a013b362658ecc9db3159c76c4ee18306137c0ec4edf86aa10426afc11d1abd3b765c38c99035e312a76dc64d0c96159c5ff4ed98ada1712732c2f31ab5198e1e685f10b823742298c5311cc9)))) (q (q (ReplayFast.packedGroup 6 0xcca0d4c5c7144d064e52a8aeb1415062e19584fb094a128425384f9091a183c30884f3053e17e40c5894112d20ad4505418b8bf2184430784f9094e128425284fb065613cc14f818b12920ac467f8d0f18b6149c0d4418b8bf20cac30884cd0c1e13e425384a1094a13ec279829f091a0adc6668cff1a26343c62d831b0b5a14840a381930e06373c3a28231194e062c52683fb12ad08c66aa8d8109b62f9c680823106623442526c1af09922e4c3be8d0092a311042d88dc8853f17e44a88a150bce290415982511a162dd4534844707e20f1c535829f11fd13ce2798de91d3a29a45c8852713360bd4057821692d333fc6878c5b0a4e00dc71a44f3850203a474e84f305fa257e1738e6c928b2dd468544f389e6352c35186f70e7a365c4a2894d12af17e42fb8a4c929b106457849459b1227a2279ca4f152a095c5c88e750a4e26a2195c4fb09e613e44ab832b12be29bc15a85f914a10cae308860f094e13cc25284fb09f225144ab832b1cd6349462e894d12d2106c5c4494d8bfe25345ce83751a3601946c08c1f052232a2195c957094e183c4a282810c2213e425284fb14b20cac532836707020f640958ba516d230c40d685ff1b022dda532c32b12ae2514308860f09f2129c27d84cd189a17fc12b827d14ca34d4650c3651a7d313663f8f97035a3ae4659432b94b20cac4ab860f094e2514140861109f213cc27d8ca119fa2ecc1b58c4d129a341669a80651b02308c1488cb2989b0a1c626872d18fd33f630784a71cd62512650c38107b23e725c4ce9d12cd296625384f309f625144ab8b891d3a259c15a85f914b1255e508895697133a7453c49578c22183c25284f909e6342c4ab8a9716eb3ad46894a118c2212945ba4957894e3a744a2c4f309f6255c50e894517120ad42fc8a1099371a8c7324b89894a13cc27c8957144a25ce3088b7492af184430784f909e6128425284fb0b8e25cc4ab895f14de0adc5b98f53152d255e5c4895698ab33fc1388c64971312942508b7296eb342c5c58cfe92af184430784f309f6171c4b98b7512ae259c2d88c4d129a0ac45c44c4d8bfe31544b44b758c22183c27985c712e62dd453c85b1189a0acc52385ff1502315620d8d46989b342c20f8a8696eb184430784f3094a171c4b98b75056e342c5c5c3791a0d2e26308860f1a252dd65ba8a79056e33fa5bac5b11a4a33f420d82b705662a042ff8a4694cb0b2416580650a220a924b9c4fb094a13cc25384f9151e32845ba8d0515723a7451f89730bf229924b9c973056e2a9c1438c4d17120de45c54c4d98aa0e046c08c4d035e326a682caa7083e2b225bacca10c1e13e427984a509f62a3c553897316ea2ae420d8ac50bfe299417e82b50256182c1728a3f19f73cb41874ca18c22183c27984a1094a13ec5478973094e342c15b8a3f050204ac4b98f95196131767cd8b9c98ab0e041ba8cfb03723172618cc3116d606b45c94c319d7e2e742888367174d2eb60048d0503722eb25c8cf911a912dd609583f696cf30c45b38b91035a2dd2618cc55037206cc6184c5598aa06bc6504f9d82562eea7cdcc65037233fa6e9c0091a42350465b803707b2374c19a4cb7801235041388d06990b343c64281ad196d3e6628885ff1b013e5e6858c7f03722eca7cac0d707553e4e01b8c051af335e419a4f919a860f646934ded9bda11926bfcd7f08b12c3e1708527161d2fce12b8bf298eb0b9c2938c751ddd18de29f86530c6d3aa63288ea89f1f15b41d94e878a8a174c31f43e5962a16c41f24d7585d604d22b5c1011d0d0f461728d7485b709841e841f18ad607c2008c2db0022147c16782148e9b00a400446dd8dba1d32041c47f0105083621e820c9eef0b947bb4f8d894a0e347274f8b99c230bc7c4cb9906f62ec27c3c27d07de09ea7c2c2f10c553e0e17781369eff02bc06d4e3b820238ea6bac2ef1ae92abe5578a9f08322a62557c41d083e2aba7becf7b10ce1064431404b82ea012a7bdc41d083e21ea7bbc499026d102607b84089e6f2df464581b319753cae03983609da72d7c22e4ec393f210645004e8994fa10645424e85925210644904e3d86023bba298c48b03da14c2716c47506c137de17781349b1b0b946dd4b25887e2c92674c2e50d3f0c5434f86f68e6b32fc5bf8c8f19d21cd46734d7585e62692110c3cb04410e0e1c18d1c9a13302410283aa808702c402183aa99c33384691836b1a6533861bb83831a2d32c66608b81037230fa64fcc09075510261e7840898f70bfc7774c53997e2dfc0d98c8e987b128c253827c985312947274c19887a10ec53e4bcf82822e3e35a8eee964b0b946e145659832342414d8c9c8087012402143eb923e1064493425984b2096c76140638ac2018c1dc41d785ca38920b7cce1081d040e0838b5a80c7040c1258062818f053c0a881d880c7040c0b78561018a030c05f85650766075c59280c700c60faa592c5610766075c63d856502023da447e8b8f164a00820ebc3b3088e1594048850306ae164c28f8011086e0f2470e814f02a2075a5c7cc7b0e7e076a141c2d105052c961e5840891fb053c62947878a3e164a311c5610771176620e87868207158408183b8815b02b4010445584ae0c2c152422184b21152081c5610766034406485610206164c0b782210186159405f851f0022) (q (ReplayFast.packedGroup 6 0x1cb20c5c58b19dd059e1b186110006056c0b3838703161844675418b806e393c22384cd0a16000430786110b1634c46a083ad00ca127c0e38e53195e1d3400481b30e59059e01b8e4f088e133428580010c1e18445dd8ba7093e01945bc8b5900ba0a440b3869b0b0e0eb45dc81c709862dac13881ad05721b0c0ca41678c222e1a0adc15b06da0dd45d7415b976603561b88d3e80bf0d9c66a402f805e3284692402f86920db406a400381a6000a002cd1b1a6a0de406a4003806e000c06684cd06c6142c1dc85810755000e01b84cd06c6142c3078e4f088e000c069802f000a1df40958d50805f150c7b740058c22183c69c8037099a142c727832300021d04002802f035a32ac02f8cdc805f09c424e8bc9005e0f5460286bd0eca16e42cd8e9d0f8624dc70e81fb1a6d051e66e8b2b09c9019e0d68c98800b2c142728c6a8007034c1b180371c9e111c266850b00061844677836306da001202fc06704861dd2002c0371c9e111c266850b0c2233ac001c58b075900063088d0b1662051c000800317261394680836d1a0d000e1c38d06800318440008b93000604a460d40038c22051c59880011726139468080371a16183c689839303260c8c26680050a16017c033800280bf199c26484c1194e34440a88eb90ab21dd2002c1cb0007329c2648666800318440ad8c1b00a200045e2802500f61844685815b1836069c68083ff00a2387a000c6111a16056c60d81a71a020ffc028814700be2f9c71487130e2a1c5c70c82850d0a01ec0008003000a06ac05d81170462086c14384db194d017e30881471a0e342c0ad8c1b034e34041ff860f1a2600dc14f819303161ca43978dcf0d0a059c02f8001194e13040d5875d1a210a7e30881471a16056c60d81a71a020ffc02885050462329c3858ccc8463059c38b8685040a316c0e38ccc834f184401b814702b60e3403b8e3f1d36393c59883e883270f541ee8e4f008e2fea0adc1470c22056c680838d00c9056e308819302b6329a0c9c61100620724666415b828e1844263815b0e2e1c820adc0550d16064c5f38ccd034e2f141028c5b039a056a102c0291c85071e1028b06834f00946058095035606bc62d8bdf160d064e0688ccc828f18440a38ccc83170ffc21041478c2233fc685860f1a26062c5c98b110e1a1a140158973028e306c028807a82b7081433741478c2233fc685860f1a26062c5c98b110e1a1a143818dcf005625cc0a385050062329c029807a828f0194680815b0392051a0c5c9730c22183c6858b7519fe344c66681d10936064c1fd877d1a020ffc60d8031194e069c0c58710834f1df477141938842126c231418b9b060cb20b3c4c91bdd056e01881478e42329a01bc03702b6062c252861101aa0de41b68d1a81ab34841b38d30806f056c0a380d503160cac27d84a5094e13e430784cd0c2201943be85ff1d72059c1bc8009006e064c729872d1a81064e0c5815b0c22129427d832b01aa13e403281470efa17fc2668eb91716059e60f8ca902ce0a4467f41679a420ef44a5416599fe34ac6328c1f19520a4413882b882c716e42358bd682b7184467780d9028f129430881471a4a18440a38bb30c2213e40c581471a16035427d84a70c1e00ac1b58c7f1a8e1cb41438d04828f03540c5832b09f6129425084a709f212343078611028e056c0b18bbb16d62e4c01b83d904e237b460241638c22183c24684f9094e129427d832b031603542508147173a056e1ba838118ca34ac67f802904e2059439686b90d7a0a1c6a987650b6a11ac68d80651b0232a45eb8c1e828f051c5db83811a4d051e0a38375070233fc68d8d2b18ca01940148c1f0e5a0a1c1488d811951051e2938b6b17762e741ec8163006e35e206ac18b09f6129425384f9099a18440c980d518ba3e5c1c0836718622dac2ff81ad1d7e2e9c03a81a681ab184430784a1094a056c06a8d250636064c19584fb094e12342668c7f1a8e350c0a381ad006e09c4290852719de32cc0b381c71d721ae435f8d450bfe1b043be83351a6a16ac260874481ab064c0ad832b09f61294253848d0c1e133430882310a4e0a7c6958c6518aa06b466a8ca90e1603540e380311d722fa45e38d29183e17fc02b802f0efa059c68d86b907fe13046e78352853f056c19582310a4e062c25284a7091a183c30883791ba508c60c584fb094a128425384cd0c22349c642836700ce069c69b85ff0ef9064e508818a82b7056c0c9818b0656129425084a70c1e18445e88231136a270c1de841f1a7d08c64e183bd196e3a744c8415b8656064c0c584a50942129c3088231053e056c19981fb06620ef468381b9175e03545e5433381b22eb41de833196e62ad20adc18b094a1234307861102b605641988cd506f233ba198cce719a20cd43358464853f31fc6328379001108c625284a70c1e18441188c65190e0f6463f4231894a129c3078611128a06e411880d919de33dc1ec8cd4846331745dd83d9176506a666483d91975064e30885c6831713e4308818b0326171c5394193831613ec27c86110326171c4b141938c22183c24684f9094e1284252818b09f6064c15b8d0b1a2633fc6878c5b16ea00dc0ac83330e0e1c243ab87650b6611bc2954193891a06a4575823112c60ad42fc81928463342c6898cff18b62dd401b84650cd6) (ReplayFast.packedGroup 6 0x6f43a18677062a0c043d440938006059c21f8093027a0ae4191823110ce3df441d844d037a349439e86a31e06352c19888088463000c0b3843f01260ae41ef8847064e0fa4351873d046206f21f4c3231e06352c40883dd07b6172c69543df88320c9a198c3df0b96351a193c09319de0c9419183e88007000c15c889b064e1064231885c864f000c15c889b087e024c1918327111e062c40f8d8b01d21ef46ba86a10d522cf470688348127000c09e82b9064e194444d885d10ee024c3eb846308320cc4447881f056e0aec37b86a31a9603a477a446380060b9421f85e50f7900de1728036883736dc189440380c63a0a1f4c0d9072d0e6e22584b686f7095c1858ee886d715842ca41c9827a0724435436982d20a021b2c73d1a9e2c521abc2b7057506f609e81bd064a0c8c22d8397011e3df20dec8671efa06f21a9c30b1d790cd6083846086630cc444788ad08320ae444d4331864622b40c5c5d1165905960b28cd8827b0cc419a818b027a0c8c193812b1b150cd61928327082204a409e4331827a0c9419880d919b10cc609e832301b2337c1b28cd283a333841ba838b070234620e3c36706e62e6a0b3c5c9038d04f60b3813c838f0c8c1938f6483173dec449841b110104f61928323027a2e645d08365175104f6192832306620c941918d1d06d634b2002c44f060a3b4a001c323064a000c002818b027a071c1bc8167070a34640e88cce838f059c19283231a2a0dfc69781d119ad062e09e816706460db41b383731a3e0744668416782ce0c941918334800b001409e818b06f60d941be8003064a2e8469981d119b1062e0028003027a0c94696836b06d22ea469d81d119bd00161918d1d064a0c8c68b8003027a0dbc1b883231732348c0e88cd2800704f41b1848108f20c94191818b019a001400183531a3a345c1b781c71a450d4e1b1848108f20c941a9836506f6071c699435386c6120423c83251a5a0da40e38d3a80070c94191813d03160d8c002812902560334240847900060de41bf8367038e34ba001c325064600141b1848108f20d4c68a8c1d06e60ffc68f850d0c26000c1fb84151ef6224a1a9c363090211e4192832306da0e1468c81c79d9e142a0c5c13d064a0c8c0c581c7066b0ccc5ca836d172d0cce1bc8367173d071e5d48325038e0d945d041c786462e620c5c13d064a0c8c0c581c70e7a059c22f833186fa0dc468b41678702059a0c5c2f306461ec442688b303161bda0d3c1a71cc90cb60a5814d0cc90cae2d48e5085730c94193860c853f0c940ca4093864a0c8c2828093073508c61928327089e113430687ac827b072409e41cf812614220e4c323064a07220e6c5611d8d07260478396827b04f40e3c32303171a8c6a78ae51b8e0274785413d90d60c9419386af0e7a062c431894d10ce10441da8107016604f43d041a79ade371a0cac5610765064e04e8ae283170c8c193844707e22dcc1d485a90a3e16da0b3c32506460e1c1ba8d1482cb33b42018c1282c70d8c25084cd0006141a0adc5d717e5051e1788527087a18b2073c96d158e138455040d585e601963668dc680c30d5c1ce405f8252039a01dc3251ead00e626585850a1500de180844f1b75008e37b86fd0d46353c37980178e721c3a001c0010c1e184400181ab002e008c01b81cf039632a465c8cb3186a126c1ec8f92806f184400b81668047184430780010006005c0118d210c22183c0008003002e008c69f836307020d9c01b8065174e074402f40378c22183c0008003002e008c69f8381007200dc0e780608073184430780010006005c0118d3f07022eec0e88cf6806f184430780010006005c0118d3f07b20e040d5803704e200ec5ac81d1182d00de308800316d60744625402383560d8c0b38005039e07440e5877d00ca0fec0118cef06f234ac6328165183e1b94148805d0d32395c396402399520de465940178006184400b802319660724677402380460d8c1b6803900ca00da01cc039039632aa01bc03703962c4c2724037870e2de471f849e804732bc0e48cea802f000c0d58363000200dc3078611002e00e401e81cf1c9e008c65b8d4107aa00ec0948c208047184400b8039000607446778611002e00e400181d106da051a00bc0030c1e1844011801701aa2cfc5a28b05070e073c56f40d58c22183c01180170006035463f81cd19dd0356308860f0046005c00180d5070e00240e68cea81ab1394308860f0046005c0018b6b00c307345c3403b85220ae4372803b1aa611a2011cd471a822d4c1c384e51775005e000861106c601940118291000606ac01b8271093a005c72783d5057200ee37386e50ec6354c0b140239842308c57b838709ca2d6200bc0230e59000e3088003002e011c01e836300c200e601c803b01aa34d201dc375070e34c201ccbb3175e0db45d3402f9d7e06cc0d68b6a802f000c00a8017006e13341b1850b0002183c3088167007200ec002877d0be217fc2ab83b9019e0a041fb802f19d633541b183791a8e2ff463f8d0504e20f7c5064005805e001202fccef00be3372001c6110006056c0b3c167173a2ecc1bc8bae82cf059c1c383811a41059e692837d1a7d056e30884cd0c1e00dc000800302b60d8c2858e4f088e059c5d98d471a6a127c0328cb3184606cc148818b075a33bc0e38c7f0052))) (q (ReplayFast.packedGroup 6 0xed243cc0d10c4508ee0a88153061a08ea43bc30b1ad521ce21e8457162921ae21e86bc8e2305440a7871090cf037c02b865a822b015c04a811490c70e3439f826f181117ce2f9825f055121861e4876690bb084c36f83aa909b0b9421f85e48bff17fc78448478a9e0ee2421c1211e7d20ee27e8de09013092440447b985f21ee2364c6530d9116062c08d708d9b112436641d1861a07420adc2f702b520d62258e86898f0b4c26348318a6e2d02135c2e904d507ee0fd8f0e831b05240c6482b8606364236ec6fd0db91a9e17986a6857f0afc78a45d987f6176200ec12f003916ae2d58ad68a630bac782452b8a5614c212cc2d904b1209e1038d088df30b8437c459b8616166a40fc2f11ce1206e2508f8089b70c2c26d40838912020a40ac26f076a04c4097835f015a00841a18dcc90231afc325480f84be169a10fc651043d106e20d845a90170c2c7068e8312e120260578e928e070b9438147b982a6053c3dc47dd85ca03cc34f42b38566200c15a88008f73152c10b47a98c8a1e5e06883b88a2b1454401478f889a0bcc21e83150d3e37246e1802301d216a420e87cb07ee0cdc3e4478d8b5e16b423946e585e6183615a83128a2b079c1ea8815103620643d485150e761cf435486a30f72203c226878d028a1e5c180814108c2015c08585fc8a2b1ea41ea86e50a2a16a43068da28dcb05440748d4b0d421b9c3cb86a9101e0c0418586e48a2b1ea428a86a10d521e3c3dcc3c70bfe1e5c19a84128a2b1ea41ea82e50a2a18363c68151028a1de435486e70f2e203c180844f0282118402b810b0c191ea621f82e510020bf46e483150d3e16a437b86fd01d21a8c6a786f30a2b14543c7c78f101d1e9620e8af08f1f2bc420e8b21100d079e3ee847b0912178c17281511012079c445881b1e061a8c37b873d129a225c3dc831305621b9c41841e783ce202c3cb821d85ca0c0422781f980460c520f3c01f002a0414797815103f21f2c0f38c7305621abc39e88270dce21e43d28af1083a118471c886083cf3cbc172881103ce38943d241e79e5e188417286f50dee1a8c6a78d4b15ca368c6e380ef01d609b40f341f9856e20440fc8ce51a9507e615b8f2f0c420b940a780ef01d6207c62b826d05761bd437b86a31a9e2b946e381e78d521e3c0a287a50602113c3d481410102017410e809503f2079a40fc2b704ea3de46d1481182a2053c6138bf71945202645288151e5e21f234dc2e505fa3bdc34d8ed08f730c043dc47dd9152206479788868faf053c3dec44505ca0c5434d8dc88f630bfc63a434d82aa053c1a6469b8b521bdc34d828083ef1bd437b80810d4607dc7c147ad85620b9c5a8862a8f53113c72f47a18a3e3d6a3bbce45027d1dd620c8dc28eaf1d5c3ee476d85ca1db231bc44b0c6d1db6227843f06263ddc37a809d0d52050405980da8ecb10f46e443ed861a05440a983ec8527049c148c76505220a4c607429185360a44644476599960a4460a406782a2053c6258067199908361788527077a08323acc1e11ba91d5e418852710551c4e3898b5c8e9b053c6584327890e11ec0a8814f03620c9c5b34733988e32540d78b848e5b18441534721890e11ec0a8814f03620c9c6624717986e1c4e0d98c248e2330dc5bd81af19111c36241847b02a2053c0d88c371912142c0d7808f16f51c2e04688fc8e0f0ac415d470385622c7c78042b385660adc41146e782421d62372c45102a2055459e813f1cfa2002366c5c91aa11b262968dae8c0b13146d343338c0a191a045c08b02d6074a0e8c5630c9d01ae03580730769071e0e88f8b0666071c5ca46c3837e30da360c4a31b091afe302860108d118be135862e8d7b0b9c6e546b98d46353c78c469b81d2326a34cc5051b3d1a2e35484608d071a8c6a78e651ac218aa337c56d0ace11a2148c2950522325a149cc1505263032335c63b0866192c6b5849c8a332c1c25683aa88d7134c31e851908d5199e26587768cc3146426a84688c670b9c459460d8ef21e0c3548317028217f6732873315c9176e08c811d015911662278b5f08b117562b383b88007000c2ed4531800614c22e2c0031cf10b7600182dc8b7b000c75445bb800636c22dcc0030b7516de0018eec8b57000c364459b80063d022c5c0031e91161e00185bc8ab3000c601455780063b62295c0030aad13ce0018ace89b7000c76d44c780061db2262c00317fd127e0018c78893b000c319449b800617f2041c003010503fe00180fe891b000c2ea448b80063872240c0030b8902ae00180aa88f3000c6fd446f800636f2235c0030cc111a6001848a8043000c01044658bee191a231c069071e13141b043e588820f921f4c4a1064d0f7e48b88e71e5e2432198c4d103963ae2193c5890a990c9602a83750d050816029820486473d5437b4035806a164a166c2d7059a09ea14fc049160e2f545e040ad8006029c056428f86022d6a0dec2e1190106ee21e81bc83630a3c0d881ad037506c664481b11985000e14f8002806703440648032839f02cc04e80da83930b9409ec2ff0629000e09e800310e60c9419181ce8007000c0e442b987520eac118c44b0a99073e1cb848108f20c9419181cf072906f61738dc282cf0ac41708f4f167900de21f8036812735fc78140038006059c21f82b9012621ec42182e5089a) (q (ReplayFast.packedGroup 6 0xcca289c321063e113c28989608a2b192c32785610cb1144e15e85e48a1b0c8418f844f12c1142e2ad846489e73b943d9441b86420c7c22d841b0e760af4377441b86420c7c20d82c312c101a60348e2d1bb513ae732844509d5136e766850687e7031c1f98018898b09bc1f680c30065130e17f83010f29064e5f8851f0326370224ec49d0c5912be083855e893f0cdc5f8802f0a8a2f841a6449d8a3e2fc224dc6090829125e047812c891b0c04173862106420c7c2228b49085d122e32083b289130d5469a448786420c7408884070e4e1adc59e446389b2118a241cd0d176a06cc65a4481863e0c84367447b8612377a1f8c4470b920fc45b983c90a660082037c06f0e7d11be51c8ab30b622b2a18cc4f102d20c6440d8ae703da1704010446b8ac209242a0859488d32e1c0d98c98835f11a45c681af18a111a60d681b316c506e661681b91939005600a881087db005440a43e9802a18121a7c0150bb50d3600a8660864f005433742b9802a1afa159c01508d502b600a80ac852700542954271802a1d6a134c0150b7908ee00a85ba846300542dc403b802a00ea108c0150b6d082600a85aa840b00542cd41f7802a162a0f3c0150b0d068e00a855882c700542ab4155802a13ca0a9c01509b5054600a84c4829f005424f4145802a127207fc0150935031e00a80fe8177005424640ab802a122a03ec0150901019e00a80aa80730054257402f802a11ba010c01508d10066010801580ce00bc00c815102aa053c0d8801500720b2405d807d05ee031c153861111521ed418087d6818f053c017801902a206c42438039017601f417b806705ea0fa4063808f16ce005415a882d09fe1d5a063c06700320544017814f036206ac241847b0a16195428640bb80720b3c164806700320544017814f036206ac241847b02a60554388870d1912023c2c2850d197e08dc3088cc1054e02ec1bc836d1976118c65e40bb805e1fdc0c2882480fb00e4164801500320544017814f0362019c0aa82b705661cb440c403980ce005400c8151005e053c0d88155007201f417280bb04f609f407486130d3e228205dc01500320544017814f036206ac241847b0176143404787a90e2102ee0a781530032054401781b100ce00e42c482110b0a15cc00a81450c22184c32b80bb056e1c846648c37198e3224665849702b2130c289859d0f161d143aa8528817700e403386570a2900e6033801500320544017814f036206ac241847b02aa1424285870d0c26023c15b82b504fa068c43b8800802b005400c8151005e053c0d88067035611ec40188530c2602ec047803906a102ee017801902a2053c388873304e21c4a00ac01500320544017814f0362019c0aa827d0c26214a00ac8530592006405d82f710b20bd43f08151005e053c0d8806708f600540aa86110c263a741538281107e208c063874d064e1ccc29383d9109e3cdc27f8e4e818f00640a8829281770b2400c8151005e053c0d88067035611ec0a9815510a6184415382b310461c440478039046e32240c287f480fb006417f830107da1e4a033c02f0032019a017c02f00321c2a017c7c7005e0b943c883010032054418a86f50d521f4c328807d0f9e32643e2846105362cf467c85f70f9901f61858208805f1e443e383010faa1f3c227844505ce372418a878f0d3e16a401187cd01d23abc3e5401f85aa193200cc48708f621e406b802f048a0ae401780d101ae11ec00a83b500320eb42238e4f071a0364063401981a201f406b80d903ce054400f8489029e00646578bcb167e00245f58baf040a014c04a867b0d1a02e439580bb1d9237041e940bb907200dc4344019805e11ec06883b501b2079c24180150032058c72780bb06c22b7c1374163869e0ed205dc02f048a11ec24388790a9a147c03e824101a2079c241801500321fdc3f288391c9e0ee40f082ff05c60c546e2854f0dea1bdc40386d70da60ed41128efb06c207dc568826e80fb034406b80d903ce21e4241847b002a00641b1807d1c9e111c1d683b506c209bc16a8b3f15be192c1c48163169501f6017824501ae21e4243847b1f2a08c41d4402f805e21e43e880d101ae03640f3848308f605440a7823b001230d45b58be31786014c13487d500fa0d8c1c4850b190501f604a80250f1205143e4807d1b8219f433d87cb0d12197c34680a301da1a9c05d4269829e002458287d1003e122422583ad07521f3c1de87c91d9237041e9872a847700bc13487c103ce21e41a6823b0faa365c3e3434d8fa21bdc1a687d515ae09321a6cd4f0d461c0473285310e1e1efc07487c30b520d32134cd8903cf035c0f341f7862a081433f871d07821a7c21f826903ed0d3e1c680c683cf1ee40f3844b0752036443c80d1076a19441a780c68f73079c11dc7b910f208ec12647b9815e1ee20f3c02f10fa08fc12287c70f820bfc0f3851f0faa1f1c440c4450d79079e0578153029e3dbc10b82f503cd21f643e823b818a08ea43ec879049a11ec24388790a9a036406b847b002a0eb41d58659088e393c28280c690f703a434f402f81b200ba3d4c2b7103108260a881551d7500be06881ab10f200bc11d824c805f05440a781b510f206ac01787a910fa35ac104887a90fb05440a78ad2805f053c0a880d9005e329c62d81af172521ee0688f9515fe) (ReplayFast.packedGroup 6 0x44e351811283cf2bbc3114113800e0bcc2228e65026e037c0168bda80f70d0c1d4400d8ca22b5a005c09d0ab5001e00682d5087e0c8418f800b02261eac295844d083a1edc03d86f50dde188400387ba80f7003416a800b02261eac20e879f0f6e14ac3ce82e500f61e6c77b82b10abe1e6203dc00d05aa002c08987ab083a1e7c3db844d0a561e7421f8321063e17e40f386ef0d4201ec1a385570f75044e00681130f6d0c6e0b481988227044c006879d05ca3794261831483cf003418d831d0c421eec3288b3b166e0e3430e4113801a1bdc3db800d0f3a0b543518d4b00160c742fb81130f7601ec32885590f4e191c2fa835501e60f742b3879900fa34e2089c00d0f3a0b543518d4b1a9e002c172870f07ba3cf43d3400b801a1e7417282d5087e002c3d581e70f76044c37b86fd0d46353c3798b830c5a117c04e851f075a10c43db85f71bce38543d983bd0f3d044e00681130f6d0af618586090a29044e006800b0f56079c3dd879d1bca155a005c00d0f3a0b5421f847100160c84236831d089a2bc420d873b0e7a1c943518407080a352c14a81130d3a1dbc2f541e7898a00340f386510f6d079e00687a707c61e6417b82d5057a117c0f3879f077a13ca15ec00d0f3a0f8c3cc82d5087e0c6c190873d0d460f9c6a583e101d216a43db827f05a237c20f3c31d0911003616a843f03ce1434310800d10b60b5421f851303cf0b54227843f06420c7c15e833d0c420bcc21786ed09021aac3c1873d0e1e1ce40f38840867b0af400682d5111a106420f88ab113221d416fc08f06aa3a3c1ce8f5907660b0e2528326857b0b7c31082bd001a131444c42bd85be0af4310800d05aa10fc20e887505861abc3518137062702746e042c385be188400682d5083a21d445582c3089e0c6c09f8b3d020e1004419830b0bf217cc59a833d03ed0b7e00682d5089e10fc190831f085e1bb435b878306260b7c2d4870f069a2cf445588330bf217342df81f6869b0c7c19082d5087e113c376878306260b7c2d4870f085e1adc0068899069a11840838f4711550d36006831f06420b5421f844f0dda1e0c18982df0b521c3c42d431385aa113c21f831f064210bc355800d01d213ac6ba810110390b7e00682df05ca0bcc42d42df87ee0c7c19082d5087e113c3768783001a0b7c28f8dc7066e1b1443a83c7083a226216fc2d5087e113c18f8321085e1aac09b809d1b41079e18f832105aa10fc227842f0cee22ca006c2df098a079c189800d05ca118a189c1e70602118a006c1e705be0034189840d09150c4e16a843f03ce0d34233808f06263b0409a431385aa113c16f81e7069a119c35086a9028202cc764400d83ce118c16f83fb05aa113c21f8321063e121c35086a30d521bbc37b813f0626041c0068540890f0b5421f813501d2079c1a68467011e38dc243446788ce1944438454188c6150406c8b288a830b5443d812c890f079c23182d508c21aa437a88b288cf0b5420f865111110036238800d001611b414a85850bd1118e3288854869b0b5422781e70ca20b5421f85bc83cf0b5421f81e7168e14320f3c2d5089e10fc0f3831f064210bc33b88bb04d221520f3c31d16760b7c16a81e71112107c1aa887083cf0c7459d8df108ca0b2426a81e685bf121c16f82d504d2150216fc2d5089e10fc190831f05be118c1a680e9026a1a8435186ef0dee0b0c18a885488c70b9442a434d85be0b542438895083a21c4227843f06420c7c231809d026e1a84354834c88c70b7c16a8487112a10746e08870869b1bbc161813f020e125a16fc2d5089e10fc190831f0b6a10bc355807b8b920b5421f8651043e3c7c16482df026a03a42d383f6800f17241ea862708e20c6c005800708ce0c74328821f1e3e2cdc59d8ad116aa0b2425585b31b5a1da41a686850c9201ec2318ae08b6b0c6c328821f1e3e2cdc16485a7895605566d68154890f0b5421f850d0b4e16d41ea82d5087e143415e844f08b60b0c39d87250c4e11c4190846d08ce0c7424384050bd61dac3b185b30b7616f66e188548b7717245a145b585aa10fc28682bd089e116c39e86a3026a0f9c39d87250c4e11c4190846d063a169c24384050bd61dac34a87630b6a3c0c4448e99105116d616a843f08e20c6c00680070642119c07a85b507c1169e44a8651168d156e28f8da08a5b12dc57582f70b9610c429c852d0cd6051416885a70c8e156c05d43e385aa3c0c07986a50e460f8a2dcc18b1d3a174425986190c3e0514280855510622c1a2dbc09d0b57147c1d644eb86420c7c27542d591460b5413488a68b3b0b94730459b8616180c327458b830a07022c3c3cd1ba112362aa86c8884f18240e842d591461ebc4258301088a1234228842711221fac2fb8de50ff6365c35e86f70a3e1a8c5c18e65013a161c32782c905a60b5410a458781d215b42b383ad088e21fc78188170cc639a401042d5891a1144448884b084e1fac22283011bca1fec35e851f1b2e1bdc3518b83013a161c16482d305aa191410b826f1d8e209a2c3c5f71be20b2416982d5042e085413783ad104e10c470a448d891a212a2c2c5dd022d109e180842708a231d44488de71139157e2e88b2e8ab31e9c20f879e8567190415945579b2e1e522a0c89508322222295c7ab08321e9a1f1c31b064210ec1f145298ab6))))) (q (q (q (ReplayFast.packedGroup 6 0x8ec12f830105ca3bbc17b830108961bd413882a501660f540b1c3b904b2058c13f423b83d20c0418786f50dee1aa4351823b1e06097c152c301089609a4559827101660ee401782cf10c20c9c2a28341074d09c63548b4d13f629740f085fc805f20d422583b90baa15b41598327005e37f4430401d803a097e06285de803b0074134810706022afc228803b971e04fa00ece990616112c55f801d059600ec15480c901c60eb200ec301003a02cc347403b876a175416782cb0616112c15282a90a22038c244803a820b09b47aa407580ea0b94082423b9e62283a082c0e90602112c08281e9096e040455984431e8604d20f4c2691e490416074830108960c3c37a86f70d521a8c751814101660ee42ea856d026a04cc221809d03d20eb44ad81050c6a0b2416782710c9507a60808a5708362aaa082c0e908960ee41598133013a0eb41d4895b008e0c9c56a88610b4604120a8c1e91471038e299854502a101d6074830108960b9412f82cf086e038c777844b059e10dc165830b0dea1bdc35486a31d46050409f80b3020e17541dc83b50476192c157863500ea02b41d6423b8c0619040a883d30a8a08ea12fc0e906020b9477786f50dee1aa43518ea3028204fc059810704bd12a631d863d0952054a2e1c8350b86195a12fc5df003b0c2c22583b9076a0acc00e82ab055201d412f80ad03ef256c0fb45df8ae20ee20f5c1e118f630cc77d419d833a07ac3564529849602347a640bb8ca614a405d449981860062043c08701ee19ba18ec2e5093105b627d816d03b901f612b82f90c0e054403e831c88f7112431f85c303db07b474842bf857e0202184c245011a0c2210cc1df1e260862237c8b9056a23ea18cc30b1e890c2618c8b1a833f11bc2ef4197810a00620b9c5f9033e02341208aed032e2bf40e9830908f602f40b9801883d33db44b64087847e07a4043468d811e0d5434644d7861636745f684d70c9d1ab607b80fd003117f63548e8c810f021c2fe418d85e6188412880eb0b5a09cc2d78665053a07940c646a781b204b2352c44518e9121e12284868b0f159c0b183270572161a243c169090d1a7617289d70d3a295a34fc1eb1acd1a767508f028d2f0b940b382b119f6246a0a6c63301e9052e0a5814d01011a5622887768d1f11445e746838bf207da306c2ff0c1917361798682859b05a46b185cd1cb20b3224ccf03056e1262191c3230c091a362df8ec68d13347c69d8381175519e606f84808ba710f47ad45c38b86174c10243539c160d4c26b837a8a8f0564737417382e6068a29ac5470c6214d410886578ee20812206c40d0d1d069630e82a9054e140427681a48b3b0ef422f44278e0a109c32c453d805a195a26bc4d70349106e182859c848f14f412343098612106a337c2f518f916e632a85b888d7194c2354069871e01a2296c6510a59142e32a850a8cdb183c360466b85e61ae20fdc62103f519a617186dc8cc30c0472f402385e6008a32fc2fd0dc918e617f830111c114e617f830111bd02ee329848d05ee197c03e84310c7214e405d82b91ba1197e17b807d0c75196e4ec837b13a1195e06f81148c671a5c007461f85ea122a302c2e30ef517f60338d628bf7198c2e7802088230bac708416f8dd205bc208448b9a9e31b4245416f8dd205ba2f5c2b9082517a62158ede893713740d081210935178e5b684dd073916fe1ce8397094a375a2ddc75d10dd08ce11981da890f0b346b141b98dd206e213cc47f1b1d06e60dc84cf03b506e60ed85bb03a50106020821483533cdc24183d907b606e413c81a9170a06cc64a4483970233040d98c9083732d5c5fc81b317e906be2df81af037106de2418487172606dc65345dd9b8e24ca2edc6ad1b8d005e35786a90d46353c39d8016820b0b6c08245cd82d237a46b145bf835e2dc227cc5a31e0d07ce374861109a207cc20a4093887e107c049437f87160dfc5cb43338ada0cca26cc4d9099a0e72039c3c7081e01cc71344b582ee173c27c84b48b7b29a47818a148b77129c2834247848e13dc2c945138e7a1d0c33b85128b6b0064058c0b11e52217223cc11b023e10ac23c8f4a868b156405883b1075620c41a28020847b04bc77840a9847a02a400c42c386aa3b1c74782c3073916ce23a85e30c3516c622786788b4f287c54885b114f5161617085e48abf10c420945598a9214dc010423d847a0062243c4870905155e1d48ad9075913be27784f9004115061ae85fb082908f623c809a810f08f40b480871be510ae08f842a87eb0f1c22383f48857046c00c43e588560f9220dc1971e75057e36982e105fe078478e8f5482bb05740af841a8a57045c142800e8a270b9c6398e248a1b0bac09b44f38a3e39ea275c6551dcd119e3808e070e6d106e20d846689872d3c6d0448b8d463812243c1bf1df111ce239848689130ce41d34007800e219a08ac0070229121e003878c8903001c2fe4473800e3c420c6c0070319003e003800e88e3001c336446d800e196a233c0070e31118e0038472885f001c3a2441b800e19a2206c0070cbd101e18082ff11b5101679788ea87cf0bc460343e38a863902135c2e705fe0c3c37b86210a4e07841358b0e87c302cc311434d8e02356457c434385fe36ea19ecf431f050c8627f873e863f1bdc319431d82ee09f216ac057016a) (q (ReplayFast.packedGroup 6 0x4d2054c08501510a3e227843d08b61cf46a781470d46189c26587d905ce37e4147813700ae14ae04a8112829b00b40a6407585de3e0c04f8135005a01d2279c4f30a5628244ff841d083227b42b589f68a57238442689e4896f19dc25b45239b6e38f2279c0471411132e4f3843d0ce2132a26ac9e71c7a2612265c9e3028e25e225bc4b713a5130e1de88d6896f38f44bb41918322089a244cae51b8e0274279447d8bf2135a216ca83083a29c2214c419083a29a2129ca791502094c547440d883228ba1f9c0af0a86327c40443e98c3e1cf207dc22101f6039436243b7813e0162171c41f0b390b361718eea845309141664059844a08a40a4805886470bfc592431d85ee018c74042e985ca10fc1a1425588322c92129c4470cd507ee174830703f503fe28082b301fe185a11bc4c7046d08d622286211ec203547918f768447111c1f940b9869e08d4056406586020c7200dc0d100ca147c00d40658172019450d801d15163dbc79c401b80ca02e4122895514360074545801b076a0ee426a8f3903ef3dbc430855882bb0bb43108628817302e403283231435017618381e10a4e0bb431084450e022b8c04f81f70ef21e0435786d901021b5409d8e030446154412a8253103e01742a9815c8647035c06883b9003a2a2c79c82d5888e368467183a884bb0c2c2fc81191e4d07de17686211a9e18ba032c1f71026007451d88ed00ca09740fa823f048a27345b781511e1a28cc152c45104cb0c046cb86f50dee1aa40a082d5027d09760fb801d147602e451b88ed131e080618086a480cb07dc47680b90602007451d82e7062201944c7823f048a250c37b8d4f0d461c3c6e38e650a3e3dbc5e88a2b0dbe0f7406c80d1076a137457f8c6280cb07dc4768301003a28ec17380b9146e149c03241f78402097400e82b712de2b2c1588a63003a09045038245138617e4170801d18f61bdc351813306323c0c04e856d0ace2ad4118844703ed097600e80b904022b24170892f06020c4437a86f70df61aa4351867304ba09144b782651e062ad2132c0af003a37047b78aa30a3e1384262857d1582153c76a83b884bb080400e80b9125e007412e825f140d097600e82e106020c4437b86a31e062ad422389c30266027412cc3ad0752256c6e08ce30a9a0ecc26283b908fa030c1b04201817209741228241054907ee0f085270c42096413281fb04010a961708e31062a1bdc6398e31054a099e15d86f71a9e2c5435186f506460d344d88267088e1c3c57285f90b5202740fbc77103ed0a9615d86f71a9e2c5436986a305c226fc5018ab103c2111c29880e284bb097411f8e3104ba02e417083150dee353c58a86a30dea1b5c05781f50c420cb41db8dc70e1e2b9473285210a4616b401680eb04da020404b80a30d0e11b4217865d0322154c11380b705490ede5588c6d1edd0c8e1a689c0854b246c22385ab1b8d099e6a786a30dae355c31082e1065a371c3878ae51cca148429185ad01de03ac1368081012e028c343865d085e11b42a98191044e02dc02b86f911f5097605c825f0499019600e80651475096631086d104ce1032067cc6d098502e605c8eff0172090c4e683e10492263c1258eb103c2286c17f894316de283c30281851b7d02e612580b9048624f400e896f0c42092449c80cf1ea20eda067c95505fe2dbc15283228173090c1258249003a02e44d089e1151624140ac81e10c420c1c12c825d019e0fa2206cef303fd0fa6758824b16de10b212cc2e90a3e160c2c6853b0a5e1b441f48f168173092c124842904ba02e4067c58f0486092c20680cf0c4502e67588429056e00741248e0f0486092c21681590172260412c8996885b092c124825d18b510a615b801d0492383c121851f0b06163429d852f07d2319c18886f70da610a44e18547140d10a615b801d0492383c121853b0b1a160c29783e918ce0c4437b8d4f18d90ede2b9880a83fb0dfc0fe406d80da0eda206c1b50ac237aa1bfc40d06fe1a22206c379070a0e1c5cd4373975630bc1b98b9e83fb3e245d440b983fa232202cc059081a02e220bc11d0232019a1e9c42b082d007615c801c859f001c5ec42098412389a15cc0af0a96112c1d642b38496166212ec1811ab508d612e80f904690abe1d580390c950a964a1825112950a0e19383b8803b09a400e8a8884e31b2c0e1425985fe0ac40b3830f136e1bdc3518f03098a26c200ec01d04d227020fec1591171038e77d85b703f9007612f8259008e09640718c67003a0b9447688fb05620c3c37b86a31e06131448d4259803a112c12c84b71259096600e80e318ce24b40f4892311da1a5c47d41e98ca2171c10f85c91e3e0b246d68533028a008432484cb0c29038e00e88dd05ca31ec37b86a30896237447681331e06027448d83ad12b614cc07181530c6a170a0afc0df01e20452099c6a31f0604cc214815e803b097c00e407581da14aa00ec01d05ca01d413481e9008f0bdc225823b047a02fc06180ad00320eb41d4895b008e14cc02485870572191c3278631050507a60f48259098a0c0418786f50d5205042168a0503c220ac34e8a0e84b302cc11dc44b07720ed411e85d506be02b41d6895b064e0ae41e68ad5086d01d600e8e9906023bbc37a86d71b66153c3048121140a07841128183055500761728075003a) (ReplayFast.packedGroup 6 0x21ac3de86f70a3e055c60486d30756027416640ff920e0c1c227843f02ee03fc0a080b31d9213145378a79083e102414a40ff951e0bcc21f86af0d521a8c6a782530e761ce43154005808e02a4002866301fe0b06204844f05fe0b9418a86f50d52050423080b3020e0ee41da835f015a17dc193855f12b508a61de803681ff0fd40bb822908120bfc147803f1ee21bdc37e8d4f0de60a2c17180fe8517230c3808916845310f421d8920800b02a40238005045105de20485cb089608ec06180bf0d5a02b400c828100920ea2002c3070cc60e6c2fb83f51832102458c8551052a00fc0028a7d14860a2c4ce4005800a107c520828b133500fe331840907ea0bd414c856d0ace0c9c2fd855902ee395423c803e853302bc34f83b91ad20ecc00c835d06890a2e1798621060e113c0f081470ef2093c3548081011a30ac09f828b052e0a6465242958bee198c5ad8e2f020e02cc2a0855f08260ee46d485d50bf610d419380ad0c36155c305400594e6292c1de841f000a34f414a8d02849f1de43c186a9062e04fc7658e6484530e6c4858663049e2304057822908fa22c40d088f5030a0fd448082c1077a154447f42c1991e32b406c841f058623fa127c5f705e6188433181e1028e1e043c187850daa0c5c40f8e6502ae03a458c828111ea173c18183270de2193c1278b64821302bc1094047808e2b0c0548109008e2a0c18382e5006e33a418a83bd0dea1aa4230810701d2125c54e410d887e0c1c2278b5b1c5e116c02b80b50e7a353c086421d8ad610b2023c0a90212011c10e82c1098a0b94183844f159a07e455b42c1860e113c1728037062a0ef437a86a9028202cc764830907da0b02184c02315510b0654c885f05670804132421d843a2a32081c44f16b638bc22d81030e790876159821c85770f1c1aa808f072e0cfc2f480bf07690ace2628f7508120a3e1aa808f1d920e5c06180bf0a95087632c80a9060e113c21f8b5b1c5e116c02b80b3016a1cf4764821d077a34fa10ecd4f14e620dc086c7010225042649380a9008e24244988109098a10fc17f8ce9126a37241ee891e82130bfc21f82e519d20c5407486f70dfa1a8c3798b8308be02741de8935122a31d43468487119903fe4908c75118902a603389cb00ce02a44e882e5087e2344180844f0fde39cc230814101fe1bdc01181038d4614ba07fc06711762342054c269139e019e27984d501fe019c081830105ce113c21e828f043a02a43f88e7308c214ec0a040a989e6135407f8067020608740848301089e39cc2308141167a041c05989f1044204042e88731015204b2084c4f309aa03fc0338103043a0c042278e7308c205040838109021a3d1c3fc831f09010a3e180837b020e39cc23042839ce62cf2081c0670fe607d405782290506277408085d107ea2c8423e89df13b6274c20e810285071fcc17a81f50506277c20c894d02061cf470089d285071fcc0fa8663163217dc4e98103083e276c71583271d8d040e182844f087a116c5ad8e2f0e7a04343518113012a2b92033c8d505ea019c46c81010ba22fcc1b488d31ee60bf4585851f1edd019e46a82f500ce236c4a6873d0e86353c33b85d30a3e0c244578e010cbe234a033c409163217dc46982fd0206107c46b835b00ce08a47b98efd07ba33a2081c8d30812040c08f806704521a7c7b9842b02ea1a6a081c8d308121054374835f0aca019c1148f7281ff135427982bb01fe040c0808e9d03161744583817106020b9c22783150dea1aa43628141079205f6059828282070aec07f82e7089e040c32a850b034a05f44f889d5167a044435786611a9e0ad42e9893b0a3e0aca0d2c65504ae17e418581a482fb0b9c21e817d083217920bec301089e0a3c4bf410381fe0c0421e82c102fa0d4c25b841902060dea1a9c9fd18ea25fa0bec0ff0bee05f2160c97d18ea27d20bec301089e05f44c1828f80463bba0bec301087a31d41478e73083e1184257897a807f17dc20a861b0abe0eb41d3803f1f1903fe227897901fe277474e818b0b7212cc024817d13c608344ed808d1e6903fe4bc844f087a0b0432a850b13be253439d873d0d52353c59e8f8513a616a407f83528583189c2658419083e277c4ed86630aa10aee21e88d5117a0b9c15d88d91d3a16e40ab88df028e31d43c082c1088e1b5407142bb917a14f446f86550a16236c4a6873d0e86353c33b85d30a3e0acc1a98f73057514f621e814718ea1e0c17e86f311a6253458c88da89ab13cc26a8e970a7a279a0afc43f0602113c39d815f0e79152e19d80188a7b0b9421f88e30602113c3ff82f509e6152c74e85d117e605a44ec893f056a33a47bb8ea50a7a19822a5c43f11c60c0427989f90a9628047618b5b020e044432d454b8cc610fc227854b08b6107c4f78551811e0b0a2a5c2e5060236e226ac4f309aa040474e818b0ba22c1c0468e21020e152c47189e708c21aa439d8b2107ea27bc3d28a008a970bdc10f454789fe0e72285c50b15ba11942aa85fa89ab13cc2a3839b13f210fc4f383010ffe113c26a86f50dee057e35486a319d211840a0815f170512de20c894d16b61d0c08884b68a8f0e6c4714457877a115a299c52f028113ce279843d11c2113c3fe89e506020b9c7398461028214cc29dc52f063f1a8c18f453385ce07e2297c0570cf2))) (q (ReplayFast.packedGroup 6 0x7c20c841d014e019c18380a1089a0fec1e881031c7616e4046835f020e04fc35786a91a9e1bd439d8c7b08ba0da4380833514dd040e183815b068a1c3c38085a9020629a42758a7882b70c1c7448aaf18f633a404786f501d21aa41d7410b81c6029c131825f00ce0c1c050801f089a0fec5ad845b020e1d0c1bd867718f6033c190410398f635941a940e384c6097c03383070142007c22683fb01c60dec2fc810716b604fc20e86a90dea3ccc18e899b0d3238ea071c0a704c6097c03383070142007c22680e3083a040c08085d11c76042c172835f020e1dda085cb211335040e20c83fb063a26d4141899481c70c1c2268b5b08b604443a189991606264a053c39b0143040c05080e304c6097c00f844d00ce10fc053893505e2242417f83c91b85040e21f80e30bae0284131810104be007c081841d07ee0cdc48a4103814e098c050825f003e1134033845b0e8619dc1fa40a7919a028621f826304be007c08580a100ce0c1c071810107f6029c081815b083a2aa424b834f1b81056e18383fb02b6040e31082f1043a31ec37a814b020508760c9842c82b72a442098a66814f098c12f801f021610740508067060e038c08083d5089a029c0ad410b887e042a0a6c49708aa14441da410b84c6097c00f844d08b61d0c33b873d0d46019c1838b5b02161cec71780b7016a028407183d5043a31ec1e8833f1bee3e0c42b814c843b0c1c13183d1067e04d409b87ed0299056e4e482f3068a1c3a053cbcd13590286131825f00ce038c00f815b087e028420e80a7043a31ec37a86a9167a15ac529421d87f60872053c26304be007c21f80a1083a038c2b589ac8143098c071815b04be019c18383d5003e11341fd8e2f08b62d6c05a873b0e7a1d0c08886a90d4619dc1f18c7b014e3e0c050835482c731ec61982cc81c7098c12f801f07f6038c1f58af10e8619dc033816307eb31ec484416384c6097c00f844d00ce0c8c46040e3887e098c12f801f07f6019c07183f502c6106455d88850206392a0b1c3f504c6097c03381e101c60c1c21f801f15e22d6c39d8743020e044436b867718f6292418584550806060c32c8b230c99038e131825f00ce0c1c00f83fb05ee0fd40f082ef0876058c7258c7b19d21bdc074844b0da620bc0ab80e288770fd4131825f003e019c0b1841914b629ec209cb3d0d6a31ea0b1c3f505ee098c12f8067060e10fc00f83fb1c5e2bc4059873d0d4637dc074844b02c50fd6131825f003e0fec05e83e384c6097c00f8067060e113459289a28793107449a819312290da679a82c286bf023471043458ef21e0c354831706890d560a0813f00ae037c07a869308da2084088884486a710f4180844f1ec20cfc3454345827e0cfe35486210282052c297433585e21272190c73b0e7a0c843548d4f0666051c5238b3d15010cce542811114950c86227873b0e7a1aa46a78461027e0c145238a4b0e02264a18ec99d0832267a184c4fb164d07be17986a31a9e3adc09a415f86020bcc310844f08b637e45ad873d0d460cb40af852e83ab198c2fb8dab0ade15a40d185fb0c16186a05ec9bb083226ca053c3091325026e0f780bd014e026a069c3711a6502460ed81d501a6024464f430985de10fc09a407b888e030c05f80ad00f60062169c50503b90b0e53983bd151d0a5605783e283cf0b541dc4177818602fc0bb41978112065a055c5950b2e13b405541cd8ac2165a081c2e5089e0bfc63d8f610dee008c35486a30a66118205dc2f30205007e00280bb003e033e32a86230ac2384c2fa80c3076617bc1908294808f1a8c6a780ce802f0bcc00b401f8176011c00280a905860c7400f81cd0317062c20141cd860e113c0e681e6858702ec541401f8ac2100c031801f0766191c18588610b4908ce28082330b2d0b060f08d86852b02ac2c840bb800a379c0238005015202ec18e8307089e018c3118561080602cc00f818b028209bc0e6c2e5089e1abc35486a31a9e1bd439d8c7b1392368c39c89b28393023c06d40bb8152011c00283070176018c3118561039a02cc00f826f18323dd4717418b85a60b245744047800a02a4023818b120614b4494843d05fe365c35e8dc90dee147c2d486a3170602746d083ab0caa1ef47738c08831700146f3804681f719542854047924e018c31185611c260ccc30080ab01a21652002c0470152001407d8a81124a113c17f839b158a062c4dc81c910d6008c28f8f6f1559062e173844f05fe078463d87bd0dee008c0ab86d3155a111c07140fb800a011c0548295060e03ec1cd818b05ea0b9401b8ce9062a0ef407486f50dee1aa42308107025a023c06c848b153d062e21f844f05ca0c546dd8ce90dea1bdc1de80e90d521a8c2308137020e0274096808d011e14643de8a9e81f70c1c1cd8a850582267c057869f058629d474e818b0ba203ec7b78d9b040e1d2a161c307108a043421e82c1133e02bc179844f083e29ac25a808f049e18ac31685a90a3e07b41d681450862186c6e884ee8583113c106814714d6023c127429592060bfc1cd8929087a33a463a876510d603a446385a90a3e0da47b788b708fa31c448c88f907ba0ad40c28c9c84a7107c2f241778112006207fc6a9066a04b2002c0a9008e001407f81770cc60b020bbc0ff073624cc2628409051e00fc17f88cb1dde) (q (ReplayFast.packedGroup 6 0x25e42868d75060e00b47178b5b01bf02d4167408380ae113c21f845b0e7a1a8c00384471f0602741d6895b0baa0ee4041854c813f111c047833717e20e7c24f858080b310745468a6f0206064c5474057805e001c02b84c51206107448488ff03d2064c4854057805e241c4608007098a240c578873d1a9e051c48581e9121100be0038057005e016404f84c51371027e20e89c5135607a40c989c680b3001c02b805904be00bc172800b013e0fb41dc89fd146a31ec37b8133013a370416a81e901e9027e223800b013e059c2ea83b5077215b406f841d07f604bc5288f2b0a2217e4155402f84be016402b8007005e111c08282290216023c19b81930a3a0e5c15d80ed137904560988766821713144d34105888e113c20e85d5076a0ee42b6810501bf023c19b80de820b26b44bd87e303d209944d7402f800e015c02c843f1c7a1bdc3518b83013a1bd43548037077a08042238dc1055a0d0401784c5075a0ee454f8083864e020c430402f855a0d046e0844708c22cf408285d915520eb40a98635005d04160f48a5505aa0c62076c5d501d903d60978ac2813f107451e8a250326040c51f405980ae001c005825f00b223bc465853911be0b8421f831519d21bdc074809f126618840828dc8813f03d449286cd126101662238059013e22f44678f7103261bdc461866b083a231a04fc43f07720b5404e8b830d461aac37b878518f6051c4714095917e02a43d888f280b30b94005823b012a23ac463840711b63bbc67481e10dea1bdc07780eb0dae04cc04f884700b10256172800b083a02540f488f10c72238448a8eef1b821bdc04e813281eb107449881031225025620e88cd0206230a02bc00700ae0252076c49f0771037e5f8839f093e35c204ac25f000e025429c8b25089a1314492409584be001c21f809505c203b43a180df0cee04f445e40ed888e2bc422f83bd07da17541dc83b5121e15b40c9849f1251037e39e87431a9e19dc0a38c7b11c607a4470409580160a0c45f4057887e0f54227845b0e8619dc39e86a306022d6c6fc8e3d0b0a015c00587db1a962e0c01680df01ea025431940078c46001a071c00b043d001e12f8007087e03b4071890114f2267422781491c96045435587850e02042a08ac99d1202113c0a48a750016285c175850d1aea02740748114829329e4764823b14d2083453e411592022774183844f00160fec20e8e4b14d2023c06d824d1aee14140968181073a076408386e9054604fc70b86af0b52353c315810b84d229f2071c0ed083e106408580e315023b2453740e3889e10fc00581150d461aac39e878508ba038c764823b1336045e38082c281c7267c541826901c504562de8f031d922862085c8ff1d92240a076c43f0016087c076883d14f227740868a7d04d229ea076c44f08b61cf46a786a300163c0c50e89870e02288405ec269143d001e311800680eb0adc7b5400f85ca09440854007843a113c4268075000e03b43f3825f12fa09944da823b04d202f2003c21d00ea21341728301089e03b408a888304be27d463d86f50dee00dc67486a9026603bc07584610282027c00380570e36003c1e18285083a045c5568251056208ec11a8ab8822b03b4172843f0602113c00582011c7a1bd437b803719d21aa436b86a3077a03a407780eb08c2050409b810700ae025412f811503c20ee42a782250292060c0078d9502b604b406c808d011e05e44ac850f0361056e227826908420fec0ad41158ff20452076c3010fb901d6426800b00ea262c20c841f131a3b244c44075909a10fc227800b0a46117403a8a2d04020ef45188a231d9209a42068a2880eb106420f8321083e1064172843f0602113c71e831d0dea1bdc37d867719d2078435486d70d4619cc1ee80ed01e20f5c230814100ae02d41dc854f044a052403a84710536063c14b859f0cca1894231852503d612542be4321944a3b2451a431d85ca10fc180844f1c7a1bd437b8ce90d521a8c07680f108c2050409b8115100a3b24406421d8c460872162c8e11cc6234a10ec21d058a0b8412f83b90a9e0c7446288d918f6078417f86f50dee33a436b813301de03ac1db431d88320c72162c00b11d2106420f88eb1d92239a10ec2c504be0874578845f063a247448c83bd1d92243218ec0f31e5e33a417f84070476238a17bc2ff0fb90b1621f800b11de22fc12f828381520c8c17f844d18ea23ac11d88f2843f23944808f2f121609a4484421d8e7a1d0c35186771e061c1c47b88c506ae31ec45a88d902e6247a0b1c08d0496036a023c0470ded04be20e8aa482170ac411a4103811e2fc419b851d0a8a0fc2071ca85028e2a02053c6a90dae0b1404040a180f6019e0978da4801710fc07182630142097c00f83fb00ce040c053810b08320874131825f003e042c20e80670206038c05081010ba23a740ab821f03d6002c0b1421f964223fa10ec92112020bfc63a80cf1239042e053826304be019c08180e30142007c22683fb08b61cf43a18d4f0cee31ec4858147019e241a081c0e30142098c12f801f089a019c4608103119e0b9c08588c5020217442dc88cb06860ef459088c28217038c131825f1182040c46782e700ce0bfc00f844d0ee9040e131825f00ce038c05088c105fe007c22682f7043e095446240e3887e038c085826304be) (ReplayFast.packedGroup 6 0x4c6492894d1239044e490894d1251014e17280bd05fe0c5437d86cb0dee33a421f826301e6051c48e87a3116a21ac6e4857b0a42014a086c2e5062a1bf437986f7087e363422f844d1d0a04c448c40bd8226238a055c00700460012029c62118e609b413a86650382070c0f18053031211ca011c0af088e3dbc033895b0a6e01ec0a283b90ada0c9c0fb82d90455007e0038239000e0ae400f80231202242c00380bd01960fa44a64023800e0ae400f890b05e602bc008843f1b823dbc13788ff02b6147c4818057120e18b420e8456803f001c15c8005021a00d4055801f089a032c0a3811302f20b7c202401f800e062c08982e9003e365c37b80230c3e23a200fc2ff000e02bc04780db01660014131801f1b2e21ac37a86f70a3e15dc36b8b1f17a2089c36f81831e35062e4718921028e0bfc12a80ca8157001c002810d006a0ae4055844d01960f7c0a3811302f23cbc20f88ef077a337a0bcc2ff014a246408185f710d62c5c28f85b4828f238c49082f711e502ae055811305d2051c6cb83bd004624320a3c91d1226107c0d4411381523cbc46c4035815e0fcc2a1808f09fe00d42a3410d800e02bc00882b9087e37047b7826f02b6147c086844d1252101c35e410d887e02ac7ad87830f0a1bcc33b845d1b2e130c46f40ab91c6245c49983bd05d1018e223809b015e1a8c6a78d6d163e173410583cb09120a7c0608d9a803f24cc797819312390016003801f047e001404780c51efd00566ee85690029007e031817901560014003811310a22a340dd8a91021a02bc6e08a7b1e5e106400f8a1e822702ac0a3817880c7001c03181130316287a089c063000e00142358a911e5e0a5453d4063800e09240558179060e0014047876d031e11ac2b0811300c6284c15a89470a062a4a031c561060e113c21f8007163a018c6f5859508d2147c4ba824f1eb5063e002808f0156001c1248179060e1db4227843f020a0adc158846b0ac2044c533894f1b8e140c3c34179800a001c05480af057237045048f2f13ed02ae003800511c2242417f80ab04c6032c085844d164a0fac0578dc081570014470890905fe0b9421f88f1015633a437b80f30d46247c1898b8282930bac39e86ff0e85051e1838005011e03fe172831519d21bd407480fe822715840a7859b03da164c27a8204820b1de43c186a9062e05040e7850c80fb032c475401380260522002c0070472001400380e300fa113c4f6886d05722aa41328a7080fb2454002c007047210fc003818f02f2044c1318005020a10741838b5b020e04444268a8d10a22924086830b17da01f4548411382f2113c0c7843f000e038c0ec89e5151a214450f8307077a16c4049845d016e02d453d873b0e7a1aa409f810702262a440a38a49167a082454141d982f2063c0ec81bb04522b342898f2f0f4a2adc2628ac283b308a451e4179831e0764131800502f21134484863916490766484818f087e0b9449888e111e218e41de834319d211340798927098a247a0ddc2b9000d06a617f81ba831f056c0034179883a032c478415b8a863dbc1f94153814a12620a4c3cf0bd104761bd847d023a105c3568486828f0be422484a90a6a0be423d407d842207b403e413d878e3d1c08d811f022b04541114131888a07ba097c2ff0449045e18182c080cf111c033410b87f6007a082c26309e5040e0618da881eb02a44e640e383ea001a065c263003d0296052869e819306ac0d440a18356178a04fc44704b101761f2887280af11342278902802f0bfc471400b86ca2532003c05d00ae001c05080cf089e031421f80b30016020c04f8411002e169c0648a9113ba18ac1838d7c813f158479080cb013d02860038057019e038a02ec057000e002c050805d143a2a3c79780cf14f1017600380570142033c00580bd00ba261c4d28f2f1339017605980c5089e005c0648a7d107a01744ee40c99e063cbc35089e70d52396a00bc44f142e288405480171cb502f647289011e5e242a050c0bd0896028400340bd8016001c02b80b3017a0314134821f089e032435086a902820c1c4f240c99e0629ea063c0a91e06277204ac0bf018601ec06383370796362a02bc2e5000e02cc6a68007012a03d402b80831199015e00581030106033c02b853f0ca6123477286370592178406482ae80af015c37b870718f60b1202bc2e50d4603b46a58f0311b2248417f80570ec9040e005808311e103d6062800681db1a8c6398f0312410256003800b018a025445f88bd05fe33a407988c5019f111c0504095818a0b9421f8095019e02ac37b86fd0d46353c3798b831e06027449880ed0896028448f40cf818a10fc13480cf0dee1bf43518d4f0de62e0c781809d01da24742ad85dc81db051c49084c51b8224a43d2828a819f09a43838c7b11a6238c12e8f2f00f62362055c6390629025621f800b11de025413488f0813f14fc32985948107379c06740598caa090c2b187610bde02aa007c2fd001d015e1368234805f09441638b3c800f188c01780070106015c02c84c51501015e041802f000e015c26285d5076a0ee44cf856d083a027c4cd40578106015c227802f000e10fc17784c50baa0ed41dc856d013e10b40f482d5013a04dc35186ab0e7a1e1408b845c8107097c02b802f0106113c21f845b0e7a1a8c00587df130e)))) (q (q (ReplayFast.packedGroup 6 0x153c293870102ba1de436c82be804300140068a88803f00d40028a1b000a00745458f2f004629da006c005008e0074021800b14762b04497800d02ce298a006c0050602114400e8a3b003617e4006801f140e05cc4b782b7037a332c37a86a91ebe330200fc005061617e41808451003a28ec170801b06320c542a785670ada1bd437b86a90dae1a8c09f82191e06041c55a801f055208c434182cb0c36128427d8040801b001400e8a3b0036270c0068a0702e625bc032807502f62ad2006c005003a270c18082e10ae60c6477786f70d4604cc781809d05aa2ad2005c0050086006c02380830016204c51988ed141e1144100841b04ca2cf44c78b6f01ea1abc046819b02da353c6b68b1f0e1e082c060816b0b5207c404d8021028a0b6c00c400b8106010c0058239000a355c00682b111f608044cb400d800a099a005c083008601fc00281f51aae006c005800d1d5a3d72006c44505ce18840eb8f771dfa035437a86f70b5a16bc29086d702961a8c73280eb01de09b4040809701461a1c236865d085e02dc2a981908017001479784451aae0b9c31088dd11f6246c6cb82b104a21c0c3d686f50dee3ddc0ab85a90dc2316404b800b001a03a4077818d011a38da041c0050086020c4098a3311da11441008265131e08e407a4083800a011c021857300360074579807f000a0c642b685670a9e15cc00e8af31c620c2c2fc80831e5e024415b8c730dee365c4f9893d04621dc4046816d0d05024622281f505ce18840eb8f771dfa035437a86f7013a147c29086d702961a8c73280eb01de09b404081df012e085405182cb0d0e0a9c236865d030602dc1134083800a3cbc011891a80ff0014718844518ea23244db89810fd20a92021c005003a011c03f8ac1159219544978e0d000a0c0432a801d1476010c5318f6704a2044459e85e70d621d84371829d030614a473f407f800a006c02382e701062af451b892b08a2059c52f85f900fe0c642b3856d0462186c3b8868309f625ac15b8cc119961004330407f800a01fc51b40838106011a03fcf2f156101ae6448d811979011e0358005003a28e4023825f1409011e0028acb000a3cbc63d8047156501ae0028abf000a024403e8acb1382227c035892d08a2059c1328a6115e62812035c005125a001400d816714c200141858acb0a2a15840a786030c0e164c14984a7048e2c7c035807e8127023c2874091800a28e203fc6f703ad01f6002801c80db07f41bf806d0d120df4691406d87120e0a035c00502a101760028aa080af1ba40368d8e80a700146538dc91cfd010e0028dd8807f00140cf4035800a2a22016c36300fd007e18585f2802f0c0400b400d85d6098c0ab86df1666002e13b8d74800f055c6048f0b03fd00160038239001a002c2278005087e001c07180ab014a00d401f801300ae014c22e845b00ba01ac00f8f2f0832032c50c401f860e029400980af14ea010c35786b30d621a8c6a786db0dc63994572870f1b8e00b42d4851f0aee0eb45e881ed08620ce40a2801f1486044403e8227016602d41dc818d064e374450b407d830606144a982450a0a0242021c08f027e050459e81070166010c521406b81523cbc4ee405d94f210645404057800a002c006803f011e02ac00382b9014a004c057843f13ce3a241838e2f16b602cc083833300870ee41da80db0bf20aac1ac82450ebd00fe0038005006a02ac006800b089e10fc071803f00a6117422d84290086032c1de8a691e5e2852029c2f30c42113c39d873d0d521a8c0638e6515ca0c1c016814b027e037c0a0403f806a0ae4052844f087e279c53e8a7305860c1c049841f1442116401f811d0665010e53c841f14dd00360038239001900de2048018801b002c01b800c8027004c1474037811e0c0407f401f901e0812006c0ab000e0ae4005830105ca113c07180370086188400f8043089e10fc054800d1e5e11741de89e880870c04172843f045217946748a99155e03cc0858a26806f02ac0038005006a0ae4005830105ca113c02181f9000e001401a82b9008600dc052830105ca113c21f8a971106014c0658aad145a17dc0818149162e116c00c8387070a022402b824519d20c546e489670df609cc13a827080af0c0405881050f41014e180843f083a1e9428980ba80870b9421f8aa704a62ae201ac0af0492150c6d08034803f09946cb832d0ded003639e86a31a9602a400680f313f1003639e86a31a961cec35484611a9e0c04172844f087e0524387800d07ba0cfa006c301087e05240af400b800a001c00f8249047e010c483800d121602ac480800b07f60b7c06588ff11ca0ef420f80f300b9002e02180ab1202001c002800d1216007c12288b10492241c11f88d5014a015c481841900a60ef447f808f0016239417a847d11ea31c40688185035e0ee41da8cb3161a080c0ba864506b20b72029c901000e003448588b111aa21cc472847d11ea31c40c28cac8087001c00f823f048a092400282e5001a02ac05e82ff062a1bdc37d86fd0d961bcc02183fb05be3c34065814707be014c79782e311dd014e6a786a311d2247445a88f701da14c4270858a80870b9405e82ff062a1bf437986f719d203a421f810d00a6044c4358dc90a3e16a409883bd00fa001c052894d11d2243417a8043011e04b4580806b0b89) (q (ReplayFast.packedGroup 6 0x22c04882fd1c92022c04881830156018417382fd1cca2b94074809d090e03cc0f08f61012b02ac04580910dae17f411280b3108d01ae05582e70116024405e82b51bfe06143068c6f189e30ac5f2806b0dee331c6618b7b0d460ddc5ee8ae4801f0504045809100c2003c00180f28117018404580411e5e025404b85ff010502560a0800b00c1022e0a0806104ae2c640a781730602020c1bd810716721abc3548b011ec20bd40794089811202540458099174102c64328c40815f03b42938082814b33c42bb8cf28147044c2938040814304740c88f2f005d026604a836f17610256044808b070a0db45d1408b87120e1c069408986e630bc1c583751a5d02161b881de80f7032c063800512bd01a60ff80a900cf0c1c0ae406180fa076202fc07d0215015e020811307ce04c2029c5270afe1c02025c61f01c5008e20b80228093019c03d8622807f1bd436b812e806701f432c401f9bfe031a008c0a9030a06ba001c0a5006602240cb800304c20044215812b1b6900460198003003e021423f83610091000e00f8053002202940198197011a022400f800300a602bc23a817f007e0ea472780f90796017c165820e807f00cc0448085003e0294218803f00961dcc1a8404b8066012606683b4807f0d741e984d3076500ce00f800300a602bc06d80c5003a00cc0248011815e00440fb8559007d01261ae8f8e807f02bc04c83aa8067000c0578053003e056c008807d10c200cc32c803e8067000c057805301b6031400e8011079a10dc21c847f0066001400f815b014a01f42f8840f0abe0ec4090842b00ae02c4045851f0d222db406e401f8006014c05780a5011e004c06d800d0065000e02980af05ea028c24380cf0092000c1d582110a920e7c28e8559043a1422001c0a5015e014c0348049012a033c06180a305ea004403e833b0672171400c849701ca012c25880030e56007a001c2f51cee000c277806080970294057805300d2030c024833b05ea028c2e28011018a033c19c827b090e11fc10e80b70142218c0ca8508809302bc02980a305ea012c06480491d89032605280af00d2030c05182f50b8a006413d80671811012e05280af00a601a406280a3090e033c019800501860bd403e83ab0752147c2188439088e03742dd804b00323aac07084830192314c79b83790339033e05280af00a60334034c0db0252065c2048eab044210c41da80690751028e05280fd01ee065c0a980da80a7014c06883b480a71e5c11f824509ba006c12480af014a01f406780d907562bfc02982f5042e0b5c2ae81b504fa03a419580c680a708fc052801b019e02bc06c80a3000a0eb421c843308620eac7b7824509ba0bd403e88270092080c1ac85c505ba1ab400c8eab023209fc2d48645043e07f402940dd8d7a031a06cc23f048a1374124801b014a147c2a4820701ba03640da80ca81bb2bfc363866718be1ab410f40d9847e0014122807d110206d406340cf811e02140cb84090ee5028e0578f6f014609241f980330391028e01980af07563dbc1da80a301b604242598dda814702bc0528f6f07560ed41dc807d00360364122823f0196137457f81b7043e06d43568359104d026660481088067033c061803301a202fc059809902ba0314054830700fa00bc05783ab0752147c2a485370862176c0598b4d027605e408385ea8133057412f80a9060e02bc03e802f0132084c255872b07462c7c3578b4d02f208f41e68327053102660c8807d005e0bcc22280a9060e18840fa81491812366c00980dd02f2007422883c5169a05a435786b301961a8c36786db026a04dc04c80f101461a1c1d0846d0a2e07940c3822c843f0bd4734821d064d06de32c81b6843b096c1174219863e399210ac179167a06ba108c0af0a860eaa01ec393007a393a002c0051c61006e002801a841b0014237420b800a0c92073c00501cd08260028b6e840b001479241ff800a355a0fec0051c9907e60028e7e83e3001427441ef800a29720f6c0050fd107ae002898083d3001446e41e3800a281a0efc005078107660028ac883af001456541cf800a108a0e1c005084907060028aaa837b001450741bb800a293a0d7c005148906a60028a60833f0014531419d800a2a520cdc0051235064e0028a568323001453b418f800a27ca0c6c0051565062e0028ab4831300144db417b800a2a6a0bcc00514fd05d60028abe82e7001455e416d800a2b020b5c0051221059e00288fa82bf0014476415d800a24120a8c0051259053e002892a829300144244147800a29b20a0c005150d04ce002898e82630014515412d800a28ca08ec0051435044e0028a3a821b00144cb410b800a270a082c005119103fe00289a081e700144df40ef800a26c2076c005138103ae002894281c7001449c40df800a22e2065c00512a9031e002896e818300144b240bd800a25aa05dc00512b902de002896c816b00141df40ab800a280a054c00513c1026e0028a04812f00145584091800a297a041c005158d01fe002892e80eb00145514065800a27aa023c005135101060028a36805f0014545402382d20bd46b1819d105d007e1648bbc803b00140068905003a2a2c3108a1b05d629fc4f08307003e26840f08021004600bc5224023800a26840f08307003a2a2c31082eb0bf20c2c7538319150e) (ReplayFast.packedGroup 6 0x892034c061002e110400182ff18ea07b408282b308a203740764061802e1104001806103d2041403e852702ba15cc35e8af303fd018600182f3002e110400d8061060222cc35e8c751b921bdc28f81eb0b521a8c1208219170603a404e8e9f0755018612f80a8802f01f400180610496001c03480610482006c03e808b005e01fc00b82e5062a131437a816d0d522ce459e8b4d020e067c05981010299022e03082410116000c12580070172078403e8467013a027a05cc1ed01fe017c08282b308a213140c44061817201840c640c781fe04340c4841b0209031607f81891d16041205cc0610092000c00d80ab0172035c6e040b980fa196428780e71a1a039412b8d5f017203140f340c181c6031c065820101bd0186008806080d303040c840618036018403e800300d2001c71d80c1831603bc100819a80c3006c12181a50006090c00d806100d338ec0c8406180d215cc00780611c76066c0c781930182070422881111cba1832072c1fd006903866488c8d00e6322a06ec011031103661b184e281a70d8c0e740cf86c60cba066c363038503261b1834a81870d8c71440bd86c60fe205ac3630169002e1c0800a8177138400540a386fa002a04cc3870015020e1ba800a81030dc4005407b86da002a039c367001501961c5800a80af0e14005404b8022109a01fc011057900f6252803c806f0c0c2fe401f86f2002a008cde50006379c01b80a901fe057400f811d00fa00bc008801b0bee001c29381fb011a0b7c6628cc116f6012c00583811b66338c65d4037806e001403e80650216078402b819f0dce36cc0c1854f007e3bba032c011011a007c00d85f700ca04cc039804b05620432039c8431e5e03ba032c011000a007c02b806500e6057c4a8819a80e701cc100800680e719546fa40659bce210c003820102cd015e01b81e10022023400f807d1c1e006c2fb828700960ac409e807d00ae1ba40b78f59082a10c421a811f0132363c0f985b280af023403e801b1e9a074c02b80a302ae3182025ccc119962dec1058cbd0dd2074c78d818100160e0465d4037803e01f402581e2802301f400f8f0d041201a40088e0f00ca078c22281eb18ee149c01b4065803e01f40088e0f1e1a01a4104849b003617dc18886f71a9e01ec03281bd01d606140398c990caa015a032c1e11e1a01a400f820906221bd424d807d003601940fc819f1612316203dc01b01c637fc086406584d600de6f3800680233c34034849b00fa007c00d802f035e032c05480ff023a00441288c99010200da025c08301e9007e00f807d005e0bcc3108b19035e01940ea80a902ba03ec00386630bee012c74a800301fe1c040f0877902fa20aa025c1af015201f4017800700d2068405580cb030a322464b828d0096000c07f404b85e618843ac8700803f03ec003806503aa2c64034800300f60684055807d003e0b9418a86f70d4a012c0868dff03d5007e0f1801f033d01ee03282df0cc617dc74a808d064e191c32782d105923d8c13d827f1812184c036406585be019405d865500fa2bd2032c0bb0caa002c074807d0cc617dc1fd8b1900d2030c0f9861300ca0c9c27d84a5015601ec05e81270522067c4af81ae80cb35a403286ac8187102433185f70c36173c1f78327077205dc03640bd89063cdc1bc87348177198c2fb84651be20b441648327187a3662055c003049901ce1e380731c4e046c08a40a582ca0ffc1fe8c14812330440b2840119b501d62ba807501490226205872a80eb15d42bc857b19e901b6036839f00150066082825f060201f46c981ed00be07ac32a80070566257c6e4845101d216a40c48e951aba198c2048103064e0064032c0bf077101761ce8089001501661cc81c70015011e00181048017051c005816b0602001c03e807500061a94023400b80ba002c73181ba8017002c02c80fb02f50166005807d00ea0b9c31080910d5e1aa433a86d30dea0164032860d01760c6c0cc804702ae19a416680b3013a058a005c07d00ea379c00540998c3213e430e409798123e1a04ac45106020b9c3108e8b062a1bd437b86a902961a8c09f8ae5021e14aa048cb3d02d5022e03e81e30006092c05481eb000e08040f4408381063cbc0c7408384c61314006408185da18840f081591c11018617382f101fd0106088816c801f01f40eb800f006f1954003400f80fa001c6f1802f03c6067c00780c7011a092c311823303ad003e172860d0dea1b5c001810b07c2045a003c1410116024400780070156090405e82b5029e0bf4030800301e60bc400d830f012e020a003c14f001e000c10d80f303c2022c048814105fa0184178801b000e3d8403086210116024404082890129001e0f0808b01220bf403082f1061e1bd437b86a90bfa1a8c3698b3d01663994572817307720fb476485d501d202742b68007050217ec041400f811602440a082fd00c20b9c0078041029e020c01b8315012f022c04886f50dee1aa43518b3d1cca05cc07481d480d70c340d18236806f0504030806b012e003c02080830116024404c808d03b6133c0e981711ed23c6c06483b9017e030c01b806e8193159c19381450cc63cac148409982820184035808d012e074c007804102e23da41da83b3017e030c2b38327010600640a285c105b5025e0a0806100d6053c007804105ce))) (q (q (ReplayFast.packedGroup 6 0x4401d804f009200340ae81af006305e40508b3d00621aba027c00b000e1c043bc86a9009e08540ae404f8016001c0ff86a4809308e4008830d002e03fc063801b004a13c400c8dad00d500ee03e807f005e067c0b68451022208e401d805e802b0c3400a400b8092002a022c0870019010e04680170206004c01f8205081202b409181b919d62e1c0408cdc807f005c66640139d9202fc009402d805a06b4070403b860200ea01bc4db004a143a011c023002207ba007c0db00b20e9401f400b80aa003c31380030086011401b851505920b442b08017009e164c2818097011a002a027c00f0c4e000c0218045006a147c02880371c26162428f800f0c4e000c02180450a2a0c2c16482d103a2005c0d38ae301d2027404684b10e8e09e40ed403784be001402a804f1d06158400b808d006e16240ed8adb077100de02a800f0c4e000c0218045011a00dc00284771aba158400b85930a0630a40054055801e189c0018043008a00d401b800502a207f40d4841b02e9014600281ff00a1013e00786270006010c02280350ac2005c01b82fb0616190c027836b0a3e0ee41d9806f0a0601460fe80d4808b005c32a8e131d06013c1b582d1059214043368044808700dc2b98005008606bc0ae819102f2391c08e404f802e0732007c573000a003a01bc573006e3acc0074037802205440088037000a06a201bc037002200d201bc30500060bcc00880ed1ec2158400880ed04be0ee404d80b303c200da025c0a5012100fe2c98075000d00e6014851b180900b665d8cbd00e63302012c4a5094213dc27d80250756000c04e80af15c5009625284a100fa00bc03f83ab00060e9c180809d021610e419e400b8016334c66f80a31701001601682e500460c2c03e8003007e097c002809b02ea075c0a880ed03c2114431082011ec200941f08006805b00d4011c02d1cc600e4003815d16c202a41bd801102f2114403e802f0bf2135c0ae8307002e023401180ff049e1c0201cc5f900220d1c00e4031802e11146a7870100c603fa016c011005a35ec0d2800c805b2d8403e8011003a0dec0838027000e001400e801700561a94023402b85ca22cc10086f7012a187c0c44027800a0b9403f869502d9009618380a6803f0564004400b8016026400f8b7c80172dfc0058cd08013012c5ae8c37006231040df8c3f00ca009c6008051004a00b40138c010062310461b804b16ba30fc03286811b2a034c1ff8c3b037e386c3a880bd001201b42bd80b118860ec41d280da804b012c5ae8c37006231040df8c3f00ca00940158bbf187200241d28c430af602f43a88e1b1c6500c60258b5d004e30040288c3f00623124229820b1876013c069838d0e5e30e4342802b1c4500c661b804b16ba30fc01881ab0366309401c8083001630ec61c8f991ccd00e60258b5d186e00c40d98c250356133461f8afb0e9201541c68d8109ba30e4150802b0116311c25185a1098e17b41ea80668063012c5ae80310072013c0258b5d187e0e3461c808b188e183c05b4039809e012c16984fd00962d740138c0100a230fc01c8c3b071a30e4015808b005a311c3408d95019a0f540554055987e012c5ae80271802014461d83ff0171013e0258b5d009e30fa013cc3f00962d740138c39001600ac0338069187d009e0258b5d187e009c027c0990011009e0138c4100962d741c68031807230ea013c04b16ba1b0c0188751004e013a018c0570062012c5ae8c3f00ca0cdc26f8afb09ce12442478c4718860e7404483a30dd500c602584df097e12ec6128c4903ba00c2013c04b16ba009c06b404f8e3e386c0258b5d187e019426f802d009e2f4c02d80551875016e1d8806080af137c036804b80ae012c1c78c3b0726310425e805d00b630fa034c3db01ad012e61c805d00ae30fc0348c3b0096016e065805d0192015a025c057187201a41ca8c3b099230940e5804b1d92016a034c0570722310461f812b03e22fba033c0cd1ae6033a02ec3fb00b6002402b805d18760e441c783b1188230e462280b1092612e406c874f0e3a02d202ec05d187d015e61f8057187601ec0044057801230fc57d801f00ae30e42728c4080c3002405880b480bb0ffc0948c00807330fc0418c3f00ce00e40d5806901a100e661f803918020ffc0684039824a015461f8bef004e00b43408d9500ba00e462383dd0199017602a8bef004e00b433d8dcf018630fa01cc06700ee136404f8c3900720d2402e860f0cf6354c030848507f60342030c28705460182061cc0107fe030a06bc12517dd034602a80b9187d032e38a8d9501a502e606987291b9e030a055c07d1b09019e0338c3e813f0d2403b8329072d022e1ec8b110e123654066406987fe3004018871680cf082c62440618ea63092025c4c1099231143ae8c248037043415a80e2802f01f4030801b00fe000c08582ef005e22cc00b83010dea078c3548067033e012c0b68b39020e0dec0eb406791661bd43548b3d00ce05b200bc00300fa01840858017088600bc63d86f70d460bbc09a80e90dea1aa417f806902da2ce408386a680d3018403e80678022075a030c06110f2001a030c00300d2018429380fe80c301a400180ff00d201840338061002e1104179862d0f021b5440f81570ce61de436b81e1043615cc055808d01a20ee42a7857d1dc2) (ReplayFast.packedGroup 4 0x2c00b807d0dd2363c026807100120074131802100661844025816d009e0622010c00b000e005c5c38cdd182e00a403c80410cfa19fc35d871d02c2021402940138002007c0e2802503560cc4268800b002e01f400880130a0e00cc3748d8f06b62e1c666804d00e20024634866d007233da00fc00300020cc4005807d189e360400f80111dae16fc287401f8076005400dc04f01fd00560058007002a006c100820c802b07fc0058007069a031a009c00b002200cc00a40018006004c000800b011a024a000c013011a004c00280110efa1d0400b800b0012001c03e80c1000208240478e3b007a00b2000c00b000e01f40608013000a00443be8741002e0004063801f007e184c6658cbd1982008c1fe8127050204b2009c0050042011c00580330086004c2874021808e008400180ed009e0104013404780420044017c02f0082000c01b404180fa01fc020819e806f01f41e8802f0022002c003804f008e03140f580ff03da04e4159402f8022002c0038027009e011c00181eb01fe07b40c484510565009e03e8027005d008e00b8ccb181e0a442008022804301240108239006e00ec02780ec806f08e40058033061a001c00b807d002a00dc41d84a71dba0302010c00b009200cc00b8021002a00942538edd016d0126005800700fa)) (q (ReplayFast.packedGroup 3 0x40ae8045009e0412000c00f0076002c003807d000200340184001801200ec00b808d00022c6c186801b002e023418480011636002c003820100320552007c03b0016001c00b8167035e00ac0064009801e002c003807d007608e4060801502ba06bc0bc80ff060a044422887010a4e1de400486a91b02050c05985710775003e0018001002e004c00e801f1b0230ac3bf8c6f001d007e000800b000e005c5b68c93011e02ea00ec07d006e07e2009c00b000e01f406040098002002c003801703622db404784ad017633c2000c00500023624000800b006618441a340018026000400f81c50356000c19884d109be) (ReplayFast.packedGroup 0 0x4005800700fa000c0eb8151006a08040764001800a004401780090076))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23915 : (runProg 6 (evenMask 217) (s23915,get4 s23915 0) p23915).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5951 := (m.poolC false [63] [12, 60] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h24 h60 h64 h72 h76 h80 h92 h102 h103 h108 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u76 (R u72 Z808 72) 76) 80)
  have u96 := (R u80 (R u76 (R u72 Z820 72) 76) 80)
  have u112 := (R u80 (R u76 (R u72 Z821 72) 76) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u104 := (R u103 (R u102 (R u72 Z2060 72) 102) 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s23915 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4422,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1119 u24 24),Z5575,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2199,(R Z7308 u24 24),Z2199,Z2199⟩,(R u127 Z3037 127)⟩,⟨⟨(R (R Z166 u8 8) u12 12),(R Z4656 u112 112),(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨(R Z1357 u92 92),(R Z5739 u96 96),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u113 Z2513 113),Z7555,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3355⟩,⟨⟨(R u76 Z501 76),(R (R Z5261 u79 79) u96 96),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1556 29),Z6378,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2672,(R (R Z7704 u64 64) u92 92),Z2672,Z2672⟩,Z3620⟩,⟨⟨Z934,(R Z5426 u112 112),Z934,Z934⟩,⟨Z1833,(R (R Z6822 u24 24) u108 108),Z1833,Z1833⟩,Z2867,Z3877⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4469 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1167,(R Z5606 u96 96),Z1167,Z1167⟩,⟨(R (R Z2266 u12 12) u60 60),(R (R Z7376 u64 64) u104 104),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u14 Z264 14),(R (R Z4698 u60 60) u112 112),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1404,(R (R Z5780 u60 60) u112 112),Z1404,Z1404⟩,⟨(R u113 Z2549 113),(R Z7583 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3451⟩,⟨⟨(R u76 Z548 76),(R Z5296 u79 79),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6474 u24 24),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2736,(R (R Z7747 u64 64) u104 104),Z2736,Z2736⟩,Z3708⟩,⟨⟨Z983,(R (R Z5459 u96 96) u112 112),Z983,Z983⟩,⟨(R (R Z1894 u38 38) u39 39),(R Z6849 u108 108),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,(R u113 Z2921 113),(R Z4216 u79 79)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4527 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u72 Z1233 72),(R Z5653 u96 96),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u45 Z2335 45),(R Z7506 u24 24),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u127 Z3242 127)⟩,⟨⟨(R u72 Z332 72),(R (R Z5211 u79 79) u96 96),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1474 29),(R Z5855 u112 112),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2587 49),(R (R (R Z7636 u24 24) u92 92) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3496⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5342,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u102 Z1755 102),(R Z6634 u108 108),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2775,(R (R Z7816 u64 64) u104 104),Z2775,Z2775⟩,Z3763⟩,⟨⟨(R Z1011 u24 24),(R (R Z5500 u60 60) u112 112),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R (R (R Z2052 u8 8) u38 38) u39 39),(R Z6951 u104 104),(R (R (R Z2052 u8 8) u38 38) u39 39),(R (R (R Z2052 u8 8) u38 38) u39 39)⟩,Z2976,Z4258⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4562,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1299 93),(R (R Z5699 u60 60) u112 112),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z7524 u108 108),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3320⟩,⟨⟨(R u65 Z434 65),(R (R Z5232 u60 60) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1501 29),(R Z6027 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2647,(R (R Z7661 u24 24) u104 104),Z2647,Z2647⟩,Z3572⟩,⟨⟨Z904,(R Z5379 u60 60),Z904,Z904⟩,⟨Z1815,(R Z6798 u104 104),Z1815,Z1815⟩,(R u127 (R u103 Z2821 103) 127),Z3841⟩,⟨⟨(R u29 Z1044 29),(R (R Z5537 u96 96) u112 112),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2157,Z7093,Z2157,Z2157⟩,Z2996,(R Z4326 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4432,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1136,(R Z5584 u60 60),Z1136,Z1136⟩,⟨Z2229,Z7314,Z2229,Z2229⟩,(R u127 Z3044 127)⟩,⟨⟨(R u76 (R u72 Z178 72) 76),(R Z4663 u60 60),(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,⟨Z1362,(R (R (R Z5744 u60 60) u96 96) u112 112),Z1362,Z1362⟩,⟨(R u113 Z2519 113),(R (R Z7567 u24 24) u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3373⟩,⟨⟨Z524,(R (R (R Z5265 u60 60) u79 79) u96 96),Z524,Z524⟩,⟨(R u93 Z1590 93),(R Z6403 u24 24),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2676,(R (R Z7716 u92 92) u108 108),Z2676,Z2676⟩,Z3637⟩,⟨⟨Z943,Z5433,Z943,Z943⟩,⟨Z1837,(R Z6829 u92 92),Z1837,Z1837⟩,Z2877,Z3911⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4487,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1172 u24 24),Z5632,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u45 Z2300 45),Z7491,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u102 Z283 102),(R Z4722 u60 60),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1409 u92 92),(R Z5786 u60 60),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u113 Z2553 113),(R Z7596 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3456⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z5301 u79 79),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1712,(R Z6487 u24 24),Z1712,Z1712⟩,⟨(R Z2757 u38 38),(R Z7765 u64 64),(R Z2757 u38 38),(R Z2757 u38 38)⟩,Z3725⟩,⟨⟨Z988,(R Z5468 u112 112),Z988,Z988⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u104 104),(R (R Z6856 u104 104) u108 108),(R (R u102 (R Z1972 u101 101) 102) u104 104),(R (R u102 (R Z1972 u101 101) 102) u104 104)⟩,Z2946,(R Z4228 u79 79)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4533 u96 96) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u72 Z1243 72),(R (R Z5660 u60 60) u96 96),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u109 Z2361 109),(R Z7510 u24 24),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z5217 u79 79) u112 112),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1484 93),(R Z5864 u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2591 49),(R (R Z7640 u24 24) u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3506⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5353,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1765,Z6654,Z1765,Z1765⟩,⟨(R u102 Z2779 102),(R Z7847 u64 64),(R u102 Z2779 102),(R u102 Z2779 102)⟩,Z3774⟩,⟨⟨Z1022,(R Z5506 u60 60),Z1022,Z1022⟩,⟨(R u109 Z2115 109),(R Z7008 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2984,Z4274⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4570 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1315,(R Z5710 u96 96),Z1315,Z1315⟩,⟨(R u49 Z2494 49),(R Z7532 u108 108),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3325⟩,⟨⟨Z459,(R Z5240 u79 79),Z459,Z459⟩,⟨(R u29 Z1505 29),Z6115,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2653 u60 60),(R (R Z7665 u24 24) u104 104),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3586⟩,⟨⟨Z920,Z5404,Z920,Z920⟩,⟨Z1821,Z6803,Z1821,Z1821⟩,(R u127 Z2828 127),Z3849⟩,⟨⟨(R u93 Z1070 93),Z5544,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2171,(R Z7136 u64 64),Z2171,Z2171⟩,(R (R Z3020 u60 60) u63 63),(R Z4349 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4448,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1143,Z5594,Z1143,Z1143⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z7334 u24 24),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3083⟩,⟨⟨(R u72 Z186 72),(R Z4675 u112 112),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1368,(R (R Z5750 u60 60) u96 96),Z1368,Z1368⟩,⟨(R u49 Z2524 49),(R (R Z7571 u24 24) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3385⟩,⟨⟨Z531,(R (R Z5272 u79 79) u112 112),Z531,Z531⟩,⟨(R (R Z1628 u24 24) u64 64),Z6430,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2680,(R (R Z7729 u64 64) u92 92),Z2680,Z2680⟩,Z3644⟩,⟨⟨Z955,Z5441,Z955,Z955⟩,⟨Z1854,(R Z6834 u92 92),Z1854,Z1854⟩,(R Z2887 u104 104),(R Z4190 u79 79)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4506,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1181,Z5636,Z1181,Z1181⟩,⟨(R u109 Z2314 109),Z7496,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3195⟩,⟨⟨(R u102 Z292 102),(R (R Z5197 u79 79) u96 96),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1414,(R Z5843 u112 112),Z1414,Z1414⟩,⟨(R u113 Z2557 113),(R Z7612 u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3463⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5307 u60 60) u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1735 u38 38),(R (R Z6530 u64 64) u92 92),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2764,(R (R Z7775 u64 64) u104 104),Z2764,Z2764⟩,Z3733⟩,⟨⟨Z993,(R Z5489 u112 112),Z993,Z993⟩,⟨(R u103 Z2022 103),(R Z6863 u108 108),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2965,(R (R Z4236 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4541 u60 60) u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1255 29),Z5668,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2395 45),(R (R Z7515 u92 92) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u80 (R u72 Z387 72) 80),(R Z5222 u79 79),(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨(R u93 Z1489 93),(R Z5951 u64 64),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2605 113),(R (R Z7644 u24 24) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3527⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5363 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1789,Z6682,Z1789,Z1789⟩,Z2791,Z3799⟩,⟨⟨Z1034,Z5519,Z1034,Z1034⟩,⟨(R u109 Z2128 109),Z7082,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2988,Z4298⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4579 u60 60),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1322,(R (R Z5714 u60 60) u96 96),Z1322,Z1322⟩,⟨(R u49 Z2502 49),(R Z7541 u104 104),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3331⟩,⟨⟨(R u14 Z477 14),(R (R Z5244 u60 60) u79 79),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u29 Z1509 29),(R Z6186 u24 24),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2663,(R Z7673 u24 24),Z2663,Z2663⟩,Z3596⟩,⟨⟨Z924,(R Z5412 u60 60),Z924,Z924⟩,⟨Z1825,(R Z6811 u108 108),Z1825,Z1825⟩,(R u127 (R u103 Z2833 103) 127),Z3857⟩,⟨⟨(R u93 Z1083 93),Z5566,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z2183 u108 108),(R Z7204 u92 92),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3028,Z4373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4458 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1147,(R Z5602 u96 96),Z1147,Z1147⟩,⟨Z2243,(R (R Z7346 u92 92) u108 108),Z2243,Z2243⟩,(R (R Z3101 u92 92) u108 108)⟩,⟨⟨(R u1 Z201 1),Z4687,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1376,Z5772,Z1376,Z1376⟩,⟨(R u49 Z2528 49),(R (R Z7577 u24 24) u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3422⟩,⟨⟨(R u76 Z541 76),(R Z5292 u79 79),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z6458 u24 24),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2708 113),Z7735,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3661⟩,⟨⟨Z968,Z5452,Z968,Z968⟩,⟨(R Z1867 u104 104),(R Z6841 u108 108),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R Z2892 u104 104),(R Z4203 u79 79)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4514 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1198,(R (R Z5644 u60 60) u112 112),Z1198,Z1198⟩,⟨Z2329,(R Z7502 u24 24),Z2329,Z2329⟩,(R Z3206 u125 125)⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z5203 u79 79) u112 112),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R (R Z1437 u12 12) u60 60),Z5848,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u49 Z2576 49),(R Z7631 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3488⟩,⟨⟨Z742,(R Z5322 u112 112),Z742,Z742⟩,⟨(R u102 Z1750 102),Z6582,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2771,(R Z7795 u64 64),Z2771,Z2771⟩,Z3756⟩,⟨⟨Z1003,Z5495,Z1003,Z1003⟩,⟨(R (R (R u103 (R Z2027 u101 101) 103) u104 104) u111 111),(R Z6880 u64 64),(R (R (R u103 (R Z2027 u101 101) 103) u104 104) u111 111),(R (R (R u103 (R Z2027 u101 101) 103) u104 104) u111 111)⟩,(R Z2970 u60 60),(R Z4246 u79 79)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4546 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1286 93),Z5689,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2457 u16 16),(R Z7520 u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨(R u80 (R u72 Z396 72) 80),(R Z5228 u79 79),(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨(R u93 Z1494 93),(R Z5986 u92 92),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2615 113),(R (R Z7653 u24 24) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3538⟩,⟨⟨Z894,Z5375,Z894,Z894⟩,⟨(R u103 Z1798 103),(R Z6778 u64 64),(R u103 Z1798 103),(R u103 Z1798 103)⟩,Z2817,Z3823⟩,⟨⟨(R Z1039 u92 92),Z5530,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2150,Z7086,Z2150,Z2150⟩,Z2992,Z4313⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z4650,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1353,(R Z5734 u96 96),Z1353,Z1353⟩,⟨(R u113 Z2509 113),(R (R Z7545 u64 64) u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3341⟩,⟨⟨(R u76 Z489 76),(R Z5252 u79 79),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1535 93),Z6350,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2668,(R (R Z7687 u24 24) u64 64),Z2668,Z2668⟩,Z3616⟩,⟨⟨Z930,(R Z5420 u96 96),Z930,Z930⟩,⟨Z1829,(R Z6817 u64 64),Z1829,Z1829⟩,Z2846,Z3873⟩,⟨⟨Z1105,Z5570,Z1105,Z1105⟩,⟨(R Z2188 u108 108),(R (R Z7227 u24 24) u92 92),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u127 Z3032 127),Z4393⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4426 u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1122,(R Z5577 u112 112),Z1122,Z1122⟩,⟨Z2209,(R Z7309 u92 92),Z2209,Z2209⟩,(R u127 Z3038 127)⟩,⟨⟨(R (R Z167 u8 8) u12 12),Z4657,(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨Z1358,(R (R Z5740 u60 60) u96 96),Z1358,Z1358⟩,⟨(R u113 Z2514 113),(R Z7556 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3357⟩,⟨⟨Z505,(R (R Z5262 u79 79) u96 96),Z505,Z505⟩,⟨(R u29 Z1564 29),Z6382,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2673,(R (R (R Z7705 u92 92) u104 104) u108 108),Z2673,Z2673⟩,Z3632⟩,⟨⟨Z936,Z5427,Z936,Z936⟩,⟨Z1834,(R Z6823 u24 24),Z1834,Z1834⟩,Z2870,Z3878⟩⟩,⟨⟨⟨Z35,(R Z4470 u96 96),Z35,Z35⟩,⟨(R Z1169 u24 24),Z5610,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R Z2267 u12 12) u60 60),(R (R Z7382 u64 64) u108 108),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z4699 u60 60) u112 112),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1406,(R Z5781 u112 112),Z1406,Z1406⟩,⟨(R u113 Z2550 113),(R Z7585 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3452⟩,⟨⟨(R Z564 u79 79),(R (R Z5298 u79 79) u112 112),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6478 u24 24),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2745,(R Z7748 u108 108),Z2745,Z2745⟩,Z3710⟩,⟨⟨Z984,(R (R Z5461 u60 60) u96 96),Z984,Z984⟩,⟨(R u102 Z1967 102),Z6850,(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R u113 Z2927 113),(R Z4225 u79 79)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4528 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u72 Z1237 72),(R Z5656 u96 96),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z7507 u24 24),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,(R u127 Z3244 127)⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R Z5212 u79 79),(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u29 Z1476 29),(R Z5857 u60 60),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2588 49),(R (R Z7637 u24 24) u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3498⟩,⟨⟨(R Z750 u13 13),(R Z5347 u112 112),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u102 Z1756 102),(R Z6643 u108 108),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u102 Z2776 102),(R (R Z7826 u64 64) u108 108),(R u102 Z2776 102),(R u102 Z2776 102)⟩,Z3764⟩,⟨⟨(R Z1015 u24 24),(R Z5501 u112 112),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R (R (R Z2053 u8 8) u38 38) u39 39),(R Z6958 u64 64),(R (R (R Z2053 u8 8) u38 38) u39 39),(R (R (R Z2053 u8 8) u38 38) u39 39)⟩,Z2978,Z4262⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4564,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1307,(R Z5700 u112 112),Z1307,Z1307⟩,⟨(R u49 Z2490 49),Z7525,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3321⟩,⟨⟨(R u65 Z441 65),(R Z5233 u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1502 29),(R Z6054 u24 24),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2649 u60 60),(R (R Z7662 u24 24) u104 104),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3575⟩,⟨⟨Z906,Z5380,Z906,Z906⟩,⟨Z1818,(R Z6799 u108 108),Z1818,Z1818⟩,(R u127 Z2822 127),Z3843⟩,⟨⟨(R u29 Z1056 29),(R Z5538 u96 96),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z2158,(R Z7094 u64 64),Z2158,Z2158⟩,Z2997,Z4329⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4442,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1139,Z5588,Z1139,Z1139⟩,⟨Z2230,Z7318,Z2230,Z2230⟩,Z3049⟩,⟨⟨(R u76 Z181 76),Z4666,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1363,(R (R Z5745 u96 96) u112 112),Z1363,Z1363⟩,⟨(R u113 Z2521 113),(R Z7568 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3380⟩,⟨⟨Z525,(R (R Z5266 u79 79) u96 96),Z525,Z525⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z6406 u92 92),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨Z2677,(R (R (R Z7717 u64 64) u92 92) u108 108),Z2677,Z2677⟩,Z3639⟩,⟨⟨Z945,Z5436,Z945,Z945⟩,⟨Z1838,(R (R Z6831 u92 92) u104 104),Z1838,Z1838⟩,Z2879,Z3915⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4498,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1173 u24 24),(R Z5633 u112 112),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u45 Z2302 45),(R Z7493 u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u72 Z285 72),(R Z4723 u60 60),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R Z1410 u92 92),(R Z5838 u112 112),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u113 Z2554 113),(R Z7604 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3458⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z5303 u79 79) u112 112),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1727,(R (R Z6490 u24 24) u64 64),Z1727,Z1727⟩,⟨(R Z2759 u38 38),(R Z7767 u64 64),(R Z2759 u38 38),(R Z2759 u38 38)⟩,Z3726⟩,⟨⟨Z989,Z5469,Z989,Z989⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u104 104),(R Z6857 u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104)⟩,Z2952,(R Z4231 u79 79)⟩⟩,⟨⟨⟨Z87,(R (R Z4535 u96 96) u112 112),Z87,Z87⟩,⟨(R u72 Z1246 72),(R Z5661 u96 96),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R (R Z7511 u24 24) u64 64),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩,⟨⟨(R u72 Z382 72),(R Z5218 u79 79),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u93 Z1485 93),(R (R Z5866 u60 60) u112 112),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2602 113),(R (R Z7641 u24 24) u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3512⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5358 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1786 u39 39),(R Z6670 u64 64),(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u102 Z2780 102),Z3793⟩,⟨⟨Z1025,(R Z5510 u96 96),Z1025,Z1025⟩,⟨(R u109 Z2116 109),(R (R Z7015 u64 64) u104 104),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2985,Z4286⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4572 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1316,(R Z5711 u96 96),Z1316,Z1316⟩,⟨(R u49 Z2496 49),(R Z7538 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3326⟩,⟨⟨(R u14 Z465 14),(R Z5241 u79 79),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z6118,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R Z2654 u60 60),(R (R (R Z7666 u24 24) u64 64) u104 104),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3589⟩,⟨⟨Z921,(R Z5408 u112 112),Z921,Z921⟩,⟨Z1822,(R Z6805 u64 64),Z1822,Z1822⟩,(R u103 Z2829 103),Z3852⟩,⟨⟨(R u93 Z1076 93),(R Z5546 u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2179,(R (R Z7151 u64 64) u104 104),Z2179,Z2179⟩,(R (R Z3021 u60 60) u63 63),(R Z4351 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4449 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1144,(R Z5595 u60 60),Z1144,Z1144⟩,⟨(R (R Z2238 u108 108) u111 111),(R (R Z7336 u24 24) u108 108),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,Z3089⟩,⟨⟨(R u76 Z187 76),(R Z4676 u112 112),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1369,Z5768,Z1369,Z1369⟩,⟨(R u49 Z2525 49),(R Z7572 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3412⟩,⟨⟨(R Z533 u12 12),(R Z5273 u79 79),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6446 u64 64),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2682 49),(R (R Z7731 u64 64) u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3645⟩,⟨⟨Z959,(R Z5443 u96 96),Z959,Z959⟩,⟨Z1860,(R (R Z6838 u64 64) u92 92),Z1860,Z1860⟩,(R Z2889 u104 104),(R Z4198 u79 79)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4507,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1193,(R Z5638 u112 112),Z1193,Z1193⟩,⟨(R u109 Z2317 109),Z7499,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3196⟩,⟨⟨Z300,(R Z5198 u79 79),Z300,Z300⟩,⟨Z1415,(R (R Z5844 u60 60) u112 112),Z1415,Z1415⟩,⟨(R u113 Z2558 113),(R (R Z7617 u64 64) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3464⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z5308 u79 79),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1736,Z6550,Z1736,Z1736⟩,⟨(R u102 Z2768 102),(R Z7776 u108 108),(R u102 Z2768 102),(R u102 Z2768 102)⟩,Z3735⟩,⟨⟨Z997,(R Z5491 u60 60),Z997,Z997⟩,⟨(R (R (R u103 (R Z2024 u101 101) 103) u104 104) u111 111),(R (R Z6868 u64 64) u108 108),(R (R (R u103 (R Z2024 u101 101) 103) u104 104) u111 111),(R (R (R u103 (R Z2024 u101 101) 103) u104 104) u111 111)⟩,(R Z2967 u60 60),(R Z4239 u79 79)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4542 u60 60) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1260 29),(R Z5669 u60 60),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2440,(R Z7516 u92 92),Z2440,Z2440⟩,(R u127 Z3292 127)⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z5223 u79 79),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1490 93),Z5974,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2612 113),(R (R Z7645 u24 24) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3528⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5366 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1791 u39 39),(R Z6706 u64 64),(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z2794,Z3800⟩,⟨⟨(R Z1036 u92 92),(R Z5521 u96 96),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2133,(R Z7083 u24 24),Z2133,Z2133⟩,Z2989,(R Z4302 u60 60)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4580 u60 60),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1323,(R Z5715 u96 96),Z1323,Z1323⟩,⟨(R u49 Z2505 49),(R Z7542 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3335⟩,⟨⟨(R u14 Z478 14),(R Z5245 u79 79),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z6246 u24 24),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨Z2665,(R Z7674 u24 24),Z2665,Z2665⟩,Z3613⟩,⟨⟨Z925,Z5413,Z925,Z925⟩,⟨Z1826,Z6812,Z1826,Z1826⟩,Z2840,Z3861⟩,⟨⟨Z1091,(R Z5567 u112 112),Z1091,Z1091⟩,⟨(R Z2184 u108 108),(R Z7207 u104 104),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3029,(R Z4377 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4462,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1148,(R (R Z5603 u96 96) u112 112),Z1148,Z1148⟩,⟨Z2244,(R (R Z7352 u64 64) u92 92),Z2244,Z2244⟩,(R (R Z3102 u92 92) u108 108)⟩,⟨⟨(R Z244 u101 101),Z4688,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1380,(R Z5774 u112 112),Z1380,Z1380⟩,⟨(R u49 Z2530 49),(R Z7578 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3427⟩,⟨⟨(R u76 Z542 76),(R (R Z5293 u79 79) u112 112),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6462 u24 24) u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2720 113),(R Z7740 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3689⟩,⟨⟨Z969,(R Z5454 u96 96),Z969,Z969⟩,⟨(R Z1868 u108 108),Z6842,(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2893,(R Z4207 u79 79)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4516 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1200,(R Z5645 u112 112),Z1200,Z1200⟩,⟨(R u45 Z2330 45),(R Z7503 u24 24),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3207 u125 125)⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z5205 u60 60) u79 79),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u29 Z1468 29),(R Z5850 u60 60),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2577 49),(R (R Z7633 u24 24) u92 92),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3489⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5333,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u102 Z1751 102),(R Z6599 u64 64),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u102 Z2772 102),(R (R Z7797 u104 104) u108 108),(R u102 Z2772 102),(R u102 Z2772 102)⟩,Z3758⟩,⟨⟨Z1004,(R Z5496 u60 60),Z1004,Z1004⟩,⟨(R (R u103 (R Z2029 u101 101) 103) u111 111),(R Z6882 u64 64),(R (R u103 (R Z2029 u101 101) 103) u111 111),(R (R u103 (R Z2029 u101 101) 103) u111 111)⟩,(R Z2972 u60 60),(R Z4247 u79 79)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4547 u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1287 93),(R Z5690 u60 60),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7521 u64 64) u92 92),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3317⟩,⟨⟨(R (R u72 Z402 72) u104 104),(R Z5229 u79 79),(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨(R u93 Z1496 93),Z6006,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2616 113),(R Z7658 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3540⟩,⟨⟨Z895,Z5376,Z895,Z895⟩,⟨Z1800,Z6793,Z1800,Z1800⟩,(R u127 Z2818 127),Z3827⟩,⟨⟨(R Z1040 u92 92),(R Z5532 u96 96),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2151,(R Z7087 u104 104),Z2151,Z2151⟩,Z2993,Z4317⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z4652,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R Z1354 u92 92),(R (R Z5735 u60 60) u96 96),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u113 Z2510 113),(R Z7546 u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3351⟩,⟨⟨Z495,(R (R Z5253 u79 79) u112 112),Z495,Z495⟩,⟨Z1553,(R Z6354 u24 24),Z1553,Z1553⟩,⟨Z2669,(R Z7688 u92 92),Z2669,Z2669⟩,Z3617⟩,⟨⟨Z931,Z5421,Z931,Z931⟩,⟨Z1830,(R (R Z6818 u24 24) u92 92),Z1830,Z1830⟩,Z2852,Z3874⟩,⟨⟨Z1114,(R Z5572 u112 112),Z1114,Z1114⟩,⟨Z2189,(R (R Z7247 u64 64) u92 92),Z2189,Z2189⟩,Z3033,(R Z4403 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4429,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1133,(R (R Z5578 u60 60) u112 112),Z1133,Z1133⟩,⟨Z2210,Z7310,Z2210,Z2210⟩,(R u127 Z3042 127)⟩,⟨⟨(R u76 (R u72 Z172 72) 76),(R Z4661 u60 60),(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,⟨(R Z1359 u92 92),(R Z5741 u96 96),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u113 Z2515 113),(R Z7560 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3359⟩,⟨⟨(R Z510 u78 78),(R (R (R Z5263 u79 79) u96 96) u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1565 29),(R Z6398 u64 64),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2674,(R (R Z7707 u92 92) u104 104),Z2674,Z2674⟩,Z3633⟩,⟨⟨Z941,Z5429,Z941,Z941⟩,⟨Z1835,(R Z6826 u24 24),Z1835,Z1835⟩,Z2871,Z3879⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4474,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1170 u24 24),Z5613,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R (R Z2268 u12 12) u60 60),(R Z7489 u24 24),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u72 Z276 72),(R Z4702 u112 112),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R Z1407 u92 92),(R Z5783 u60 60),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u113 Z2551 113),(R Z7586 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3454⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z5299 u79 79),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6482 u24 24),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2747,(R (R Z7753 u64 64) u108 108),Z2747,Z2747⟩,Z3716⟩,⟨⟨Z985,(R Z5462 u96 96),Z985,Z985⟩,⟨(R u102 Z1969 102),Z6853,(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u113 Z2933 113),(R Z4226 u79 79)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4529 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u72 Z1239 72),(R (R Z5658 u96 96) u112 112),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z7508 u24 24),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,(R u127 Z3246 127)⟩,⟨⟨(R u103 (R u72 Z336 72) 103),(R Z5215 u79 79),(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u29 Z1477 29),Z5858,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2589 49),(R (R Z7638 u24 24) u92 92),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3503⟩,⟨⟨Z830,Z5348,Z830,Z830⟩,⟨(R u102 Z1757 102),(R (R Z6650 u64 64) u108 108),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u102 Z2777 102),(R (R Z7829 u64 64) u108 108),(R u102 Z2777 102),(R u102 Z2777 102)⟩,Z3765⟩,⟨⟨Z1019,(R Z5503 u60 60),Z1019,Z1019⟩,⟨(R u45 Z2084 45),(R (R Z6991 u64 64) u92 92),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2979,Z4266⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4565,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1309,Z5703,Z1309,Z1309⟩,⟨(R u49 Z2492 49),(R Z7530 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3323⟩,⟨⟨(R u65 Z447 65),(R (R Z5236 u79 79) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z6058 u92 92),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨Z2651,(R (R Z7663 u24 24) u104 104),Z2651,Z2651⟩,Z3581⟩,⟨⟨Z907,(R Z5398 u112 112),Z907,Z907⟩,⟨Z1819,Z6800,Z1819,Z1819⟩,(R u103 Z2823 103),Z3847⟩,⟨⟨(R u29 Z1057 29),(R (R Z5539 u60 60) u96 96),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z2159,(R (R Z7107 u24 24) u92 92),Z2159,Z2159⟩,Z2998,Z4330⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4445,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1140,Z5591,Z1140,Z1140⟩,⟨Z2235,(R Z7320 u24 24),Z2235,Z2235⟩,Z3079⟩,⟨⟨(R u76 (R u72 Z184 72) 76),Z4667,(R u76 (R u72 Z184 72) 76),(R u76 (R u72 Z184 72) 76)⟩,⟨Z1364,(R (R Z5747 u60 60) u96 96),Z1364,Z1364⟩,⟨Z2522,(R Z7569 u24 24),Z2522,Z2522⟩,Z3382⟩,⟨⟨Z529,(R Z5270 u79 79),Z529,Z529⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z6422 u108 108),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨Z2678,(R (R Z7722 u64 64) u92 92),Z2678,Z2678⟩,Z3641⟩,⟨⟨Z953,Z5437,Z953,Z953⟩,⟨Z1847,(R (R Z6832 u92 92) u108 108),Z1847,Z1847⟩,Z2881,Z3923⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4502 u60 60),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1174,Z5634,Z1174,Z1174⟩,⟨(R u45 Z2304 45),(R Z7494 u108 108),(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u102 (R u72 Z286 72) 102),(R Z4724 u60 60),(R u102 (R u72 Z286 72) 102),(R u102 (R u72 Z286 72) 102)⟩,⟨(R Z1411 u92 92),Z5839,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u113 Z2555 113),(R (R Z7605 u104 104) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3460⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R Z5304 u60 60) u79 79) u112 112),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R Z1733 u38 38),(R Z6510 u92 92),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2762,(R (R Z7769 u104 104) u108 108),Z2762,Z2762⟩,Z3729⟩,⟨⟨Z991,(R Z5470 u60 60),Z991,Z991⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u104 104),(R Z6858 u104 104),(R (R u102 (R Z1974 u101 101) 102) u104 104),(R (R u102 (R Z1974 u101 101) 102) u104 104)⟩,Z2953,(R Z4232 u79 79)⟩⟩,⟨⟨⟨Z88,(R (R Z4536 u96 96) u112 112),Z88,Z88⟩,⟨(R Z1249 u96 96),Z5666,(R Z1249 u96 96),(R Z1249 u96 96)⟩,⟨(R u45 Z2383 45),(R Z7512 u92 92),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z5219 u60 60) u79 79),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1486 93),(R Z5869 u60 60),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2603 113),(R (R (R Z7642 u24 24) u64 64) u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3517⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5359,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1787 u39 39),Z6674,(R Z1787 u39 39),(R Z1787 u39 39)⟩,Z2782,Z3794⟩,⟨⟨Z1028,(R Z5516 u112 112),Z1028,Z1028⟩,⟨(R u109 Z2121 109),Z7039,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2986,Z4290⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4577 u60 60),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1317,(R (R Z5712 u96 96) u112 112),Z1317,Z1317⟩,⟨(R u49 Z2497 49),(R (R Z7539 u104 104) u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3327⟩,⟨⟨(R u14 Z466 14),(R (R Z5242 u79 79) u112 112),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u29 Z1507 29),(R Z6122 u24 24),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2659,(R (R Z7671 u24 24) u108 108),Z2659,Z2659⟩,Z3591⟩,⟨⟨Z922,(R (R Z5409 u60 60) u112 112),Z922,Z922⟩,⟨Z1823,(R Z6806 u24 24),Z1823,Z1823⟩,(R u127 (R u103 Z2830 103) 127),Z3854⟩,⟨⟨(R u93 Z1077 93),(R Z5548 u60 60),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2180,Z7202,Z2180,Z2180⟩,(R Z3023 u60 60),Z4361⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4450 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1145,(R Z5598 u96 96),Z1145,Z1145⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z7341 u24 24),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,(R Z3099 u108 108)⟩,⟨⟨(R u1 Z195 1),(R Z4683 u60 60),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1370,(R Z5769 u112 112),Z1370,Z1370⟩,⟨(R u49 Z2526 49),(R Z7575 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3413⟩,⟨⟨(R Z534 u12 12),(R (R Z5274 u60 60) u79 79),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z6450 u24 24) u92 92),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2688 49),(R Z7733 u104 104),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3647⟩,⟨⟨Z960,Z5447,Z960,Z960⟩,⟨(R (R Z1865 u104 104) u108 108),Z6839,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,(R Z2890 u104 104),(R Z4199 u79 79)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4508,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1195,Z5639,Z1195,Z1195⟩,⟨(R u109 Z2324 109),(R Z7500 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3199⟩,⟨⟨Z314,(R Z5201 u79 79),Z314,Z314⟩,⟨Z1418,(R Z5845 u112 112),Z1418,Z1418⟩,⟨Z2574,(R Z7622 u64 64),Z2574,Z2574⟩,Z3465⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z5310 u60 60) u79 79),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R Z1737 u38 38),Z6563,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2769,(R (R Z7781 u64 64) u108 108),Z2769,Z2769⟩,Z3739⟩,⟨⟨Z998,Z5492,Z998,Z998⟩,⟨(R (R (R u103 (R Z2025 u101 101) 103) u104 104) u111 111),(R Z6873 u64 64),(R (R (R u103 (R Z2025 u101 101) 103) u104 104) u111 111),(R (R (R u103 (R Z2025 u101 101) 103) u104 104) u111 111)⟩,(R Z2968 u60 60),(R (R Z4242 u60 60) u79 79)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4543 u60 60) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1261 29),Z5670,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2446,(R Z7517 u92 92),Z2446,Z2446⟩,(R u127 Z3295 127)⟩,⟨⟨(R u72 Z391 72),(R (R Z5224 u79 79) u96 96),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u93 Z1491 93),Z5978,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2613 113),(R (R Z7651 u24 24) u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3531⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5368 u96 96) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 Z1796 103),(R Z6707 u64 64),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u127 Z2815 127),Z3810⟩,⟨⟨(R Z1037 u92 92),Z5525,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2136,(R Z7084 u92 92),Z2136,Z2136⟩,Z2990,Z4306⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4583,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1327,(R Z5732 u96 96),Z1327,Z1327⟩,⟨(R u113 Z2506 113),(R Z7543 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3337⟩,⟨⟨(R Z483 u12 12),(R (R Z5247 u79 79) u96 96),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1531 93),Z6274,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2666,(R Z7678 u24 24),Z2666,Z2666⟩,Z3614⟩,⟨⟨Z926,(R Z5415 u60 60),Z926,Z926⟩,⟨Z1827,Z6813,Z1827,Z1827⟩,Z2841,Z3866⟩,⟨⟨Z1095,Z5568,Z1095,Z1095⟩,⟨(R Z2185 u108 108),(R Z7215 u24 24),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u127 Z3030 127),(R Z4378 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4463,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1160,(R Z5604 u96 96),Z1160,Z1160⟩,⟨Z2247,(R Z7354 u104 104),Z2247,Z2247⟩,(R (R Z3103 u92 92) u108 108)⟩,⟨⟨Z247,(R Z4695 u112 112),Z247,Z247⟩,⟨Z1381,(R Z5776 u60 60),Z1381,Z1381⟩,⟨(R u49 Z2531 49),(R (R Z7581 u92 92) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3428⟩,⟨⟨(R u76 Z546 76),(R Z5294 u79 79),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6466 u24 24) u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2731 u101 101) u125 125),(R (R Z7741 u104 104) u108 108),(R (R Z2731 u101 101) u125 125),(R (R Z2731 u101 101) u125 125)⟩,Z3691⟩,⟨⟨Z970,(R Z5457 u96 96),Z970,Z970⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z6847 u64 64),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R u49 Z2895 49),(R (R Z4211 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4525 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1228,(R Z5647 u60 60),Z1228,Z1228⟩,⟨(R u45 Z2332 45),(R (R Z7504 u24 24) u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3208 u125 125)⟩,⟨⟨(R u72 Z329 72),(R Z5208 u79 79),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1472 29),(R Z5853 u112 112),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2578 49),(R (R Z7634 u24 24) u92 92),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3493⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z5335 u112 112),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1752,(R Z6610 u104 104),Z1752,Z1752⟩,⟨Z2773,(R (R Z7801 u104 104) u108 108),Z2773,Z2773⟩,Z3759⟩,⟨⟨Z1005,Z5497,Z1005,Z1005⟩,⟨Z2047,Z6887,Z2047,Z2047⟩,Z2973,(R Z4248 u79 79)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4548 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1292 93),(R Z5693 u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7522,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3318⟩,⟨⟨Z406,(R (R Z5230 u79 79) u112 112),Z406,Z406⟩,⟨(R (R u93 Z1499 93) u125 125),Z6010,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u113 Z2617 113),(R (R Z7659 u24 24) u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3542⟩,⟨⟨Z900,(R Z5377 u112 112),Z900,Z900⟩,⟨(R u103 Z1808 103),(R Z6794 u24 24),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u103 Z2819 103),Z3829⟩,⟨⟨(R Z1041 u92 92),(R Z5535 u96 96),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2152,(R Z7088 u108 108),Z2152,Z2152⟩,Z2994,Z4322⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4654 u112 112),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1355 u92 92),(R Z5736 u96 96),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u113 Z2511 113),(R Z7550 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3352⟩,⟨⟨(R u76 Z499 76),(R (R Z5255 u60 60) u79 79),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1554 29),(R Z6358 u92 92),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2670,(R Z7694 u92 92),Z2670,Z2670⟩,Z3618⟩,⟨⟨Z932,Z5424,Z932,Z932⟩,⟨Z1831,(R Z6819 u24 24),Z1831,Z1831⟩,(R (R Z2862 u24 24) u64 64),Z3875⟩,⟨⟨(R Z1116 u24 24),Z5573,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2197,(R (R Z7277 u64 64) u108 108),Z2197,Z2197⟩,Z3034,(R Z4409 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4430,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1134,(R Z5579 u112 112),Z1134,Z1134⟩,⟨Z2211,(R Z7312 u104 104),Z2211,Z2211⟩,(R u127 Z3043 127)⟩,⟨⟨(R u76 Z175 76),(R Z4662 u60 60),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1360,(R (R Z5743 u96 96) u112 112),Z1360,Z1360⟩,⟨(R u113 Z2517 113),(R Z7565 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3372⟩,⟨⟨Z512,(R (R Z5264 u79 79) u96 96),Z512,Z512⟩,⟨(R u29 Z1567 29),(R Z6402 u24 24),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2675,(R (R (R Z7711 u64 64) u92 92) u104 104),Z2675,Z2675⟩,Z3635⟩,⟨⟨Z942,(R Z5432 u96 96),Z942,Z942⟩,⟨Z1836,(R (R Z6828 u24 24) u64 64),Z1836,Z1836⟩,Z2873,Z3881⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4486,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1171 u24 24),Z5615,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u45 Z2297 45),(R Z7490 u92 92),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3158⟩,⟨⟨(R u102 (R u72 Z277 72) 102),(R Z4703 u112 112),(R u102 (R u72 Z277 72) 102),(R u102 (R u72 Z277 72) 102)⟩,⟨(R Z1408 u92 92),Z5784,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u113 Z2552 113),(R (R Z7587 u64 64) u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3455⟩,⟨⟨(R u76 Z593 76),(R (R Z5300 u60 60) u79 79),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6486 u24 24),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2749,(R Z7762 u64 64),Z2749,Z2749⟩,Z3724⟩,⟨⟨Z986,Z5467,Z986,Z986⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u104 104),(R Z6855 u64 64),(R (R u102 (R Z1971 u101 101) 102) u104 104),(R (R u102 (R Z1971 u101 101) 102) u104 104)⟩,(R Z2942 u125 125),(R Z4227 u79 79)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4532 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1240,(R Z5659 u96 96),Z1240,Z1240⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z7509 u24 24),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩,⟨⟨(R u72 Z380 72),(R Z5216 u79 79),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z5863 u60 60) u112 112),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u49 Z2590 49),(R (R Z7639 u24 24) u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3505⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5349 u60 60),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1762,(R (R Z6651 u64 64) u108 108),Z1762,Z1762⟩,⟨Z2778,(R (R Z7831 u64 64) u108 108),Z2778,Z2778⟩,Z3773⟩,⟨⟨Z1021,Z5504,Z1021,Z1021⟩,⟨(R u109 Z2110 109),(R Z7000 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2983,(R Z4270 u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4568,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1311,(R Z5705 u60 60),Z1311,Z1311⟩,⟨(R u49 Z2493 49),(R Z7531 u104 104),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3324⟩,⟨⟨Z455,(R Z5237 u79 79),Z455,Z455⟩,⟨(R u29 Z1504 29),Z6082,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2652 u60 60),(R (R Z7664 u24 24) u104 104),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3582⟩,⟨⟨Z908,Z5399,Z908,Z908⟩,⟨Z1820,Z6801,Z1820,Z1820⟩,(R u127 (R u103 Z2827 103) 127),Z3848⟩,⟨⟨Z1065,(R Z5540 u96 96),Z1065,Z1065⟩,⟨Z2170,(R (R Z7127 u64 64) u92 92),Z2170,Z2170⟩,Z2999,Z4341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4446,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1142,(R Z5593 u112 112),Z1142,Z1142⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R Z7332 u24 24) u92 92),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,Z3080⟩,⟨⟨(R u76 (R u72 Z185 72) 76),Z4668,(R u76 (R u72 Z185 72) 76),(R u76 (R u72 Z185 72) 76)⟩,⟨Z1366,(R Z5748 u96 96),Z1366,Z1366⟩,⟨(R u49 Z2523 49),(R (R Z7570 u24 24) u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3384⟩,⟨⟨Z530,(R Z5271 u79 79),Z530,Z530⟩,⟨(R (R Z1627 u16 16) u24 24),Z6426,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2679,(R (R Z7726 u64 64) u92 92),Z2679,Z2679⟩,Z3642⟩,⟨⟨Z954,(R Z5438 u112 112),Z954,Z954⟩,⟨Z1848,(R Z6833 u92 92),Z1848,Z1848⟩,Z2884,Z3947⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4503 u60 60),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1180,(R Z5635 u60 60),Z1180,Z1180⟩,⟨(R u45 (R Z2312 u13 13) 45),Z7495,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3183⟩,⟨⟨(R u102 (R u72 Z289 72) 102),(R Z5194 u79 79),(R u102 (R u72 Z289 72) 102),(R u102 (R u72 Z289 72) 102)⟩,⟨Z1412,Z5841,Z1412,Z1412⟩,⟨(R u113 Z2556 113),(R (R Z7611 u64 64) u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3462⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5305 u79 79) u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1734 u38 38),(R Z6514 u92 92),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u102 Z2763 102),(R Z7770 u104 104),(R u102 Z2763 102),(R u102 Z2763 102)⟩,Z3732⟩,⟨⟨Z992,Z5471,Z992,Z992⟩,⟨(R u102 (R Z1975 u101 101) 102),(R (R Z6862 u64 64) u104 104),(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,Z2964,(R (R Z4235 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4538 u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1254,(R Z5667 u112 112),Z1254,Z1254⟩,⟨(R u45 Z2386 45),(R (R Z7514 u92 92) u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨(R u72 Z385 72),(R Z5220 u79 79),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u93 Z1487 93),Z5935,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2604 113),(R Z7643 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3521⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5360 u60 60),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1788 u39 39),Z6678,(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2787,Z3795⟩,⟨⟨Z1031,(R Z5518 u60 60),Z1031,Z1031⟩,⟨(R u109 Z2122 109),Z7054,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2987,(R Z4294 u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4578 u60 60),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1321,(R Z5713 u96 96),Z1321,Z1321⟩,⟨(R u49 Z2499 49),(R Z7540 u104 104),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3328⟩,⟨⟨(R u14 Z476 14),(R Z5243 u79 79),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z6150,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2662,(R (R (R Z7672 u24 24) u64 64) u108 108),Z2662,Z2662⟩,Z3595⟩,⟨⟨Z923,(R Z5410 u112 112),Z923,Z923⟩,⟨Z1824,(R Z6807 u92 92),Z1824,Z1824⟩,(R u127 Z2831 127),Z3856⟩,⟨⟨(R u93 Z1082 93),Z5549,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2182,(R Z7203 u24 24),Z2182,Z2182⟩,(R u127 Z3026 127),Z4369⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4451 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1146,(R Z5601 u96 96),Z1146,Z1146⟩,⟨(R Z2241 u111 111),(R (R Z7342 u24 24) u64 64),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R Z3100 u92 92)⟩,⟨⟨(R u1 Z200 1),Z4686,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1374,Z5770,Z1374,Z1374⟩,⟨(R u49 Z2527 49),(R Z7576 u24 24),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3417⟩,⟨⟨(R Z536 u12 12),(R Z5275 u79 79),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z6454 u24 24),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2693 49),(R Z7734 u108 108),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3651⟩,⟨⟨Z967,(R Z5449 u112 112),Z967,Z967⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z6840 u104 104),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R Z2891 u104 104),(R Z4202 u79 79)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4513 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1196,(R Z5643 u112 112),Z1196,Z1196⟩,⟨(R (R (R u109 (R Z2328 u101 101) 109) u111 111) u125 125),(R (R Z7501 u24 24) u92 92),(R (R (R u109 (R Z2328 u101 101) 109) u111 111) u125 125),(R (R (R u109 (R Z2328 u101 101) 109) u111 111) u125 125)⟩,(R Z3205 u125 125)⟩,⟨⟨Z317,(R Z5202 u79 79),Z317,Z317⟩,⟨Z1424,(R Z5847 u60 60),Z1424,Z1424⟩,⟨Z2575,(R Z7626 u64 64),Z2575,Z2575⟩,Z3467⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z5314,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u102 Z1749 102),(R Z6567 u64 64),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u102 Z2770 102),(R Z7790 u64 64),(R u102 Z2770 102),(R u102 Z2770 102)⟩,Z3741⟩,⟨⟨Z999,(R Z5494 u112 112),Z999,Z999⟩,⟨(R (R u103 (R Z2026 u101 101) 103) u104 104),(R Z6877 u64 64),(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104)⟩,(R Z2969 u60 60),(R (R Z4243 u60 60) u79 79)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4545 u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1281 93),(R Z5688 u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2456 u64 64),(R Z7519 u92 92),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3301⟩,⟨⟨(R u80 (R u72 Z393 72) 80),(R Z5225 u79 79),(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨(R u93 Z1493 93),(R Z5982 u24 24),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2614 113),(R (R Z7652 u24 24) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3536⟩,⟨⟨Z883,(R Z5369 u96 96),Z883,Z883⟩,⟨(R u103 Z1797 103),(R Z6752 u24 24),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u103 Z2816 103),Z3813⟩,⟨⟨Z1038,(R Z5527 u112 112),Z1038,Z1038⟩,⟨Z2140,Z7085,Z2140,Z2140⟩,Z2991,Z4308⟩⟩,⟨⟨⟨Z141,Z4584,Z141,Z141⟩,⟨Z1328,(R (R Z5733 u96 96) u112 112),Z1328,Z1328⟩,⟨(R u113 Z2508 113),(R Z7544 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3339⟩,⟨⟨(R u76 Z488 76),(R Z5251 u79 79),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1533 93),(R Z6290 u64 64),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2667,(R (R Z7686 u24 24) u64 64),Z2667,Z2667⟩,Z3615⟩,⟨⟨Z927,Z5419,Z927,Z927⟩,⟨Z1828,Z6815,Z1828,Z1828⟩,Z2843,Z3868⟩,⟨⟨Z1101,(R Z5569 u60 60),Z1101,Z1101⟩,⟨(R Z2186 u108 108),(R Z7216 u92 92),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u127 Z3031 127),Z4382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4464,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1165,(R (R Z5605 u60 60) u96 96),Z1165,Z1165⟩,⟨Z2253,(R Z7361 u64 64),Z2253,Z2253⟩,(R (R Z3104 u92 92) u108 108)⟩,⟨⟨(R u14 Z255 14),(R (R Z4697 u60 60) u112 112),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1383,Z5777,Z1383,Z1383⟩,⟨(R u49 Z2532 49),(R Z7582 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3430⟩,⟨⟨(R u76 Z547 76),(R (R Z5295 u60 60) u79 79),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6470 u24 24),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2734,(R Z7742 u104 104),Z2734,Z2734⟩,Z3694⟩,⟨⟨Z979,(R Z5458 u96 96),Z979,Z979⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z6848 u104 104),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,Z2916,(R Z4215 u79 79)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4526 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u72 Z1230 72),Z5648,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z7505 u24 24) u108 108),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,(R Z3209 u125 125)⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R Z5209 u79 79),(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u29 Z1473 29),(R (R Z5854 u60 60) u112 112),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2579 49),(R (R (R Z7635 u24 24) u92 92) u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3495⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5338,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1753,(R (R Z6626 u64 64) u104 104),Z1753,Z1753⟩,⟨(R u102 Z2774 102),(R (R (R Z7802 u64 64) u104 104) u108 108),(R u102 Z2774 102),(R u102 Z2774 102)⟩,Z3762⟩,⟨⟨Z1009,(R Z5499 u112 112),Z1009,Z1009⟩,⟨(R (R Z2051 u38 38) u39 39),(R Z6947 u24 24),(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,Z2975,Z4254⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4561,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1293 93),(R Z5698 u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7523 u104 104),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3319⟩,⟨⟨(R u1 Z408 1),(R Z5231 u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1500,(R Z6026 u64 64),Z1500,Z1500⟩,⟨Z2628,(R (R (R Z7660 u24 24) u104 104) u108 108),Z2628,Z2628⟩,Z3566⟩,⟨⟨Z901,Z5378,Z901,Z901⟩,⟨(R u103 Z1809 103),(R Z6795 u92 92),(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2820,Z3830⟩,⟨⟨Z1042,(R Z5536 u96 96),Z1042,Z1042⟩,⟨Z2156,Z7089,Z2156,Z2156⟩,Z2995,(R Z4325 u96 96)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4655 u112 112),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1356 u92 92),(R (R Z5738 u96 96) u112 112),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u113 Z2512 113),(R (R Z7551 u64 64) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3353⟩,⟨⟨(R u76 Z500 76),(R (R Z5258 u79 79) u96 96),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1555 29),(R Z6370 u104 104),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2671,(R (R Z7696 u64 64) u92 92),Z2671,Z2671⟩,Z3619⟩,⟨⟨Z933,Z5425,Z933,Z933⟩,⟨Z1832,(R (R Z6821 u24 24) u104 104),Z1832,Z1832⟩,(R (R Z2866 u24 24) u64 64),Z3876⟩,⟨⟨(R Z1117 u24 24),(R Z5574 u60 60),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2198,Z7307,Z2198,Z2198⟩,Z3035,Z4413⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23915 ok23915)
