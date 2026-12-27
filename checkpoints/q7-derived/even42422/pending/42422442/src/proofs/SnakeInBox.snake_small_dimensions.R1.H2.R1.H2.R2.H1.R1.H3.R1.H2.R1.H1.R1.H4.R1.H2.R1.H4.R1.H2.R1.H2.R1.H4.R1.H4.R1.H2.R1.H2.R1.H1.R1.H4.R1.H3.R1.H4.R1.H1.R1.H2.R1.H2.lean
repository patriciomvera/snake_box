import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s29448 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506477) (lf 57349) (lf 57349)) (node (lf 121508719730829) (lf 6715398548333900709904) (lf 121508719730829) (lf 121508719730829)) (node (lf 12953575607) (lf 1144037463540351072) (lf 12953575607) (lf 12953575607)) (node (lf 1925315) (lf 9076536752677232869390) (lf 1925315) (lf 1925315))) (node (node (lf 1188963496839159812) (lf 3539291) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 12349391012) (lf 7527082313574408159256) (lf 12349391012) (lf 12349391012)) (node (lf 15772246155) (lf 1153059502846640142) (lf 15772246155) (lf 15772246155)) (node (lf 15906676941) (lf 9445624786226239815748) (lf 15906676941) (lf 15906676941))) (node (node (lf 9731956871) (lf 878296495538143256) (lf 9731956871) (lf 9731956871)) (node (lf 12148170899) (lf 918839887569453084) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 1130534360702631992) (lf 14295916691) (lf 14295916691)) (lf 69826975031351)) (node (node (lf 117110136316053) (lf 112163071557699) (lf 117110136316053) (lf 117110136316053)) (node (lf 171527639580696) (lf 954868685796442158) (lf 171527639580696) (lf 171527639580696)) (node (lf 1810525) (lf 8707502790911056789516) (lf 1810525) (lf 1810525)) (lf 1729453183866994784))) (node (node (node (lf 1597587) (lf 3506487) (lf 1597587) (lf 1597587)) (node (lf 6509797393) (lf 963875883037933584) (lf 6509797393) (lf 6509797393)) (node (lf 565315) (lf 9372081013107238862932) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 828743699055116308) (lf 15906676933) (lf 15906676933))) (node (node (lf 1138699) (lf 3309933) (lf 1138699) (lf 1138699)) (node (lf 33538393350181) (lf 1135012669415194648) (lf 33538393350181) (lf 33538393350181)) (node (lf 130306155323589) (lf 137998776008726) (lf 130306155323589) (lf 130306155323589)) (lf 17114718439)) (node (node (lf 1140957193) (lf 1134990677303123992) (lf 1140957193) (lf 1140957193)) (node (lf 93091568025198314593337380) (lf 9371864809538799108124) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134705007206597) (lf 1130534361642156102) (lf 134705007206597) (lf 134705007206597)) (lf 16577896633)) (node (node (lf 10256777027746147745798) (lf 116561655652436) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1515701) (lf 954868686199095348) (lf 1515701) (lf 1515701)) (node (lf 16980353237) (lf 7674584201973245181964) (lf 16980353237) (lf 16980353237)) (lf 141304224555201))) (node (node (node (lf 10000375941) (lf 3162439) (lf 10000375941) (lf 10000375941)) (node (lf 10773348927598900822020) (lf 8265105194513416765456) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 117111478853765) (lf 1130533257969762312) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911047) (lf 90166933192740) (lf 16040911047) (lf 16040911047))) (node (node (lf 42334217805837) (lf 3416479) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062952877763674252) (lf 9298122867041077215256) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7449747471) (lf 137999715991588) (lf 7449747471) (lf 7449747471)) (lf 7986896947)) (node (node (lf 936828446616682632) (lf 963856087936163868) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9002857884217955877012) (lf 9297969755648862617644) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 118211661586583) (lf 1130534364192292972) (lf 118211661586583) (lf 118211661586583)) (lf 2056435)) (node (node (lf 1253401) (lf 1144030862041055299) (lf 1253401) (lf 1253401)) (node (lf 1548467) (lf 1135012671428460598) (lf 1548467) (lf 1548467)) (node (lf 17114587351) (lf 1107962482066325516) (lf 17114587351) (lf 17114587351)) (lf 3211529))) (node (node (node (lf 4765048839) (lf 3424597) (lf 4765048839) (lf 4765048839)) (node (lf 10847144907794593103878) (lf 900814493674995736) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8486466154191170060422) (lf 1130534357749841932) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726059) (lf 9076734923155465437220) (lf 15906726059) (lf 15906726059))) (node (node (lf 95118293049477) (lf 878287698908119056) (lf 95118293049477) (lf 95118293049477)) (node (lf 131403384938639) (lf 900815593455075356) (lf 131403384938639) (lf 131403384938639)) (node (lf 123709085556937) (lf 1153059504457252902) (lf 123709085556937) (lf 123709085556937)) (lf 139104664576213)) (node (node (lf 46731190542357) (lf 105564793757742) (lf 46731190542357) (lf 46731190542357)) (node (lf 100617327796375) (lf 9298077842039919706156) (lf 100617327796375) (lf 100617327796375)) (node (lf 189122443116568) (lf 630578721601978376) (lf 189122443116568) (lf 189122443116568)) (lf 9335178535360133824700)) (node (node (lf 84122774184073) (lf 6420169578360718196752) (lf 84122774184073) (lf 84122774184073)) (node (lf 8389107741) (lf 123158725656672) (lf 8389107741) (lf 8389107741)) (node (lf 140752589652176) (lf 1098955282677825548) (lf 140752589652176) (lf 140752589652176)) (lf 3522845)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440943) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 120958896808076) (lf 8264925050528321617936) (lf 120958896808076) (lf 120958896808076)) (node (lf 12819292335) (lf 1135023667752697940) (lf 12819292335) (lf 12819292335)) (node (lf 1876069) (lf 936826793187737614) (lf 1876069) (lf 1876069))) (node (node (lf 110511187370119) (lf 3195235) (lf 110511187370119) (lf 110511187370119)) (node (lf 1400875) (lf 9297969744653746339864) (lf 1400875) (lf 1400875)) (node (lf 59928820162629) (lf 1130504671472320532) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906480301) (lf 1153035862406922320) (lf 15906480301) (lf 15906480301))) (node (node (lf 11745222791) (lf 878301993096364056) (lf 11745222791) (lf 11745222791)) (node (lf 16308920467) (lf 1135012669683630108) (lf 16308920467) (lf 16308920467)) (node (lf 1744981) (lf 1130512371275055172) (lf 1744981) (lf 1744981)) (lf 16577880279)) (node (node (lf 117110136283269) (lf 117660629778467) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107974297) (lf 1144019870146347054) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510321693) (lf 7674512144379207122956) (lf 6510321693) (lf 6510321693)) (lf 141304359002305))) (node (node (node (lf 1409359877) (lf 3391803) (lf 1409359877) (lf 1409359877)) (node (lf 303139) (lf 918844284810657808) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 1130480481410842632) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 738672805482364950) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624254603) (lf 3473779) (lf 13624254603) (lf 13624254603)) (node (lf 59926403915789) (lf 963880281621315608) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793800333) (lf 137998776467478) (lf 121509793800333) (lf 121509793800333)) (lf 1144045712696983726)) (node (node (lf 5435957261) (lf 878296495806578716) (lf 5435957261) (lf 5435957261)) (node (lf 99517816152213) (lf 8265105201110486532124) (lf 99517816152213) (lf 99517816152213)) (node (lf 990909030104334484) (lf 1153059506604736582) (lf 990909030104334484) (lf 990909030104334484)) (lf 140753999134904)) (node (node (lf 118207768879251) (lf 123158725681248) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953526425) (lf 1144019870549000244) (lf 12953526425) (lf 12953526425)) (node (lf 16980353181) (lf 6789149493632830849036) (lf 16980353181) (lf 16980353181)) (lf 17248821441))) (node (node (node (lf 13221666949) (lf 3375437) (lf 13221666949) (lf 13221666949)) (node (lf 12148056197) (lf 6346382606463792283672) (lf 12148056197) (lf 12148056197)) (node (lf 8412634141899923931268) (lf 1153059502443986952) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15503777959) (lf 1153011673150652452) (lf 15503777959) (lf 15503777959))) (node (node (lf 86321394720907) (lf 3539325) (lf 86321394720907) (lf 86321394720907)) (node (lf 26941189349415) (lf 6641602571436743295004) (lf 26941189349415) (lf 26941189349415)) (node (lf 7449665551) (lf 1130538757407031332) (lf 7449665551) (lf 7449665551)) (lf 16443662515)) (node (node (lf 1204243) (lf 1144000075715338268) (lf 1204243) (lf 1204243)) (node (lf 65424767508519) (lf 9297978762848117375020) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108007568553951430) (lf 1130538762373087342) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 70926889558109)) (node (node (lf 204823) (lf 1135030259721961539) (lf 204823) (lf 204823)) (node (lf 1564843) (lf 963880283634581558) (lf 1564843) (lf 1564843)) (node (lf 794719) (lf 7305793435686459179020) (lf 794719) (lf 794719)) (lf 3244301))) (node (node (node (lf 11208302727) (lf 3473751) (lf 11208302727) (lf 11208302727)) (node (lf 15503581351) (lf 9297933715856727310360) (lf 15503581351) (lf 15503581351)) (node (lf 114912455614601) (lf 1153059502712422412) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941613) (lf 91266444820518) (lf 1941613) (lf 1941613))) (node (node (lf 6346382602072256233604) (lf 105562780491792) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1071961176664260750) (lf 9297942725255005323292) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14027432081) (lf 138002668585008) (lf 14027432081) (lf 14027432081)) (lf 16980549813)) (node (node (lf 83418980840614172431630340) (lf 105565196410932) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135802505322663) (lf 9371909854331165917228) (lf 135802505322663) (lf 135802505322663)) (node (lf 104576584825608356753915930) (lf 738665108900970504) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 115457138711704186634747998)) (node (node (lf 828746454143238280) (lf 7526974222785304559632) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16980123837) (lf 963882483328925772) (lf 16980123837) (lf 16980123837)) (node (lf 942187) (lf 666610813397794830) (lf 942187) (lf 942187)) (lf 3227941)))) (node (node (node (node (lf 1335429) (lf 3244337) (lf 1335429) (lf 1335429)) (node (lf 14966841487) (lf 7896017190651223769104) (lf 14966841487) (lf 14966841487)) (node (lf 17114325167) (lf 1144031966519083094) (lf 17114325167) (lf 17114325167)) (node (lf 7047258149) (lf 7674737325460087685134) (lf 7047258149) (lf 7047258149))) (node (node (lf 10268778629) (lf 3211625) (lf 10268778629) (lf 10268778629)) (node (lf 11745468587) (lf 7527091320773662916632) (lf 11745468587) (lf 11745468587)) (node (lf 59928551661581) (lf 1130533258775068692) (lf 59928551661581) (lf 59928551661581)) (lf 9298226494919463764140)) (node (node (lf 1140973581) (lf 109961363873816) (lf 1140973581) (lf 1140973581)) (node (lf 64324987412517) (lf 963880281889751068) (lf 64324987412517) (lf 64324987412517)) (node (lf 6241820741) (lf 1130534361507938372) (lf 6241820741) (lf 6241820741)) (lf 17114783927)) (node (node (lf 7822230218758660702340) (lf 123158188548192) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953526455) (lf 7896161322331974303790) (lf 12953526455) (lf 12953526455)) (node (lf 8389369933) (lf 675616913140924428) (lf 8389369933) (lf 8389369933)) (lf 17249067233))) (node (node (node (lf 4630618117) (lf 3350935) (lf 4630618117) (lf 4630618117)) (node (lf 1351843) (lf 7822338300747308433424) (lf 1351843) (lf 1351843)) (node (lf 1613893) (lf 1130493675550572552) (lf 1613893) (lf 1613893)) (node (lf 7986815079) (lf 747687701318516772) (lf 7986815079) (lf 7986815079))) (node (node (lf 1155085) (lf 3277175) (lf 1155085) (lf 1155085)) (node (lf 130303739125925) (lf 7896125281440327368728) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707800064226900869260) (lf 1130538756467507222) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 17248919761)) (node (node (lf 44533509398537) (lf 105563585798172) (lf 44533509398537) (lf 44533509398537)) (node (lf 134702591025317) (lf 864786797509853228) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269653250196) (lf 1130537660848177232) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 17181868216)) (node (node (lf 100615582834823) (lf 1008918473160097859) (lf 100615582834823) (lf 100615582834823)) (node (lf 499739) (lf 9298077846437966217268) (lf 499739) (lf 499739)) (node (lf 794719) (lf 9445480640251838119948) (lf 794719) (lf 794719)) (lf 3293443))) (node (node (node (lf 1543577607) (lf 3539277) (lf 1543577607) (lf 1543577607)) (node (lf 125906229502117) (lf 7526974227183351070744) (lf 125906229502117) (lf 125906229502117)) (node (lf 6912925767) (lf 1130504670935449612) (lf 6912925767) (lf 6912925767)) (node (lf 197919140266084) (lf 7674728330355460833316) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 112710479093899) (lf 3441023) (lf 112710479093899) (lf 112710479093899)) (node (lf 61026184060943) (lf 7822194192156302082076) (lf 61026184060943) (lf 61026184060943)) (node (lf 12322920488879407022094) (lf 1130511269750145062) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 2007157)) (node (node (lf 12013707411) (lf 105564659540012) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 963875884916981804) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108007568553853078) (lf 1153059509691744372) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 114852675792889672121417788)) (node (node (lf 3825410069) (lf 6641512492847125954576) (lf 3825410069) (lf 3825410069)) (node (lf 2056363) (lf 7896125297933001785398) (lf 2056363) (lf 2056363)) (node (lf 794705) (lf 7674737324360576057356) (lf 794705) (lf 794705)) (lf 3162391))) (node (node (node (lf 13355835527) (lf 3277145) (lf 13355835527) (lf 13355835527)) (node (lf 127005875364007) (lf 900815593186639896) (lf 127005875364007) (lf 127005875364007)) (node (lf 110514207752328) (lf 1130494775464869902) (lf 110514207752328) (lf 110514207752328)) (node (lf 68726792233005) (lf 107759119401008) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7527046286980775231620) (lf 963849490866397200) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1369121227842879504) (lf 7896017197248293535772) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1008921229187940496) (lf 138005084799024) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 139104664461525)) (node (node (lf 99516339626131) (lf 1008905279020490804) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651925158) (lf 8264952088618760306734) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056413) (lf 9445669789237164769288) (lf 2056413) (lf 2056413)) (lf 141304358953199)) (node (node (lf 101165338640520) (lf 9297861653864642740240) (lf 101165338640520) (lf 101165338640520)) (node (lf 12684992669) (lf 963886881375436884) (lf 12684992669) (lf 12684992669)) (node (lf 1990885) (lf 738668407435853838) (lf 1990885) (lf 1990885)) (lf 3162407)))) (node (node (node (node (lf 1204363) (lf 3506485) (lf 1204363) (lf 1204363)) (node (lf 14899724430) (lf 9371765723749927010320) (lf 14899724430) (lf 14899724430)) (node (lf 1153027620231151800) (lf 9371900864724097204300) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564549) (lf 9076897040647423164430) (lf 7852564549) (lf 7852564549))) (node (node (lf 110511187435657) (lf 3342697) (lf 110511187435657) (lf 110511187435657)) (node (lf 15772016811) (lf 918839887301017624) (lf 15772016811) (lf 15772016811)) (node (lf 114912724082829) (lf 1153002877058244628) (lf 114912724082829) (lf 114912724082829)) (lf 8523735087)) (node (node (lf 44531361898505) (lf 954846689523949592) (lf 44531361898505) (lf 44531361898505)) (node (lf 64325255864357) (lf 7822338307344378200092) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135043605) (lf 1153059506470518852) (lf 64327135043605) (lf 64327135043605)) (lf 140204310421687)) (node (node (lf 47832447000599) (lf 138551552901244) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953526453) (lf 9372080992216517935150) (lf 12953526453) (lf 12953526453)) (node (lf 15101305037) (lf 6125057699778824273932) (lf 15101305037) (lf 15101305037)) (lf 17249050849))) (node (node (node (lf 9463472261) (lf 3227973) (lf 9463472261) (lf 9463472261)) (node (lf 1351717) (lf 9371864802941729341456) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 1130511267736879112) (lf 117111747322053) (lf 117111747322053)) (node (lf 7986798663) (lf 828752495148138532) (lf 7986798663) (lf 7986798663))) (node (node (lf 42333143965709) (lf 3187075) (lf 42333143965709) (lf 42333143965709)) (node (lf 130303739076749) (lf 7896161310237346398232) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436432455) (lf 1130504672546062372) (lf 5436432455) (lf 5436432455)) (lf 17181802704)) (node (node (lf 114908697059465) (lf 918820090991370268) (lf 114908697059465) (lf 114908697059465)) (node (lf 6936804533563976614036) (lf 9297942734051098345516) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839052823) (lf 138004682096744) (lf 5839052823) (lf 5839052823)) (lf 1007731)) (node (node (lf 12282159239) (lf 1144026463994478659) (lf 12282159239) (lf 12282159239)) (node (lf 417819) (lf 918839889314283574) (lf 417819) (lf 417819)) (node (lf 1040479) (lf 936825693676109836) (lf 1040479) (lf 1040479)) (lf 3514795))) (node (node (node (lf 2617368583) (lf 3457359) (lf 2617368583) (lf 2617368583)) (node (lf 30239724199943) (lf 6420241640352802766872) (lf 30239724199943) (lf 30239724199943)) (node (lf 118210990497927) (lf 1130517865075179532) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449976939) (lf 936838889426518052) (lf 7449976939) (lf 7449976939))) (node (node (lf 112709673787525) (lf 3244417) (lf 112709673787525) (lf 112709673787525)) (node (lf 91277957943850287122137102) (lf 9371720694350722990108) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436448785) (lf 1130533259983028262) (lf 5436448785) (lf 5436448785)) (lf 13724904574675183108148)) (node (node (lf 945853788350218387) (lf 963864884029186092) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 93696104730988573316399126) (lf 918844286689706028) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510256153) (lf 630578717843881992) (lf 6510256153) (lf 6510256153)) (lf 9445872513900345131228)) (node (node (lf 3825410057) (lf 7895891089861657165840) (lf 3825410057) (lf 3825410057)) (node (lf 4094074909) (lf 9372080996614564446262) (lf 4094074909) (lf 4094074909)) (node (lf 123709958095056) (lf 936825695286984716) (lf 123709958095056) (lf 123709958095056)) (lf 3391773))) (node (node (node (lf 1122313) (lf 3391835) (lf 1122313) (lf 1122313)) (node (lf 11208532105) (lf 9297942723055982067736) (lf 11208532105) (lf 11208532105)) (node (lf 630859) (lf 1130512367651176462) (lf 630859) (lf 630859)) (node (lf 15906726093) (lf 1062963868517138480) (lf 15906726093) (lf 15906726093))) (node (node (lf 3154255887) (lf 1144021517400522768) (lf 3154255887) (lf 3154255887)) (node (lf 3691421747) (lf 7896026204447548293148) (lf 3691421747) (lf 3691421747)) (node (lf 5839151123) (lf 1130512370469748792) (lf 5839151123) (lf 5839151123)) (lf 2023543)) (node (node (lf 99516339658901) (lf 1008906378532118582) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653868811560468630) (lf 8264961095818015064110) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728715) (lf 6789041407241773760524) (lf 1728715) (lf 1728715)) (lf 9445881521099197104318)) (node (node (lf 1946329101) (lf 7822194185559232315408) (lf 1946329101) (lf 1946329101)) (node (lf 1564735) (lf 1008923977160851542) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 7674584203072756809742) (lf 1990887) (lf 1990887)) (lf 3309863))))) (node (node (node (node (node (lf 286725) (lf 3522861) (lf 286725) (lf 286725)) (node (lf 103364630315148) (lf 864786795630805008) (lf 103364630315148) (lf 103364630315148)) (node (lf 12953575599) (lf 1144052856703139964) (lf 12953575599) (lf 12953575599)) (node (lf 1990851) (lf 9445471634152094990350) (lf 1990851) (lf 1990851))) (node (node (lf 84122371432583) (lf 3318163) (lf 84122371432583) (lf 84122371432583)) (node (lf 11141415048) (lf 7822230218754297856024) (lf 11141415048) (lf 11141415048)) (node (lf 1053954476615417994) (lf 1130493676355878932) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906676909) (lf 9445669822222513602628) (lf 15906676909) (lf 15906676909))) (node (node (lf 96216999387271) (lf 783709902542848024) (lf 96216999387271) (lf 96216999387271)) (node (lf 16308936883) (lf 954868684588482588) (lf 16308936883) (lf 16308936883)) (node (lf 16309215443) (lf 1130537659237564472) (lf 16309215443) (lf 16309215443)) (lf 13798732086116386390102)) (node (node (lf 99516339626117) (lf 112163273834572) (lf 99516339626117) (lf 99516339626117)) (node (lf 171527639564312) (lf 963875885051199534) (lf 171527639564312) (lf 171527639564312)) (node (lf 6510321749) (lf 6051198665889813790732) (lf 6510321749) (lf 6510321749)) (lf 211114890592352))) (node (node (node (lf 7158066364012550996100) (lf 3178809) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6509764625) (lf 1008911879311720464) (lf 6509764625) (lf 6509764625)) (node (lf 581699) (lf 9372081019704308629600) (lf 581699) (lf 581699)) (node (lf 15906676901) (lf 936830091722620948) (lf 15906676901) (lf 15906676901))) (node (node (lf 1006739467) (lf 3162479) (lf 1006739467) (lf 1006739467)) (node (lf 26941055082509) (lf 1144019868669952024) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 1130504671606538262) (lf 114912724033677) (lf 114912724033677)) (lf 16040911023)) (node (node (lf 26939175837705) (lf 1135014318682636312) (lf 26939175837705) (lf 26939175837705)) (node (lf 93091568025198314593337364) (lf 7896161312436369653788) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134705007206549) (lf 1130537660177088582) (lf 134705007206549) (lf 134705007206549)) (lf 17249001657)) (node (node (lf 84023517546404981246148614) (lf 116561655005251) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416622745) (lf 963875885453852724) (lf 12416622745) (lf 12416622745)) (node (lf 14832803997) (lf 738667311682322444) (lf 14832803997) (lf 14832803997)) (lf 2105569))) (node (node (node (lf 11074117765) (lf 3260743) (lf 11074117765) (lf 11074117765)) (node (lf 12148121765) (lf 9298122862643030704144) (lf 12148121765) (lf 12148121765)) (node (lf 125908377247941) (lf 1130534357481406472) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911015) (lf 1071946878650023972) (lf 16040911015) (lf 16040911015))) (node (node (lf 80999653353768227677749252) (lf 3441021) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709974640019669132) (lf 9298167903037351002136) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449698375) (lf 1130533259848810532) (lf 7449698375) (lf 7449698375)) (lf 111830139851395719213236274)) (node (node (lf 114358941237388) (lf 1008892084880957468) (lf 114358941237388) (lf 114358941237388)) (node (lf 9002857885867424645268) (lf 864791195556429868) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116164759) (lf 1130537662727225452) (lf 135804116164759) (lf 135804116164759)) (lf 2056427)) (node (node (lf 1677910037) (lf 1008923970718318659) (lf 1677910037) (lf 1677910037)) (node (lf 1548459) (lf 1144019870683217974) (lf 1548459) (lf 1548459)) (node (lf 1827031) (lf 1152998479011119116) (lf 1827031) (lf 1827031)) (lf 3293449))) (node (node (node (lf 79187223900077411688054791) (lf 3490133) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 10847144912192639614982) (lf 7527046284777389129752) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1035945575395639430) (lf 1130537656284774412) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943819) (lf 9445669804630327558180) (lf 16040943819) (lf 16040943819))) (node (node (lf 112710479093893) (lf 819734301515366416) (lf 112710479093893) (lf 112710479093893)) (node (lf 855780147877691534) (lf 7822203199355556839452) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14027432137) (lf 138001057775664) (lf 14027432137) (lf 14027432137)) (lf 139104664576181)) (node (node (lf 29138736029701) (lf 109962841055278) (lf 29138736029701) (lf 29138736029701)) (node (lf 135801968418983) (lf 7896161321232462676012) (lf 135801968418983) (lf 135801968418983)) (node (lf 761931) (lf 8707493781512778776584) (lf 761931) (lf 761931)) (lf 2089087)) (node (node (lf 101715094462613) (lf 6715317483540607893520) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953559221) (lf 138551888445564) (lf 12953559221) (lf 12953559221)) (node (lf 843877) (lf 1152998479011577868) (lf 843877) (lf 843877)) (lf 3244321)))) (node (node (node (node (lf 1106053) (lf 3457327) (lf 1106053) (lf 1106053)) (node (lf 990895282651824268) (lf 9297942718657935556624) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1564855) (lf 1144030867007455316) (lf 1564855) (lf 1564855)) (node (lf 7315726437) (lf 78072305287182) (lf 7315726437) (lf 7315726437))) (node (node (lf 13490004103) (lf 3309923) (lf 13490004103) (lf 13490004103)) (node (lf 3154485291) (lf 9371756720948718764056) (lf 3154485291) (lf 3154485291)) (node (lf 44535388872717) (lf 1130511268542185492) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590605) (lf 9445831973799331790956) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 783705509597364358) (lf 105564056256536) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8929043885775664726162) (lf 1144019868938387484) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5704933445) (lf 1130517868833275972) (lf 5704933445) (lf 5704933445)) (lf 16577880247)) (node (node (lf 6641530511650192507012) (lf 117660629778499) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416639157) (lf 954873083842953262) (lf 12416639157) (lf 12416639157)) (node (lf 6241820749) (lf 666609717644263436) (lf 6241820749) (lf 6241820749)) (lf 2105599))) (node (node (node (lf 2483101701) (lf 3473723) (lf 2483101701) (lf 2483101701)) (node (lf 319523) (lf 954873081829687312) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 1130481580922486792) (lf 1630403) (lf 1630403)) (node (lf 1099008066820014244) (lf 7305649325995941199894) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 11476787339) (lf 3195253) (lf 11476787339) (lf 11476787339)) (node (lf 90671650296583557193433100) (lf 1008916277895102488) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130305886822541) (lf 1130533258909286422) (lf 130305886822541) (lf 130305886822541)) (lf 17248936173)) (node (node (lf 44533509398541) (lf 783712101566103580) (lf 44533509398541) (lf 44533509398541)) (node (lf 134702322573461) (lf 9298122869240100470812) (lf 134702322573461) (lf 134702322573461)) (node (lf 1098999269653364884) (lf 138002668781648) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 140753999134904)) (node (node (lf 10268893319) (lf 138551887888451) (lf 10268893319) (lf 10268893319)) (node (lf 1515673) (lf 963880283500363828) (lf 1515673) (lf 1515673)) (node (lf 9298167940976408625308) (lf 7305658327697637818380) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3162371))) (node (node (node (lf 13221798021) (lf 3391821) (lf 13221798021) (lf 13221798021)) (node (lf 15369412773) (lf 6641530511643681980440) (lf 15369412773) (lf 15369412773)) (node (lf 8412670170696942895236) (lf 1130493675819008012) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108016365720617126) (lf 7305739405685070168100) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 95117487743115) (lf 3359103) (lf 95117487743115) (lf 95117487743115)) (node (lf 34637904994343) (lf 6715389547731715719196) (lf 34637904994343) (lf 34637904994343)) (node (lf 12322920488879407054918) (lf 1153059504323035172) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 16577880275)) (node (node (lf 1543675923) (lf 1144021518205829148) (lf 1543675923) (lf 1543675923)) (node (lf 65424767508503) (lf 109964049088556) (lf 65424767508503) (lf 65424767508503)) (node (lf 999917328870719638) (lf 1153059509289091182) (lf 999917328870719638) (lf 999917328870719638)) (lf 70926889558077)) (node (node (lf 1677910025) (lf 1144037459110920259) (lf 1677910025) (lf 1677910025)) (node (lf 2056383) (lf 1008916279908368438) (lf 2056383) (lf 2056383)) (node (lf 6510338129) (lf 882782499758440460) (lf 6510338129) (lf 6510338129)) (lf 3162383))) (node (node (node (lf 13355786375) (lf 3490135) (lf 13355786375) (lf 13355786375)) (node (lf 12282290311) (lf 6641611576436974796824) (lf 12282290311) (lf 12282290311)) (node (lf 114912455598217) (lf 738668406630473742) (lf 114912455598217) (lf 114912455598217)) (node (lf 68726792478797) (lf 9445669805729839185958) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7526974222789667537028) (lf 107215269789712) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1071961176664227982) (lf 864790094971043868) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101206729) (lf 16845176880) (lf 15101206729) (lf 15101206729)) (lf 16443547861)) (node (node (lf 86321931657363) (lf 107215270084660) (lf 86321931657363) (lf 86321931657363)) (node (lf 135802505322647) (lf 9371954890327439704108) (lf 135802505322647) (lf 135802505322647)) (node (lf 1827037) (lf 7674584199774221926408) (lf 1827037) (lf 1827037)) (lf 115457138711704186634616894)) (node (node (lf 84122707067016) (lf 7822122127965194256400) (lf 84122707067016) (lf 84122707067016)) (node (lf 12685058221) (lf 1008918479602712652) (lf 12685058221) (lf 12685058221)) (node (lf 106994141370981130044981282) (lf 7674512145478718750734) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260709)))) (node (node (node (node (lf 1597573) (lf 3375413) (lf 1597573) (lf 1597573)) (node (lf 12751913102) (lf 864791193677381648) (lf 12751913102) (lf 12751913102)) (node (lf 2089151) (lf 1135030264822464608) (lf 2089151) (lf 2089151)) (node (lf 7852630117) (lf 8707800029585975410702) (lf 7852630117) (lf 7852630117))) (node (node (lf 110511187370117) (lf 3228009) (lf 110511187370117) (lf 110511187370117)) (node (lf 11611234443) (lf 8264961083723387158552) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947140) (lf 1130534358286712852) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1957999)) (node (node (lf 26939175854093) (lf 109964250251288) (lf 26939175854093) (lf 26939175854093)) (node (lf 64324987412501) (lf 1008916278163537948) (lf 64324987412501) (lf 64324987412501)) (node (lf 7852433477) (lf 1130537660042870852) (lf 7852433477) (lf 7852433477)) (lf 16577781975)) (node (node (lf 7822230220957683957892) (lf 123158187999299) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416639129) (lf 9298122879135705120814) (lf 12416639129) (lf 12416639129)) (node (lf 6241755165) (lf 7674521151578461880332) (lf 6241755165) (lf 6241755165)) (lf 17249067201))) (node (node (node (lf 2483200005) (lf 3547567) (lf 2483200005) (lf 2483200005)) (node (lf 1368227) (lf 7896125277042280857616) (lf 1368227) (lf 1368227)) (node (lf 11953940565911115702338) (lf 1130494775062216712) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7047274567) (lf 7305658340891777351716) (lf 7047274567) (lf 7047274567))) (node (node (lf 24740957888523) (lf 3309943) (lf 24740957888523) (lf 24740957888523)) (node (lf 130303739125901) (lf 8265060162915189489688) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898132620) (lf 1153059503383511062) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 17181819116)) (node (node (lf 5436219409) (lf 107215269888028) (lf 5436219409) (lf 5436219409)) (node (lf 134702591025301) (lf 900815594528817196) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761367) (lf 1130538760359821392) (lf 1761367) (lf 1761367)) (lf 2056315)) (node (node (lf 118207768879239) (lf 1008918479804039244) (lf 118207768879239) (lf 118207768879239)) (node (lf 1007677) (lf 7896161325630509187124) (lf 1007677) (lf 1007677)) (node (lf 8523620447) (lf 828739301008605196) (lf 8523620447) (lf 8523620447)) (lf 3326211))) (node (node (node (lf 2617319431) (lf 3359055) (lf 2617319431) (lf 2617319431)) (node (lf 125905692565637) (lf 7895909108658213191704) (lf 125905692565637) (lf 125905692565637)) (node (lf 5839052807) (lf 1130511268005314572) (lf 5839052807) (lf 5839052807)) (node (lf 197919140266084) (lf 7674737337554715590692) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 112711552835723) (lf 3473791) (lf 112711552835723) (lf 112711552835723)) (node (lf 61026049777679) (lf 7895981168451274506268) (lf 61026049777679) (lf 61026049777679)) (node (lf 12322920488879004368910) (lf 1130512369261789222) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 68727329415221)) (node (node (lf 14161191059) (lf 109962706837548) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 1008911881190768684) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510272597) (lf 1153059509825962102) (lf 6510272597) (lf 6510272597)) (lf 114852565098911132447113276)) (node (node (lf 204821) (lf 864774701002719248) (lf 204821) (lf 204821)) (node (lf 1126004373065187498) (lf 8265060179407863906358) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1056865) (lf 891789699013197836) (lf 1056865) (lf 1056865)) (lf 3277079))) (node (node (node (lf 11208417415) (lf 3293529) (lf 11208417415) (lf 11208417415)) (node (lf 127005338427527) (lf 7527055291976643887128) (lf 127005338427527) (lf 127005338427527)) (node (lf 114362699792520) (lf 137998239137806) (lf 114362699792520) (lf 114362699792520)) (node (lf 13429788191944845590604) (lf 936857579513495600) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 7527046286980976582788) (lf 1008885487811190800) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 167129056133136) (lf 864791194482688028) (lf 167129056133136) (lf 167129056133136)) (node (lf 1728595) (lf 138005219033136) (lf 1728595) (lf 1728595)) (lf 139104664461493)) (node (node (lf 117108525670547) (lf 1144013269854871604) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651925142) (lf 864791195690647598) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827027) (lf 6051171644292049518604) (lf 1827027) (lf 1827027)) (lf 9445881521099734106334)) (node (node (lf 101165338624136) (lf 9371648630159615164432) (lf 101165338624136) (lf 101165338624136)) (node (lf 16980091053) (lf 1008922877649223764) (lf 16980091053) (lf 16980091053)) (node (lf 1876163) (lf 6789140487533087719438) (lf 1876163) (lf 1876163)) (lf 3211559)))) (node (node (node (node (lf 1335435) (lf 3359031) (lf 1335435) (lf 1335435)) (node (lf 122058542596238) (lf 109964048859152) (lf 122058542596238) (lf 122058542596238)) (node (lf 140750441922748) (lf 9371909871923351961676) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852564517) (lf 738671705970737172) (lf 7852564517) (lf 7852564517))) (node (node (lf 13490069641) (lf 3506539) (lf 13490069641) (lf 13490069641)) (node (lf 8633859947400709554314) (lf 954868684320047128) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886871749) (lf 1153059503249293332) (lf 130305886871749) (lf 130305886871749)) (lf 13503584176538450182190)) (node (node (lf 3288473615) (lf 954870333587488792) (lf 3288473615) (lf 3288473615)) (node (lf 64325255864341) (lf 7896125283639350624284) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726246480931749908) (lf 1130517868967493702) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 140204310323383)) (node (node (lf 47832446984211) (lf 139650862661699) (lf 47832446984211) (lf 47832446984211)) (node (lf 106115288703129) (lf 900819993112264756) (lf 106115288703129) (lf 106115288703129)) (node (lf 16980386013) (lf 738667307924226060) (lf 16980386013) (lf 16980386013)) (lf 17249050817))) (node (node (node (lf 10000343173) (lf 3260741) (lf 10000343173) (lf 10000343173)) (node (lf 55528894341157) (lf 7896161305839299887120) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840344261) (lf 1130512367248523272) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986798631) (lf 882795691481890852) (lf 7986798631) (lf 7986798631))) (node (node (lf 42334217707533) (lf 3219847) (lf 42334217707533) (lf 42334217707533)) (node (lf 846771849111306380) (lf 8265096191712208519192) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6376005703) (lf 1130511269615927332) (lf 6376005703) (lf 6376005703)) (lf 1990771)) (node (node (lf 114908697043081) (lf 918841536836894748) (lf 114908697043081) (lf 114908697043081)) (node (lf 9002857885867424759972) (lf 864790096044785708) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7986667543) (lf 138005084799080) (lf 7986667543) (lf 7986667543)) (lf 1007723)) (node (node (lf 14429642887) (lf 963886874261880899) (lf 14429642887) (lf 14429642887)) (node (lf 352283) (lf 954868686333313078) (lf 352283) (lf 352283)) (node (lf 15101321431) (lf 76972793659404) (lf 15101321431) (lf 15101321431)) (lf 3547567))) (node (node (node (lf 4764852231) (lf 3539279) (lf 4764852231) (lf 4764852231)) (node (lf 56628540203047) (lf 6641602569237720039448) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035945575462789314) (lf 137998105378828) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 109412288176133265261412394) (lf 8707800041680603316260) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 95118293082253) (lf 684626312694005776) (lf 95118293082253) (lf 95118293082253)) (node (lf 96218744414351) (lf 6641611578635998052380) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510223377) (lf 1130534359494672422) (lf 6510223377) (lf 6510223377)) (lf 16980549875)) (node (node (lf 1220629) (lf 1008900880973979692) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 1008916279237279788) (lf 101717107859607) (lf 101717107859607)) (node (lf 189122443133012) (lf 7231754255613330292744) (lf 189122443133012) (lf 189122443133012)) (lf 9445872513900345131196)) (node (node (lf 204809) (lf 8264825971336519286800) (lf 204809) (lf 204809)) (node (lf 8389107765) (lf 112163609378892) (lf 8389107765) (lf 8389107765)) (node (lf 140752589668572) (lf 8707800028486463782924) (lf 140752589668572) (lf 140752589668572)) (lf 3440925))) (node (node (node (lf 1188959098322862084) (lf 3440987) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12416508041) (lf 6715425574329711493144) (lf 12416508041) (lf 12416508041)) (node (lf 876619) (lf 137998239596558) (lf 876619) (lf 876619)) (node (lf 15906726061) (lf 1098992666072973360) (lf 15906726061) (lf 15906726061))) (node (node (lf 9961448974183116652550) (lf 702645109250031640) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3691405331) (lf 9297978754052024352796) (lf 3691405331) (lf 3691405331)) (node (lf 102158438002440724053245970) (lf 1130517868027969592) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 69826975260727)) (node (node (lf 117108525703317) (lf 13423345827) (lf 117108525703317) (lf 117108525703317)) (node (lf 1515577) (lf 9297978763947629002798) (lf 1515577) (lf 1515577)) (node (lf 2056403) (lf 7305550241306580729868) (lf 2056403) (lf 2056403)) (lf 9408965512754617893054)) (node (node (lf 85837127663780156267462668) (lf 7895981161854204739600) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4228309039) (lf 1135024766727454806) (lf 4228309039) (lf 4228309039)) (node (lf 1892547) (lf 738668411193950222) (lf 1892547) (lf 1892547)) (lf 3326247))))) (node (node (node (node (node (lf 548869) (lf 3359023) (lf 548869) (lf 548869)) (node (lf 120956816359564) (lf 7527055287578597376016) (lf 120956816359564) (lf 120956816359564)) (node (lf 1581247) (lf 954875284611039308) (lf 1581247) (lf 1581247)) (node (lf 1990819) (lf 828740400520232974) (lf 1990819) (lf 1990819))) (node (node (lf 9731907719) (lf 3514795) (lf 9731907719) (lf 9731907719)) (node (lf 12349390984) (lf 7896017195049270280216) (lf 12349390984) (lf 12349390984)) (node (lf 1679437) (lf 1130494775867523092) (lf 1679437) (lf 1679437)) (node (lf 16980484301) (lf 9445831951809099235396) (lf 16980484301) (lf 16980484301))) (node (node (lf 11745239183) (lf 878300893584719896) (lf 11745239183) (lf 11745239183)) (node (lf 12282388627) (lf 963875883843239964) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 1130538758749208632) (lf 14430134419) (lf 14430134419)) (lf 13798700558169410289718)) (node (node (lf 117108525670533) (lf 116561118134339) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115288719541) (lf 1008911881324986414) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321741) (lf 666609713886167052) (lf 6510321741) (lf 6510321741)) (lf 17249067261))) (node (node (node (lf 1089541) (lf 3277113) (lf 1089541) (lf 1089541)) (node (lf 158336117080088) (lf 1135012668878323728) (lf 158336117080088) (lf 158336117080088)) (node (lf 614467) (lf 16845176859) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 9445615752638705991700) (lf 16443547845) (lf 16443547845))) (node (node (lf 9597722763) (lf 3285391) (lf 9597722763) (lf 9597722763)) (node (lf 59926672416805) (lf 918844285347528728) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306960662733) (lf 1130511268676403222) (lf 130306960662733) (lf 130306960662733)) (lf 17114718383)) (node (node (lf 44531361882121) (lf 1143997876692082712) (lf 44531361882121) (lf 44531361882121)) (node (lf 93091568025196665124454420) (lf 9298113862040845713436) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134704470204565) (lf 1130538759688732742) (lf 134704470204565) (lf 134704470204565)) (lf 17248985273)) (node (node (lf 10268893331) (lf 117661166649411) (lf 10268893331) (lf 10268893331)) (node (lf 12953526425) (lf 1008911881727639604) (lf 12953526425) (lf 12953526425)) (node (lf 16980353229) (lf 8707601870102859120652) (lf 16980353229) (lf 16980353229)) (lf 2105537))) (node (node (node (lf 13221601413) (lf 3293511) (lf 13221601413) (lf 13221601413)) (node (lf 11611185285) (lf 9298167898639304491024) (lf 11611185285) (lf 11611185285)) (node (lf 117111747289221) (lf 1130537656016338952) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781959) (lf 1098968476816900132) (lf 16577781959) (lf 16577781959))) (node (node (lf 81000833945388945089052676) (lf 3473789) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062952877763625100) (lf 9371954879332323426328) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5033746447) (lf 1130534359360454692) (lf 5033746447) (lf 5033746447)) (lf 16577896691)) (node (node (lf 114358941237384) (lf 1134992876326379548) (lf 114358941237384) (lf 114358941237384)) (node (lf 1499191) (lf 900819992575393836) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 1153059509154873452) (lf 122609976533143) (lf 122609976533143)) (lf 2072701)) (node (node (lf 1677910025) (lf 1135024762163740739) (lf 1677910025) (lf 1677910025)) (node (lf 2056381) (lf 918844287360794678) (lf 2056381) (lf 2056381)) (node (lf 2089183) (lf 7305739392490930634764) (lf 2089183) (lf 2089183)) (lf 3326217))) (node (node (node (lf 9597689991) (lf 3408215) (lf 9597689991) (lf 9597689991)) (node (lf 12282355879) (lf 7822194189957278826520) (lf 12282355879) (lf 12282355879)) (node (lf 114912455614661) (lf 1130538755796418572) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040943787) (lf 1071946878650482724) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552835717) (lf 878301992559493136) (lf 112711552835717) (lf 112711552835717)) (node (lf 1071961176664260774) (lf 7895990175650529263644) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 114912724066449) (lf 138001863180336) (lf 114912724066449) (lf 114912724066449)) (lf 16980549861)) (node (node (lf 46732801155093) (lf 954858784151855150) (lf 46732801155093) (lf 46732801155093)) (node (lf 135801968418967) (lf 9371900847131911159852) (lf 135801968418967) (lf 135801968418967)) (node (lf 1007709) (lf 639585917098639368) (lf 1007709) (lf 1007709)) (lf 70927023792239)) (node (node (lf 101715094462601) (lf 864776900026007568) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953559213) (lf 139651400073342) (lf 12953559213) (lf 12953559213)) (node (lf 942181) (lf 9445795892225754628108) (lf 942181) (lf 942181)) (lf 3178789)))) (node (node (node (node (lf 1138821) (lf 3522863) (lf 1138821) (lf 1138821)) (node (lf 12819030159) (lf 864790094165737488) (lf 12819030159) (lf 12819030159)) (node (lf 17114325175) (lf 1008923977697722454) (lf 17114325175) (lf 17114325175)) (node (lf 7852597349) (lf 1098956382188994574) (lf 7852597349) (lf 7852597349))) (node (node (lf 84122371432581) (lf 3342691) (lf 84122371432581) (lf 84122371432581)) (node (lf 3154468875) (lf 864791194214252568) (lf 3154468875) (lf 3154468875)) (node (lf 59928820162573) (lf 1130512368053829652) (lf 59928820162573) (lf 59928820162573)) (lf 139104127590573)) (node (node (lf 1187857) (lf 105563317362712) (lf 1187857) (lf 1187857)) (node (lf 1482805) (lf 918844285615964188) (lf 1482805) (lf 1482805)) (node (lf 7852433491) (lf 138001863475268) (lf 7852433491) (lf 7852433491)) (lf 17114783975)) (node (node (lf 7822122132367603810436) (lf 117660831973462) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953526455) (lf 963880283097710638) (lf 12953526455) (lf 12953526455)) (node (lf 8389369941) (lf 8781316788803793485836) (lf 8389369941) (lf 8389369941)) (lf 17249067233))) (node (node (node (lf 4630585349) (lf 3506491) (lf 4630585349) (lf 4630585349)) (node (lf 352291) (lf 1008916277358231568) (lf 352291) (lf 352291)) (node (lf 1663171) (lf 1130484879457419272) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 7674584207470803320854) (lf 1892455) (lf 1892455))) (node (node (lf 13624270987) (lf 3162487) (lf 13624270987) (lf 13624270987)) (node (lf 90673421238059478307651596) (lf 1135017067461705752) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898132676) (lf 1130534358420930582) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16040960209)) (node (node (lf 3288473609) (lf 105563585536028) (lf 3288473609) (lf 3288473609)) (node (lf 103916265447573) (lf 9371909845535072895004) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098995421161226388) (lf 1130533262801600592) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16510779576)) (node (node (lf 12282175639) (lf 139651399532611) (lf 12282175639) (lf 12282175639)) (node (lf 499763) (lf 1135017069340753972) (lf 499763) (lf 499763)) (node (lf 1826911) (lf 747674510937079820) (lf 1826911) (lf 1826911)) (lf 3187075))) (node (node (node (lf 1105927) (lf 3457357) (lf 1105927) (lf 1105927)) (node (lf 15369281669) (lf 864776900562878488) (lf 15369281669) (lf 15369281669)) (node (lf 8412670172895966150788) (lf 1130494775330652172) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 197919140266084) (lf 7674674287159932289060) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 112709673787531) (lf 3383707) (lf 112709673787531) (lf 112709673787531)) (node (lf 26941189316623) (lf 864785696924467228) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322848423588385046542) (lf 137999849750566) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 16577880243)) (node (node (lf 5570207763) (lf 783720897659125804) (lf 5570207763) (lf 5570207763)) (node (lf 65424633159703) (lf 918839888643194924) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568553951382) (lf 1153055653616320539) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 114852675792889672658419804)) (node (node (lf 3825410071) (lf 5756068777307456864272) (lf 3825410071) (lf 3825410071)) (node (lf 1466539) (lf 1135017069474971702) (lf 1466539) (lf 1466539)) (node (lf 6510321745) (lf 8707745985290935238668) (lf 6510321745) (lf 6510321745)) (lf 3244303))) (node (node (node (lf 10134610055) (lf 3178841) (lf 10134610055) (lf 10134610055)) (node (lf 15503646887) (lf 6715398552731947221016) (lf 15503646887) (lf 15503646887)) (node (lf 114362699792580) (lf 738668412469018638) (lf 114362699792580) (lf 114362699792580)) (node (lf 68726792478765) (lf 936849882931986480) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7527046280383705464964) (lf 109960827002896) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941189365777) (lf 900818891990007836) (lf 26941189365777) (lf 26941189365777)) (node (lf 14027399313) (lf 138004547862576) (lf 14027399313) (lf 14027399313)) (lf 16443547829)) (node (node (lf 99516071190675) (lf 109963242799139) (lf 99516071190675) (lf 99516071190675)) (node (lf 135801968320663) (lf 9372080991117006307372) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810643) (lf 828737101985349640) (lf 1810643) (lf 1810643)) (lf 115457138711704186097745982)) (node (node (lf 101165338640532) (lf 7895909104260166680592) (lf 101165338640532) (lf 101165338640532)) (node (lf 12685058205) (lf 1135019269169315916) (lf 12685058205) (lf 12685058205)) (node (lf 1892581) (lf 6051207674188580175886) (lf 1892581) (lf 1892581)) (lf 3309861)))) (node (node (node (node (lf 1138823) (lf 3391797) (lf 1138823) (lf 1138823)) (node (lf 14899396750) (lf 900819990696345616) (lf 14899396750) (lf 14899396750)) (node (lf 106115624304824) (lf 1144037464077221984) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315693637) (lf 9002947934765865107470) (lf 7315693637) (lf 7315693637))) (node (node (lf 13490004101) (lf 3260777) (lf 13490004101) (lf 13490004101)) (node (lf 15772000427) (lf 9297978751853001097240) (lf 15772000427) (lf 15772000427)) (node (lf 100344237589254090412032012) (lf 1130537656821645332) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 8523735147)) (node (node (lf 44531361898509) (lf 918817891968114712) (lf 44531361898509) (lf 44531361898509)) (node (lf 33538930286613) (lf 1135017067730141212) (lf 33538930286613) (lf 33538930286613)) (node (lf 5704818709) (lf 1130538759554515012) (lf 5704818709) (lf 5704818709)) (lf 16577781943)) (node (node (lf 7822230220957885309060) (lf 123158390112352) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1515703) (lf 9371909855430677545006) (lf 1515703) (lf 1515703)) (node (lf 8389369885) (lf 675616916899020812) (lf 8389369885) (lf 8389369885)) (lf 141304358772929))) (node (node (node (lf 4630683653) (lf 3178821) (lf 4630683653) (lf 4630683653)) (node (lf 1400995) (lf 8265060158517142978576) (lf 1400995) (lf 1400995)) (node (lf 11953940561512599404548) (lf 137997836484616) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047274535) (lf 7674593222366639472676) (lf 7047274535) (lf 7047274535))) (node (node (lf 42333143932939) (lf 3342711) (lf 42333143932939) (lf 42333143932939)) (node (lf 103915460010125) (lf 9298077831044803428376) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854107422429315212) (lf 1130494776941264932) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 15973843152)) (node (node (lf 79724190736521) (lf 109961632309276) (lf 79724190736521) (lf 79724190736521)) (node (lf 103915996881045) (lf 7822203208151649861676) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839151175) (lf 1153035862406725659) (lf 5839151175) (lf 5839151175)) (lf 1024123)) (node (node (lf 12282159251) (lf 1135019264605519939) (lf 12282159251) (lf 12282159251)) (node (lf 516147) (lf 9298122882434240004148) (lf 516147) (lf 516147)) (node (lf 778327) (lf 882782497342357516) (lf 778327) (lf 778327)) (lf 3350935))) (node (node (node (lf 4764803079) (lf 3408207) (lf 4764803079) (lf 4764803079)) (node (lf 8412526040113556504708) (lf 9297861658262689251352) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736550504384708614) (lf 1130512367516958732) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 24160051302) (lf 891802893152731172) (lf 24160051302) (lf 24160051302))) (node (node (lf 86321394720901) (lf 3506559) (lf 86321394720901) (lf 86321394720901)) (node (lf 91277957943850287122169894) (lf 8264916049926136627228) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1712209) (lf 1130517866820010022) (lf 1712209) (lf 1712209)) (lf 68727329300533)) (node (node (lf 12013723795) (lf 918828892922937388) (lf 12013723795) (lf 12013723795)) (node (lf 93696104703966975552176150) (lf 1135012670757371948) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5839167513) (lf 5239505895649074839560) (lf 5839167513) (lf 5839167513)) (lf 141304224719085)) (node (node (lf 1677893641) (lf 900803498021683216) (lf 1677893641) (lf 1677893641)) (node (lf 1548349) (lf 9298077847537477845046) (lf 1548349) (lf 1548349)) (node (lf 8657838161) (lf 8707754992490189996044) (lf 8657838161) (lf 8657838161)) (lf 3326231))) (node (node (node (lf 13355901063) (lf 3342681) (lf 13355901063) (lf 13355901063)) (node (lf 8486322024707295297670) (lf 7895990173451506008088) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114362699776136) (lf 1130504671069667342) (lf 114362699776136) (lf 114362699776136)) (node (lf 13429720636300764741676) (lf 108858631045168) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1171471) (lf 1134986279256612880) (lf 1171471) (lf 1171471)) (node (lf 167129056116752) (lf 900819991501651996) (lf 167129056116752) (lf 167129056116752)) (node (lf 5839167571) (lf 140754333728816) (lf 5839167571) (lf 5839167571)) (lf 139104664330421)) (node (node (lf 117110136283283) (lf 105565330628662) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076626847213796245654) (lf 900819992709611566) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827019) (lf 6124958620587021942796) (lf 1827019) (lf 1827019)) (lf 9445881521099734106302)) (node (node (lf 237595) (lf 864785696119160848) (lf 237595) (lf 237595)) (node (lf 16980091037) (lf 1135023667215827028) (lf 16980091037) (lf 16980091037)) (node (lf 1876131) (lf 7231862345302922264590) (lf 1876131) (lf 1876131)) (lf 3227943)))) (node (node (node (node (lf 1597579) (lf 3408183) (lf 1597579) (lf 1597579)) (node (lf 1946361873) (lf 918839886764146704) (lf 1946361873) (lf 1946361873)) (node (lf 140750441922744) (lf 9298122900026426048596) (lf 140750441922744) (lf 140750441922744)) (node (lf 6778560549) (lf 7305649324896429572116) (lf 6778560549) (lf 6778560549))) (node (node (lf 13490135177) (lf 3178861) (lf 13490135177) (lf 13490135177)) (node (lf 1417261) (lf 963875883574804504) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 1130493676490096662) (lf 112713566560397) (lf 112713566560397)) (lf 17114718443)) (node (node (lf 5435957263) (lf 963853888912908312) (lf 5435957263) (lf 5435957263)) (node (lf 64324987297813) (lf 8265060165114212745244) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470319301) (lf 138001997692998) (lf 134704470319301) (lf 134704470319301)) (lf 9372058511608756486326)) (node (node (lf 47832446984199) (lf 139651064529022) (lf 47832446984199) (lf 47832446984199)) (node (lf 12953526453) (lf 109964049154100) (lf 12953526453) (lf 12953526453)) (node (lf 15101304989) (lf 7231862344203410636812) (lf 15101304989) (lf 15101304989)) (lf 17249050849))) (node (node (node (lf 11074084997) (lf 3293509) (lf 11074084997) (lf 11074084997)) (node (lf 10773348927599370608674) (lf 9298113855443775946768) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 112713432342661) (lf 1130517864806744072) (lf 112713432342661) (lf 112713432342661)) (node (lf 6912794663) (lf 891802890870849572) (lf 6912794663) (lf 6912794663))) (node (node (lf 24740957888517) (lf 3375485) (lf 24740957888517) (lf 24740957888517)) (node (lf 1062952877763674276) (lf 9298113859841822457880) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7449747527) (lf 1130512369127571492) (lf 7449747527) (lf 7449747527)) (lf 7986913395)) (node (node (lf 79724123619464) (lf 954848888547205148) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002857885867424759956) (lf 900818893063749676) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426780905495) (lf 138005219033192) (lf 65426780905495) (lf 65426780905495)) (lf 2072827)) (node (node (lf 14429905047) (lf 1008922871206674499) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558540946620442) (lf 963875885588070454) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 17114603743) (lf 1062926485121531916) (lf 17114603743) (lf 17114603743)) (lf 3424519))) (node (node (node (lf 2617434119) (lf 3244369) (lf 2617434119) (lf 2617434119)) (node (lf 10846928735012479320070) (lf 6715389545532692463640) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 963880284776317062) (lf 1062926485121359884) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040960235) (lf 8781587017975575740452) (lf 16040960235) (lf 16040960235))) (node (node (lf 112710479126669) (lf 878285499884830736) (lf 112710479126669) (lf 112710479126669)) (node (lf 131403384971407) (lf 6715398554930970476572) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750395921) (lf 1130537658029604902) (lf 53331750395921) (lf 53331750395921)) (lf 16443662549)) (node (node (lf 46732801122323) (lf 1008913530458210348) (lf 46732801122323) (lf 46732801122323)) (node (lf 135802102669479) (lf 1144024268058640428) (lf 135802102669479) (lf 135802102669479)) (node (lf 189121772027928) (lf 7305541231908302716936) (lf 189121772027928) (lf 189121772027928)) (lf 9445872513900345000124)) (node (node (lf 466969) (lf 9297843639466133225488) (lf 466969) (lf 466969)) (node (lf 4094009373) (lf 116561655890004) (lf 4094009373) (lf 4094009373)) (node (lf 1153045214564942032) (lf 9002947933666353479692) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3473693))) (node (node (node (lf 1188963496369373188) (lf 3473755) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12416491657) (lf 864790094702608408) (lf 12416491657) (lf 12416491657)) (node (lf 15772262603) (lf 1130534357884059662) (lf 15772262603) (lf 15772262603)) (node (lf 130307900154029) (lf 1107999865461932080) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9731956875) (lf 878287699444989976) (lf 9731956875) (lf 9731956875)) (node (lf 7717969971) (lf 9371765730346996776988) (lf 7717969971) (lf 7717969971)) (node (lf 14430150867) (lf 138001058168888) (lf 14430150867) (lf 14430150867)) (lf 65428660084791)) (node (node (lf 99516071190661) (lf 13423345731) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772813337) (lf 109964049104942) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056395) (lf 7674485122781442850828) (lf 2056395) (lf 2056395)) (lf 2105473)) (node (node (lf 103914386137229) (lf 9371720687753653223440) (lf 103914386137229) (lf 103914386137229)) (node (lf 8523341879) (lf 1144031965982212182) (lf 8523341879) (lf 8523341879)) (node (lf 1892515) (lf 8781388847497343172622) (lf 1892515) (lf 1892515)) (lf 3391789))))) (node (node (node (node (node (lf 548871) (lf 3408175) (lf 548871) (lf 548871)) (node (lf 120958896808084) (lf 7822203192758487072784) (lf 120958896808084) (lf 120958896808084)) (node (lf 17114341567) (lf 963886881912307796) (lf 17114341567) (lf 17114341567)) (node (lf 8929278100447367282850) (lf 882783596853985294) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10268778631) (lf 3162467) (lf 10268778631) (lf 10268778631)) (node (lf 12349374600) (lf 8264952076524132401176) (lf 12349374600) (lf 12349374600)) (node (lf 59928551710789) (lf 137998641790996) (lf 59928551710789) (lf 59928551710789)) (node (lf 16980484269) (lf 9445669823322025230406) (lf 16980484269) (lf 16980484269))) (node (node (lf 11745222795) (lf 819738699561877528) (lf 11745222795) (lf 11745222795)) (node (lf 16308953267) (lf 1008911880117026844) (lf 16308953267) (lf 16308953267)) (node (lf 8929188018558074372242) (lf 891820483057057819) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 17114783987)) (node (node (lf 117110136348821) (lf 116561320345684) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416639157) (lf 1135012670891589678) (lf 12416639157) (lf 12416639157)) (node (lf 8389402717) (lf 7305577262904345001996) (lf 8389402717) (lf 8389402717)) (lf 17249067261))) (node (node (node (lf 872488965) (lf 3359035) (lf 872488965) (lf 872488965)) (node (lf 158336117047312) (lf 1144019868133081104) (lf 158336117047312) (lf 158336117047312)) (node (lf 680003) (lf 138004682096667) (lf 680003) (lf 680003)) (node (lf 16443547813) (lf 9445795896623801139220) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476770955) (lf 3482023) (lf 11476770955) (lf 11476770955)) (node (lf 59926672416781) (lf 954873082366558232) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306960629957) (lf 1130512368188047382) (lf 130306960629957) (lf 130306960629957)) (lf 140203773485231)) (node (node (lf 3288473613) (lf 1144021517937393688) (lf 3288473613) (lf 3288473613)) (node (lf 101716973740181) (lf 9371900838335818137628) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098999269653364932) (lf 1153030364848939078) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 17181884660)) (node (node (lf 100615582834835) (lf 117661167542358) (lf 100615582834835) (lf 100615582834835)) (node (lf 1581241) (lf 1135012671294242868) (lf 1581241) (lf 1581241)) (node (lf 14832738461) (lf 747674507178983436) (lf 14832738461) (lf 14832738461)) (lf 17248821441))) (node (node (node (lf 11074183301) (lf 3342663) (lf 11074183301) (lf 11074183301)) (node (lf 15369347237) (lf 9372080975723843518480) (lf 15369347237) (lf 15369347237)) (node (lf 7822338331541218279556) (lf 1130538755527983112) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577781927) (lf 1107975676205858852) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000834017446539126980612) (lf 3506557) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 9372080980121890029592) (lf 1433647) (lf 1433647)) (node (lf 6375923727) (lf 1130537657895387172) (lf 6375923727) (lf 6375923727)) (lf 16443662547)) (node (node (lf 114358941221000) (lf 1135014318951071772) (lf 114358941221000) (lf 114358941221000)) (node (lf 31339772698647) (lf 7896026213243641315372) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116066455) (lf 1130537662861443182) (lf 135804116066455) (lf 135804116066455)) (lf 70926889558125)) (node (node (lf 3825410071) (lf 1144031961552699459) (lf 3825410071) (lf 3825410071)) (node (lf 1564851) (lf 954873084379824182) (lf 1564851) (lf 1564851)) (node (lf 1843297) (lf 828739304229896204) (lf 1843297) (lf 1843297)) (lf 3195149))) (node (node (node (lf 10134560903) (lf 3424599) (lf 10134560903) (lf 10134560903)) (node (lf 11745419399) (lf 7895981166252251250712) (lf 11745419399) (lf 11745419399)) (node (lf 110514274869385) (lf 1152998479011733516) (lf 110514274869385) (lf 110514274869385)) (node (lf 9224444023324234301610) (lf 882796790993518630) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112711552966797) (lf 105564056190992) (lf 112711552966797) (lf 112711552966797)) (node (lf 1071952929991475342) (lf 8264925057125391384604) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15101206733) (lf 138001997414448) (lf 15101206733) (lf 15101206733)) (lf 16980549845)) (node (node (lf 46732801187861) (lf 1008901980485607470) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642742935) (lf 9298122878036193493036) (lf 105015642742935) (lf 105015642742935)) (node (lf 680011) (lf 7674485120582419595272) (lf 680011) (lf 680011)) (lf 70927023726655)) (node (node (lf 101715094446217) (lf 900805697044971536) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559197) (lf 954875284074168396) (lf 12953559197) (lf 12953559197)) (node (lf 827459) (lf 6051198666989325418510) (lf 827459) (lf 827459)) (lf 3195173)))) (node (node (node (node (lf 1204357) (lf 3178801) (lf 1204357) (lf 1204357)) (node (lf 14966513807) (lf 900818891184701456) (lf 14966513807) (lf 14966513807)) (node (lf 1564847) (lf 1135024767264325718) (lf 1564847) (lf 1564847)) (node (lf 7047258181) (lf 7674674275065304383502) (lf 7047258181) (lf 7047258181))) (node (node (lf 9731907717) (lf 3178857) (lf 9731907717) (lf 9731907717)) (node (lf 7181033515) (lf 900819991233216536) (lf 7181033515) (lf 7181033515)) (node (lf 59929625468997) (lf 137998642249748) (lf 59929625468997) (lf 59929625468997)) (lf 139104127393965)) (node (node (lf 9346855575561) (lf 107215269855256) (lf 9346855575561) (lf 9346855575561)) (node (lf 29140480991253) (lf 954873082634993692) (lf 29140480991253) (lf 29140480991253)) (node (lf 5704933397) (lf 1130533261996294212) (lf 5704933397) (lf 5704933397)) (lf 17114783959)) (node (node (lf 7822230220957885309074) (lf 123158187999267) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 106115288719513) (lf 1008916279371497518) (lf 106115288719513) (lf 106115288719513)) (node (lf 6241820701) (lf 9445399575458545303564) (lf 6241820701) (lf 6241820701)) (lf 17249067201))) (node (node (node (lf 2483134469) (lf 3522875) (lf 2483134469) (lf 2483134469)) (node (lf 417827) (lf 1135017066924834832) (lf 417827) (lf 417827)) (node (lf 1728707) (lf 1130485978969063432) (lf 1728707) (lf 1728707)) (node (lf 7449944167) (lf 936831191234248726) (lf 7449944167) (lf 7449944167))) (node (node (lf 909820592747806859) (lf 3252619) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 90673421238057828838834188) (lf 7822338305145354944536) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8117504253868195217548) (lf 1130537656955863062) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 17248936145)) (node (node (lf 5435957257) (lf 105564056289308) (lf 5435957257) (lf 5435957257)) (node (lf 101716973625493) (lf 9372080982320913285148) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002017000365523092) (lf 1130534362313244752) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17181884600)) (node (node (lf 14429659287) (lf 139651400097918) (lf 14429659287) (lf 14429659287)) (node (lf 499755) (lf 1144024268595511348) (lf 499755) (lf 499755)) (node (lf 6510338135) (lf 8707610877302113878028) (lf 6510338135) (lf 6510338135)) (lf 3285391))) (node (node (node (lf 1006706695) (lf 3490125) (lf 1006706695) (lf 1006706695)) (node (lf 99517413499013) (lf 900805697581842456) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630279) (lf 137998104920076) (lf 1630279) (lf 1630279)) (node (lf 197919140266084) (lf 7305793448880598712356) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 95118293049483) (lf 3408255) (lf 95118293049483) (lf 95118293049483)) (node (lf 61026184060967) (lf 900814493943431196) (lf 61026184060967) (lf 61026184060967)) (node (lf 12322920488879407054862) (lf 1130504672680280102) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 9224480056519836713138)) (node (node (lf 10134659219) (lf 810742495423397932) (lf 10134659219) (lf 10134659219)) (node (lf 93694038668630720082395158) (lf 954868685662224428) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108003719927611542) (lf 1153055653616377972) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 114852675792889672658288700)) (node (node (lf 1677893641) (lf 6346364587667236257808) (lf 1677893641) (lf 1677893641)) (node (lf 2056371) (lf 1144024268729729078) (lf 2056371) (lf 2056371)) (node (lf 8657838161) (lf 9445615748240659480588) (lf 8657838161) (lf 8657838161)) (lf 3277077))) (node (node (node (lf 11208351879) (lf 3211609) (lf 11208351879) (lf 11208351879)) (node (lf 100617059360903) (lf 864786796167675928) (lf 100617059360903) (lf 100617059360903)) (node (lf 936859236700815496) (lf 1130493675953225742) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 68726792429645) (lf 891820483057057840) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 7527046286980976582794) (lf 954842291477438480) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 167129056133164) (lf 7527082315773431414812) (lf 167129056133164) (lf 167129056133164)) (node (lf 15101206673) (lf 138004682096688) (lf 15101206673) (lf 15101206673)) (lf 16443416757)) (node (node (lf 117108257235091) (lf 963869282075697204) (lf 117108257235091) (lf 117108257235091)) (node (lf 7010591510958326464662) (lf 864790096179003438) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810635) (lf 936823494652854280) (lf 1810635) (lf 1810635)) (lf 115457101795695841518534718)) (node (node (lf 828746454143238280) (lf 8264843985735028801552) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16980091061) (lf 1144026468424073292) (lf 16980091061) (lf 16980091061)) (node (lf 1925349) (lf 6125057700878335901710) (lf 1925349) (lf 1925349)) (lf 3326245)))) (node (node (node (node (lf 1204359) (lf 3424565) (lf 1204359) (lf 1204359)) (node (lf 14899724438) (lf 7822239221555506102288) (lf 14899724438) (lf 14899724438)) (node (lf 1153027620231151800) (lf 7896161338824648720460) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693605) (lf 9076734911060837531662) (lf 7315693605) (lf 7315693605))) (node (node (lf 10268844169) (lf 3309929) (lf 10268844169) (lf 10268844169)) (node (lf 11745452171) (lf 109964048924696) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947084) (lf 1130538756333289492) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 8523735143)) (node (node (lf 26939175854089) (lf 918841536568459288) (lf 26939175854089) (lf 26939175854089)) (node (lf 31339638464533) (lf 1144024266984898588) (lf 31339638464533) (lf 31339638464533)) (node (lf 7852433429) (lf 1153029265336860699) (lf 7852433429) (lf 7852433429)) (lf 16577650871)) (node (node (lf 1237015) (lf 138551351017539) (lf 1237015) (lf 1237015)) (node (lf 12416639129) (lf 9298167915131978907694) (lf 12416639129) (lf 12416639129)) (node (lf 15101305045) (lf 9445408582657800060940) (lf 15101305045) (lf 15101305045)) (lf 2105597))) (node (node (node (lf 4630814725) (lf 3195205) (lf 4630814725) (lf 4630814725)) (node (lf 1466531) (lf 9298077826646756917264) (lf 1466531) (lf 1466531)) (node (lf 11953940565910645915652) (lf 1130504670667014152) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449927719) (lf 8781397866791225835556) (lf 7449927719) (lf 7449927719))) (node (node (lf 24740957921293) (lf 3449251) (lf 24740957921293) (lf 24740957921293)) (node (lf 130304812884133) (lf 9371864807339775852568) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898083468) (lf 137999715532836) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 17181819088)) (node (node (lf 114908697059469) (lf 109964250284060) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702322458773) (lf 8264925065921484406828) (lf 134702322458773) (lf 134702322458773)) (node (lf 7986667591) (lf 138004547862632) (lf 7986667591) (lf 7986667591)) (lf 1040507)) (node (node (lf 14429642899) (lf 1135019269370642508) (lf 14429642899) (lf 14429642899)) (node (lf 417835) (lf 109964049170486) (lf 417835) (lf 417835)) (node (lf 8523604055) (lf 891789696731316236) (lf 8523604055) (lf 8523604055)) (lf 3482023))) (node (node (node (lf 1543626759) (lf 3440975) (lf 1543626759) (lf 1543626759)) (node (lf 1368103) (lf 9371648634557661675544) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 936825696562053132) (lf 127008023060679) (lf 127008023060679)) (node (lf 24160051300) (lf 8707755005684329529380) (lf 24160051300) (lf 24160051300))) (node (node (lf 95117487743109) (lf 3539327) (lf 95117487743109) (lf 95117487743109)) (node (lf 91277957943850287122169870) (lf 9297933718055750565916) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6510223437) (lf 137999850209318) (lf 6510223437) (lf 6510223437)) (lf 68727329169461)) (node (node (lf 14161207443) (lf 954857684640227372) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 1144019870012129324) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510272537) (lf 6124949611188743929864) (lf 6510272537) (lf 6510272537)) (lf 139104664395965)) (node (node (lf 3825410069) (lf 7526956208386795044880) (lf 3825410069) (lf 3825410069)) (node (lf 4094074925) (lf 9371954895824997842998) (lf 4094074925) (lf 4094074925)) (node (lf 1153045214564942032) (lf 9445624755439914237964) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3375389))) (node (node (node (lf 13356032135) (lf 3359067) (lf 13356032135) (lf 13356032135)) (node (lf 12416508069) (lf 8264925054926368129048) (lf 12416508069) (lf 12416508069)) (node (lf 1663051) (lf 1130511268139532302) (lf 1663051) (lf 1663051)) (node (lf 16980484331) (lf 114356189265968) (lf 16980484331) (lf 16980484331))) (node (node (lf 25839664226315) (lf 1143993478645571600) (lf 25839664226315) (lf 25839664226315)) (node (lf 1466419) (lf 7527091322972686172188) (lf 1466419) (lf 1466419)) (node (lf 7718232147) (lf 1130511270958104632) (lf 7718232147) (lf 7718232147)) (lf 9298262528114529304756)) (node (node (lf 86321931657349) (lf 954863182198366262) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653869361651826838) (lf 7896026214343152943150) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056415) (lf 639588116121894924) (lf 2056415) (lf 2056415)) (lf 9445881521099733975230)) (node (node (lf 1286173) (lf 900814493138124816) (lf 1286173) (lf 1286173)) (node (lf 9298023808193998979228) (lf 1144030866470584404) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1925351) (lf 7305649321597894688782) (lf 1925351) (lf 1925351)) (lf 3260711)))) (node (node (node (node (lf 1335443) (lf 3424567) (lf 1335443) (lf 1335443)) (node (lf 6509797401) (lf 954868683783176208) (lf 6509797401) (lf 6509797401)) (node (lf 140750441906360) (lf 9371909876321398472788) (lf 140750441906360) (lf 140750441906360)) (node (lf 16443613413) (lf 7674584206371291693076) (lf 16443613413) (lf 16443613413))) (node (node (lf 7379382255801213173892) (lf 3195245) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26941055131685) (lf 1008911879848591384) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886871693) (lf 1130494776001740822) (lf 130305886871693) (lf 130305886871693)) (lf 16040943791)) (node (node (lf 44533509398543) (lf 1008889885857701912) (lf 44533509398543) (lf 44533509398543)) (node (lf 93089501971846011145191444) (lf 9298077833243826683932) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 117112149942421) (lf 1130533262130511942) (lf 117112149942421) (lf 117112149942421)) (lf 17249001717)) (node (node (lf 10256632912558071889926) (lf 112163609141324) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12416622745) (lf 918839889180065844) (lf 12416622745) (lf 12416622745)) (node (lf 14832804045) (lf 7305649320498383061004) (lf 14832804045) (lf 14832804045)) (lf 17249050817))) (node (node (node (lf 13221568645) (lf 3342661) (lf 13221568645) (lf 13221568645)) (node (lf 10773348923200854310916) (lf 9371900831738748370960) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377215173) (lf 137997836943368) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577847527) (lf 936838887815643172) (lf 16577847527) (lf 16577847527))) (node (node (lf 42333143932933) (lf 3391869) (lf 42333143932933) (lf 42333143932933)) (node (lf 1062944631225090188) (lf 8265105198911463276568) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436399631) (lf 1130517866685792292) (lf 5436399631) (lf 5436399631)) (lf 7852679219)) (node (node (lf 936828446616682632) (lf 954870333855924252) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9002839869819446395028) (lf 7822230229749414133804) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038389123694614) (lf 140754333728872) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2089211)) (node (node (lf 7896026202252887867526) (lf 1135023662652096579) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564861) (lf 1008911881861857334) (lf 1564861) (lf 1564861)) (node (lf 1843423) (lf 1098955282677366796) (lf 1843423) (lf 1843423)) (lf 3178761))) (node (node (node (lf 4764917767) (lf 3293523) (lf 4764917767) (lf 4764917767)) (node (lf 10847144912193109418018) (lf 864785696656031768) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1035937878814244998) (lf 1130533258238197772) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906726091) (lf 9002947946860493013028) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552868493) (lf 702640711203520528) (lf 112711552868493) (lf 112711552868493)) (node (lf 131404458746023) (lf 864786796436111388) (lf 131404458746023) (lf 131404458746023)) (node (lf 1513262256791060496) (lf 1130538757541249062) (lf 1513262256791060496) (lf 1513262256791060496)) (lf 16443662517)) (node (node (lf 29139004497941) (lf 1144008871808360492) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802102669463) (lf 8265060173910305767468) (lf 135802102669463) (lf 135802102669463)) (node (lf 189122443132952) (lf 7674476113383164837896) (lf 189122443132952) (lf 189122443132952)) (lf 9445872513899808129212)) (node (node (lf 3825410057) (lf 9371630615761105649680) (lf 3825410057) (lf 3825410057)) (node (lf 8389107757) (lf 117661167517782) (lf 8389107757) (lf 8389107757)) (node (lf 140752589668560) (lf 1062926485121990668) (lf 140752589668560) (lf 140752589668560)) (lf 3490077))) (node (node (node (lf 1188963496839159814) (lf 3490139) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 101166211170440) (lf 900818891721572376) (lf 101166211170440) (lf 101166211170440)) (node (lf 13758980235) (lf 1130538755930636302) (lf 13758980235) (lf 13758980235)) (node (lf 16980484325) (lf 1153035862406725680) (lf 16980484325) (lf 16980484325))) (node (node (lf 96216999387275) (lf 774702703288090648) (lf 96216999387275) (lf 96216999387275)) (node (lf 12282405043) (lf 109964048957468) (lf 12282405043) (lf 12282405043)) (node (lf 16309199059) (lf 1130533261190987832) (lf 16309199059) (lf 16309199059)) (lf 69826975162423)) (node (node (lf 117108257235077) (lf 13423370432) (lf 117108257235077) (lf 117108257235077)) (node (lf 1405154423445291032) (lf 918839888777412654) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1126021967398977738) (lf 639588119879991308) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 70927023841377)) (node (node (lf 121508719730837) (lf 6641611572038928285712) (lf 121508719730837) (lf 121508719730837)) (node (lf 8523341871) (lf 1135030264285593696) (lf 8523341871) (lf 8523341871)) (node (lf 1990891) (lf 9002749776382260445198) (lf 1990891) (lf 1990891)) (lf 3457325))))))
set_option maxRecDepth 524288 in
private def p29448 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b4011843908761274255815302e215fc12a85c304222aec7e487970ebd3f2637b85f90bfe386635486b495773ee43b08f551f8a2aec1118a9d158b154c54d4abb9f922a745438a9315762b145618a770e0203e436b8e189f932fe47e3c55517e53f167d58723050103ce052810a8037178423584290116025404d809d1f921884255844d01da03cc2d1801b014a10a47e28fc69f933e747a68fb91f9215ac25482191f9702940764fc988523f141038fc7014a008c0a883d302160b7435a4fc7842608642e18ec50852081c0a78023037e034405383951f620f4c1b2872c9f8b15c42bb8207042e3f0e10c814f014a008a7a3c0191e8d3f0676283d30d9a0c2a2f0c5e11f7f0f947dec4051f393db61de8f6d11793aee75d857e9f5f05cc7d74fad84663eae32382749f431e9c2ef4f9b88063bea2f0c46b0852025404d809d0bc23e841df83c307e23e6c2b585970b323ef410c84a70c523e5415f4fa98c421ad27d0c09508d6026c2f085bf085217642ce85970b323ef425386291f551786214808b012a026c04e8f4d1d260fc42f08f9f094e11343148fa1012a10a404e8f4d1d26026c04585e11f3e113431484a70ad60fc406782bd07920a447d445e19e9a0fc47498fb9085208241038fad019e008c0b9844d0c423d341f882071f7208240678023029e3efc1e482910bc13efe7a683f105793ef621485970b3211327d6c0cf1f593eee1d3841c9f732644111890a8bc3042c10945df8bc215ac2ef4fb791ae20be1de8833105d3ed61a98fb391a2207e45b881e9f6310a4312844d0b4614941034fad8c5210a4749844d1f5a3ebe2d182069f5b10a43148f2b02e611327d5c2bd058a0a4c0754fa9821608627d3cfa31f4b2a6426e8a9e9f47088c5f98ba50dae2ffa7d0c56b05860f247c78217029e080a7cfc5a30b2e3d327cec3a708293e6e7cc8f4d9e9a088c1108a4c9f3316fc2ec4f97823604446dc4f95814a03aa7c9c4ff0d9d3e4608e8129026635da7c7c2350526008a7c6c34904c53e2e20184149f13108c03084549f0f0bfc1e94f858466190c3034f8380f61f9c45d87c09f03224c408c8af10213dfe3288f7d84c23dee406888e9ef322e44074f7780f6210445c87be9eeb0a441714f739a060c5c64a4861918622dc4304f71807e112a7b7c6070e821b2c2bf4f6d919a209a21ac42108693dae45c88409ed308a411f4dd9824e04cc6ec4f67824204bc0968db88e9b1cd43a646c78e821b1a7b2c4210c1e10d27b1c1d30a2a2aea363c6c70afd3d8618b8611006609027afc60f0ca51bd637a875c9ebb053c0c64f5b88f2161424a4f598b8a104c3bc40ef81de00340794ea788163a9a7abc59f087212ba7aac4e30d711bc6203873f0e0e1e3c3bb46e18de21b843034f5387be19c43a847958b7a1e527a8c73d0b421b9c3b047958e7e1e547a7c4070ef13d3654f821d160d107e2d2875e832b1cf43ae875f0d8a187c303418f831e003c0ca441d883e0efc20e4f4b8cc6120a24cc0a9093203b27a2c0751e893d2639f87070eee15cc3674f47837e02941094f17800e000478b4f458856151c7a1c64508c53d06308823e8a4310343ba451d8a3a14842bf47af8c5e19523d6c823104a1eb43d788ad112a3cfe38285e50ca53c6600380011e313cf618383d29e771bbc3964f3985fe0dc279bc04903213cd645c888e9e671ebc438855c9e63053c0df477b8e7e1dea797c8951e5b22944124f2b885208c402580229e5314242ae44a78c42129c2264f239e46194a793c2910575228e45c88a29e4b31f42bf4f239e3a2242790c6290096112278fc88310793c7645d87e69e37053c023833703211fbe44c823f0f6b1ed43f74f198c1e194c76b84369e2f157476d84369e2b22944384f1388561172788c42b08bd3c3e320864905c93c262158f089d47091401148599d462162786c85311793c2e39f82750c86191c3bd4f098c92117a783c23304e9138627085d89e0b16747484f0387e23a3a780c47f015d3bfe0c2817300453bf60b7817f00453bee14882e89d1f168c7474ef98b3e14a277bc42b08c53bd62158ef38c92118a778c2330c9209d2777c3e708351f2645787c89ddb0fa420d4eeb8b4605ec2984853919a214a3e7c8a50f9d236645788d89dd31cf43af4ee7917620da3dbc7b710b11ff646087fc90d722144354ee590d622144104ee3903e22dc42b4ee18b4e0f9c1044edf907a220c3f64edd87ca3b0a76dc837117621ba749c5a71d253b562d48ed48eeb1cfc3ba4ed98ca63b5e41b88bb11213b561fa82089da7205c45b88c29da30a441724ecf831211142984ecd919622f2765c3e508293b261d284149d8f0e6c74b4ec5846a08dc1e94ec385220b02760c73d07e61a3c3b04eab8e6a3aaa3ecc8c10fb13afe12183eb05753af608482189d77055c10b48159182205275cc42d085e15fa75bc2ff1d6b0a441f583d29d670fb4758c179040d3abe104820507da0642756c39303e13aae2ca874e9d5306040f94ea7835a085a752c6250895203645c87f08f771eec40648878f5a221c2f54e9f9d3e1db2751c8a711a53a8616b8e9f91a6202e453880a900b23344024e9d829e008a74dc4fd0a5522fe46088be919723344654e9987323a5e1f184149d2b0fac15e4e9381ce3a461f882088f731ee43ef4e8f82f6081a746c09d03e5) (ReplayFast.packedGroup 6 0x78c80f85311c5921ee1158fa490cf15a443388b710f540ce31a8fd6a06302a42bf502f8c1e40b63178650a057226432a5029824601ea813c60d0a3d409639086510c1a397a811c1cf00f94086096807a9cfb39f43e247ef8fde1f1280fc84111721efc80841c38296070c0d1501d8ff617ac418888ca03710ac03a854708c140662cf852aa02f10ac035845ea00f401c6d0489f9176227a3e5c8b90f953fe6153861509223fe27bccf7905e13ff61158ffca02b1e442de85dc904f233441383bca027101c3c9841a9faf08ac7eb5011825a01fa3e9c53d06961f4a807c405042514c629c84548a5b14b42b6853093a3387c7268e5f067e0c6c4e84fc980c23f227f7c3470c7a017c21185391fde1152806ce1f1c9a397c19f831b14fd402e14b80cd01fe3c02804c1d31c3d401e1538e5aa00b10a422550038b460812800c9e714363ffe1f382029d332a5c20a8e9907ce293c6df81f91c3d3ff613082f31ef33de43f84fed868e098a7c6c4ab0899179e21480451fd90cb62f385e50bc614f4711834b108a3e343824327865a0c9c1e94fc99faa3f24040c22b01013fee41b8515117621bc2b04ff98cb219d27fbc0a5021a042a7fac5fd00453fce163810a9fe3108c1a68e231fdf3f6c7e4cfc910893fb625584489fd7174c2af4fe98e0e181a1b4c0551fa90d8e1b1836907a53f9e2998462911322ec44485ea9f1b220c45948ad917222b2040c63b1f1901fe03f800101013f96210802d086d3f8e0f18f309fc30a641e94fdf83fa064a7eec02d1f013f6e115863d04c53f660a78e1e9faf0b341304fd5884618e429b84549fa7104c7e8c5c5042d3f3e73e87fa9f9b0ccc0c84fc991061fe27e2c60b0ca53ef631f871d0bff17fc3544fb18ca63e9e7b5888e9f4b0b3c1304f818842186428984369ee3396471f87af1f020bca2a8c42b08ce3dc22a7c54f0ae615427d1c0771e113dee27e854c9ec31b1431286069e8f145421b47d39c461f4c0d14ea588523a9274fc34d1c2539f641888990c9d39e6211845503421f4e3e988429ce7072c717c5391551388e31c853d08a9386628f8055112e01f43e1c8830f850dde322806b08c10dd61ba83c706ed385e01c81351f9538561148f609c2708ac70847f584560d241318f7b0ca91f3611582cd04c203ec3fa88af0f99384631a805d04c5116e215845a8fa722943e9434380e2117a0c4c24903120cfe1a183c1067d38360d785c30a9937ae0bd85a30a55376e2b8856b081a1dda6e8c7110a4136fe0a7818a9b2713ac7c84b3f803203447574a878e6a164405d8f530ce20ab4532c8c50fff229c3ff4803840a053c75745e19066200a28fc6330ca5137638f8e5e84231c7c73142018e3e14aa0ffc28b05ad006e00d83c3077e1784233846b0852022c04a809b013a376c55d8f4d07ea0fb40ff85c30b8a08041078a65042207f428f80d109b908062e18fb91e9a0efc1098201150e04cc0938d931d3e3742543ca87025239cc74f8e2e950f364474f8db684030f040fe820094cb02542f08ddb013a026c045846b00362aec7dc8f4d07da1f9c23381ff0b8a170c1fa83c3077e083c2fa82111e8e07f428f47e78c52095226eca6509ba1f9a2fac36d06be0a0226ec11d09ba37a40e985f48a3f02747dc846708d6025404d80ed087210ec25582550a3e1bdc3628fc905c609ec53287e7023a386470247e79c4639cc3f38e7c94cb04cc08d8e111c2e37ac3f3c1d30a6e2a7228fc51f0266046c70a8e131bf229946f5451f8a3e388c73d8e3f0a2e074c18e8a828a3f04747068df11bd23e8c18e85d1150d08062b9820f014a056401141ff9e9a0fb41fa8fb9078a0efc2148217043207fc28f8201014a008c076849d1d75147e7a68429040a168c2d384a7089a182431286290a3e1f9c0948fa71b7d1f9e6dc8e231cf639e471f8517063a0aa459f41ff8852053c0ff80ad0045147e09387e683ff0fb41e281ff0322147c2bf4ddd814a03a26edc46b1f2136262df82188fcf04cc3f38da11bb636246ee8a65854a074c28b8a649f3f102c2078274803711ac7c8801a9f2f10241b74f918f46177a74fc53903922a7270cc1dd0ba22a7a704c84b1182215226ec22309ba2a626ecc2d70e6e3a7a559cf2f07051fbe41888988beb1364559423f845200bc154823e8037119c23584290116025404e801b0bea382410182090b46169c253844d0c1218a43f787e7824e37646d08dd11bb618cc1148423054a1944448888f117622e43f38841047e08f4000830d08aa064429c814f1b2517d610885f51c133ef47a645f58412169c09481330852080c1048fb10ad6168c2d48dbf089a17d43148e091f4e0e840b8833b0e5a008c17f8731020e3f12704c4051d32085c6bec14f03211fbe6dc8e791cee39cc71f86330ca608a4154802f0fdd08467c88f971afa049c704401b8bc211ac04580950136027400d821115770e9c254c7a5083908462148413081e08447cf84a9094e11343afc5ed0bde3862108c40f0826102c7dc8f4d07960f1c10382110032034405280a91f621d7c21f851f030e15fc12a85c31f722aec7e28fa517f230045df8b8517d61c0426c80f91c2d3e961118a9d1f4a29bc5518a8d14be1c041768e7c95771d7435b86b90cba1a423afc429089a064431483a106750846207841308163ee47a683cb0852)) (q (ReplayFast.packedGroup 6 0x35ac0f0819d9006387a0a5ce2d06ee39340e38d6b029601a471681a300be394c3248f111cb20ddc7268d6b1c5a068c02f8e5308ce394430781c31cb238b40d1805f1ca635ac2338e510c1e0ddc726834b033a398478b809d0a26137473141a386ee068a15fc2bf07860b121bbcd6b04f6052e71681c91c5a38d4253814b1bf2396402e818d1ad60ddc2338e510c1e18d41158e3f059a3dfa0a5c05d031a39646b5837708ce3944307863500d6052c3e88e1f04561944448888f117622e441b87f104c20b1c43a809b021521d66b5803b1cb2183c2108019014a36840188437886e3e04284883d9f9a397a3e8c05d031a35ac1bb81a188ce394472c8eb7107a220c44b860f033f18d4328414b9cb201740c68d6b06ee119c728806b0856079c70f814b1d6e20d445c87d10342067c1a68f431cc1067e02e819e834314cc0d0484180d63bda3eac569077a210443f43779ad601740c6806b06ee0d3473086451e210dde02e818d06ee35ac0358e590c6a384c3fd8831113222d47888e590c8a3cfc73044a79c5a38d402e81a286ef10ac1bb8d6a834738b40c6842b1ad6396472681cd034638d41158635068e38443fd883110ea22647af86531ca2182423385510a1215741bbc5330a760ddc73041a3834635ac253818c8347068c04e8d6a83870e047978656834739647268e2d039a35ac79a86310a760d2c3d68e7306fe20c418687d50386068c70f814900760644284855d10e221cc4528883112a22cc79f4f35831a19246b5806b1e22398472c818d1ad6119c728860f1c9a192471681cd1cc61c7c72f86570a2638b40e68d6b031a01ac2158895114a21c4779cfe70ab9398e73185df083a174c54f4eb7806a3d1a72dc06b0fa7190478844a780d63c22108c6311f9e3a7a0c6c211201235ac75b8e2d1cb208440e0803b029e1f4c304860d0c16183c72f8e5b1ca21494214818d089a129c2558eae8fa73adc716814f1ad6019c72c8e530fa608440e08a838c662a0c79a851e9d6f072410845e78c42179a559c4091d6d1f7e3ef83bd1083221441647d39c6a1f4c13d8d6a8fa7084435dc1dd1c9914f60a787d2865b0c340c842119ad608441968e5303c238b429c8e590c66108c22a8841117221b42af85d31cc62114441889703ce393472c90270a7a397c38f8e60865b3964729863308461aec7298e59065a35ac108863300ce053c54188b9111e1952541c22b08461fc4420826308aa0d1429981be865b35ac71a827b065922ae2078218865b394c1088e4d115638b472c8633084614e422a88451106225c1198a830f5e3d7c28f80211cba39441968643204a3982455ce53029e22ac4228883112e2a0e72c86331ebe147c8138fc50f5e39443048e5f1cb6397421485250cba3cdc36f8f84915735ac0348e590c66108c22a8fd50a6639843e9c36d037d1b6611587af059e3df2108ce530422387c36c8e610e461c847318e5f0a2e39643198655112a229443885d30ac11b6629b8fd5108222e4436855d0a2e397c3928feb1cc51a9e11582cf1efd112e0df8019021510fe306864c8423394c3538e35087e39647268fc91cc2387c74682111cbe409c18d8ab2842335ac72c86331c3e200c728803f0852189422585090db2179c72d82111f891b6670f8da1200607e438f8e630bbe174c5894211912a229443882108d4f394c21f8e591c3e18cc2118d6b0d4e38b429c8455108222e4436855d0a12145c28a8e5f1ca21894214803f013a112a353ce531ad639643198e1f1c9a200c728803f085210fc1198423197e025c7468e3f20021b6473086471f1a0db480f888f112a22e44528841104a11541c185330636397c3128f610d4e11242f3847d0532199a36cc5371faa211442088831172225c4368f291de510fe21f8280842315842e98210887f39643198423087e1aee716853908aa21144418897203d10fe70f8e4d0fa639843238d6b00d208cc72c863308463e341b682c71006394401f901f1122223c45d88b91156210422a8533087e39742648df9020a027c00d8f70887f10a472c8e4d1c3e1a9c72f833f0c1a0c6c28b8a830db21a7c35d8607087e4032353c4290d8a3d84353871c900700d47af8ed71e8d1f4e6b585371faa211442088831172225c436855d0a12145c28a8e5f1ca21894214803f0896200c716814b0fa5200e2848d6b007e10a472c86330136006c7798fc51b42396c0fc84a7100627327d2c00d02151f4e21187d28a7b18cc1a5853d1f4940de1198f9f0425400670f8da103f2049c8004b3f8b4e2cfa7a3c4210c1e3d1a298c4230a611fd631a87f4a06b01dc77a502b82a615fa812ce590ca63f143068e5b1cbe3d8432e87af1cb939ce3188e72a047108421b4fed8456098a7d5c22b0c6a3fb2779c0451de53e36039823306da3eaa6b5cd6b1c7d3bce2148e590c66147c7e286091f1a396a739c899116a3cfa6b5cd6b1ce614cc7798e53204638b42a381db1cb23984318902510621f148085025a0563962811c1cb202239643e288311132407c2f18656a03f195472c4fa58f5a0e02779ce59084618cc02a845503b6407a739ce7308560a0c03b8ef29e6300a48114e739ad6394c23982870506015472c86331ce6387c01481d500fa407c3e28fd51062398444c90249ce73e947398e2d00e60d6c7984fa580aa396431984230382) (ReplayFast.packedGroup 6 0x50c442827b11692216789814b117212fc140814b0ba222ec0e988991fc622141af888d181922ee0a585d11f222aaa45cce551bee38cc71e86351166203444786511ebe182c72785e71cad22de0f288b59be612fc72548b380b240ca458c63504c122be2458f6491531cc4362872e914f1884224488d8a6e3802445c14b11162232452c4a9152d226e0648022911b0dec2e881dd111a2aaa445c87f012e222a44cc4bf1bcd22364418a9691170dec2e88a1b110628b2442c14f037e102c6c448838f4e1072440c60f0a3d1186324846090ff04740998df090fb0194788487980be39e23e6c0590f991a9e31a86a68db318d436c48778c6a195243ac3df150d21ce1198f0a90e31d0c2bf419d88520672431c4291ec1217e0308ff090bb108c711484f84523d02426c7351ea51bd639e86f49097135c7ad48458b3e3b3a3a9c7350ea508f6114823c848308a412041fb83ea07ea219c42108650976115825c88ab108c22a42618456098212fc22b04bd20ce2078ebc8edf1cdc3b7476b8e6e1daa3b4c7370ed11d3e39a874e8ea31cd43a8476d8e6e1db23f0c8330fc11f4644287d0907b22144314831910a213a3d6c8310f591f1641887c489f7220c27d47b191061ec241bc88310e520b644188449057229c4264063916e018a40bc8b7102d1ef646087bc8f5723043d548299182212a3f3c8cd0fcd206e466881a904b2294458480f915e21723f1c8af0fc51f1e45d87c6801322e400446c391521b0a32dc89b0cb517ae44685ea8ff7222c2f54569910215a23f8c87d0ad11f9e43b85688fa321fc2b447bd90f215a227dc85f09f50ef641683bc8f6720ac1de47ab90520ef2031c7bd00c500263d580088f631ec400447ad8f6600223bcc59d1f311dde0308fda868710ac1a1477384663e7a3b0c2310fcd1d763a08f92847f185c11f475b885a3d2a20fc73d083d1d662018eca8d9f1cfc7a746bb8e821b3a14dc2350535199e39f87728bfb1cfc3bb45418e7e1de2241c42d090509561188254888f10a4223444d8852113229ec7430ccd141e39e875c89bb1cf43ad44a78e7a1d62230c42b08c10c2e11b830a893710bc28344638e7a1d8222fc3e11d551126214844888bb191480d44378e7e3d621bbc0771de10d2e2148f20858b1694760427580b601846f7419d894611220c6c1dd0701052e0a58d6b01360674729818d00c238d413d8e4d08da077400d82c50952274a0a5cd6b033a394c0c680611c6a08cc02d8df90296019c1bb808f026a0d2c21b814f01fa041401185fb04e910de6d08d6b033a394c0c680611c6a09ec72682c50296387c0e881f91d32293c1df820286970d2c0de814a86ef35ac71f82c50296019c04f803b007240021a5cd6b033a394c0c680611c6a09ec72682c500b637e40a5806706ee026c04781351b420d2c0df814f041a387c0e88e98869735ac1bb809b06950dde0ce8e53031a018471a8d6b02960b1402d8df900ce10dc1bb809e886f0034007810b04ca06fa1bbc19d1ca606340308e35029635ac13d8e4d013611b4162806703ba006c4ec89d30a6e1074730853d0e3e27421a5c14b033a394c0c680611c6a0db4730835b1c9a0b1429b81dd15510b166b5809d1ad6025c6b5814b00ce0674729818d00b637e40308e351cb2078470f86331006394401f8e3f085208cc80080a503430694011419d833a35ac0d0827b0d75068672c8d6b0342119c7288e350c6a08ac0ce81c10296019c4018f5f1c3e224444788bb117220dc3f8834b1c9a0b14000803104c236841638e3f059a37e409a887502150d2e0ee819c834338d40ce842b1ad6052c033845d08be15042a285fd0bda190472e81dd1c9a396431a819d038210ac6b5814b00ce0d2c6fc81a11ca23d7c40188911c3e22ec01d814f106e21d401141a1833a10ac6b5814b00ce32fc01f84490aa2167c2bf847f03a63f64011419d833a35ac0a580671e1206742158d6b0296019c72c8e350c6a117422f85410a8a17f42f686411cba068472681e5069637e41bb8e511006387c01d814f013e0dfe07e802286ef35ac0ce842b197e00fc2a884490b3e15fc24d86b4869735ac0a581e51cb218d4115842b00ce32fc02c82d304c21fec3f88831117222644078f5f1ca200fc2a88449013e167c086857f1c7e127424d900705e106861bd8280833b35ac0a5819d1c6a09ec726834b03c2053c01d8649034239642338e510c1e10ac0338f4508c6398429986310ca61eb444a837f114a0c344388f2903210d2e6b5819d1c6a192472c84671ca210ac0a580671c3e145475b8837117621bc77941a38d8a1c720cece590c6a06846b584671ca2183c0a581a31e8a39840ce803b029e0d2c1bb85331e2e142428981911cbe0c341998e4d0f5a0dfa1bbc14b029e35ac01d81a11cb2119c728860f00ce06fc3298f19112a14244528191104a0c341c3837f1c990d2e72c860f04c50b160a5814f1ad600ec72c860f084210da0cece590c6a35ac233819d1ca1098e31a822b1f9e098a0d0ce591ad6119c728842b0296019c1a281a11c6a08cc3248ef1012a3d142318e610a8a18c44018e1f029e008c7cf8107043106866b584671ca239640a58f451cc2068c1a48e4d0c6a0d1430780670342387c01d814f1fc614cc3298895114a21c42ae85090a2620f20d0c1a11ad5068e72c86350296))) (q (q (ReplayFast.packedGroup 6 0x10727f3c83111a93f7e37485069fb71f4446a4fd98dce141a7e6cfb70edd3eae201841a9f4b1c043b54f9f83f60c741574f998f4e3d82189c31303f53e4e2dd85da9eff0f5c2c580c11efb059c0fd4f71820a36227b0c5970bb53d6e1d2841c9e9f3d3c0fd4f598f4e3eea7a9c10505d1216e12b82e48f771eec42d4f4f90561f727a5c645202d3d1e41888c69e87231441584969e83036c1044f3f86b6085a74bc401070a3a5a79ac39108393cce13282e29e5f16741044f2980ea3c4a715c61d1c5520ee28a85611e2a00d441d8dfc9c9300dc7248edf1f013a760368e9c9e43053c7954f178c7a0982785c15106153c2673283d28a6301bc2984ef5824201fa3d9c2d710161eca779c07b0f86225c28f4ef180e21f4a30cc5190c313b3e26787b70fe139e631e80531cf201f275ec0411d7a064c762889a9d970f9c20a4e5d8c523972196c61d06593b062e182188d931b241854ebd80823f7a755c6111c553a96314804b08991d6e054875a9d3322ec03f4e7d8c6600ac3088e589cf31efc7b580c49ce70a6c1e94e658cca0a6a731c02d00f922ee3e188ba9cc318443178f231c55397e0ed807e9cbb012c8024e599cfa01ea0b4c1690481395e16988b09cab11940ce4885809222120cec0450339394e2c584f51ca3125c727c82b0fe139362998ef690f718dc43d4e4986323922725c61d0869392630d82409c7f076c03e4e3788fa14f23e7c2ff06e505a63e781689c6b04e4719cfa5013d38be76c84349c5b019409a80a5111938ae01782a31ed1217642e87e49c4701741a38fec9c0700dc70182409c3f15ac2a641a98352056270ec7d30d69384e3f4881105e9380e78e88910a3d38062b985d89bff00dc30e8dfd062e20fc3da82409bfb14548114dfb8a6611526fbc509032137d602c82cd0c6a3ff26f9c611205937be30e8f691dbe408a6f6c02f0546184431a8de79e46213a421c3e5082a0f2416047eb9e66210a3e7c7cf0fd531b60bc83ed0b4e081a635c0370c2219444488ee71e3a10d47b48485053a385a606c6110ca50cb601b90230482142419648b5903a0d4a25bc0531e6112c6258856f096d1f36406888d0eee00643e6419b8c7a01841158423101a3dac446877708aa02840cd8008911b18f4030885d901a3fcc13047818d121ad2298c2e10c863c1a1bfc14f06fd0e062058372839b07341c0405780ae21fc0a544c18c1e1302062c05f0a61015e0628057111a37dc3c08ded00be01a46fd85e3111e3dac42e8c0d1c011e06062888d1bee015c0a5827b1bf637cc6f885e3112622544088f1505e60b1c7c688b51c0119861c7841485670f4c15986610f0122e6183875c85330a6430340c591720312543c525089922d60ee85d10a6e157a457c6650f03029c14d40c5818a015c0a58781023e22342e8827b0136027472581dd1b26276a3c0c05700d21e02446c05700d23bd23c0cef51c791dc6202841a8e97149c0c8474989123d9236ccf151085196e7ea8537116919562cd84a68b9f0f0c10444c19db222ba25dc05d1f5512e6448864c877b100c20c42759ff63ada108c6411ded015e062814b111a0a04062814b04ea015c5438def1bee017431a85e3111e3dac29840578116119c02b8def1bea017431a860f1ebe084413188951c023c5439087231bfe380c28983bc80af130402b86350caa38ec3078f5f0422098c44a8e471e2a1c8472285130e4639241dec5cf0ac206642ad4275818a052c1408de7150e37bc6f88df7045618d413a85e30db222444478893101a3dac46c877704c20b1c16482cb097212ec1a284551bfa108c6358c6d1faa14d47008fbd0e421d8c3b88dff1c0618342e787810e8e1d2c3a487d1077a196c17e8888950f2a1c32a84bf1c79379e045809d012a119c7098ded1bde37d431a860f1006379c0a78fe3068a0e1c13181910a123c62709c4c10caa384c71d46558caa22ca709c63500b2183c7af880304c6223c1a2880d116638a47f18e1a911b37ec25f8e551bf6022c4464e119dce22442f14df9882635ae2e282188983130477b86411c6d22ee44b85e28cab203432a488d89823bdc3208e648f9b0d140df40c5818a22343e688bb1bda09ec6f981c7114922ee0a580c5111a1f3445d806908c209ec45c8d6a9b4305d40ac4d6b9ad6392a457c031115d35ae0e3900f152d22ee0348461117522e625f814a8c33186481147cd8f9a03146f6888d107237dc0e48e2f1bd91f3641c814b023a12fc72a8e33117238f431a8d9f01461f3265fc53b1c8d30363239036950f12fc71948b787ce081a446c839038203140a5888d1bda22dc6fd4a0f9f4e178a446c0c5012e223245ac8431e2a157a446c14b023a22d444649d5860205624e8c30502b123362d38204918314a42bc84ae917712fc71548b79bee017c29c863308aa210c78a85d10abd0dd61cb83748caf112422386250a55195644785e38cae178c32a48b58b7e085244cc88f0c9922362e88a2c910b1494752483980d63c4a3e4c5c50435045665e857e818b221401c803f004a052c44680c51bf637dc6b98df50c66222c45740c5911a052c0338885007e00e40078091037e023c01d84bf004a39546cf8e4f1c3a0454051848b115e275441c87c9018a057c0b08a0f14560e1c3778188911b019c789488b9dae3d7a442c0670296222c78988b7013e) (ReplayFast.packedGroup 6 0x45fe0c0852ca2fb10e4296517b8e161c54303517981760ab21c0c2ff070145de87686b2a2eb0fb41035173813a44e28b8c3eb04a244c614882bca1db1a7c3518606a1c318d47e24e038c3a380a59fc00d167d186e30d9130a1570fa485550dd89ae43b27ebc5b921c1395e2d290dc9bfb014c72b4def806e37ba01ac0351bf91ce602c8fd68d871ce436144fb884e13ea7d2c3fd1f49451e1f791469c9700dc7254f1780c23c5a837c58d20dd186601a8618a1130f7c8444f4187e23d027f8c5a31fe145be2028d88a26b0f9c7474e198c463862195c32b22692a1e3128a86a13b0fa484e50d78b52435a230c07708c11d860258760a2db1014871516b8b7e176a8b4c20921f603b28b3c2070412029477f5165830a082a8b1c2651f2d3e962db8fa4a2c31c2c38a86788baf166427385d6a2bf036c850515d84d21a8c768515b8f261b3a8acc0dd2195455e35291558f1610da8a9c3c9077e0af28a8c41304313bb63cf8eeca29f16fc3d485dc9e671024799514d8b8a104c2fe458b88f2162c2b4514b8ad615cc82bc6ef20ad45260d6840b06dd451e37484dca28b0fa420290aaa0930f341e08243057940161f583a104864014824514387920efc34482c0a2832bfc05c8bdaa27f01bc7d6513d8b4e082220fc68f083d104620886a50ee93fa63868fe8a277104c2e284370bfa1a847f4513984860a1a3e4c4130f9144de34c8b8c9c33010c15c8254876b187c8894357805a183c70c86330c1e147c0168891111e3b9c7b590230aaa44521aac357076a0d5234dc6590d351dce3b982168e771ce439d888687670ecc1d887f0a26b054436448b180a622c276cc60f1db23f72196cee71e3a0cb2543c049150d44ce033814f03c206fa898c31d04813f3e7e78260a25f0d1c131512d806e18747b4512b907e1f1403f44a188ca12841a541698c360c740b451298c3a00dc7c1cf831ed1449e31b84c0a24b16541f087509ef30b3c7bc887a9cf3072c73c4edf806e187476f8e2aa21f188401f846b221d3b7e76f8434a247119c77851218f0a141a88fca2913ce03044fb511d8db61aea88dc2a3166543ce02390f29eef01547bb83689cb300b472c4e7d80aa39f288cc0610d4d445e0248dbea22b015422a51138cba3e12888c6310ca5443e2508448a21b01540ef807ca21717dc348411393ee2b3c05c8b58818f028c08980c69de701543058ef29143228478f8434a2130b3c792510781360a0a72cc60f1cb11bd62d083ef0de91fae29b87eb1fa944161328393050919e633c86810c0d440e310861f0a4d44062e18717037a153287fc79707ea16a486b8ee90db61bca87ec5a3015a02942bf83c5041143ee76a8041216d10f6271843d08e943e60db81bb004543de2d9873703ea16243de50f589fa14a2879c337219943c614b82e8a1df10a421684aca1db161483d46f38cfe19dc30346e38dc61bcc30350e1851603e487050eb8816170c0de8216a1d316bc2d98bfca1cf102c0d68212a1cb170c0d7821490d31edc43450e38b8606bc10b50e185da0ffc34c8dd8a1bf102c0dc8212a1bb1a1425a50db81c6082a86cc5ed0bee1a4435a4085810a051286bc3f50a0d43562c88f432111421e2d49086a16f16a485b50d38b520fd43cb8506a1a3025c0a350cf8b520fd43cb8ee8a19b189c12a50bd8b5242f22e0c41105d71c3c2e085fc85cf0bac1e482e6a19705ec80150c98dae2f72850c3ed2141431e34284aca18b1e4485fc6a5217d430e0bd8528a18306cc0f850bf8822150285ec179216d42ee06e8ed4a1731e642ef50b787ea081a85ac69905ad216e144885aa167037410250b1826e0ba2857c7a30bb542762cd909c9d431a64750876e90eb0a2c1768874a15b1b5c19150ab875242a63cd8418a1270ea484950a787d23ba2852c3e307361062851c5bd0bb542860bc8202a13f0b5c3dd84ce91930f747bf86d70fc22324844509d8f423ba284dc6cb09353ece7d9876ea1331c442fe430f861e07ea80ac4e70b32405284bc5971f2542560ad8202a1270f9c20c50918c4e188c231508f81ba3b82846c685083d1e261f484070f12106a845c5a107d21e7c7ec50898ce216443a9508787ea3ba2426c591109942161fa8e8ea1071c8c2a750818dae414a83fc6270e5941f604b83ab050d41ee23c8496a0f316743c685bd09de177283bc26f1f2d41d63d887faa0e71a0c33d86068cc3100433050718f4a3faa837c3db0dae1d3a836c24306020ce2835c0d720d51e761f9879ca0d7032c011506985fe0cf2833c575096541963e888c684d709ac1b74ee59dca0d4a831cf47092541861a9905f9f661daa82ec7a32079416e06f8146a0b311e42495057830214aa82ac79120790d4612b8350a0a70f6c769874e8f3b166c3ce504d87e24132828c50102b11e763ce9036a09f1e7481e504d8b3a3d02825c75505794126121833aa08f0f947d5504589fa152a821c0db040541063d28f5aa07f0ea4441503d89de177a81dc479099d40e60438286a06f1a1c774503381be0b021c8c40107221052816c5bf1d4d3f3639b870105f23f32812c3910831407e1f48faa9ee3103c7b8501b8f4e106a80bc5b908f2401a806c669092d402634c876c9da73b4c19150078eda21642675005879a0af2800c0b103f53fee3d38fea9fe710c40ad85289fe3061c1034feb873a)) (q (ReplayFast.packedGroup 6 0x5dc10146cd86ca1b32404cf671abe049c6b74807801a48923fec1e5042d1ece18583d28d1b1a3437284dc8d9b05542b2c6cd06150aae17c83d903ea0a2c1fd82d70f66201c40485650fb21ff440f81fb05560c5c1a947538b7203e43a94f7d87b23df2961c3ab03e14abe85b816b255e439a7bec58f1ef94b0630f86f6a563169c0bb92b0a4c3069c93052bf83664af603281f0a34f170c8d352bb8d323ed295cc03903d14ade36884a6a2cb168c1f880e122c93f861fe8fe0a56b170c7bd527f87d2100493f52b3808e0aea958c0e30409458e1829162a55f43ec8d152ad835a07b280ec22b203a097a955ced521f645a47e590f09da73b4c2ff52a98e121c4c8394f6f8c8a3dba953c28b05da488a952c28b07ae1eaa3b8c3e70ee1039e34480e68ea71a6493e45ff87b61d4a2fcc5f90bfd458e1ca9162a547056c19152a1902a0c8a94fc37d06454a7685b90fb0321107e1f9841ea5370fcc1e95299848e0afa94bc24705014a561d58284a527006400b810aa5230df41a9528f860e0dc2946c26508123b427dac3fd1fc21c040cc8fb49f670ff47d98358a5171cbc0d1c1a30e614a263a0830907a54a1e36b858d02ca414a7f0c5b71fc14a161228091050d4a0e118823305014a0638b872ea4ff1e6c8124fd98b423f6293ec47909b2133a072c24501ca0afa93dc03901d53b262028ec8a4f3066492d5277880a49d61f2841aa4e71a142534e57885210b491f8e568d171694345525d8502497414252718dce1caa345c68b24df1b94253526d8dce1cc2935c6e7094d49a63be8fbaa4cf3ccc1e69162a4cb1e4c20e5263871a12a2930c30522c5399616e8e64a4bf0b941e18414a4bb00f4866525b87fa1c047da8fa4a4b31e4c8e95257860a0f4a92ac3070ebb1b743ae51a989c646a2929cef90af23d5a856c167215949463758730a49f13f4706524d802e062a925c0650215492637586069fbf0fbc7ef52478aea0862922c78723a549062018eec821f36cc0878e04a3f749048fd80eca4870cf4023833aa483005400580eca47f007400980e8a3b709248ed523d88ae11ca91dc29701a23c0283bc4fd1df310e477c41b9837241da91cd1c517d548de8e19088a46b01cc1734235846a08cc1724a6594ca0aba919c26905cd3f86380876e9f2f1d0c7f042db85b63e5a918c4fd0b3e10e4293522f837206d4011522d80e60b8a8cbc741232d48ae0208043067d44861f786e9224148a62e291b4a44f104c8da52258016042a732c0ab1cc9436e2d383ed21b522662058898a4431bbc2d19220a133103484c522387fe03e434c85b909b211e484f42ad87be0ab4532875284d7102c135518385fe460a90fd21f170948860c38e9a9d4316e4750521f85da2d4a8efc17d23bd41d612d825920e948763c791aaa16b0a2c1ff80f92169486e20282189d8f101476352198d421dd28e0c68708c5401e06791c100453ae62e28eb89adb16e4803410f821e35b290bc3eb049e47d290ac4050831484e2e181bb0435140e2ba80cf015d0c0e28187090dbe0c0a908c6470e5d0dbe17f836ea41f085c0368218a41b0fac0c180e10405482e45e88cb1f4948262b98216a40f03cc10952058072027a901c49b0afd0ca619483d2a403206c3eb51ff87d6093c0c18338a3fb019c0df51fb801e06fa8fcc27105c947de143828100d23eb2135c1b904d53ad62078eb4a2e31a0c8b851f581c20aea16cc69905b1226638b81bd06e51bfe2c8848d0ea11bee37d86ff110e226216cc0f905b147ce121838704ca0a02439c5c5082621ca8f8c6e921a547be1f791ed8f2e42328f5c1af03d947a63778181067d479e31f871ca3cb1e5c3439146a3c71bb4125833ea3c31a2415f513b886e1a7489d41959d7206528efc249067d47761e482c2a3b705f419c50098b7240228ecc0450a5146ee20985c52375475e032806d03d547562b68579096945e60c08301239508de11b9178a3a71a9421b4eb187d6103c8508eb1019e03842b585711066471c01150678ad6419a8e8c6891f29473e3a1829507a509461f582510dda0cea0d0c1ab034147363c58dd0a397069482851c984860a028e3c3011d69468e08491a2a38b21348e1cf47230d436e0c190daa3830a040348286a37f01bc08551bd81ea1f228ddd1b5214146e61278f94a36f1b443a751b5843202948c851b38b8a3a9a8d8c0ab232146be0b88183004546b63c591ab8e2245328d4c4390961461e2c88671230d469e87c82169ad70fac1e68329057521ce439806f1ad5112e8a68711089510ee21d884085330f341e18298a34b0f341e1833aa347041c01151a182da008a8c0c2171d7606fa181c3030d7545f62c88595163945e618080229063167c21c91810a4d2006176828b07be164433880bb22f22004418907a8e3706048be47198e361c628cfc04508e94676103919d04110a66762829907a5467602080eca337082410380411f9546661218282a32f0c0c1e95195885210ac2365193a32202ac05282c0a323085c10c918f80da042a8c6c0450899112e2e28413229a085c10c870f00da112a8c5c019037d210623a884108d9462621c84ac8ef71714209877a8e331c6430351678b46459a8c3c0bb20f7136483d51798ce245e271bc2951c6d039e1f880e7058146163498436a307102c1e94ff187da3fc28c0c5790959) (ReplayFast.packedGroup 6 0x3bc20e87d3111a3c5c006809f0382089e36182268fa737140ee83830f062d2c5ed8aff1192158239dc34b007e1124223809f0c4a165c14081e7266214aa263c36b09d6396c27784e701de070c0d186ad0d5e13bc27380ef09d6135426386110dfa18d426286511b0222441528f1d0ce51bf63088daf1b560a943198f230ce5131e27384eb098e36bc6c08da5098a0d2c3078dcc898f182c2638dab1af6131602c84c4898f182c27784e709d6131c6ba80611f9e360c8b786c385da2d2a263c4ef09ce13ac26344c5859a3f3a1b5c4eb1cb613bc27380ef0386068c35686af0ace09e41b584c51ae63694263c11b1b051316319842301de135411486110ca2224444788951dce3c747b5873b1e2a19cc1528c5d1b02016c22a84c5098e1b0c01b90231ca6392a361c0690b8e373401f8447013e14240e085608ce72d64567823d1ed244b423c859307b200cc7a7849486d709e46ea8d7b1b3e0a942f189f7112603e440882ee85af046c7098f68834735642758e5b1b6e13bc27386af0d5a36f4305836b1b4e159c6bb805b05ae190c319864d111e3dac22a8fd50a6637047c6827b06da1a940d1456780d214c4170902d1c650b5e31982d686d7396c6db86350ace01842e3864d111e3dac7c480c51faa14cc6c88dc10b7e0dac2ed85970ce6027c22381c103c236d441d8d848ce70034446436ba2a208641b5840f1f79159e03382d79b223ec406241c389de139c07786ad0d5e13ac0e18a291b76369c6de86930b8e438444a8f1505ae36dc32087d308b601d42998d910396157a16bc63500a64384447880d1fda225c3e18f6b1122182c7e7822b1b8613542118f891aba0b5c73e807b1b3600b41a58db485af16d41fd889f0c1603e4517828b05ae427c405856708f211ec33988890e8e0bf437e86c2945f2b3c10e8b4b074a2982514c1c309de139c35684eb09aa28bc6aa812d0c66015403c80ef13ee28a44f3847907ba0a0c1a58e590b2612546e688511de61f8401481fa9aab13ac27384ef0d5e1ab40778ddf025a360a517c1c309de139c07786ad09d604b44fb8a291aaa377c6ea8daf1de237d46c041c389de139c07786ad09d63e8c6ad8a2f1b6e375430585e3112e1f0c6ce8dc503be070c03f8345022e14c46bd4d9d9b3a045c6bd83950a6136764fb8277054a367a6c1c9f71452286c338909d268128be27584e709de1ab40778d5b0c6628bc6de860b0ca2223c44b8f6b0f86357488a853300aa3f540628f311b8236446c2835d00e63f8a6aecdb306ae44346da834b1b3528be27584e709de1abc35680ef1ab604b473e89f71452357413b8da51de619c40168029145e36746c1859b110a129a6aec8831435356e6ef8dbb025a355e4fb8a291aab286c338909d145d1dce08684e701de356435784eb0b7e046c6aa8d5726860a1c141853100de0d6c3b94d57821a03bc6b08d59023635547788d5d0c660d2c6ad8f5f111e20347b593471aae14c41708277205a107454b821d25dd4d1e08685bf04ae3c5c3bb8f89050a0b1c17683450a662d2c202933f074a4d168c59190877b1e941ce83bca687190c1414fcf8c6a3f3a9a0c40508360f9c44183a9145e2c5410e8aaca67f16fc2028216a67b0374258533b825e01fa814c02720513fe6029807a90cf219c29f4f898c7a3e22450c491006222847fc5339919e1f640fd53378af215bc29353358b3e149a999c3e3260a1062998c5730bb54cbe1f484dca34f10148d3532d87521e94398532b801a002c04992cca4f30be493c532987d21e8420d5327881e17146fc8217034a468a992c685263d4c8e1f4879f21194c863cb841ea63f1e5c935531d87561cc28e4c3a12391430e2d190c2a21b00ac886468d87e61a32930c39324c1477e1cf91dea42b0f9c90a51cb82de472a8bec58722f940261ff9008a637165c8b5461b8066186a541c06115051f3603687cc9f9b0ff47e6437f80da0dfa98ccbdd0ab22a5a98bc3fd16e54c564428338a6270f7c3a75311909a2b328f4c3a323d14c3e00a800b01e106a60b681a8a61b21344fa530b802a002c07453098c92181a983cbf50aa62fea8c6c045089112ae255918ca60b0f1c1df833aa60702ec86a53018032003c07652ff8dde14ba97ed2d111d546e61f582bd23720b0297dc5a908c548ae9158f948603140418052f9843e238297bd1af040d4bd69158fcaa5e7274c978c559143d06a628281a8a5df2b341768adea5db16a476a80a522d1417e82f8358a5d7088450952e9a5d22a6c2ab8bf0a5d315642a98a9c9ecf16242c28583163120264048f67025204cc6ac52e78b4e12b26d0c0d900450c061808da083530c040d4510b8bda442a972cbfb109a2d42971ca1b04422bfa970c45d042d468602091a0a31b18848c652df89222d6296ec5c71e9a279410f89d2a5b70c040b68158a5b306bc2a5436f80da01bc1b752d785da2e0a96ac5870b0a2fb289ec0dd22794b4e2b68158a31700548c550d58ce20f7c86a52d18446243a924c5a31e811b7636e9248a59f025c0a2526b8b4249aa966cefd03e54b2e1c7841ca59316843708506a5471b44951502585f24a921ccc3e720490c2e1c6839906154b1e31386f6a58b188c12a52258ec2095431184ac8d9b1b341e94fc19cca3f02784c019060a3c228f1c3a123c547d612291f49adf168c2944d5f81c2)))) (q (q (q (ReplayFast.packedGroup 6 0x3adc7c08c8d1a46078478d42ef84f209f4031800105ae11242f188931022224477383d10796334c02d8c710bd20b1c172863f06d633447b2848505e60bbc093829d1c2e31322f4c11f078a15dc1e5841503ba18ec54b809b0bd2274a31dc5770796027404b8a1b0bd3049c8da8c4c8b9b2df404e8a6e80c709e413e85e3112a3cb4031811f07960f142bb873f0af610542e68cdf031a07742f4809d15461c042a48a9c8bd32f9454b8701035e2f7a2e6c0611a4a0d240c6411f99f201846674063879609e413e819705ae112401e8079078a15dc2b8844f023e12ec07a86730ac617a412c8cdf00c6336c3268cd5118610542ec873d0e7e2f8c5f28be10e5a1d942e686b50da219a43a645e987960f441728563078a18ec2f4864d99aa0f142bb83cb0ae21932339c27d08561d0c3a082310c8241fc303463b8796158c31d8cfb0ce61cbc3d185d1171d19ce67d85770ae2026c2ec85d10266282231dc3c50aee0f2c2b883491a6618ec326c09b082a17642e88133144518ee1e283cb0bd33e745be456380ce04e4234809f21c63ca225dc5770796086208fc3cf079609e413e837100020b5c224880d0e860f4439f84bb05c6047c2b188b3059e179463e45638e861cfc63882d10bca336a08fc25f16ea31c4234809b19aa047c50044bb88560f3c1e5827904fa0dc416b85e311223b9c406874307a21d0411884bb04be333c2b182e50c823bc4891860708d233443118cd50e9233622b1c56316e912ee13c827d05ae11243a1873f058e12ec66f82cf1a92179632086a889770f3c1e5827904fa0dc439f84bb199e158c7788bcf0d32336a2b1c5770ae202742348cd50bb217440ee8a92897709e413e82d708920b3c16383cf07960dc403388ad0976027404d842b0e861d0439f82310216462c29984570e0a181c35486bd0c4e351a25dc27904fa0b5c22482c905960b3c1e783cb06e203d422785e31122227c45687330e7a1cfc7788bcd179e309c397872d0efa1b4479485b9201214cc46788d30e0a22fc3db85e90bca1b0426987ab0ac611e41ef86750e99112640683cb079e33346718635097632842f188911dce11241b88cf3069202043bb825f00b2339c639873f0c7633942339123179e1a64677463b800200f44018f191f02321c2848cf1066e07846be4449901a338c2f188911dce12ec6508f6b0e8615f42bb857104621124673842b0c8a11747b7836b08d2188c3138ce519d233b417a8cf08893338c25d8ca1078a0f2c39f8f170eee3e2416383450a663ef48998cef190e1a6425e8eb719d23394235841517c90b5e44782d70bc633aa16bc88f106a09f413c85e319fa335c16b8d1d1f9211222b3c7430e8208c41b586071a1a189c30c8d3a889309e413e888f0bc6335c41a82d71a3a18f40308d3d089209843fc882d1f1214cc31d863f0acd18ee1e883cb05ca34e426484bd18f634ac03281390216029462d83c5079610540938a028acf208c3a0873f0e3a0d140c68cfc898f07840a7874a889334f413c8cd70e861cfc16382cf1a720e9631f86a886d71d0c3a08231085218a430342f58c26144c244843285af09e466b827d0e860f442be8577079615c42bd823108560b5c68682f51a7a3dbc30486230c4e091c2938d371a76144c7c08433006212142448c5b1a56385c23482e318f60b345c542f584f209f416b8d0d084210ac66b8cfd0e861d041e5873f079e08c437c863b06920dc417a86070c12188c3138d371a761af41b58d39074a111e16386a8874b335c1a4863b00d6097c3fb88251c9a1c121b5c2cf0cb2407217accd706920f441e5864105ca34e41678b7508ae02745bb8a6d0a76075c6549133191d0b5e2158cd719fa1d0c1e8857d0e8215dc1e58571079e08c431484671ede181c69e83710c820d241728d39059e2dd211ec6330c6a334a0e1c1a318f231c488c8c7c834720344598cdb0992334a0cdc60f0c1a344a012c4eb09ce13bc35786ad01de070c0d18d611cb6374c0cd8d7f06d603bc6ef8dbb1b460a9430b8de3047a371c01282d71b96112422386250b2e3784253874706322d549998b4085af44b43f4881102360bd211ecdbb047a009601282d6847b08f413d8dac847b36ec12b863d0e721fcc78e823d1ed244b418680331b96362c39d81e724990dae6dd82791b5a35fc166863d00b6046c7fe419b834613bc27380ef09d6070c6b08e5b1ba636ec3568ddf0d5e13542e380650ace1cec6d68dcb0c2a066c1528da3007a09f404f8dc703823fbc41d8d9503c2362a0cdc0ef1b5a01941b58da3006e19cc6f787e50502142428a819b111a362c6ca800d03ce3d721b5c27d11062d2a113c85d225908960308fce8347070c27784e701de1ab40d18d6309d61dcc6ab41a389de139c07781c303461ab435784eb0b8e396c1b584c700ca1cec1128de51b5e37343078226844b03bc032873b0c1608946eb8db11b9e18cc0308fcf0ca20b1c448888f02163b9c7b5800d013e00d40628d8f03c2365a112c60b01de019439d84d50b8e089c6d586fd0c66366401e864d013e09f44498895038236a420e87e311b23cb478a8561044a0e0c5a58bdb11921e0a113c06501de18d43288891111e224c44a8ee70fc623647968f150d86089c6e480351b0e00ec0f3809e844f2034032888d1e2e003404f81c1074a089a361c80d00ca) (ReplayFast.packedGroup 6 0x29416b8e9f194a01b41778d091f122234299810d1fc601ec0148c8a85df1d0c39f85e485af34443a1873f074a3452164c02d05ad066e0cd819e838b18d40298ce5005a183c09b8cf10ca6183c44888971dce1f0c7f286191cc6142464381c1008e0cbc0c8814f038a328209bc60f0e821cf419886270dee14248118ed7033d001608f80fb06d604dc00282c90c821ebc67742c9800a339c8138cf1117618a43a0873d06621bdc29284b7190d00161b5888f1ed6001467786410c7e339c097c36919e5001645882c71bfa31cc097800519d104be44b87c3111e18d472f810d025e0484627412f9ed618a472a80a519ce0314446806d1941001644b87c31122227c314842900a618d411587430afa15dc2b88231025e1d8414e82c900f600140138029189e321c70c8ced0c16196425e86751112339c2428f6f150e33cc35e8cf0859304340928c4f014a12f46738071021504be1978c87005204bc03d413780a6047c31a80fb10f604dc1648d2f02620bbc198832f1a8e324c3068029068f19443f78ff885df014c43d88b318fa18a421486351fda1d0c2be85770ae208c41a38d491ede348445d902900fe318470c8d4121c2223c7b58f89033232b403682ee868f014c43d88b318fa0dac37c8e9f0c9632b403882ef18c222ec81442ef80a638640528d411e5643840a7889719261f0c014807a8593047c2f1811f01f618d40298fed116604dc1b5863f059222ec1a2888f1ed60bba164c36b0c7e19044598c791a4a346c74f8131194e22ec0368053205201ec62a8029014a3c84646413780a621ec08f88b306d622c41638635047a223c44b87c320520b24320863f068e31e46928c551d3e04dc052918f194d0d1e1b5811f0c6a22cc029887b047a223c44b87c320520b2431f8f6b1fda0d1417780fa862b0b041d0876085df3e242998635018a12dc1b48cb1192e31fc0368fe285933dac3148c7d18c2395409b80a51a422234062806d195908f62f1811e831b1d0c1e883cb0e7e190477882e30d51047e07d8cd7031a32a41d08063187e014c67587430e8208c4096811f1a1a00b403d87c10f7e3b9c406887b1a7239e468e842b0c82181c30486271fca144c69d411f80a633ac1b58761023e0a7468e885f1a7a18fc7bc8d38831b03ec1ca83a10756335c0318c3f19d60634686802d047a0b2416bc12d1ff10b262158063187e014c3a1874104621f043df8ee7101a21ec69c86410c0e159c304824d191e3f940a78df6847b30fc686802d19ae33ac68e823d0c7a00b4029873f025a3fe43df880d1ed609847c482c70a663ef412ec3691a7908f666b805319d60f441e582e51a7221ec26487f918f61f0c036902900f63fdc62d418d99ae014c675836b0ec20a740c6863f1a7204b47bc418d99ae047c68e8ceb1a7a063462d802702463dda0c6c11f1a3a012c2148053046206342518ea50a12076c3f5418d99d634ac09884bf18f601b40528023029e323c0148f76823f0a741b5862900a633ac3208d39023e316c72a8d2b02623de208fc36b0c8234e414e805319d6048c7bc40fb80c60a12040c1390431018e03180fb0102347207dc06305ae203413e8cfd04f2335c67580fb19523dac39f80610c7a3c5c3bb8f8910f61ce41638345023e14cc7de8d388103018c16b880d04fa33f413c8cd719d603ec65487410e7e08f463d82cd00b21ce412e80810c5a0d140c68d3c847b09e413e806319d610ac16b880d19fa335c07d8ca9007a1d0c2be8577079615c4118823d1a72158c31b82cf04be0b241a48f6f1a790b2631186b4847b3d1433940fb8e861cfc02e8e23068e21ec316825d088e34e2031c063014315dc1e5821680c709e42f188911dce018c316863505de08f2031c27904fa0b5c22485e3112a3cb440687410e7e018c05088b304c23fb41638345023e03ec0d1c645031b151c38e40fb9ed6203443d8fed068a063413082c9058e22cc2be8741078a15dc1e585710e7e15ec0d191330e3a18fc6908c271e4a324c7c485b5082a074407d8383013a0c547e68be483471d0c39f853308aa17320c6c7410e7e340431f871d0a66151c22a8cf8823f0d1416b880d10f63dac13e811f1a0a34043398fd519f1047e16b880d10f63dac13e83c50aee0f2c2b8808118fe352433984151a4a3e242999133192e081c0e880fb013a025c57f91b503f2319207dcf6b1f1214cc3e6809b152d0286031827904fa0b5c22485e3112a3cb47b5803d199e028466984550a66047c07d87410e7e18fc38e83450319047e669806707a20f142bb83cb0ae20b940d18cdb18e212f466a8415027246d431d8209189a4b7404f812709d6288a07dc27919a60b5c7b58fd519bd028613c827d199e018c16b84490bc6225478a88911dce1f2c01e83cb079e08c408f837105de17b40508c851006334423385510a123ca429981d70ab902863208cdb0856019c89981e121f2115c050809f021a03f463882d101f50bbe13c842b007a1d0c3a085710af608c41b5860719a2189c1258cdd0c32131c642411f88561d0c2be85770ae208c4322845d1ede0dac23486230c4e334466a8cd905ea3372031c0631e8a018c000827904fa0b5c22485e311223b9c3a1873f05de01842f4811f059e17361d28d20823f047c1e283cb082a07742e645e987a20f2c172863f06d6342430790230a12)) (q (ReplayFast.packedGroup 6 0x14640fd44c792fe131c27684a0898f0d1c49985a3130e115c4ca856b085610bc47592d125b212e62a9898c894346544bf434788ae26544bf842b0852088410f88eb068e243a22ec42d0852431a22bc7a30bbe13ac7ac897e88931bdc398443f88f24c0a219c4051d810ef61f28ec8874b100c7ba4383881e438a1b8c56b040d0db61f2901286d700840098429085e064429385a303150d262158429068f0264238422f8e3e1522116c22d045e1eaa19bc3e307790cc62ca906322490cbe215842909da11b218ac4130f260f8c20d42f58fc2162a08cc039233d013e027811900f50bc602a802b1f050bbe0f291fc85af0f9c7d542c98b3a45aa130c48b1dbd097e1538f7884bb00dc811424d8c8e1cb2124c0c5194508f669085371a9104de09b888e83b312f467341cd9a3a12f469c41c58c6a04c41a341c39de208620d1c2f51dce182c25c418d9f4606320cdc88b1f01047e09a8218800f0194003411790a61d4a03bcf4d25ba288a003c0670435001602c8f788007001c0028277000601dc67c8d1d023e045a097c97f09da23aa08fc077000e339c096800280ef01dc00180050462018c313812f023e04b4675411f805a04b408f8cf0825f001413b80030462018c3138077025e00b467e8d3b03be44ac7c0412f805a045c681811f9c223e0208bc1df1d3101de08b8003000a09dc67b8d0d00ee339208bc003000e001413b82310c52018c67c8d1d19ce01de08b85e280c71d0c3a0842b2611000e003800504ee018c3a18741046230fc61d842b0c920dac30386090c46189c123824d188230dc62285e3112a3cb44488ee71872108403b864905ea144c7c08c3d0866000c0188485185204bc621862f023d04be3578730823f30f4349865911121af4623811f1e0e3e341a281cd185d047e1e883cb05d242c47e54007800a09dc03187430e820f142bb83cb0e7e15ec2278007023e30e4214862906d63e1413486471886311c2a48537082a048a08fc00500c6001c61f863304ee178c4478f6b018a30bc0398231023e200c6168047025e188c3138c4103361cc2097c063000e001461f863304ee200c6168047023e30f4227843108e2178c4478f6b018a30bc0398231025e1ac4620819b987e18cc61a85e3111e3dac0628c2f100630b40a78c3d089e10c4238860f078a0f2c3578c43099222846158c29014a008c7ce897e825f1d0c3a083c50796105c4bf92110c0d048e5fe86991705047e0028063000e012e25e8c430c861d0c39f84bf0d520b846154007800a001c675827719fa015408f836b0c8e34f409188470f8a012c0138c5b03be1fac03f850902623a942518d2a8247001c002811f06d6191c12e411f889e015400380051a1a00b402587bf1ed61f04773827700c61d0c3a083c5079608c42388fdd06d234ec69e86270e3e191c303841712fd012e8108cea800f178c0258005000e0dac323888f1ed604bc08bc8970f86077c808404b800a001c1b5864704ee012c682400780aa001413b8007023e338c67b8d03033609241218881005a224444b8ee70f863d9403d8485021a048c08b8c511f9631d208fc357023d066e31387410e7a1bdc28488811dae066a08fc1df000e344c31980550346047c88a41a3908e20b43e2889700fa3bd47e2802918a6343c64583371c31047e29980050a72329407d83691a2903ee3a0873f0c8e0db438e40078c66001413b800719ca10fc44b87c32022076467b4007800a09dc02a802d204e225c3e18e6300f607640968ce2800b018c07d811f000a30cc0038cd103460d5c66941a388561d0c2be85770ae208c40d18cdf1ede189c66e8e111fb9068e307802d0e821cf43189111100622446428ee7065e066c7c08509258e3372003c063000a30cc07d8ccd023e0f441e28629000e334c0d18cd50942395418a41a382620dac3208cdb02571ebc44b87c31cbd001e1b58063000a30cc08f800719aa12f466d863f19be012e5078368800f001407d811f199a018c619844f06d618b4025842907a215dc1e58231000e009c0148c4d190a128c5438cdd0c1a409c4478f6b222a0da4062853319be327c31f835f03c60b940e1918b06fe4642003c005199a018c619812d000a047c0318c3300aa0dac7bb807b19be1f0c31f88970f5e336a002c00500c608f4447880d186a001c61d806110f6310c78b82c7025618fc62381379ed63f52095c7430e7e1aa2003c00500c6047c11e888f101a18d43a18741046210ac003864105de0dac30382c71872189c1308f190a263112003c063023e18d40028c35047a223c40681c5068a1d0439f8c4310f6017461780070346311a003c00500c6310c0038c4901f630d411e888f101a21ec00082cf023e228c31a86f90eca1c9c34d813718821adc2508c38800f018c07d8005186a08f4447880d10f6000400382cf023e22cc6158635074e0e8412f889310222244773822b0e461c946238c450c1a1af47c08889187219643b0846518820a7415c8c3d05e204ac614425f986a0f441e58ef105ca310c1678b7c838b097c3bb82c7059e30ec1778c42800b0014406888f10ee047a0cdc60f1fc9001608f80fb000a066c16b8876833700b409b400581f6047c00281c50336225c3e182c905af014c07d811f000a071444b87c32052223c7b5887b116618d47f6834511620b1c6888c7718a6) (ReplayFast.packedGroup 6 0x14c71f45fb80ea02840018ccb007e09ec0f28ce1013e33d44598eab190204d463444178aee0f2c97040a18bf633847d180130466000c6658cf5078a0f2c20b874307a21d042bb857b0142152432386070e62187c6a282bd054a2d2a050c0a101f61cba2fdc2570be7000c14045cb8c7e1d0439f8dfb0e39158e01d806703c2027a154cd191a8a000c66583d10afa0f142b88c69058612d415492de82a7054c75d83bf040d12e600982c1057a02947514457879a0f0c19c40cd802603346d0442f8026035444d418b8192062a197d2e9065d10a6009862322250cbe5f98bf90aaa2a7a009c32f0025008608290e68027008400985cb085210bc22b87bf2186261c2b184b88043004c499882d0041172e010832f00264bf22a8c3f30d0e3d422a3c8cb2011131e082840f1df512862078f52890f170c1de432f865e004c4bf445d8162111e1f081fa885b19a486e401d89da1ada009c01305e6410422b87bf0ff20072185c77f1099004e22b801309da0bcc18543498f4a1cba193c7a52429004e00987a50d6d0c2e820854685e71e943b842ef87fe1a6407c8d6c85bb000c65d8513198d08966a282a519e9074e001814b054a33a20c3c3d1104904be766884c81db1e8c2ee40e980060aea009c0130043115c3df4013825e12843d28f5b098e18042fd80130d51007646e822111f9004e202818703a603a430085f32482008400986ab24ea1a42009c01d002603ac76e87f90fdd008620281d301d20084009801d07ce1dc476586ab044a03b48ce8fff0ad615c42d1821903220b741934225880a0084301882305220c2c1e94187830e131c30085fb0efe0bbc1a4822485df131c1774225898e0bcc1124349a4821aa20e9c1d3025e10b420783490b8646543f5442b8f4a0b5a1c7c4051dd90dae8f8929c83a7131c30085fb0d5204140e94347812e4a520e9c12f259d061e214812f085611b426389ae825f0dac0c3856325a204ba0c3c36b03a626341a385531266061c4c3436b83a60f8c35784c70c0217ec7d586a883a70e3c35686af01d2074c7ad8447098e26742d9873712d6260c2f9860308521f3c4cc836b0c4e1bdc4c3906f0dae231c7458e851a9a121c28587d086d724cc41684ed0ee5074e1c786af01d2131c349845d0f9e074c491890f124e16cc1b5876d07fa3cd4484436b920a0f6c21488cf117e41bc3a7891b0da20dac29641d381d211741c786af0b8e0084009822303a604bc3b8818b0aa1117635686af210e49ac22e88fd0ab224fa22ec6af098e18042fd86a9043e407c487438f8d5a1abc263838f0b96111e843844709da25fa223c82d126510b626386010bf61aa21c7c4c70c0217ec3549241098e1abc30085fb1eb6089435484031dde10b4179c21f128d03a626380e90efa0e3c35682f3210e1b0a216c77f043e252a1c7c4c708ba03a4179d2690b950bbe3be86010bf60b5c354422592461dfc49340e981d2121426386010bf610ac216842905de0bcc97386ab1d063a1c74486330c1e19cc0a58e2f005a35c413c86a91cd60b1c11242f385de131c30085fb0d5e138c35482d712fd0bbe1778221043e0bcc27486af105a3d6c46e42f38852131c07482ef04420bcc25890ef043e08843e0882d071e48fa179c6010bf610ac21486ab0d5a3a0c7438e7f1d1218cc7af88931022111c17946738c1e00dc71742ef885610a4177846d126d0bbe27486af0ff223f47ad893281d3131c30085fb085a10a426a82ef095a4b9c258856b0ce603a23e0c4c70ad618042fd86738d520ef608288aa8693041410c40e980260074074834911c2087c416838f877a23721a4c2210f890bbe1a486ab09aa131c30085fb08560084214838f0ce61aa4082840f126e11bc499821308660bba2e5c99d0efe26621c7c3490f8a1aac3b887c086931aac33484d508ba131c34985d5108e44942e58221043e22f4465834911f220b446e876d083a0ff41c788e486931aac26a821f098e18042fd80210d5204142078219042605142e1834905df10747d582ef07860d6c1714847843e26647ad8922907702c40a14673885a10a4339482d844223aa412c0030579208e00183d1078a0af2339c5a70ce51fe611192f88fef04146fc47ef91ba248c48b91c512011fae4898557134d1fa6203878f21251f8e3c5869a8d871b0c20f8e568c5313b404c8144830f061c31447739eb625fa263c4c7074e4994263c4c70ee51f4e8a685f50f911f3e2c38585136d1f361d492648f970f9c80947c589b623823e0c4db11d50d2648784db12fe0d2447547bf957626523d7c40b035a1f3a3c1c6ef22fd1dce39f8eb88c4f05ec313474b8d0e433a3a4c685219d158e215842f0ac51b062d483f5210e4234360473b87e61a1c26e46fd87e640da361c4e908bb169422e46c18d0e45a234dc41305d519ce06e84ae8c9b1e7c325c687214d18ee3be8fea8c5310a421785a325fd189e214842f1add18661fa820a8bd3104c87145e58b4e42ca2e6c3a903e5159e20991908ac7170c96c455d8ad63a9a2a8c5cd0c0217cc2a889470ace1a4449486711c4d15462e68013003a158c2ae80f1043e15446c745cd936624ec10f89168acf158c93b89328ac7158c93b89948ac7087c93b890e8abb2574009801d136603c40608d8e8aa303044804547922624dc10f89a88a3322fc83744918922))) (q (q (ReplayFast.packedGroup 6 0x31846f68cda826f004c1e58577042e027c08680030afa15c42bd8137029632d416784bd12c6045487c8838826f04dc66b8c5b059e446a09bc6110c5e39843288c4d18b2224c167880f14e22b8410f84de82630f2c2bb87fc823f012c2bb83cb000e0284002804b1c3a15dc01f83ab013e0f2c2bd8723072a152408f9133042d047e2b88577007e15f41e58131023e12ca098c5710af6195a029c57d0aee15c42bd82cd2211012e00280a10006014c09b81870096052c65e81a30d69012e00181310506178c4488f1d109e00ac61e804b187504c66958d37187e3474098861705e1061e09b80350e861cf431085e70d221aac0c381cd1a55061e009818700061d0439f895316ba19e4141862d04d2303459988910d323c747558c60830f000c0cd4137800604dc2f386ab030e066e0a58cbd097a33120c3c2a318b631646148c55026239f209bc003030e066c0988137198634dc73e8d1e826f000c1528cbd097a04dc0d1c4bf18de0a0c3a1873f0c860b84354419b800630c41528c40830f074c69640539f46098a027c003009e0894661404f854a0a8c62f403580060f441e282bb0bce061a002c003000a33046958d0d0c3a013c14e8035187e04c489482f100a634747d18cd6806b0f441e2800305760a74660861d006e09ec66b8f690fca1fb478f81a31a3a066c0f38035191d068e25f8e2d18f5066e01c8577079601ac08f809e80f70f441e58ef105ca192443e404f800a343421080031982187401b81a301421d0c2b8873d0af61aac69c804f0d2212147258835107e1ed412087251a76149c2898013061a000c66082290e861d0439e873f13421bdc6048c0b0c0e34ec369862d0389013e0018cc10c3a00dc61287330ae21cf439f857b0c3e1a048818d3b1f02144c41f8def180a302460587b5053e0a844268241117a0c4441383fd072a2f1a002c1a30142000c3a1873d000a052c68580370d5634bc317804f0ce61214348861f033634c2027c0030296342c01b829d109e3c74448902e800b068c0508005009e1aac03d835d0aee0f2c2b885d9026608642e88135145901ee03d862f0c1e000c39282dd1e3209ec3538cb480f718bc3a1857707961cf41308673181a12144488f1d225a0a74348861f069a01ea0e2c695110d01ee01b819b18c5013e05081a3000a183c02786ab00f600b40e2835d0c5e12f42608c551f4631321aec003198a0984630407b80f6310a027c0a103460014027807b0d56310a03dc003186200dc3a1873d0c5e40bc3398891090a3c74896829d0d22187c0cd8c44809f02840d1800504c608cc30780030afa15dc2b8857b009e1aac662902f097a224408a8ee700c63f9430f82dc809f02841318013026239f401682330c1e1aac1ae902f1122225c7738f1d0f860974120804f00fe01ec0b280511f4631e46538c8d014a010474e435d9f463482131c003050500160018cbb0c22001414e82a318a6098c668835d187200ac0e2435d99a2000c65d8611078a15c401c84c518ee019409a809f1bba079c103426384c609ec61c4263800632ec0988e7d04c500160018cbb0c22001461c81310056071473e826319a100161e883c500060d7415d8577079600e43558d1104f6334425e8d0900d60de40868135000a31da1bcc7fd013d0d761ae8c3907a20f2c355827b1a22334417282cf16650d760018cbb0056213c3558f1d1a2222446f941a38142000c0d1835d0e4a18aa1aec0131a1a000c65d8d0f054a185c68585710afa12b41e883c5057a1d0c3a08b5912a6123435a86072686314c7c28e1719a2131463b41a38ae215f425680a100060d7430a83790c56105c23081a30296074c01b8de683471184001835f0346331a230c00307a20f1415e8cc11a560a942448b58882f004c2b8857d095a000c1e883c5057a1d0c3a0862d0c0e105c6608d2b054a12244aa4417846618d466a8489133d0de639280a086bf185401b82a51bcd0d7639280131a6e000c3a187410c56350c1ae862d0c6a181c1198cd886bb000c66180370335098e7d18d08844b0a9c6254137800633141528d40814334fc1128d29084602840018ccb045215dc39f857b0c2204dc6a582631aa6152429b8c11072a1a5437d8bc884c704dc6a582251a52028431980031996184439086531aa222444478f1d1ed6186c06284c9193632cc64081e3029e0d7c0368a83037e3384299827b222a312209bc2251a5218cc05087410e7e04dc670864304c60d7413d87210e3a31246a88533222a3e9c813426380261d043a182251a5204dc6708f850c8608cc050837b0aee1cf42bd8d530a9214dc60787270dda1b4436e86251756301c68c85110a2a414c17c8395179104de0018ccb0c2201841318d53026e4442131c0610006332c3198611033e098c44783451ed6172a1a6cc6b04310aa609d9204844b105c6a9857707960f3c2bd82251966153429d846119c20de41a68bc8844b089420b8d531a7e000c6658d190c3a00dc05087410e7a18c40cd88031ebe354464d88910666053c0f18ee7065a0974020850925820aa2112c4171aa6000c66585770af634fc3089111111e20341128cb30a9a3a7c2308ce0844b105c6a98d3f0006332c3089111111e20344488f1d0bf63124015884f0c06338411980630c420892301c0031996354c69f8611222200ac44b87c30c03) (ReplayFast.packedGroup 6 0x18b432988951e2a223c7b588911e3a1cf400183cf078a221419c86f70a1215ec2bb86470a921b4439f802b00a63f5429b80011822303c2ad884f04d2161c9898b8d00c7151c45e405399f20c5c646402b8056341201ac013000a013402782330e861d0401a8621049a181a01ac005000e1844026803519fe347c6a186330a3e0c64448888f1e3a3dac3968241018a000465584550a6603ea01ac01300060f3c1e280050676001c308804d009e08cc2bb83cb00a600d401786330a3e0124448888f112e3c747b587c3047e03140318c51194601cc7e14063802608cc18c910d18c632bc6228073029e0784011818b013d014e00183cf078a001419d80a10f4a2e72027c013009a08cc0038005014215dc1e5806300d218440278cf71a1218cc28f8891111e225c78e8f6b0f863854062910d1916329461c803b00e6053c0118ce51d56314c0528218809f013c67c86330c220d5c28f8803186e22444478c8900f63dac124404f8c223924029808106ae348c05180370c221d0439e8ee71e3a097489682410a120c3437b861f009e347a040c6110e8215dc39e857b18763114701851f061a22447738f1d04ba392c89685090dee187c38f8c410a92311c3388537181d014e724861100a6348c04080a39122444438f8d24810337fc0408c8c80a737fc72486110e821cf4701851f061a2244773825d0a12020464a871f0dee187c02940818aee0f2c10b807b829e078401d832c80d3000c2be85770ae215ec65d81150c66183c0018cb9078a0f2c28f83571006223c6188c831ed6031420a8c9d03ba078454b40639f460132029cc91190e325c318835e809f0a94673404d800a17ca01acd23063233e2017c003005e32e4663831b190500be7b98319063a3222015c00319920c5c64b4007800a001c015802f0026323c00183cf078a0ce49418ceb19fa15dc1e58571082a081c0e88aeb14fa07e404b809118b6283408d8c7b014a068410b402f8056001c00182810aee0f2c01781e1042d00be1e5803b00d215dc04f802f0102343467583cb078a10540018cc107a215f42b88d2b097604d462d82bb095e0a8c2458b4c805f33ac67e83cb078a10540018cc1079e00d4442833b167600bc152804c8057000c6608cfd000e4a0c1408069061a0c5c0158c8e805f33ac0018cc107a20f142b88c5b057608241518dbf14be071c654402b80760f142bb83cb0ae2085c0a781e11b7e027c2178208800f000c143400581420014003802f1a3a00ac61f8577079633ac25d87fd027201940018cc10552027c13d8c5b001a00fc66b82a31a1a18f40308226805f001c0508005005630fc0278c7b005e046c675402f800e0014050802b187e013c63d818d1a7213541e883cb19d63e8c172805319ae04dc67586370e721fcc78e87c700b2000c66083d1078a1cf462d82bb005e028c15180c704be38ac23c80c306622ce2027c5770af60d0c32288390a9a079403d804e805700ac675404b80aa196a015c04b0e4634f47d18d1d00063304015812d1eed012e001804a809b179c69b40078256000c003804b80f20a0a003c12b0096001405080070099013e0358e34800f000c3928723023e098c09b804f18ca337c0038cc8809f063408f83d107960b9400186310c9e22440278f1d026232d2027c63107a20f1400182bb00d6047c0c68891111e3c744068e9f0d62013c031813b1d563da4630800110f504ee1158003198a331c16786590d7a2534444413780d60eac1544063800632ac66181e51d560aa462f404d809604ac00280a1000615dc1e587250e46047c0318891111e3c74406804d188e337c6648d2511663c5c7558c7f058e319409c91b4809b098c00180631122223c78e880d009a32f46698eab11663a7c62a8c79194e04ec01c806503ca027a026cf6b000614dc7ea8f89009a0eac65a82a902633aac626412b800a135405080030e4609ec7d1812b1862311c61d82290c2218c421187250a3e3114448888f0d7a14dc7b588ad11121c14381845507fa016c34a847b1ad904ae7d180a10e4604ac2bb857b075615240ed8aa882570f2c2bb821706b60864298804b025a0284391812b0479012e00280a102623334025827b1869012e391804b19e644444478f6b06d23e8c67341318006095c141857707961abc3fe804b026218d432988911e3a33bc09b86b119d904de11f819b189e31cc03282a88263000c65b404b8e4a047a002c04b04c604dc0508005009604c40c38003199a32dc6778c730c22066e16980591f9d061e1e58577042e01940c38135199a33a46778c4f224e12f46728ce7007e004c03280fd10723c440db8ff4830f079404f8ccd19d233bc01f803919ca449c6274137800a33aa098cceb000632dc3088ccd0c6a15dc1e587250e46194c6788cf31122223c78e880d0c363a7c6438ca1029e078c13180671506070c673411f800618443068cc680c7067c329863119bd012e0258577079608642bb83cb1e7e14c2025c00519d233bc0ec8cef19d618bc674823300c609ec61a804b1f523392025c003196e184401b8e2f091233b430f8ed919e1001e75586351e45001602585770796001c002811f0bce028401a86ab009600fc13d818702620f441e582e5114e121409b405385a2014c6384137813e0f142bb83cb0ae2086410480fd026d061e0018d39198a)) (q (ReplayFast.packedGroup 6 0x4411241e5802207920ecc01103b1074e00881d283a300440e841cd802207320e3c011038d068600881a0838b00440e241c38022070a0d1c0110345067e008819e831b00440c6418b8022062a0c3c011030d065600881948277004409d4139802204e209bc011026d047e008811e822b004408a40fb802203ea063c011018d031600880c48187004406140a38022028a050c0110141027e008809e81030044040407b802201ea02dc01100b5014e0088052806b004401a402f802200ba011c011004519e60c08547882a15e477c448d840608141df856b042d08ce0fc8db284631694939401180221234118897a802308cc008437f87fe3762119c48d0b8e0dfc2a34231846608c48834011802212344c8401180224a0a339c3ed2279196e2df84df232103b62df84e701d9196620785268caf091c89846558b4601ec74d46518d6e197435c464f8f463e4a325c7990ca9079e12781e686cf04240838023038e458a01ec285007a0a021b0c36706c20f4a31ed30125390dc61b882168c4f03e478b46238e160c1c1b946218dce1e5c39345698b2211e42b4461f89ce3e4230ec3f525f5098610a82130ad6098230dc00f001606fa30cc77f1541185e0ad81fa856f102414882e304de1cf41f982b724ae016a15bc3f30e7a10241488f3d056d1856377873086971e2c8e683970e221a7435081cd0e5509063c2834b0dce0902308c409079a0c1c18e449f89d24cf202ec05d225d10562cf8414853f000c14f435786fa49e219cc78706710b362e182cc84bf0d5c12f419b8792066a11fc49f047d182633e8e36845708ac83a41a381c2068a303d20f2301065639e81948c0b462c8fd46038b6e3f32112c3ed044917ee1f090ac85b30ffc16c45f787fe3a821ccc401073117ce1cb92808bd70e7c8ed419b87a2066a0c5c78b0315175e37390d28b97101c3c782ea8afb3f440298df88af746d486540e78522039a2b3c3f30d1e40ca2adc7a90ee1151e7dc88e68a7b1ea493b453b81be4782293c73d253500461d08010858b1ba416245218f3e4c8c1f485a90c96467228fc6ad05cd14763bf8fa48a2b1b5436985ea8a231e448a644df8b7a4312264c7a30bad13163c5914c89770be494344af8b661db224cc5a90c3112361d392828913161c3bf931288f70a2c7b64461a54a10a64679008882f1f7c7bf441589c646221e7c4e9028d00467ac8010803f16fc7cc401180224174473401186fe04343d185bf079e16747c9837f0022007c3028f610bba0644757849b040e0f141f884990afd0f3e485821d125d0ed63be916a85931e8c164437f87564a0a151c3ab05450de6380834c86d311e4728435f8f32166c8b5435d8a92152c37c819720c10d5e39e83f51d890d3617c929086971c3438380a1263d0ce633b83390a8215ac2ba8ee9078614f219cc3bf07923ba42b7853c8663061c290432d833e37e218ec2e902620b8a11ac2e9046a067a18cc40526510c5e3c1834b23d10c462078d8885e3103c082821285bb17142b34013881e004a169c0b120190a863c682a085a3018c83742cf8432483c09d42cd8a0a06dc2a642b785223bec1718ec308520aea158c3a303d90aa629591170a4d0a962df8832802716fc6c48013042d0a8e04b81f285431674851429f85620adc1e940938126022401142998a0e15ac2fe8ec5027109a605280410025098e10c8261877e082212fc59b0b7e0fd41038f2f21f6362410b80a5002509760388f12849b1974320802e84931b1c28e86f684833f6498f83c1077e3d243ba86a1014108fe32f80a90905004e0098e9c847b004c99342378026469a113c0132655089600992f683cf004c11b41e580264b320ecc0132591074e00991a083a3004c8d741cd80261b720e3c013245d068600981a0838b004c95441c380264aba0d1c013200d067e00991a28337004c14c418d80263ac20c5c0132275061e00987188277004c8b3413980263fa209bc01322c104c600991128257004c1da411f802641ca08ac01321d903ee0099176818f004c8bd40c5802643e2061c0131df9028e00990fe8143004c379409f802619e2040c0130dc501ee0098efe80d3004c75e405b802641aa029c01306fd013e0098f8e809b004c7c2403580261b82017c0130c0d008e009802280573c442fb8482800f0e2c79c4005952e286c10e8afe800301347d18013009e01341198007000a000c3a1857d0e8215dc2b8857b00020454319802b006a014c323860710c61824017851f0092223c7b580c508aa327402d8f8d029e468c6374053802615ec2be80030aee15c408a802b04661d0c3a0873f0a92304439686251f0a181c6628269226d00d602680010af615f400185770ae204540158005009e0f141e780350df215245d593150e5900d6009804d000215ec2be80030aee15c408a802b000e18cc2118005009e08cc12b87430e820f1439e873f079e3324323860710c61824310833b0a3e330c4b68bad175e2eac44785b90a961c5c0cb8f8d173644c41fe8b3d20be19b417e88868057000c29985370a72332407d8c9c8003004c0028007009a013c11980030e861d041e285770e7e0f3c2bd8611006a18944428607067218b432386530a92224478e8001175e2eac120826d00662e6c3808c968003004c0038611000a01343a087430466013c01a86250c0e) (q (ReplayFast.packedGroup 6 0x25bc4a782eb07e24772407c3b30b92174c2e888610b0e124c33487a1090a22b445b88d90ba6203c02280cf10b922de4ab895f0aa617a44ac48ad9e0644d44a843b38b92174c2e888610b0e1cd42108427084a22dc0588495109220ac3f383b30e9e1b4477588ad11b327042a9906f138e224c4b948b78b92174c2e888610b0e1e8486590a10ffa22cc2a9906f0bd225ba459d0cb12ae0db44c2457d882615f2430c587092619a43d084850e6a10842138425117a23143f3882b092a02c486590a10ffa203c43048ad884221863c58d16901f432c752880e8ffb27044b987fd12bd203e8508861101d1ff61f890950ff921862a9841321c625bc3c5818b0dae18946a6480fa196255c1f882c31fa6080c149817703411ff621084270dae41bc430851a849309242f482491372266c2d392b11dc222dc06889ad02d6024c1d490c10045092622087e9138e154c4e040758492236403a87fd0aa61dfc2e89041130a260478187a112a11ff62ab88b280eb23642a9855700ea3b84466898502f6243203ac8d90aae154c46e88ad0ba23a4c2d3877f0b0e1084211842501c6034446f8919121a244447f83e7116e203c21c83df1f5e01ec2b9933505de1b44481874f10c622f403a8d070ff9237e06880e30b4e068446f89a3088222dc1d4816b012607c246fd1351d1e05ec4be83bf24123be2456c8ad11b623b421c8e8f2562432c86183bf01a215cc280920f0045237689e83bf01ba209448c89110ff213949238f56904b179406e85a710492366179898a892710842138425092620ac46283b30ea122b6478855311dd11064c58553130909261248441111b3a3c1df90e2888309243bf85b3088245b40d790e321ca12341df83f9081e224c456807102160294104856d111a3832456c77f0b66153c446c6f90ed6233c45f906f12d11b1e05281eb23ae00e4011448d915a1232220c24920822612124c8b3049215643bf842521d625dc1fe82230ba226144778433090e03d43638964849322343a2897d0153170c7f884fd0b46116474d82070a52081437583bf078a110412482170152031222cc5c309fa05cc0c283cb21fa031401184590e2d0f2e2e184fd0b46085410c8263018a0f2c81847a18ce21e82459c2f3121922c61f89042891b06bc87190e5091a0f1c1df8101040e4b4c21748a18b8621ec10a88a104c522b60bb816b10f643920a0c4e9028122ae8b68996914f45b448f40a38f2e028c389872e9147170c21984051daa42dc134821691430324062489f8dc62154269489b884610942d884ca912706bc0bc82b0911b170c407488b8a0a06dc0b889d49113237c4988719128616cc21184250b86101410c848701ea24ac34c900910b2134a442c423084a16c426645838b0624f42c289390b0e4c944a2488389b212520d8ce8f21960f041df80d50192220a0d3c1a7036210ba441d1cb10f622060d0821284c321ec1304825a56205ac10483bf10f6084c13181ab104a068243dc10110f521f6873884710f703f4011487782f63a3c95890cb078203448e581a100460efc434d1d70425218e207819f0425217e068823d05b921760d08fd2909f211c20585a3042608640da8575085e173c41a48478202437a1c8c3e7072120fe2e2880e907324c48458944905b20b44a1483580f6400a418c5b707fa1c040cc873906fa0be4772482d8e320bcc4c948258aea173a3fcc1010ff1203e1f38405059d1e9e7e98ed5216e09a46fc47198e32364c4d2880f0f4e364c2aa903f12212046273914e901f364c4be47fd884e109439b85b70fcd1e9e3d3801f1b26268a3d3c9850f47165c3d147a1884210942c8906310991c662dd87190b3a42ba3b9c0b109291c666c9897d0ee61e842dd87fd0e321e9c0fa821d101e02e439b8421084e10942dc87a90fe2177c41584d50929203e8b689148f4f364c49a47738f421e9c2e5916d0ee51e9e498899b043a17a448647a18f42417447447a19b2623b43d3903c8bb7166c3d085da8e3316042ed87190f4224c42c989808e331c644a2859313691dce3b989488ffb16ec26447f981fa01ec2f247f390d2134a3f7c0c30046111429447ed8db604523d1c7a322d51e6639b8427084a1e62009c3f11e0a033c10380e100251fae706854b0e260d0a3efd07908263f4c8c5865a8f9f3b54980836a8f8f1cdc21384250b6e3f6c7d247c5813206bc706872303e11f062ce83f11e0a09a410347bf888243d23dac2ff11311e6680485b91fb51e0e36887510cd220c23bac7a924e917762df859d0bb91dce10e89248e87393c24a4739884e108c380853e89c316642704733813207aa393c15b03e51c9623f80c28e3316542c889388e2f170c822470587c63e1a182c29107820c1415e8ec30086008a381c6870f0e421a379c24323ed1b8e21284270f791b8627184748dbb0fd42d492aa8d8f1a646b645cf885e173c05746c382d610ba35ec5bf0d4f071c10b469185c202948df468f835a439c0f480fd0202030a0a9c1530afd19f61fa92ec8cab0be48404011802219521b3c01106cd09060088240856f004415b434b80220d2a2bec0110af909a600882688663004419840938022024a126c0110499004e0088012865b004419642cf80220b3a25cc011097110be008842e819b0044066423d802208f211bc011046d089e0088226844b) (ReplayFast.packedGroup 6 0x1f041128b51174603b43be85dd09aa139c7b08be917e202ec23c86d721a903b62ad859d238a03b45f446bd8d2e156c3338b830d7a1df42ee84eb17bd1af62ad86bd16a221d45f490150ed33f5c5fe46bd8ab60fc474986bd17d21f7c3e38bfc8d2f1efc5fc87bf0f422a7231cc6970ed218e426547f385220fc42079171232e485c08a82e9046a042408387f3238d20b60cf923a90230e54132803d06ce48ec0e39266901f1df48e987388ffb4a640c547f38ae208923eac0e310691f468e38ab3037d1f2608f91308f7f1efc3e482f316511f2655f821d0ccd1f1e3a9885920111efe33387a104420bcc52947a18446199a3ccc22116591e1692e864704ca1c723c1c7830e9d1ce63bf8bfc8e1b1e9482346bd8b3a3cbc10380410d79199e3338a208d7b102c35e80a51b11199e386855b0e1a0c6452187390f0a27b450889fb0e1a16fc7cc8a3b1192199a3c2c4050e1a0f8c80d47398a7a1c32395d20d214202940d0471b9e8e43720aec15d10f11c6608f83048e1b1c3451047118d32135c80b470d94821c3417989ec8e1f16a4326470d8f4a087c7ad89d88e131df437e46e3813e1ae2157c669067608e41574667946619862cc881082ab055433040d1a16e05ac76a90fb10c603440d0466180e606fa2e5c11505d111063d482d6884f05cc77c44258b3e033422288c08847191433042998f0a0a62172c6ef246101d603a82e50442087c21188e911b645148b688f511e216bc212878f1fa645340cb85ca884b01d40fa8425084e0b942c48221084623a410f88db228a23d439a916d11e216bc3f887b70cce23dc3e388e321ce03d42e88884884701d417286670b1207d4211844113361b8c3cc89608dc7109c21282e500ea43dc43285b3043e243417884870042065c4c5873912e91106211807505ca087c333858903ea1104371879b228a407c492879912051b8e82089208883108c03a82e5043e199c2c481f703ea109c2128735208224942d990f70f321f444328903118e0ef4178848708be15cc2b58197123a1b4439c8441120e3a5c15445cb8df2172a211c2e50b6201d4333858903ea109c21184251bf203d43c58437229a1a4c38684d30f6e1fc434d86611a4d1aee2d08035094d199e2e982e48cc33bdc7a280710f91150638890990ae615046ed8dd10d421a74050926f005d1506183911c86070c0c8a386e907460284389872a85331cf4890914707de1ba42b6856b0cfe19dc14c8139078e1aec33386a1014110ce310867f0cee106e3898709005d0d4614b81c685cb1c644c987190e360b9438c8075083626c42c9870f0e321e841a889bc88371c643d089bd0866270c1a8c351080a01d42ca87190a82272c20d89711062498c4bc441b8e3215044e5807503ea0f8c74b841b12f21df43e344338e320b9403a84330b2a4c8c4e442e58e321e844de807511e60b942ca8351a1162722172c7190a82272c39b807503ea109c21287bf0fce1f4437187d711aa208443287f3123e1ff44e184050cc2256c1ee80b703f6056c3d290a512e24b2c4bc83fd0e023f8417c87390d261a643ea819712ce0a240f682e506f60d42330c7190a82272c03a81f507ca49dc3be86610f8e25e23fec719114e1fce10e80748f7f1c642a085b913951e8638c80752082247c3d0821d11e51e8603a87192082247c2c785550e1f270c219c7190a82272c39b807503ea108c2128433090e03d44b385b90d32227a2a0c7190e1e270c2a089c91fa6065c2e28413043203d43c285b5084e108c212914d086e1be434987f30a7d1c3e38c854113921b863c2869a8bfb197c77443398d3a0ce22a0c78b0e32104c2e285fd0a821be438786930dc2270a38dd041123d1b8603a85950e6a07d42138423084a16d43f885cb0f6e065c8de84d28b9701d42ca873503ea109c211842510cd01d638c80751059160e95880d108b2068443443b181224984043802283fb07f40c283cb04d204ec03887168437170c062821a80eb01d42c185d307611726377871a876710e437043b180ea24c403a85c912921cdc2e885b10766172c45f86e307621014855932d236e25122e5c075119e21548048885113624ac07a869308060ba41e18f9c8b9301d449887cd0765124e27684748843067c10c43b380ea23ec2ab8941076625242e58930876701d447d855712820ecc4448075044623ea1d9c0750ab224f43bf883880eb01d41d987a10842110445185c8888311042ac8492888324642ab89ba884301d41d987a108424514220442180ea0ecc3d090b702d643ec76a81af21ca02940118071257e420c21047a1937e15642a98921115627122e4c9850ab22432210d0870842108c76a84ab0ba63a0222cc0d101c6008a196d1591fa637e40d590cb25620cb407943b380ea175c1d989c50aae248489a8996876702a44d542eb88b242da124c5a30376031403d87be80eb01d412482eb076617242ac85571382172c4dd45c9924a24642e584938aa624721d9c2eb0766249448c85530fc624721d9c55913090bae3a283b305d61f2c49242eb8aae20fc17543b38e8a24342ab897d0152262a175c9ad0152271a124c07505d6092489a90cb13362604958915910bd0bae2e885d30b92161c39a8421084e109424287a1092619a443083b3101e1f9c42484950162432c8508ea50ffa1e2c459855320de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23561e68159009d23067d78638916f14c4142403f807e00ec29444578486115a25cc04f097122ce14193431e0d22b607c85f6915701bc0328284914f0ddc7d6854e889322a42244481852a008c24080af804618e4057478585261e12451c3db07b22c2244fc2f902be4a7a44dcbed0efe2fba444c3ab252d221e5d4877f174d17f680489e0899b16c423c84d7099906562fe81948e2713f48804443a56a1c4c22147eb835e170c3f5465985221962295c0c30a5522161cf917290f30b0415f8047009d198e33180ad090521a61218e9490cf18e416047b587161ed2432c4d7146121861f883d3239e0a44354485f8ada387a42ec47f00f50ca6001832890830ffc98b425384a60afa221c4fd039a106c2219334907f15bc05748118522204241cc39504fd20c60068191093109160708245057d20461f891f48c73033c31c480f97da2f9c8378b9e8ff7195c08a47df8792483c02747cf8b86103c10c8217036e067a3d9c10b04291d5627e859f20ad1c2602783d28e0f170c38383f10e12103c1488219042e041c8fa80c48e770ffc38847098e120bcc38347098e0e1d54384877d0e761a6c513473b8ec61d2c39547098eaa1c2439d870683fb0fc42d18e9103fa081a39dc3f10b86274c39d8a2708260b3c978473b93a61cec07a8a0321d6284c1fd8e930ec61c9239dd0eb1426170c10c82150e760f2450f8785018a43ec9068a25097628323c2c0cf015e15bc74844bb86fa12ea3b4c0f50e491d56384870704461d543be87690d362a8a3b4c2230e9618623aac709044629bc3838e9315321f8c3e38aa28e7745941e547398f8e2a62395ca270efe2892392ca03144e1c4450e47098e121c1a386c15d21ca06bc2a782cd1c1a01c42b68023014a3a42384c15d21ca06bc2e183ab23d607c495f816b013a008c0528e910ada152c7a5854c8e0f171c383840f21c61c3403b47079f7e4b740d783ab03e2024487292bf03da438c1e483bf0216006405284b91d7e071495a819288af115c825833e8df7090c75f82bf0eaa4692326c09301a2451432646cb81261e6c068464d812616a406893230c9a1a52208c1870821005e00b800b0321054600c81511ce50346068835f0125097e207825e82ab055417140d181a22fe2346c7970d0e1cec34685038db603ea068c0930cce140c1108b050f4e0fd45fe86cb211a3a4c068877d16a23f5c5c146cb81260fd43d38bfd216e05ac85e8ed50b521cf43338be90d962e0c1b8840f0386467405386c987a61b2486b861d0d561b72365d2a70f8e1c245a84697a35210542a3930b0e491a562eb87ce8c73038401144278a02109a2c1c6cb02ae126a281c22315390e1e1c3824305fe460c22b826b23fe0a4c0b8802281271a5c820809317f50ec61d588a90e621e14397412d8c8e1c72049c0930d2e40fc096434f87564a12096c34f01271cac04940e7823e1aca049c66701262fe41108b048127024c34b86670762039c5fc880f09b647145f483ab023604b45ef84e3013a3a3440481f104d2359a073c6970762024c073866686e3103c14883f102ba0634431819f0342140c10c418d834a05ac1b840e797f22d4440780e7031a3c0c2d884db17d22e8c5f8847920de22f4462885310562f7c08d8127099a212c2278431013a11c21d8c66701264b5c34b8bf917062d447498be907622ff439c87c687630fc42e28fd3244e3a9c101887303c6078414240938d2e41045fd80930d2e40fc049834f9b262f7a049c72b012505fe0bf81ec865b218c2b9816b13a1024e19680930d2d08ee1d8910482bb0fc46af40938cce2fe41108b0509b6203c0498b51238a2fa4958823d17fa31b4407840f04762fc4408815d177908ee747817b21960f048e5858282bb0ff45d18b510b62262436b906f117a232c5ef876b0eda138c34a8e7b1cee433437d823b0295024e40785b1031a3c0c5d18bf107b61b5c83788bd11862f7c46588531036205c0ae8bbd035a0e5c87392ad03e2041c0b5809282bb455c5fe8e9317d211e431c8bdf1e062fc40c68ba30522103c0e083fd0eda1a4c1748ed101ea095c266815d06f61c1a0aec2f9069e057419147078522103c9428e8d02d608d2193c3a9064d0cb634b866717f22e0c1108b050e0e2d444008be9065a1ce43b4432d8b4e1cfc0c582dd0b8a37e42f88019015a0cb490147078cce2fe41108b050d2e199c7498be907e22e0c38387c717fa104c0c585c51bf21a0c8c9470787e21c1a1f3c3e707523e2a201c4030ee91cae82086968e0f1df439c914d23561cfc20985c51bf23f4c8c88707034a1cac05587b28f83382483d469781da2fec0768ac10d2e199c10e855b16551d063a08f3c8027167400947b1a0122cb228ac187229901d603a8514845701d411546fb80ea1bea3d6c0750f59002603a80088eeb01d43fd444180ea221a201c0750f610cde14981c681db1a5c0768a9d0cc21f7c0768a9d0d2e2ac42208a5308060cdc54285bf1f321dd43e047df81da2a7434b86610cce29d455884050eea200453347c194ce232455c40ed81da1f04333821d0d2e19843ef45ff8b1a1b5c2ff47df8cce2c6c23c84d90f5216fc202927515a6200405d8ae521aa3eac1f18af10dae3d8459147c181da199c10e8b048f7f11b435ec645108103b634b859d0cce16fc2ad86bd081e0a941888217020e) (ReplayFast.packedGroup 6 0x17021c0c1c71fa50d9e14b871e86a304141de884705e215ac2ba81b50b9e0892074c3eb052203a475a433d879a0f0c19e4337866e0e02182c39504ca00f41b38f3306a2499a137c29104de1d04341811f022a47e2137c29108160fc47618823019e09bc1e982e302120c122e0c5c10f43155c00887a08c7b2e4c8458b908b83004455d889f0aae2ff446d8b83020a0ef4178856b0c7a186c7a085c116a22fec4268671118a20ac5ef90dd09da20ea46dc5c720120cbc46785d7249222fc972489f80222aec3acc21f0cbf155c582465b9f4a402456e45c187ea170231ec847109e06d42178eaf027a00ec10245c18f2e47c47ec8d7d216d0e968cb81148493041493b83a50eb1064633f8677018d00460c8801104922a62008c01103221e9416b84870b82087c11189e88b83275c1108a50832318f43be80110b82197c32d8785113e1c1c0c892dc8cb7197c44f863d002249043be87710b82196a32fc89f0e0e18f43be80110b82197c11192dd0d2a1caa460cb570efe2d5232fc89f0c7a1df400885c10ee2087c11192410cbd18f62e18011113e1c1c124840f043218f4460867d05e623664e991c5154123062e380772482175442688c5105619c48e290dd0182273231ec63d05e6297a124c0110f9e003420785c3042e088c44f88a105e64bcc1248a1a9143171c55d8076913f170c1de8010907f13b404d81468f0b1864551419187ea16a476a90fb216e3f640c847758d4648ca3b4d30d14491c7e2048f8684e709cc173410381fe040c0114003800609ba38dcb090efe2c2a38ccacb109a2bea388c0f5060d1c260a18145007203c2382c6710e351b867f390dc8cdf03d439d465b8baa1dfc32d465f93e61dfc4f840119576004232dca570442277a31ec9cf044229222eaca55044227722b4c84d0ce2030438d42d587fe1cdc812422b84560b522a6cd7d04051506523884d13f913ee27886b68923136c41f40af809e02ba1c3c3f1070d123e39a85688867104c32d430789ae0c1a20dc3f111810cd61ec889e86530cd4194440187d641b21e5c3ab1d190c0e3cb830286f31004382423587fa08d21b5c7870a810d761488f328573123c24841a38572068a11ac19906f105a62078234806700cc0b442c38bae0daa0ddc3f32381004600881bb0553135c5ed41bb8376004487585d509b620fc154821f09ae2fb45808bb905fa02a420d41bb85862a6410f81bb16010d5654b821f15fd02061f780810a0d0b0e26b80108553135c54c429585260a54241423f88664c7a117c4ed0d7107f60628216837743ac2e1873d047d06467ef9301032100ae02d814280230b0c15490eb06aa1df438482fd03fa1f8c00884fb03760d72008c77d0b8613f42d180a9000215fc1dc80fd020200ac11780108773168c2e183cb01aa098a0ddd0eb10820ee42e1871101ea08540db81bb263210bc276814289f72ee45f6841b973e12ec5f341fd8fc607f21aad0eb05860aa434d81fd04460d545dc8a1d11362fb417e8b9f09762f9c0548bda86ab0aa4161869b03fa088c875835d1082174c1aa876911b10d56875869b06ba210420d80a906aa2df220dd0eb10820d541dcc55917010d5623c85c30d3235b41dc80f501aa03241aa43b98b8611e434c8d6d01ea086410a8719077e031410183ad807604f21aec22321d6289c5e18c0305fa174c5d484bb17ee02a45f242fd8b86222c17e80d5019221ec1aac0c504290bf62e1888b11b60984062887b0e3107f687585c3153229bc5468aa115460fec23c85b10efe1a643b682ef0e22233c4e980f5117e086410a884d077e06dc0dd8a5f085e07f43c28203153607448378a7c85871f8c87585c325ba0aa496a85330586087c5858b0115be24b45798b0908f216c439b83ff0d321dfc3b68d6d119e234446980f5117e207c3db82150996065c22781dd0ab22c0c27e854906ba1be41d683b905fa0bec1aa87510f7a13ec12d866b0cde1dd2161d0eb0b862a645378a8d15422a8c52683fb0efe402438888cf01ea22fc10c8215109a44941df83c9036e06ec52f866900b60b02154c73d0b8643ac154823f8b523b5487d82c30e12032445080c502a6141411f861d0e3e1532161ced507ea16a43928fdf1fb21c1c31e42a9a1d6170c370873d0586087c5858b0115be11e42d888410d320aa43be90090e22234c07a87b70432132c1df844f0ab22c0c27e85a11ea215242bf91030cbe106a154c2a90a1f156458142a98b860aa2161d0eb0b861b8454c8a6f151a2a8c52683fb08f2174c8048711119e03d441490f704320efc1e48797153216145268fd91536142c287884b20b202c4060866914be451c161818f1d4a3892154cfd909fa168437a86e7077e0aa410b441787ba07d417c841691b70fb40c182028e4b170c39e90870b523b5487d823f02a62282384c8db0e1203d43be8a0314260fec3c5872491b71c24383877d25ba088c33e8a5f153229bc43a8aa08e134b7438488d98b861c1c10c83bf25e6168c1e5800d233920fe26b8a1c8e3308641e4883f04c51c263be87070f16088c5518a5f1fae29ba24cc255008e010c24c426f852209ba2b2c5650e11099e8ae829104ee099c79391310c724a2408f43078b6240ea137c26f060e0f4a1d2c29107ca3e6c1d286ab04ee0af2026c29104ce195c31c928900990c1e18382710e31)) (q (ReplayFast.packedGroup 6 0x20c3438797045e2f820e9d0e5035221ea0b0c1a10ada15ac10b8215078e040443d81d302b1020e04191ef010641c45a987971f762fac1d882990f2e020c1f78fd90a9a2fcc06083dd03ea105c1fe87370f2e020c7ef85810ad61ba40b081fb0fae1f743ff83bd170a0a2c15788268a9b020c8f88b06882f020c19d8bbe87631e5c04186e90ca20cc61d187308533020c14c838f18010c960e890b681070cc48208b5301060cc48208ba481071e5c198904107ae020c842823f0482064420b83b1170a0a2c5838bf9177e07d42ad426187ae0a2c2ad40838f2e020c34284e90d71020e19883d70f2e41045f98beb01062efc17c854d05ea2c1c7be81670fb6205c1924083a082020c01090e71d4e43ac8d98b07170a03d42d68bf918020ffc34c8260864b0eac83e8239064a1b4439841398b4a1e5c34284a70db642341df868b067204e490c802e8a9b0cc424cc49920f9105e198904118010cd698780f10186476207fc0ff21e10cc61c78b53174a176c2a683d7153e2efc583815f06622fcc11f8241264a2fe46008beb046a480435d43318f2e07d417c83d70c22300439b83fd0aaa2fe42438b850516209c20b881317d60cc419a46118fc615545fc45db8ca21e5c2a687a70e4a2e941fa8bbf1802176c5fc454da4fe1532259c4e909650c763cb8409263e3f6433b867f0c220f0c063875d06390cc62d28685256d061e3c383390662061a361c265020a211c1788f33036a0a5c011808f027a010c141454d8f2e15342768be0888b033422244b38816211c10984b302851aee58382f50b2607ea040c78701011a3e39381fa8cab0b544674603812e3ab22edc3570efa3f647e344cf89aa133a259c1b50199114e229802e888b12c4259844508fe008a157c3a1055d12661fa85a92122126226ec7eb21c90abe17b83b707de0abc26e455b8d32180a269c0c303d50cee3cb833a88b70e2442381ad21ce03f404b816d03d1098623c87370b2607d427a87bd119e21543b7853709a5069e04b83930d1d06461cb931f032249c2041c5a907ea081c76a86c30106069a0c3c3390f0e1aec01a867f030e028206dc0db10f609840d580ae886705dc10244198e6e13d47ed8fe0834f0e5c0d381f0881b06bc0f844078fc23df2201cee306a50de61788105034a06ac02d8378862f0c5c1d183e581323aa21bcc097027905b60b6817d00450bd65a980c1160d061e0c388b8831f100c37f865105ea156c202933f21d6065c3d4853d212e03bc1bc89d714a22a445318aaf03ea0f7405b840d156e1cdc1fe8407156a3fac2ef8a81031e00940b382f91efa0f946c687d70eca1a6440d882714e6216c1ac43798ab614f417a87a9212e101c1bc440d8f521e5401285de880f16ec2ed42f5803e0bd46c98aa485eb1ea417a87450ab614f41bccd931fd61d6217ac7a90ab60de439b8319012616dc29e8feb05e90de618c89dd158e295439f8795080e16f492c836d086602e499f8025236a125c22d918b18ae0de420682f487cb059c2c686551b1e0dec05b841907ca298a3b8c5b51d9d1d665308aad149e2a9c4648a7e85eb2b045348a55157a0bd4544471f82b6400237fc6ff0805193e2ce864e8dff364c54b4651a0ba100a320d20b1099100e55d8a9e817f1d4c3dd82d8816b07ec05f80b50dfe100c265452780c61d420fec5c303f90bd60fa8f7f09ea0bd222dc4d913b9114e2048265072a031c947425d84ba116a208c3ed22ea05c4217820885cf0554293425d84ba19047d182e6881b16d404941d991b22a62040d0870cfe1c0c2d4833907ea1cfc206808108220762125c3a1049647da228d15710e64722100c7a108a20a6c39f80170022104c2e2889f1fa637e4907861b037e15f40ab87cb08a6168c3038663086e08043bd44538eb22fa2040c78706720204198c5ed0d420cc2228d1ad0535100e22884530805175e3cd8fea8537194414d801700221dc438f85d7071e1d623b8c77d0ee2226a38fc38f17d1194600b865117de0bcc14d46518536005c00886511fe21c7c83887598aaa2f9a38fd07117d1194600b80110446194438f82f3173d1c7e1ab871f05e62ee238fc391143a15542c28be68ca30bcc5f4429b802e194410f8b0116420e3c14d46518ca2005c10f8b011642498c8388af706ae2bba328c011002e087c58d429b8efe2c7a0ecc3310d423c240ec80a10e8222bc418829a8b83088c3954585908e213c07e813b106a01ec1e080d5085e071c828454d872a1adc35c86510cfe031c39486db0256497219dc6e9228e0e2c33f8677018e1ca200bc5d3002d09be20583f104dd0cde1f5840b07160bfc83492430676473c1288329018e0cda208c3390f0e104433f8ee8892f171420991b11bf1112e3c591570895005e11185c10022087c2a680170f4e197a00bc5c10022005c2a687590aae1714209920f1bf216142e3866716a22fec07e8671109a231423c84d71056125c19780b1106915362e0878f1f75053e9888b08802f170439f80110e3e005c0a784130b8a3f4c90787d11fa617142098011235a4d120a7c0110b821d6490683eb01b615f410140178e3e1704008875907e2005c06884130b8a0b3c2aa8a1e802f0fc42e0801101b6492410180171fa615342be814f007621e40a386830cf61ac435683308a9b036c1f88fd32492186c2a6471f86da) (ReplayFast.packedGroup 6 0x214125826315d616cc0b08b9f01670f545d190090d3211e426b88cf11a643dc3db80b287ab19bc8724161810a092c1ea8ba304c62bac1ee873707fe0a2c0fa85b309d21a643b688cf0f560bdc2a98ba1084a05821eac1af21d643941d6c101114e0d1a131c48d104a2e8c5cf9009119e154c45f8ba1061642145d3417389d214ec13e905a80932aec0428a7d053601241d688868093092c0428a7d053601245d440538b0a1fe40b9821323fa04fa024c4e914fa402446788bf043e2bac89e90bb0bca03742d383bf07aa2e9c2c387510cd2419c24f8263042e012402943ad8e92087c575424b810a092c211808508b61df41d6824b24ee12a43be9277110e1d2c1cd445b88b60eb41b6808504960eb422d84a987361714209873f091305741f8818d1d4e489c3ef820307a61b34785445b875a092c042904117520e6c74987c7173d0eb61d6824b010a108e8208a0c875b092c042842304960c9c12583ad010a2cec22d87a7174e126c4008b9e88b72cec5d488870e924a9c5cf43ad810a092c1d68423a0820e6a1d6c3ad049602143d387cb174e2cec43a849b173d0eb61259041010a2ea47eb8b3a873708845754369a626117c5644281850200f4962424b810a092c1d380850952092a18bc06f21bd092e506822314f907a621182110ef50216042818b235a1e2c125914c82eb1a0410040d58156008a042c08502ea3b1c0f481d317fa0354181c55317ed093e0f88f450e5d07a60f480d508b6154c04b834706ee156c5ee41e983a60e8c0f4877d0efe0da45fd41e983a60c0c2c49009119e1f6441488bf07361e5c5fd83e1224a117c33481e907d61d6418b8be9049e2fc426b847905721dca0f4c1d307462d4418581e917d10e6e80488cf117e0c0c0e983a301aa2fc41cd875923ca2fa45fd847908be143487b439b812e176c83e43038192074c18141e983d20582181cb0501aa154c5814175a0e2021418181750442289a181c08502ea0c0c3be83a304420da43954303860603441cd91e50442289480488cf117e449422f86690da240121cdc2212012233c45f839b0f2e28943b49125143a19a42a98a1f0cf2286a1cdc3a30aa6185450f4303874607dc3838303044228944fa9009119e22fc892830b091219a450e86d10eaa477c87190e5081a4c146ee809d1cba47543f54175a0e205d2172c39b1d6631b40bc90a10ca215ac308921a82eb05d43be83a305ca1c6c1b4c6e90e610b961d190bd18da1944395889b11820b944008c0285cb42f44608c6d254e226a0bac17516162794172870704a22c145798fa511a61edc1b4875316010da62a98b030b922bfa172cfd7159905d60bc83ed1d1e224c85e80930aa60f2c5ee4085810a05d483882e5149a3fc42e382fd065d0b9614d86730cbe0a6c339836905ca2bfa1b4c29b0ce6143a0bac08502ea1df47f5808502ea0da45268aa323e218621b4c08502ea1df414d83ad010a17040bac3690bae05d21b4c17506d247c45264369840247bc0bad07102ea293455189d30e72274c17dce9304573f5c52f4175a0e205d4115922104464bc2115c557012505d611189e4810b07d42c480850efa05d437a863b1fbe451c2d2866900220a6c54c90e9153a2a8c54d91e509ea1cdc52f80c109ae0da20bac77d1fd6087c3c240858b8e02142eb91ef0f2e004437a832e810b16c410f907115461a6480488cf11a61edc042801115322a7426b80bd88f243dc059c535099502163d8821f20e22a841f085891546402446788bf0e9e1b443a88669010a401452f408587c2162480488cf117e1d3c3a888d310161f6446b869907fe1cd40fa828b105e1afc336828b0c261b4433483e10b12171c0428a9b065e145c3da81fb151a02f405982a705f608aa042c4e90b3e05d4422844510f6021238fc59f082a10e48d485790e3e14ba3ddcfa515191ec6110821f20e2274a2bec0dd0bca15f43d7c03b028d1e861fb82c0879f3f4c6fc80fd034202340d284130b8a483c06683ce81b722c47a0815d02d615bc06d479b89d2037c8684425820203f48e580c3084a21ea180cbb1002e2a220bac30102ea055c80c4795811e051a3aec1b506011a06274818b0f161a0435c475981be0fac344824e8e4b0a4c78041e981fa04040b68727019a04d40d281e8825f1ec40978b1a82c313a496740d58746025c75440c99d66428406a80c902c1074e0e9817d0e491c9e27490d08e4b074c0d7808d03d51c2e01c8ddc8dff201c7e5449b9fa606946fc85e90b8a1cfc2d3887705ba02b42bf849b0d9b17c40c5425187d60e8c20582ff0f5e09448e780c68d771c2c92a46a787461852328c179214245d407080cf0ad6068410a924b03d118fe51f8fa5142d184670b81f2875b16947ef40419b7e01041d642c18e7e104c21b914d1bf20b047e94417828a04f427480f0861f165439a83d70182105c42688bd118e209c3dc830e84ab0be41fd92a51169054627480dd0285011e18283950816025c75381ad20fa15dc0f4804710fa09542f781508bb707cc87987308ab713b4239454d8b3e1fba20bc671018229944264233846638820f7c39703dd0ee63fc83b88763102c353415987820562160ce650d990a6631f802e8107020c14c879b24ed0abe30d8dbe852b0a542bf424f857e0b0412783c90526068410b82130ae604040b688d48533))) (q (q (ReplayFast.packedGroup 6 0x11c16082211462030451f8f6710ca11e41a88a3d061619c47a1435180d2011c01083e3058208848a28a1e85832c6459389eb0afa0b047eb8ae2858349048e28b2480d300842ed802100d20b04202916d0a0d0b0629d89e502eb2b347eb8ade80d300841c1840f0a0d00860238f6700421fdc6fc8fd30bd203f40d0808d00d205d41a88fd3034a46cc2e3804905810eb614583fb061d0b0600b83d903ea3f4c0cb8df901ea171439f821b169e2e045dd80c105160be41fd830f17ea1e1c19c82c1086e453424186930df2426c183857f10aa215c3ab87d9254a207c0fd8d4f06360d4a1a8c5c700922f9a0bac35100d300847e98df901fa068404680f50fee17a402385c700d2154c0ba8049002e2d447bf88c90fae2fec42983070f0e46120bac04917d101a60108fd31bf203f40d0808d0bd2011c2e3855300922c12010c047043605d41d681f50042142c2c5916d182e2ecc5b1806917220ffc145830f071e30722c5cbe717e243941c180f50e762e02285cbf722da307a010c3ad02ea011c7b383d5084241040fa821b17422d3c0608bdd013200845c0873b04c203d48738bba80430f641788021032e2eec17c8fa524b6233c1bd87d90d1d10868208be687ab41045fb43ad82ea0d4610d8b0f013210442494175808e3d9c0ba904106a101a62028097077a0bc408285770356069409e80690b990d462a983510e6e16cc21083ad21ce43ac07a8be90e762e0a1d6c21b075a07d4285858b16a20f54598458b908216cc0fa8f7f0fae1f84465876b095e1be42d987370246162c2798e0c8a172ee45a685d716fd108610d83ad03ea0e0c5f48b5101823dfc23c87d70fba1f9c415850b10950eb600b838317450d462a98bfd21d643941c183ac82eb4104023842102ea439c87580f50aa62cb458d873b15c905d602384210b8205d4580873b01ea439431483508b83154c59690e5075b06bc1d644218706025c082814509da0d42023c0470b8208842f884210f9a287a2f8c5c10442011c10d85db143e10148b68a2b075242ac27187a5265a0d2422486250f7d176e11081f50436154c33390eb22da0e0c509853b13ea283450185d785aa10a22e5c21b0b930fdc3c582c08a0f154c28380d08b83011c21089eb208215f22d2d1451649108682084208a0f154c855809288f745140494421808e086c2a980d121ca0e0c97188072526064c1e540cd835a180a023d041079e033425685a50b82086c1fb804703ea005c23d8bf7084210a223dc017114607d423d850703ea005c80488cf117e0b548378bc088f7300c5e18b570e6a41bc1fd82f908f5170600b8b87170241bc46387b91efa02c439345a5895a033400b8b0316122b7c83788bd079e232c8048b0a8a0f0b445aa44ad8d0a13a422dc7970d7110865a782d5177510463b0907c873b025c96143518aa62c42066c09705e204140d581a50199086e1ce83510842086c00880d104024b747f88ac484374b747f8830d002e171c10d832e86a30c342108017077a15ac08282f10b4a004425683ed06a2081c208913304e6141c0a2845b0d5e0e8439844ad88421694186801700220c1408282f1081e186c8c58417226612b22d2c30d002e132e24382f109d20414259814522660c3400b8105028a103c256c3a10eea116c0a0c33d095903360668140884310841d1830d002e0bc40d58097081e07cc265816c8843108463690a11d6615ac1d1830d002e103c10c8e1702c1108618680170b4a1bbc8ef84208b4b0e741868017081e438c0688553143e15f61108b028a77289c1108b0a87c72b4411089f8873b0f8c186839d1f16005a29ac78b217d143e5a7855316a1143681a84728a0f01b491a44cb852e0ca483e4161820e04240b044ada3c60b8c2e582790dbe0cfa210c40f22f2452c21044638a0e1ac423144a98e322bda250c5a7167e089224fc59f266a4cdc25684ff013d116e37686df033604542504423825a1cba1f2c7bb15450e96207829122e20fac1d284c684e71a8c1394155879a05521eec2971e01086e207888b21b6067c91d821a868f074410143158be217b438e43018b0e162452a41ff85da07fa125c8b70d6d07a61008a9c83cb2ce48458b3483a72ba48458ae282eb2b8404c855b06ee0d1a0b0c16d03e5005e00b816102ea079482081d317060e8c2a98b7d07ca2e020bac01702c205d40f2d04116dd05d68388a0302ea0fb474788931702154c06840d5a52603520bac22115bd058600b81e90b8a07940ba831514d60584100417583ca07a400b817514dd07a600b81e503d241c4535829b211e087c56d41e983ca005c5b78a6f053619cc10f8ade83cb005c0f2907113fe088c53541e5802e0216501822314dd01267e981a50b8a104c9078df90e7e1f2c3c786f10752451436781e50cc616ac9014017802e092c02480851fa637e407e81a1011a1714209920f0bd207a4820855b1739005e024824b002e37e407a85c5010a1f2c1c7915b06da1a4c13182010602292c52d8a810ce203041838e0921b9098e2e2816189d2456c35087930de21b8a00bc085002e0124340824a802f29f400b8b9e816713a42be40498092410404280490166092c3be8887173a0264276801d045e11cc2fc867f049902ce1258049010a05843cd80db20822ea45cf8aeb0b6202ca0b0c049208201240428ba91676) (ReplayFast.packedGroup 6 0x439c1cb92e30aea089c2718ddd1ead04be56c8b21238a2cba01fc1f1007e023207fc2130212041c06183ab03d901a603489e4811b218c0b781ec80c732640fc8c668093018c7e98df901fa06840468021032a06c410d85c701fe012412085c881ff0f3c031c14f025e03fc0318021032a06c40668bd1168e15a457c414f829e03fc0978063019a05dc2b49041168505de8208bb8829f03fc0bb812f00c600843a281b1019a2bf425488bd1196196a097c021032a018c07f814f02ee005c0d8812f034e0f8c1fe81f5002e0734187828b06a107368208be8834f07d45b48c1b075a2e52097cad3025e2b920a7d04102ee005c07f81a71f4a233c45f82f907fa073442680210362018c0a788d30f6e08b459841cd81fe1cd400b80210362018c45f814f03ea41045a692a516fd053e3a281cd2082053a0e6d0411601069e0bb801701fe018c01081b1091a41040fa8b5717de0eb45c44195a1ca040407e80c3035e1ccc13040ff8042065406680ff20822f0411f8bbc81ff0084066819501fe2d248458b4281ff018c0ca81a7039a16bc01080cd01fe074c06081e507fe41045e08621263e1be433486e10ed507965bd908b16e5074e5dc914517a9073601080cd03622bec8458af2834f065401080cd17b2422c5e141958042069c0e68421211606545a841cd834e07342d981d307fa008416081f502ee079416a88cf0ed61be492786210931079628482c722da438c27e82610f8a07945c342c78c7a2e0a160c1a7004206c4196908b032a2c120f2c3bf1fb1074e010821b002e121c5da908b1745073601081a720822ff411f8c02832b170c87181af09fa152c70682610f8a1cf42d083bf032a15fa0d3c063004206c40d381cd1f4a233c46987b703a60794160822d16990b0620290ab16c208b634c84d7017b16bc05e41e595ae422c56641d3839a3e944678737004206c40d382c7002e0be41fd92a503ea410458487970ba22bfc2768d34839b00840e68b6d21162d5a0e6c0210362069c163801705f20fec03183d7051607340fa858920822fbc60180c10dce1e5c98f866921ba212442888270fc217847cf8d4e839b06c4597908b1615069e0bb80210a12069c0f28b30834f069c0bb80631f4a233c4148021039a41045bf8b87018210b498f41cd8a12074c56f41a7804205dc5cc908b171105de031802101ff103c1de81050582025c2b9856b028a04f419a80ff0d461a7c35783ab039a1cc2031c021034e08b4168806320822ef2031c411104a00840318017034e05dc39a822d05a210cc8208b5105f20ffc58281f508c1104601082d1045a018c1a842d184c21394212422d8042069c0bb8063002e2094168849b208208b45db8099076508b6274904107fe0f6c2c38735090a086c17c8fa5119e22fc3a8874f0f061b4436a86d30a0e2b3c0fa822d0f560a3c33a889d088218b4208849e8a0f3e9446782d503ea2bfa24dc2d10042018c00b81a702ee41042748b7307b6161c7d288cf117e1e0c5be42d18042069c0bb8063002e0b4424d904109d22f0c0fa83db0b0e1cd417c83fb16ae0a2c41388bd0f062f9224dc825091b410458542d18042018c8208b88832b19140ca4177904a00840318017052e0b4482084e9084a300c5fd81771781109687190e5078e1092210cb6722da2d52196cb0922da2caa0bbcb5502ee2c22168c06320822e1a14bd3250041098627e84dc82ef07d41304063877a0bc48058573035606942a640218042018c2f4817703860a5c19687cb05a22f9a196c7a70f962fd2168c48d143d0a5e01080630bd20cb40bbc02100c63f4c0d28df910f605dc04683ab03e5070e41281590935018e21080630042070c1688327052d108601082d1064e2fda031c02105a2018c1938a1e852f2e047eb8b4e83870b440108383052e070c21082f3091b4714287442182b20bcc5f3429780c6008410d816b07060bcc98341c380c60b440108159043605ac0e183830c9a27e45188a3d061622f446582050c7d070e51f8c2116ca471460c416b82b2103c39e90b70b52070c1fa816b233a0a5c36442d180c6008424684210a0e0b442a9864d0042439487183bf233615b407a90eb22da210400b85b31c1a1be43b588cf117e41bc10d858b170e1f1c407458b94161cec51b42d18042018c210867d21ca0cb2102cea7035a0e5c168856b02ee4ae4102450b872e4ab2283c02100c60e0c1964159a56205640d2882d034105662078863042e05ac0c6857302b112360318021084212348b690e507062fbc5138b57171219f443a8c02891b018c1968020885f437451c442180c600842d3832d07ab4394871838325260efc104845907564afa196c5530c990b4675381ad0659018e168806320822d3a031c02105a21234412842f07aa018c210830b20822fd2217c42f00411236160904117010f8e8208b5085a300841608017091a154c1f1842f08660b4424cd04117f510ce8208bfc885f086c24c43e3858212341a8d04117050b061de82f1020a15ac2ba81ab034a10bc2e78433004505d623d80d080d305d4585404796163e945794021808e008403491b306a20f8c16080170a0e07d41108a31142e281c50f828b07f645141878a3c8a0f00841a883e3008e2c644f5857d238a16921a8c069082617a40108506858301a492c92450b9501a6010806907c6)) (q (ReplayFast.packedGroup 6 0x10409c878b005602cc3d04063820a0542020c015008213a400a913d07860efc2f280dd0a6600042a980631e02084c09f91330076071a031c7f915350106186801509d214cc000806311462a8439a8041081e04141de82f1028612cc2bb815501be0fdc1e98289149a07d45518a8d07ca0be41fe8fb6808300040318aa111460c042d78a6f012e297c0208a4d03ea2a8c546865507c9010614587350002005425980f5149a07d455183ff20121a6402040978002005406f8173107e2292031c4ad0029016e342845a80830dfc46787ab0fb222fc3a8874f054e0c4a01ac0df0d1205cc421402b89d21a2435c401595760054000801125d1005655d80630fee018c0008011077a103c08282f10ad615d401592490b0a00540aa80350002064c5508a990002064c52f884d117a232c1f281e8806b0fd485b8f97226601ec0a28273006a118a015c3bd0aee0bc4082840f00020044020802b04360fdc1aa84ed02861c24053918b06c20b8a015c2f1032e0ef42d68105081e064c0008291074a131c171869304ae01cc01581b514fa064c55181e9151a1c0417c8fb28057016c015813d0d5a09e415f404185e2041420780010022064c04b8041043629f2020c0010022103c08282f1012e0ef42b58573061a010404c861b23161c2420b86e7263e443c2974099820a0c7204bc291056e0b9a031c017012e02643c9841d06f60db43c487cb0002074c0088193243a37e47e98437229a21cc157861b01ea03f40cb86930df203c406580630e6a02f45318a51152207d412a40bd817a07d406d828b01820c3c6d882cb1b85036e52e830705f20fec20140bd817a2922031ca69152a29540fa806304a9032e0c98a7314f2296405ec3071e1a213204cc0970132000400885a30e7e3f4c2c28df90b8a104c8c581010c0e20d43ad9154813300040e980111bf203f404c85c90002062c3c58683045e0d5204cc4130b8a1cfc2d081870672120c30340678202403c0338144812f2aec0008193013213b4551800103262a640008097032629ba04cc193152d00fe34c803f2011025e39d80f501360512000d04100420de4000403f919e234c3db80bc800300840b781d300421e6c06680210002026424984ed028e07bc06b82408003025c00080210246032c0fb803f01b5048e4208b8907f62f0a06dc2a917b62f9409188d30f6e233c5be8bdf0d3202f201fc4dd21c643942e1819501b615b42bc8505077e0f24080803f00b64aca091c5b1095e1dac09190090e022dca0f7c145028e03f408080d70342134a0f5c52503dd05b600c816c81b706bc0f540cb8042036c065416d873e05b420040cb8042032c0b7c18b1bf23f4c08080fd0d0606940d0805b04a5032e010823f01960264249862909da156c0a3807101be035c02d81a503d605bc120c44d09561d7a065c0210f360d3c11f8b1715c22c3404b80210e7603d409e839d0196068211fc379004108b68af86508193032417241e9802207a2100c59f0889053e8d6845081530bac0544015802a053a0fccff10941079600b8b7083a70c3400b41cd81a61c920d8c1c10535064e0e08200809b0b7c026419187e2099a0bac3eb08ad053e00c85ce80d3434413492ce809305ec27e81b1200500fe8158192804300fc0108049075204ba024c03f08261714024802100d215ec024803f029e086c1fb8069004206449498175098906466fc803e82eb104c39f834b1f824552097c18b0f164942034d157007f012401f806922da11ea034c12f004200fc02480d1111a08841c18068825f05d4024849102ea008401f804901a2170c0d78f7b0df213f42a5844f025e16cc87280f521c60e0c1fc876b11a61edc2688699099a2812097c03f00420644097913522da1e62097c04902ea00fc0688021111a06440e68221025d0736024803f01a208fc0104175804200fc024817702e9064601f80490042199c8b6888d0a7505de0d7859f09fa170c221847d10e100fe0bb803f004205ec89a83cb169505de01f81770322073410d8021210a44d40f2817b0a16074c5e091c51771074e865817b1d1e0efc1e091cb03a6065c2d182f924b60dec0f98e17043215cc294801b036107965cf91c5174d07360c88177039a00fa0e9c6c7042507360109085009205ec89a850b143a1da49058a12836305ec2d18deb0a521bac8c64191804200fc89a8b57007e00848428177032244d45f791c5180506460bb803f0042432c0589085009227f451c8541148e2314338882b085d05de0108877007f41040bb803f009208844fa4177807e4104566403fa08205dc1108049007e008429d8a1d0182064451287050ed1064698f87970cd2064497586e11f49069e1108a0c82ef410401f802102ee069c58491c51601069e98f87970cd20644580804701761b820bbc049007e00844f489f3029e27c418588bd11963e940bb855d13c5053e01087970dce4c7201fc03f0442053a01fc03f0a66008456681a7159d00fe820803e834f0ea421c84e30f7e0d2201fc14f04360e6c1eb8221034e00842cf8049036206b41cb8ea70ae600fc03441b18b0e011c46792e3117e138c3c141a780424c941108b08829f410414b8049029e14ea0bbcfa513c606b475383970ae600fc2fe414f809200844f28a25029e4494334869725c5053e0248021117a232c7d292eb1d4e) (ReplayFast.packedGroup 6 0x117c368871f25c500662e980010022088401581f70a7600843838667143a124401f40178022087c2e98019007600cc00b840f090e2a747768ac0802f004400c85d300760054019821f03ea00ac00b8047006a4c8c5638a791582098c53440478022006410f801707b2074c2e9803b002a00cc0fa802b154229bc5518a9d07fe1cdc8759009151a233c17c87ab01320a242b3403b843e07dc2ea81f7071e4b7200cd041002208842e9800100421c1c333825500b5004655d8011008e174c96e801915be121c0198b04803300643a28011008e4b7404b8aeb1146174c00a802b161629340198b0521d62bcc1be82f909762c0c80488cf102a0a5c1aa401180a610ac0298047003200ac2e980110362088c749829b0436018c506803b0c9a43ac2e187cf03de20cc3ea403b805600440d88e930436088c0298063141a011c13880888023014c0238085002202f432687cf01c6233401d843d152d02f602380110aa62a6c0358a968023011c0298085081e00643a28011036a07a41f8826f0522154c54d8faf22ca218c0df819f245902162e9848700662a72029c2f3010a02f402385d3002a13a402980330ab213a489e83bf01ba2cfc5f8879503f902f605e85d3010a005400b8047003200cc1298a6e817b174c0428015021a005c023801900562a8c1248bfd077243ac5fb84bb030d0216023808500321d1405e81b50196088c2ac82728197011c04485d30456274a05ec0470112174c749819315321f1c4e940898056289c1118aa2808f41042e9800100321d140108707012602f44f280470aa615f40bf92e2808f174c0008019017a279404484db00420a4420787450e0e024c2c3802b160211e40658aeb07d645c48cb8251022a011c17488cf020e04248dc882905a603a2065c019017a174c00089e5019615f404480210522103c0158b0b0e8a1c1c049858711460234579804707fa0be438088cf11a222fc40f874f0da24b8c0a88197034a496c1ac837b04ae089c0cf82e282a3103c1098217020e04242b9856b0a55032e2e9800100321d1401087070aa6024a044c5d30042006405e80cb16021a2400087450e0e024c4f285530afa4b8c1d984150a8e0784044857508fe1eca065c019017a174c00089e515be00ac3e38b0a817b174c01083710ba600847498f0300021d1438380930196054405e85530f8e2f9a0a8c02b0605032e2e980211e0600043a287070126016e2a98a1e8033057400c810d0446016c06585d520822c22065c15d0032016c2e380cb071e3d32065d1450ba6008400c810d0e0e03440ae805b0aa615442be405b821a016c06582f303b1032e02d90410ba60084781810d0e0e4c1a02dc10d034e05443a490b7021a069c111805b14de1a54033c5a9037609bc195865880b7069c111806700b62a62033c1a70446174c17d405b8ba61f1a00cc15d0032016c55d8b0880b7057400c85d300b64c8c0c98015228a273202dc15d0032174c4f2805b0029006617980190ba628940008015006613a489e80dd0bca2fec1df83b9167e032a00cc5d300ce0064033802b02e6063411f89d2831b174c1b8802082e7019c0b986670e9200420b9c067002e174c0b98a1306ae06544e9417380ce280c2e982410d3240244e988d3031a439c3db871114390576015815d021a088c0f3853b165e295c3cf817283cf088c086802b03ce300c8208ac683cf174c0f380198e1e1e7c010801883cf00ac2e9819515450576015815d03ce05740158067071e2c2a04bc5d3012e074a0aec02b148e27cc513914513be05740d8418780562f0c50c818715f9079e6018187165d03a614883eb01d2079c15d417f88720ecc27180890f020844236408d872e06b40bf808c8537041c91d4297a0ee4a8c9184273943e01ac50d42718ba60d5c1828a1284cf1e5c00c4003852210243a08115052210243a08ed104e2000c08f82bc84c7402487588cf05aa2a52130c1ad06e909562a88a2480a70ee40294253953a40241dc88cf0a322a6a124c02b0ba600cc5134241805608fe3a481b0834f174c0cac74b004100ae8ab802b002d05be1f886391d8502ce0d38aea805705bc18680b3032a07040c9878b027200ac96e4195816605bc2e9819525ba00cc3f18a9c832b37e42e98021236645540c58531111102ce2e98195016600520f7c9d3143e12ec5094195832a112a0ecca2504462a820dac5d30326076452f419588261714186873f0ba600841b88488831b174c749802080cf174c03340118ba600443838020830f174c847801482df174c0b78263002905be0b7844a82e7174c93b802082df174c1b6802082bb422c59f852082ab1a643a988591fc1006600c86c080d7138c1d98439084e11b403584591eae217492941518a42006600c82c2827f0e5c09ec0c70e5d03c61f8920f02ba06342b240db8bda138c21d40cb8f5e07f205ec553170102665378a7d204a297a04bc4cb002900ae01587a080a744f41df85e501ba014a019c5570065016e274805b1611019e85d801480831a143cb8f548067000400a8041012e423c991830109d214cc03380170fee09241de810505e2086c52d856b0aea05140a184b30c3606fc5458a4b15120f7c91280b114f6052402b8fa50aa6233c3ec88bf03f600cc1b44097802a13a40008017020a050c53e80df0435010655d830d002a)))) (q (q (q (ReplayFast.packedGroup 6 0x8f424b8873065209fa0ecc4e302e5074e0d69267020e08ea0ddc1d70375020e30e83f505663b52000c0010105063e000818e8387000417a404b8002012a0ddc00104e906d60008f628363000459b41a7800229da0cec0011469066e000855e832b00042b0419380022f2a0c6c00117e5061e0008bf882ff000454f417b8002263a0bac00117d505ce0008be082db0004561416b80022aaa0aec00116bd05660008b5282ab000456a415180022c1a0a7c0011625050e0008b1c826700044f7412d8002276a095c00115cd04760008c22822b00045b5411180023052084c001171d03ce0008b5a8007000c946840922ba1a7c22980eb8d064a62001c35d014a03ac1f880f30cae000a075c35d04ca03ac15a88390207029409a927a81d70d74052928d0522102407982bd0cae010c08a80eb2512040a079c683000503c62dd84e081d304540cd82e881bf00043bc8bfe810f031c130402fa08200bc34180df03160392017c02f0756021c455834f208203c401180e9014a1ff407240f1821a021c949802f80020d3c042904100560224043810d0706103c0cf868d047a457418280d101a6228c07280c301be2c1c2ca80f107820c247618657005e3e5408a860881e300041a7868d033e0eac8e58bf30dae00fc3be86b305c2222422440e98002410406e810d010e0d3c1d588ab01be4a4c0858699097202941e083bf057e438c06880e901863f8446987b70ea62fac5f0809d09c62022074c3ab035a452413c81f081bf021482086690d0e1a2406980df01ba00048be8b0717d602e4071c7c10ea5037e000834f07564104043840f033e457408f8309053e038c14340dd80022e12061c001177d02260008ba4810f0d3c00080dd021a410487280d11bf2439c015808501ca16dc1d58bbf160e2e941fe870107b2037c3be87970ed6034c46785950fb222fc01f906f0da22fcc396831501d202240fd80b10242044405c8d651bd22fac0438f010185022636883ab02b60c6c29683cb0466067404440e98da20f641d58133024e046c0fd815b063614b41e58e0f033a35e206fc00120820eac06f88a9025a4a54071c09d17c1037e1d5872e81bb0f2414988808057053c01540d380022ffa015c08504860e7c086802b239222141a79139207205b402780231d7e3a5406e80d301be1b7c09584fa81bf4c1419f8563042500ae042825101be090c1cf810d00561ba40ba86fb058a4c149158213226644e2015c77d010a4104072824304a2043406f80d1073e22141a7903902da013c0118ebf1d2a034c33486ab02d21bcc015872d0da2038a072c001180100ae000802b16f1038e0008fa5119e22fc609917d0e99037e1f590e3078e17ac1e48085021a439406ec86923a23afa042c10d010901a60008be109da0a8c034839c80e301c410840a38092169c00c83d50c99012600c864d0c9e00040518085003219345a98ba517d603745f9817b0796012206ec00117fe19c48e185fe8147006432683ab0145032e04e840c819300045a98bff17d620045c240bd80022d4c91c8bfe816700ec04cc001243d025e1f8804f0c720aea042c37101090226702811d1cd902161d580190c9a02140e290e30792439494983f1257e219a042c0190e1a1932031c0710a9d00d65f28b7d0f8e2f6a00cc06302f200641d18035214231b4759856b081e184410c406787564c7492e88a90845018e164803280b710fc5ed40338002006401983e7174900ce00c83e7000200cc00c8a23006a2d4c02d806302b22faa031c001177e48dc36886d717e637ac2b98535180219043be931c80b7081400c405380021df42998be101b6112201ac371003100ce000801917fe0dc40b540198592000400c803303ca03245c24033a08200d41d1822d237600cc01d403fa4161d3a019c00118da00cc600403b8002288a01ac001174a0066164800100320c9c5c2402b800200d45eb401980020c9c00c830d144600ac600803b177e1c0401f8b5305da011e14588ac807f0004749815517d500ee0008327061a0064511802b1802102c0d690e71d4e0e5c07a856b252600ec5a982ed051617dc37c826106e60c5c1e080f3041100ee74892bd0c7100ae00083270e7e070c8d985c508261e2c5f5914d100203c45a940218002008460040198592000400c8b97228a2e1200cc2c90056006201ac7c717a500ae000802b006a0c9c5ff40358002451460087490e9600ce5f592a716a500860108fd716a500860008e93004100ae00087e90f4e2ffa010c7c717d500661648001148a45145114017851617da00ac0010f3a1c0c600401180ce42da000cabb002a00640008011043e021200acabb00420004008821f03a6174c00c8015002e1cd40fa8a6f00660ffc54e90eb151a00ac04c8428805713a406f86892286050c07280fd03f900860008011043e00ac55d8aa28033000400881f71141000682085d300420064148801104420004383866703ee00ac207803501660fac12883a322e2465c08a85531da2287c0968f3a806b00642e98001002207dc207802b0a76008414882210e0e199c00b8553143e023497583fd0a3a1c0417c88cf11a222fc40f845f0da205440cb81a506b2095c171834f033d006682080110442174c00080210e0e199c00b83e10b1207dc015853b1406154c50f90090032233c34487d9117e) (ReplayFast.packedGroup 6 0x45c239854501ae0d6c03983bd1e0d035e13d812d247a192432386430b8606dc2a4856d02720bcc06b81430bb2053a06bd21b03e200ec43d81470002035c06c90d8828707c410e816a8273170c2ec8172825b40d413d8473022f3e441d3817281ff1cd423c9065211103b61f490a881b7104c2e286a5232100ee55d803a818b0f840fa858d0e6a02e423c848f09b239443a187e10571030603182fd1fe20cba031c03b00ee08140318745007a45d40c187cf065d01b67e9806d1bf1018e03b83ed0e8a018c01e820922ea060c0b880c9019e18e410280c10b86031410a806f239103060c781ef01d9018e03b82050e8a07840fc90db167e0b740bf815901ba039405d828b0bee07bc37c80930b860314031821480cf030403380db031e4c8c0bf40bf817e039206dc06701b603fc991810d23da04e408b83bf21c603440d480c2822f1a143cb868b0a0608c2057c10d015d03fe03380db0f2e451407f80890dd24c7207fc02f07561e5c9369145021a0c34051817502a2070c0ac818d0b263dfc3ee882b036610c40b9809d049e11c207cd04101a5036e06d80d301b60304820816c81b70304000812d228a000401d40c183822aec0338001018201da065c00104cd00562d486fd0efa08ac00a40c18002070413340bb81f20372057c1a70182057203dc4ed013620fc0a286b70d7204140808e191165019e55d80d280a70bcc0aa4043879a0b6a006c3570185002e01e80d30076002c0518151001a019c0ba8043032e014a021c4d908f202e42ca81f5081e438c0c3808907b61cd48ab808d01ca030c03d82f907fa1c04021835309e620743ec882903f63fcc24a4067801a034c01d800b014605442ca81f5081e438c0c380890e6a455c04680e501860be402981970356069403d925b00861df4279854d020e0734033407b8186455c0728595081e438c0c3808907b600bc03381590efa02dc01f8fa506364ce2029c40f01fd010e38083fd0b6a0d4c40e8821103e1ef443588d10a7e130c7f0400d881e002c87181870b6a00ec05181510112034c0c684f5008600340ba404383ea02e4203848e801b00ec00580a302a2003418280c2801b455c0728089031a034c36b8595081e438c0c383db05f200fc0178159016e3df43ed88170bf60dec029400b80763d34182817f0112002c0c381ef02fe030c0c3837d05f2034c01d800d0b8a039411a8fb5103a1a4c414817300d605d48c3815907e20a448b28faf02d10036207803d042e20cc167918b037e0f141f8883500f6054c2809301093a14a2005c03d0f9e0034005804309fa20d40c291d88087103c2e1821901ea085c0cb87cf0016003c0bf808901860df417c80d307b600f401d818d043e163436b816503ca1df41918669217e04cc40980e510a6206c1fe834d0eca49f40ba8459119a3cdc25a84b108ee133a01ec0d30ad6160401e85a30b4e06340ba80cb02fe112c072804301120f6c0b280af081e20cc10b80bb018615540f281870cd219c40db816f02b102be0c680890dae0f6c0bf803b01ba02bc06180bba1d604ba057c16505f20df419181171025010e06980db0efa00f4065803b08960394099817f0b4e168c0c685710ad6010c06480bb015e222c097c555030d02be2b5920d0896168c2d3856f025e08540578073239104be10d80dd01ca00ec0bf8175041a1a643a981ef0f6e061c469876f0df2217a05dc3ed241a086490792930fbe18e41e98d6b0405010e1f6877d026605d401d840f0fe620cc10b821902b2065c07a810708f213648c380bb03a20d1c86a88491f961b44429881b00864bd493e834106f60e2c3b3876505ee0d4c06140cb8076050c051403d807615ac01e80c301333a9c7a6403d81b61df401d8f4d007a1a9c1a283ab005e4c74097852303da06bc033403d80763d3406d877d01a605442d5818d07c216042b680cb030e13d401e837b0746022417c81670dae17ec40c8817107a1ee4461851b03f617fc21880b10cd20764258403d807615b41a280cb030e00f406e80f9005e056404c80b70352062c8aa914d1fa61a4c37c8197055605f404441a981ca1c0400b403d8ad6103c10c8217034a067c01e80910a62092c25286b2802f039406e80f9005e056404c8016819743943f583ab019504ce2da85b9030e1a6c07240db807604cc7a681a902a2034c11385ab031a036c0bcc0b702f1036e2b58581030e3a9c06183e101b603947d2803f119e1f6428b81fa81b7062c06d8172844f00ec0998f4d0b3e00bc05e41b388f2220a0d4c13300763d342f4838301ca03747eb8179805e0562099c2270076028c0998019030e06a40bc85a7056206cc31c80bc844f169c2d1803b02fe112c072822702ea02f4875821f0fe608ae3e380dc844f168c197419d9e1e3c420a1c01911260342099c10d2142028a060c143033a03040994143817602dc0a14221853a088488f80b71619088e32e910b0d5108860d3911e843f0224069818d0976030a10dc0dd07fe03920d3c0b90176055208ec7370e6a0472095c12b043a069a102cff100ed07de1ec81f5051602dc41387d71ef907c62b68e0083df15540c641e9859a21ea0bec17d23c505560aa8acd0f52177c2758ace83cf16547d2803f119e1b443ec8617067d077e0ef819483cb0df417c86d71da50786749807682fb3f4c209817d03c2)) (q (ReplayFast.packedGroup 6 0x35443f809d00720194050864d014a1f3c08540a1814a00e493d80a101da024c365841e81db03c411b807681ab035400240df9c76015c025814b000a04a424580710076199c0788fa11439015e02b80718136001202bc04b000a037c71c805708ce38f429b8e470e46177c00d803a80af012c06f8e3901da38a40398e310a66015c07a80f31c7a18dc0388e4281e7012c0a58e3b01e6366c2608e4081eb012c002844f08d903ce0768e29009614cc02b82691c36200c72040ed800a14e471e8467197e012c29986bc81bf012c29980570296001406f8e3d08ce01c47208e3b1c8606ec31784c11c36366c1348e290f7e32fa06fc5370a72391c71485f5000a027429c8e29009614cc02b806501be06fc70d8157041e075c0c784e11df200ec0da801b1c75012e002846908d6390471e8e3b009638e40dd8e1b01da14dc29c80df1c8e17d471440ed800a39042358e3b08d238f43198f5f009638e444a8f1503ba066a06fc5330a72037a025c005013a012c0c7827b1c6200142348e3d00c239042358e3b0c1e18cc3298803111e386c4068f6b0eee11541a281990a66037e8998e2880f30724714404b89c60012014c079050e015472080df0a7238a402581c103c6386c014807d0f86225c81380e98e42391206fc05503820366720863303361b6422a404b8382012a06bc5131fba3b6c0ca404b8096391a06acd930075032e0e2872e818b1b1414c40ab9b2214e46db40a387a20a52024c10d0091028609a870a810f043405140838a86160a026c3f10099004e08680830026006404990a121ca0e0c37f40839d8e056408680131d8e034c0ba808301ba471408680130706024c069917d02ea1df48e983a30d4e03940a88731031a16dc0fa86d109ea03fa041c10d00263b1c06981750ce245f405782ed051621d4156877d0da20cc200fc01f1de21ada02ec47500090006000801280b7102492f4047881e3c3c0ce825d0686484a021c2110d69010637686df01d100fe2398004801b2aec082800d0c520012006c00d090e3dc40bf8187007e3fc40f7403f820a1b0c24382f10c36462c00683a5082e44cc01f400d890e3dc43618041020a37e4006877d00f60012006c17f0112061c00680e480833dc4034403f820a103c1d0877523c603a436f8140806b0e4c0e9401f88de0012009c74500ce0bfc00983ef0e7a007c1b3838b03720c9474b8076803f102c17f801300761cf400f83851e9a42dc1998082803f102c009801f21f600d200fc73d07de460c2058013003e0864109856b038e029c104803581da01da00fc36f01a9004e1f7873d00260e24205918321ce06b4055836f0086042a009c74500cd001655d8173000a2f943c68abb02e600145f285bd22a203d4009801f004a2f8c2ca873503ea10dc349901522d6177c5ed859709aa2f7423c803517be4154023403589ea1dc2002cabb02e61e8c55d804114361cdc0b98013003e07d45ee858f006a2f7c2db84f5004a2f8c1f08005205a035c02d803f0efa45ac2ef859909aa2f6c8a084790832394434986690d65016e55d81730b7e016c2648bda80b72aec0128be317ba00d45ef84f50b6e010450d8013018a007a002c013157601040024047957605cc009800522d615b426e4035957605cc2df804114361d8c0098005070613742b6916b0efa132401a4041957641740b9401385e605cc30f82f300820a845f28bdb002641347b884ef209e2d2c5be85dd01be0f7c338877d0b22149a009c2f300820a842ce8a1b00260ed401a401385e601040098b4b17b61364020859d0b7e097c152831117c6041c02d91c5044a1df45ce8f61219101061798172804b1d14012835f00cd00ce3a28025209e019a012c35f24fe00043cb8025019600642f980d0804b00940008077072e19dc33f840b035a021c311826d014100963cb86b30f2e00cc01286b88067011c3a2804100ce49fc33f8677018e1a1c342833b00021e5c2f9839701a21ca401986db01b200ec07780af049a04c40598db71b8236ec6d38db300c21fd2023c7450082019c93f800104ce01da020d0b9004b1ab486787450082019c27384ef0f3a13ac023802480830d7c02040478442044a020c36b24fe045c06c86ad219e1e5c000805d2642010409680b300761cbc37c810901e6011c088412d872e01da02ec0010d5a433c93f80770002045c37284f10d5a433c93f80d90f2e0e5c2f9813f0e5e199409681ad00b904b639e83f3013a0d8c94a405d81a200ec05980af01de36ec6de8db31b22182c02e85391b4e40d46db41178d5a433c3cb8745265e192c25380010076019c2b5809881b31b943f6401f829e007c1af8b14803f007c9348afe803f2bfc0a7811715fe053c0968b1101b22c5c09c8a4f205a035c7d288cf117e41bc00f413995fe053c09681391621036657f814f025a2c4406c8a4f0273155400f412d95fe49a457f814f21d6035c8b68a4f025a007e00f8b0e825b2bfc0a784bb022f3fec57640d9829e16f439f879109be2b842f48df91fa6144421b931b202a198c0d28b0d213615fc2cd8b15207a279c4008acf0a7a2bfa06bc19320ba2edc0c98a1505e62bd410e8a8f06322f3420287a90a7a1984852931b168a2f145cd88c9178d01ce09681af022e364c06c803b04f6045c09680d706b601cc78387cf0232202206cc12d04f6) (ReplayFast.packedGroup 6 0xedc1dd828d051e20543f88321063e053403a81630f5900de001877d00ae10da00dc06f227e008c02780a5057609dc397400989d6000c02584ed0076138c0298085031e002400d8037009a0a0c12b887300ab05d405f80dc809b13b4275804b00a6002400184e3007602140c7801b00ce018c01b803109aa091c0c5812301ba030c0ba80bb01ca022417c8d650d32073c0908054806f0a4401b840f05c500de2078190803700ec042806700c600c43be8285050e006c0878e190d661a7c026403181860df4044401b8076030c05d808906fa3812004c4ed09d600ec025800300a6019c042806308d611a4004808b012a00e43a2877d11521cbc398801b048e09e422485090b4600dc0c580590d663864065820b01a244cc055805b0bc6224477380310176381a018c60f0062408a02dc0bb1c1501660628fbd090206dc38b40378a3e03ea00dd1f70eea1f22004c08b012a0a7413d827d0036025c114814900b639a47058e751ce2016489680370fca002440680f71e2d016e2f18891111e3c74406912d1c0e39bc3138e6680a713ac276803b1e9a014627584ed005e00ea01cc4ed09d600ec017803880071df427184ed00a60fc4001805b00a203ac12380610d22040c141405189da13ac271805307e6000c02d83eb07e20f043be80510bf20e5444c826b042201e437b8077013a06b402f407980764c747a6405f83d611c2029c77d00b6138c001805300c20e5402f40618bda17bc12387d30d51017e029840b0efa1cbc06391cf06ca084a02dc77d00b5014e27180030efa13b4029805b80b61aca029c80725261ab402f84b880a31a7428a404b80a2012c030877d0d66014c02dc67b0d060e5409e405380a201843be86b30cd2012c27684eb0076138c03c815d086e045403f839900b6014c05781b10b26038a03cc0610096014427684eb0efa00ec03c807f860a02ca03cc2ed004e0e6402d812a80c3012c27684eb0076009c03092631e9901ce3e380e480c3012c1c8806080b70e34132805a80c313b427584e30096014426a806102ea102c039800b04de1b72039c479007602cc06e83f1002a0bbc01e80e524520822030c03b000202f41c3840b007a47cc74885772369012e27184ed09d600ec26a80670e8a018403983ed00f20bcc0ba80bd009611e43f982430d62037415e82ef092e039203cc0730efa41c4025c06100e60fb427184ed09d600ec013812700ce1d140288175007a01042c88209086e060c0b886b301ca012c33480e301b901ce27184ed09d600ec093806100ce1d1402880730efa01e4179817501ba164421b86b301ca01f633480e280f30b5c005407380ce1d1426a807305e6002a039c03b004e019c3a282f302ea01b60c7803b007a087c05e80dd08f23a44177841b00da0392030c4eb157613b401d80271e99014655d8051060a13b4275803b004e138c3568051016605d401d80770816005401e82451d22033c0e392070426017e1ca88aa80a313ac02880c280af1abc356914d10e6062c12392970e420a0c235862a80a313b427584e300a2022426a805700cd01562c883db01760374072847900a9015e17c803b004e063c1be83db0e8a1a4c08d812700ee002c0ba803d019203742c8847907e23a4406783fb040e036c0ad80e500ab35b43a980e310aa1d1c950405189d6019c3a284ed00761ab42718027008201dc0c18171007a0fb4104804b0192090c74a8823209218e41e4849701164d0c430404b8fe6218c3e78604808301dc01e917480730fc403b40198032193200fc5e7003d00a6042808718da004a013c027208200a4086802f016500b60728701018500a6013840f021a4104012802d0426085c2b9800b07464b6c014402d804e00bc086802720820694012800b074600a407c838301a200640a883e1035a030c8ab80e5024e103c0098775251601043be91df03ce06841ee80a705c60ca413c81f28053067c0488160804f364c002401b80360a1c0148e3d003635a40138e2903963904002803908ca38ec016860f009632fc0cd886f1dce10d424283ab031d012e00d8d69004e38a40e580291c7a001401c84651c76035c0744039803635a472080271c52072c0a588bb267500a600d8d69004e38a402881cb0a720362013ce41007200a42f188970f86012c00d8d69004e366c251814b03b64cea025c8370f86006c6b4804b1c62015c0cd807d0a6640d402a8e3c80af006c0ed8d688097006c3008d68807300a4242801b1ad238ec025802d0c1e38ba014c0291c76012c4018e1b00360a1c00d80391ad1012e00d800508e218c47a28e468053006c6b4804b150e386c0148e31117612da014c01b1ad200140258a871c3607540c780291c7a119431280731c72178c00d8d69000a063c0148e3d08ca052c44a88971e2a1f0c0ef807f0a12049422680451b35012e00d8e450c1a0a1c0258e3d003635a4002846500e638c431a8653112e1f0c25b8e1b0073078c01c404b803635a4014803983b6063a00dc01b00be001401c84671c7a39043198057009601cc7188061141e115200dc0790035017e00d81dd1c71006e002803908ce38f4720863300ae012c0a5805f1c52066c4368f6b097e11546f884bd00c2390c71885310136006c0de866680bf001401c84671c7a015c02f80d88073001404d80df1b36015c025814b000a))) (q (q (ReplayFast.packedGroup 5 0x7400240218efa006c35d811f0e2a0e5439740158efa08bc002400f802200ac03b803301a616541f0811d001a07d400d871301ca05ec0bf80dd030e16dc34c9009119e234c3ec88bf0f6e449422f86690da2184c00781750ce211e433581590f7a0cdc27b84f90112057c05a400f8b2a211c00d84e90966080407e800f0eba0ec4044906702be1172008c2f3060a037400d858500760bcc18283950b4600843be802f04123ebc0148011002a068c35c402f8036161401d82f3060a0fc4008802980d60012010c01b0b0a00ec17980208037498c00d90eb065d006e931806900030004044802902fe063400d90eb0aaa034200dc06707b6000401480230076006c0c680e5018605fc36b83fd05f205941918813100a214c01780dd01761a643a981ff02ea07840ac402f80ce1d1400540298002006c0c6802901c9009e34c80990b5a009c46588050ede0b6437c825704c100a639b803b010e00ac044802f02b202dc7be87d7100a00a403380c30e8a0ff417c800b03ee0372014c02f02b2009c01a90b501b900060008077073e00a41c180050006027428682848053000403b839f007600a40ac801b01ca03740188fd70efa1cba018c001007601dc00d86f9002d00a601d8001005e01da000c0010076006c1f6802902fe063407280d3007a01042c68209030602c40188e9304861fcc067817501ba07bc06881fd00fa454a018c001007600a40bf80410306034c03180b30f9e07bc068401b9fa637e455d801b235a019c3a285c508261e2c8ab914d2322020c018401b957600dc034801a806f2aec0c687e3025d00c6056803d0e7e17142bf402b95760542011c03102fd006e0c786810895005600184f0802700ec0018175017201dc013802f01de13646dc401182ea056400980c901ba020495380e48007138c27584ed0076000c55d804b004a005400883050191005601284eb09c613b401d80031576002c064401380260122008c0670076004c03140039576012c27684eb0076000c015800100ee03040694003800613b4275803b09c61354028801b00a6038406781750022037400a8009070201b2008c0110015006e02884eb09da01dc7488ed5007900260398174800713b4275877d00720024001801b10220d3c03b401b8522103c0cf915d2512039c08f87fa8007002401c84eb0006019c3a2877d09da012c94988070036027403280630046013c25c80a50d060aec13e8449027601da00dc00909da201c94984eb009600e400180670e6a1df401d84e3006e006c94a817f018605d40bd80dd01ca04cc02a9199050600c42c884790ea6488c12c825b011208e442a87b7075e) (ReplayFast.packedGroup 3 0x372005c025002a1e2c008810d000e024c016810d0015004600380c301121e2c0084015821a00540038019018602242258010803304341028000802b043400083ab0e5e49440c5931d0dde1be4012800b8016005a008c345002a00ac1798023021a0004012801105f2002c07280dd2576024c0548004802b0874008cabb02fd003e02281468007000c0024007a35a006c3898007035a0e5c04680cd03da00ec00c815b24c6039410d80dd004e1f5c01d802b004a034c2ca8179088d001e931801100ee003c3be801b0d76102c00a84e90d721df435b81370d12027c3218007072a0a0200ac00d0efa00cc00a80210446)) (q (ReplayFast.packedGroup 2 0x1c8c166805d001221ea005c00300f6026c41f81190e4607a40a24009811e003a000cabb002a1e2c012810d000200f400483a10dde062400c818122f2415c0038f3b1d360cf427f86f923ce05a400b4009802a1e2c012810d007a1df40008011010e00ac00585c309fa05dc0d780bd0012028c0098717008e) (q (ReplayFast.packedGroup 1 0x1c0068147028a040401f837700860a1414183a11c310026000803b000e01c4001800d007e0ddc14283a10016000c0a281470012007c35c4009828a) (ReplayFast.packedGroup 0 0xa364c000803b0006026c55d817280070024000803b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29448 : (runProg 6 (evenMask 217) (s29448,get4 s29448 0) p29448).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h32 h36 h39 h44 h79 h80 h84 h88 h103 h108 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u84 Z2672 84) 120) 124)
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s29448 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3533,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z717,Z4814,Z717,Z717⟩,⟨(R u93 Z1580 93),(R Z5746 u32 32),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2516 113),Z7093,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3741,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R (R (R u84 Z1037 84) u88 88) u116 116),Z4982,(R (R (R u84 Z1037 84) u88 88) u116 116),(R (R (R u84 Z1037 84) u88 88) u116 116)⟩,⟨(R u109 Z1917 109),Z6168,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2772 120),Z7740,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u79 Z331 79),Z4064,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u93 Z1286 93),(R Z5139 u32 32),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2116 109),Z6520,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3018⟩,⟨⟨Z501,(R Z4519 u32 32),Z501,Z501⟩,⟨(R (R (R Z1438 u20 20) u32 32) u60 60),(R Z5535 u32 32),(R (R (R Z1438 u20 20) u32 32) u60 60),(R (R (R Z1438 u20 20) u32 32) u60 60)⟩,⟨Z2329,Z6896,Z2329,Z2329⟩,(R (R Z3285 u56 56) u60 60)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3578,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u16 Z792 16),(R Z4853 u32 32),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5852,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2554 113),(R Z7227 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z194,Z3816,Z194,Z194⟩,⟨Z1106,(R Z5010 u32 32),Z1106,Z1106⟩,⟨Z1962,(R Z6248 u88 88),Z1962,Z1962⟩,(R u120 Z2818 120)⟩,⟨⟨(R u16 Z364 16),Z4115,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1329,Z5164,Z1329,Z1329⟩,⟨Z2179,Z6588,Z2179,Z2179⟩,(R u124 Z3082 124)⟩,⟨⟨(R Z534 u15 15),(R Z4562 u36 36),(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R u124 (R u84 Z1454 84) 124),(R Z5601 u32 32),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 Z2361 109),Z6951,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3306⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3642,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z907 u20 20),Z4889,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1753,Z6012,Z1753,Z1753⟩,⟨(R u113 Z2613 113),(R (R Z7506 u88 88) u116 116),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z267,Z3875,Z267,Z267⟩,⟨(R Z1145 u88 88),Z5045,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u39 Z1987 39),(R Z6380 u116 116),(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u49 Z2908 49)⟩,⟨⟨(R Z402 u88 88),Z4167,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1358,Z5441,Z1358,Z1358⟩,⟨Z2230,Z6676,Z2230,Z2230⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z565,Z4671,Z565,Z565⟩,⟨(R u93 Z1485 93),(R Z5661 u32 32),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2420 109),(R Z6980 u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3710,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z959 u20 20),(R Z4956 u36 36),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1815,Z6088,Z1815,Z1815⟩,⟨(R u113 Z2714 113),Z7544,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z290,Z3980,Z290,Z290⟩,⟨Z1193,(R Z5105 u36 36),Z1193,Z1193⟩,⟨Z2067,Z6448,Z2067,Z2067⟩,Z2978⟩,⟨⟨Z472,(R Z4379 u32 32),Z472,Z472⟩,⟨Z1400,Z5479,Z1400,Z1400⟩,⟨(R (R u44 (R Z2268 u36 36) 44) u60 60),(R Z6725 u116 116),(R (R u44 (R Z2268 u36 36) 44) u60 60),(R (R u44 (R Z2268 u36 36) 44) u60 60)⟩,Z3209⟩,⟨⟨Z593,Z4754,Z593,Z593⟩,⟨(R u29 Z1510 29),(R (R Z5712 u32 32) u36 36),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z7024 u116 116),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3539,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z721 u77 77) u80 80),Z4821,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1590 93),(R Z5772 u36 36),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2522,(R Z7110 u88 88),Z2522,Z2522⟩⟩,⟨⟨Z176,Z3767,Z176,Z176⟩,⟨Z1042,Z4989,Z1042,Z1042⟩,⟨Z1936,Z6192,Z1936,Z1936⟩,⟨(R u120 Z2776 120),(R Z7807 u116 116),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u79 Z343 79),Z4076,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u93 Z1299 93),(R Z5146 u32 32),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2136,Z6536,Z2136,Z2136⟩,(R u124 Z3028 124)⟩,⟨⟨Z505,(R Z4529 u32 32),Z505,Z505⟩,⟨Z1442,(R Z5541 u32 32),Z1442,Z1442⟩,⟨(R u45 Z2333 45),Z6909,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3294⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3591,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4859 u36 36),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5956,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2558 113),(R Z7308 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3839,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1114,(R Z5015 u36 36),Z1114,Z1114⟩,⟨Z1968,(R Z6272 u116 116),Z1968,Z1968⟩,(R Z2839 u103 103)⟩,⟨⟨(R u16 Z368 16),Z4132,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1341,Z5178,Z1341,Z1341⟩,⟨(R Z2184 u108 108),Z6600,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u124 (R Z3100 u116 116) 124)⟩,⟨⟨Z542,(R Z4572 u36 36),Z542,Z542⟩,⟨(R u124 Z1458 124),(R Z5607 u32 32),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2365 109),Z6960,(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R u120 Z3310 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3671,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z923 84),Z4906,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1761,Z6028,Z1761,Z1761⟩,⟨(R u113 Z2617 113),(R Z7511 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z275,Z3879,Z275,Z275⟩,⟨Z1149,Z5089,Z1149,Z1149⟩,⟨(R u39 Z1996 39),Z6396,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u113 Z2928 113)⟩,⟨⟨Z406,Z4187,Z406,Z406⟩,⟨Z1369,Z5452,Z1369,Z1369⟩,⟨(R Z2236 u108 108),Z6696,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3170⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z4703,(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨(R u93 Z1490 93),(R Z5666 u36 36),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u44 (R u16 Z2442 16) 44),Z6992,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3721,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z969 84),Z4964,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1851,Z6100,Z1851,Z1851⟩,⟨Z2734,(R (R Z7572 u88 88) u116 116),Z2734,Z2734⟩⟩,⟨⟨Z294,(R Z4007 u32 32),Z294,Z294⟩,⟨(R Z1198 u88 88),Z5113,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u120 Z2072 120),(R Z6464 u88 88),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u124 Z2985 124)⟩,⟨⟨Z483,(R Z4427 u32 32),Z483,Z483⟩,⟨Z1404,Z5498,Z1404,Z1404⟩,⟨(R u45 Z2312 45),(R Z6794 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3232⟩,⟨⟨(R Z612 u80 80),Z4759,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1530 93),(R Z5719 u32 32),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2499 49),(R Z7041 u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3547,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z770 79),Z4832,(R u79 Z770 79),(R u79 Z770 79)⟩,⟨(R u93 Z1594 93),(R Z5778 u36 36),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2526 49),Z7137,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3794,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u93 Z1070 93),Z4993,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1943,Z6216,Z1943,Z1943⟩,Z2785⟩,⟨⟨(R u16 Z355 16),(R Z4083 u36 36),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1316,(R Z5151 u36 36),Z1316,Z1316⟩,⟨(R u44 Z2147 44),Z6556,(R u44 Z2147 44),(R u44 Z2147 44)⟩,(R u124 Z3032 124)⟩,⟨⟨Z509,(R Z4534 u32 32),Z509,Z509⟩,⟨(R u124 Z1446 124),Z5566,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2337 45),(R Z6920 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3613,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4869,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1712,Z5976,Z1712,Z1712⟩,⟨(R u49 Z2577 49),(R Z7489 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z247,Z3855,Z247,Z247⟩,⟨Z1128,Z5023,Z1128,Z1128⟩,⟨Z1973,Z6288,Z1973,Z1973⟩,(R u120 Z2880 120)⟩,⟨⟨Z372,(R Z4147 u32 32),Z372,Z372⟩,⟨Z1348,(R Z5420 u32 32),Z1348,Z1348⟩,⟨(R Z2188 u108 108),Z6620,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u124 (R (R Z3104 u108 108) u116 116) 124)⟩,⟨⟨Z546,Z4603,Z546,Z546⟩,⟨(R u29 Z1471 29),Z5623,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6970,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3679,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z927,Z4912,Z927,Z927⟩,⟨(R u39 Z1782 39),Z6060,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R (R (R Z2651 u20 20) u36 36) u56 56),Z7523,(R (R (R Z2651 u20 20) u36 36) u56 56),(R (R (R Z2651 u20 20) u36 36) u56 56)⟩⟩,⟨⟨Z282,Z3883,Z282,Z282⟩,⟨Z1158,Z5095,Z1158,Z1158⟩,⟨(R u39 Z2002 39),Z6412,(R u39 Z2002 39),(R u39 Z2002 39)⟩,Z2946⟩,⟨⟨(R u65 Z440 65),(R Z4327 u32 32),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1382,(R Z5458 u32 32),Z1382,Z1382⟩,⟨(R Z2240 u108 108),Z6708,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3182⟩,⟨⟨(R u16 Z577 16),Z4738,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1497 93),Z5674,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z7001,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3729,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z980,(R Z4969 u36 36),Z980,Z980⟩,⟨(R (R Z1868 u108 108) u116 116),Z6120,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2754,(R (R Z7646 u88 88) u116 116),Z2754,Z2754⟩⟩,⟨⟨Z298,Z4027,Z298,Z298⟩,⟨(R (R Z1224 u20 20) u56 56),Z5121,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R Z2078 u103 103),(R Z6484 u88 88),(R Z2078 u103 103),(R Z2078 u103 103)⟩,Z2989⟩,⟨⟨Z491,Z4451,Z491,Z491⟩,⟨Z1408,Z5516,Z1408,Z1408⟩,⟨(R u109 Z2316 109),Z6862,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3242⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4766,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1534 93),(R Z5732 u32 32),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2508 113),(R Z7083 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3569,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z4848,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R Z1655 u80 80),Z5801,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2530 49),Z7170,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z185,Z3800,Z185,Z185⟩,⟨(R u93 Z1083 93),(R Z5003 u32 32),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1954,Z6231,Z1954,Z1954⟩,(R u39 Z2807 39)⟩,⟨⟨Z360,Z4095,Z360,Z360⟩,⟨Z1322,Z5158,Z1322,Z1322⟩,⟨Z2156,Z6568,Z2156,Z2156⟩,Z3038⟩,⟨⟨Z522,(R Z4548 u32 32),Z522,Z522⟩,⟨(R u84 Z1450 84),Z5586,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2357 109),Z6946,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u124 Z3302 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3635,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z883,Z4875,Z883,Z883⟩,⟨Z1749,Z5992,Z1749,Z1749⟩,⟨(R u49 Z2589 49),(R Z7501 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z262,Z3866,Z262,Z262⟩,⟨Z1140,Z5036,Z1140,Z1140⟩,⟨(R u39 Z1978 39),Z6360,(R u39 Z1978 39),(R u39 Z1978 39)⟩,(R u120 (R (R Z2892 u88 88) u116 116) 120)⟩,⟨⟨Z386,Z4155,Z386,Z386⟩,⟨Z1354,Z5429,Z1354,Z1354⟩,⟨(R u44 Z2198 44),(R Z6660 u116 116),(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u79 Z555 79),Z4619,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u29 Z1478 29),(R Z5654 u32 32),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z6974 u88 88),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3684,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z953,Z4952,Z953,Z953⟩,⟨Z1800,Z6072,Z1800,Z1800⟩,⟨(R u49 Z2682 49),(R Z7540 u116 116),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z286,Z3889,Z286,Z286⟩,⟨Z1173,Z5101,Z1173,Z1173⟩,⟨(R u39 Z2034 39),Z6432,(R u39 Z2034 39),(R u39 Z2034 39)⟩,(R Z2970 u60 60)⟩,⟨⟨(R Z455 u77 77),Z4347,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1386,(R Z5464 u36 36),Z1386,Z1386⟩,⟨(R u44 Z2255 44),(R Z6719 u88 88),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3205⟩,⟨⟨(R u16 Z582 16),Z4745,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1506 29),Z5707,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z7010 u116 116),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3452⟩⟩,⟨⟨⟨Z141,Z3735,Z141,Z141⟩,⟨(R u84 Z1018 84),Z4977,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6136,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u120 Z2763 120),(R Z7662 u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u39 Z310 39),Z4048,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u29 Z1255 29),Z5132,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2096 45),Z6500,(R u45 Z2096 45),(R u45 Z2096 45)⟩,Z2999⟩,⟨⟨Z497,Z4495,Z497,Z497⟩,⟨Z1412,Z5527,Z1412,Z1412⟩,⟨(R u109 Z2322 109),Z6890,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3261⟩,⟨⟨(R u16 Z682 16),Z4806,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1553,(R Z5738 u32 32),Z1553,Z1553⟩,⟨(R u113 Z2512 113),Z7087,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3534,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z718 u77 77) u80 80),(R Z4815 u32 32),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 Z1581 93),(R Z5752 u32 32),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2518 113),Z7094,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z172,Z3756,Z172,Z172⟩,⟨(R (R (R u84 Z1038 84) u88 88) u116 116),Z4984,(R (R (R u84 Z1038 84) u88 88) u116 116),(R (R (R u84 Z1038 84) u88 88) u116 116)⟩,⟨(R Z1920 u103 103),Z6180,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2773 120),Z7747,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z332,Z4067,Z332,Z332⟩,⟨(R u93 Z1287 93),(R Z5141 u32 32),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2121 109),Z6524,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z3020 u60 60)⟩,⟨⟨Z502,(R Z4520 u32 32),Z502,Z502⟩,⟨(R (R (R Z1439 u20 20) u32 32) u60 60),(R Z5536 u32 32),(R (R (R Z1439 u20 20) u32 32) u60 60),(R (R (R Z1439 u20 20) u32 32) u60 60)⟩,⟨(R u45 Z2330 45),Z6903,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R (R (R Z3290 u32 32) u56 56) u60 60)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3581,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u16 Z795 16),(R Z4854 u32 32),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5868,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2555 113),(R Z7230 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3818,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1107,(R Z5011 u32 32),Z1107,Z1107⟩,⟨Z1963,Z6252,Z1963,Z1963⟩,(R u120 Z2820 120)⟩,⟨⟨Z365,Z4116,Z365,Z365⟩,⟨Z1330,Z5172,Z1330,Z1330⟩,⟨Z2181,Z6592,Z2181,Z2181⟩,(R u124 Z3085 124)⟩,⟨⟨Z536,(R Z4563 u36 36),Z536,Z536⟩,⟨(R u124 Z1455 124),(R Z5602 u32 32),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2362 109),(R Z6953 u116 116),(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3647,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z920 84),Z4892,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1755,Z6016,Z1755,Z1755⟩,⟨(R u113 Z2614 113),(R Z7508 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z268,Z3876,Z268,Z268⟩,⟨Z1146,Z5049,Z1146,Z1146⟩,⟨(R u39 Z1989 39),Z6384,(R u39 Z1989 39),(R u39 Z1989 39)⟩,Z2916⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4171,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1359,(R Z5443 u32 32),Z1359,Z1359⟩,⟨Z2231,Z6680,Z2231,Z2231⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u44 Z569 44),Z4675,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1486 93),(R Z5662 u32 32),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u79 Z2421 79) 109),(R Z6981 u88 88),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,Z3357⟩⟩,⟨⟨⟨Z113,Z3713,Z113,Z113⟩,⟨(R Z960 u20 20),Z4957,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1817 u103 103),Z6092,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2719 113),Z7545,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z291,Z4003,Z291,Z291⟩,⟨(R Z1195 u88 88),Z5108,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u120 Z2068 120),(R Z6452 u88 88),(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z2979⟩,⟨⟨Z473,(R Z4382 u36 36),Z473,Z473⟩,⟨Z1401,Z5488,Z1401,Z1401⟩,⟨(R u45 Z2299 45),Z6726,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3211⟩,⟨⟨Z594,Z4756,Z594,Z594⟩,⟨(R u93 Z1527 93),(R (R Z5715 u32 32) u36 36),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2490 49),(R Z7026 u116 116),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3540,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z722 u77 77),Z4824,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z5773 u36 36),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u49 Z2523 49),(R (R Z7112 u88 88) u116 116),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3773,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u29 Z1044 29),Z4990,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1937,Z6196,Z1937,Z1937⟩,⟨Z2777,Z7847,Z2777,Z2777⟩⟩,⟨⟨(R Z349 u103 103),(R Z4078 u32 32),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1304,(R Z5147 u32 32),Z1304,Z1304⟩,⟨(R u44 Z2138 44),Z6540,(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R u124 Z3029 124)⟩,⟨⟨Z506,(R Z4531 u32 32),Z506,Z506⟩,⟨(R u124 Z1443 124),(R Z5544 u36 36),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2334 45),(R Z6911 u116 116),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3594,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4861 u36 36),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5960,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2574 u116 116),Z7311,(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨(R u65 Z232 65),Z3843,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1116,(R Z5016 u36 36),Z1116,Z1116⟩,⟨Z1969,Z6276,Z1969,Z1969⟩,(R u120 Z2868 120)⟩,⟨⟨Z369,Z4135,Z369,Z369⟩,⟨Z1343,Z5181,Z1343,Z1343⟩,⟨(R Z2185 u108 108),(R Z6608 u116 116),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u124 (R Z3101 u108 108) 124)⟩,⟨⟨(R u79 Z543 79),(R Z4583 u36 36),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u124 (R u84 Z1459 84) 124),(R Z5611 u36 36),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨Z2381,Z6962,Z2381,Z2381⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3672,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z924 84),Z4908,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1762,Z6048,Z1762,Z1762⟩,⟨(R Z2626 u116 116),Z7513,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z276,Z3880,Z276,Z276⟩,⟨Z1153,Z5090,Z1153,Z1153⟩,⟨(R u39 Z1998 39),Z6400,(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u1 Z408 1),Z4188,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1370,(R (R Z5454 u32 32) u36 36),Z1370,Z1370⟩,⟨(R Z2237 u108 108),Z6700,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3171⟩,⟨⟨(R u44 Z574 44),Z4707,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u93 Z1492 93),(R Z5667 u36 36),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u16 Z2444 16),(R Z6995 u116 116),(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3722,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z970 84),Z4966,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1857,Z6113,Z1857,Z1857⟩,⟨Z2742,Z7611,Z2742,Z2742⟩⟩,⟨⟨Z295,(R Z4008 u32 32),Z295,Z295⟩,⟨(R Z1199 u88 88),(R Z5116 u32 32),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u120 Z2073 120),(R (R Z6472 u88 88) u116 116),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u124 Z2986 124)⟩,⟨⟨Z486,(R Z4428 u32 32),Z486,Z486⟩,⟨Z1405,Z5502,Z1405,Z1405⟩,⟨(R u109 Z2313 109),Z6798,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3234⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4761,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1531 93),(R Z5720 u32 32),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2505 49),Z7045,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3563,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R Z4838 u32 32),(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z5781 u36 36),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u49 Z2527 49),Z7147,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z182,Z3795,Z182,Z182⟩,⟨(R u93 Z1076 93),Z4997,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1945,Z6220,Z1945,Z1945⟩,Z2787⟩,⟨⟨Z356,(R Z4084 u36 36),Z356,Z356⟩,⟨Z1317,(R Z5152 u36 36),Z1317,Z1317⟩,⟨(R u44 Z2150 44),Z6560,(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u124 Z3033 124)⟩,⟨⟨Z510,(R Z4535 u32 32),Z510,Z510⟩,⟨(R u84 Z1447 84),Z5575,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2338 45),Z6924,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u120 Z3299 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4870,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1733 u36 36),Z5980,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2578 49),Z7492,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z255,Z3856,Z255,Z255⟩,⟨Z1131,Z5024,Z1131,Z1131⟩,⟨Z1974,Z6292,Z1974,Z1974⟩,(R u120 (R (R Z2888 u88 88) u116 116) 120)⟩,⟨⟨(R u16 Z373 16),(R Z4148 u32 32),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1349,(R Z5421 u36 36),Z1349,Z1349⟩,⟨Z2189,Z6624,Z2189,Z2189⟩,Z3105⟩,⟨⟨Z547,Z4604,Z547,Z547⟩,⟨(R u29 Z1472 29),Z5632,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2385 45),(R Z6971 u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3680,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z928,Z4915,Z928,Z928⟩,⟨(R u39 Z1783 39),Z6064,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R (R (R Z2652 u20 20) u36 36) u60 60),Z7531,(R (R (R Z2652 u20 20) u36 36) u60 60),(R (R (R Z2652 u20 20) u36 36) u60 60)⟩⟩,⟨⟨Z283,Z3884,Z283,Z283⟩,⟨Z1167,Z5096,Z1167,Z1167⟩,⟨(R u39 Z2003 39),Z6416,(R u39 Z2003 39),(R u39 Z2003 39)⟩,Z2953⟩,⟨⟨(R u65 Z441 65),(R Z4330 u36 36),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1383,(R Z5459 u32 32),Z1383,Z1383⟩,⟨(R u44 Z2243 44),Z6712,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3183⟩,⟨⟨(R u44 (R u16 Z578 16) 44),(R Z4740 u32 32),(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5675,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u44 (R u16 Z2454 16) 44),(R Z7003 u116 116),(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3730,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z981,Z4970,Z981,Z981⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z6124 u88 88),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R Z2755 u56 56),(R Z7652 u88 88),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z299,Z4031,Z299,Z299⟩,⟨(R (R (R Z1226 u20 20) u32 32) u56 56),(R Z5127 u32 32),(R (R (R Z1226 u20 20) u32 32) u56 56),(R (R (R Z1226 u20 20) u32 32) u56 56)⟩,⟨Z2083,(R Z6488 u88 88),Z2083,Z2083⟩,Z2990⟩,⟨⟨Z492,Z4467,Z492,Z492⟩,⟨Z1409,(R Z5521 u32 32),Z1409,Z1409⟩,⟨(R u109 Z2318 109),Z6887,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3258⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4767,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1535 93),(R Z5733 u32 32),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2509 113),Z7084,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3572,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 (R Z776 u77 77) 79),(R (R Z4849 u32 32) u36 36),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5806,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2531 49),(R Z7203 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u84 Z186 84),Z3808,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1091,(R Z5005 u32 32),Z1091,Z1091⟩,⟨Z1956,Z6232,Z1956,Z1956⟩,(R Z2809 u56 56)⟩,⟨⟨(R u16 Z361 16),Z4096,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1323,Z5159,Z1323,Z1323⟩,⟨Z2161,Z6572,Z2161,Z2161⟩,Z3043⟩,⟨⟨Z528,(R Z4551 u32 32),Z528,Z528⟩,⟨Z1451,(R Z5588 u36 36),Z1451,Z1451⟩,⟨(R u109 Z2358 109),(R Z6947 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u124 Z3303 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3637,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z901,Z4883,Z901,Z901⟩,⟨Z1750,Z5996,Z1750,Z1750⟩,⟨(R u49 Z2590 49),(R Z7502 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z263,Z3868,Z263,Z263⟩,⟨(R Z1142 u88 88),Z5037,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u39 Z1982 39),Z6364,(R u39 Z1982 39),(R u39 Z1982 39)⟩,Z2893⟩,⟨⟨Z392,Z4156,Z392,Z392⟩,⟨Z1355,(R Z5432 u32 32),Z1355,Z1355⟩,⟨(R u44 Z2199 44),(R Z6664 u116 116),(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u79 Z556 79),Z4651,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u29 Z1480 29),(R Z5656 u32 32),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2409 109),(R (R Z6976 u88 88) u116 116),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3688,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z954,Z4953,Z954,Z954⟩,⟨(R Z1812 u103 103),(R Z6080 u116 116),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2705,Z7541,Z2705,Z2705⟩⟩,⟨⟨Z287,Z3975,Z287,Z287⟩,⟨Z1186,Z5102,Z1186,Z1186⟩,⟨(R u39 Z2039 39),Z6436,(R u39 Z2039 39),(R u39 Z2039 39)⟩,(R u124 Z2973 124)⟩,⟨⟨Z459,Z4351,Z459,Z459⟩,⟨Z1394,(R Z5468 u36 36),Z1394,Z1394⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u60 60),Z6721,(R (R u44 (R Z2263 u36 36) 44) u60 60),(R (R u44 (R Z2263 u36 36) 44) u60 60)⟩,Z3206⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z4746,(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨(R u29 Z1507 29),(R (R Z5708 u32 32) u36 36),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7011,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3454⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3737,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1023 84),Z4979,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z6148 u116 116),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u120 Z2764 120),(R Z7664 u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z321 u15 15),Z4051,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨(R u29 Z1266 29),Z5136,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2107,Z6504,Z2107,Z2107⟩,Z3012⟩,⟨⟨Z498,(R (R Z4514 u32 32) u36 36),Z498,Z498⟩,⟨Z1413,Z5530,Z1413,Z1413⟩,⟨(R u109 Z2323 109),Z6892,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3263⟩,⟨⟨Z696,Z4807,Z696,Z696⟩,⟨(R u29 Z1564 29),(R Z5741 u32 32),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2513 113),(R Z7089 u116 116),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3536,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z719 u77 77) u80 80),Z4817,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z5754 u36 36),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u113 Z2519 113),(R Z7107 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3763,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R (R (R u84 Z1040 84) u88 88) u116 116),Z4985,(R (R (R u84 Z1040 84) u88 88) u116 116),(R (R (R u84 Z1040 84) u88 88) u116 116)⟩,⟨Z1924,Z6184,Z1924,Z1924⟩,⟨(R u120 Z2774 120),Z7767,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u79 Z334 79),Z4072,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u93 Z1292 93),(R Z5142 u32 32),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2122 109),Z6528,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z3023 u60 60)⟩,⟨⟨Z503,(R Z4527 u32 32),Z503,Z503⟩,⟨Z1440,(R Z5537 u32 32),Z1440,Z1440⟩,⟨(R u45 Z2331 45),(R Z6905 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u124 Z3291 124)⟩⟩,⟨⟨⟨Z35,Z3585,Z35,Z35⟩,⟨(R (R u16 (R Z800 u15 15) 16) u32 32),(R Z4857 u32 32),(R (R u16 (R Z800 u15 15) 16) u32 32),(R (R u16 (R Z800 u15 15) 16) u32 32)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5930 u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2556 113),Z7256,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3823,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1108,(R Z5012 u36 36),Z1108,Z1108⟩,⟨Z1964,Z6256,Z1964,Z1964⟩,(R u120 Z2822 120)⟩,⟨⟨Z366,Z4119,Z366,Z366⟩,⟨Z1332,Z5176,Z1332,Z1332⟩,⟨Z2182,Z6596,Z2182,Z2182⟩,(R u124 Z3091 124)⟩,⟨⟨(R u79 Z539 79),(R Z4567 u36 36),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u84 Z1456 84),(R Z5603 u32 32),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2363 109),Z6954,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3649,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z921 84),Z4896,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1756,Z6020,Z1756,Z1756⟩,⟨(R u113 Z2615 113),(R Z7509 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z269,Z3877,Z269,Z269⟩,⟨(R Z1147 u88 88),Z5050,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u39 Z1990 39),Z6388,(R u39 Z1990 39),(R u39 Z1990 39)⟩,(R u113 Z2921 113)⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4183,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1360,(R Z5444 u36 36),Z1360,Z1360⟩,⟨Z2233,Z6688,Z2233,Z2233⟩,Z3158⟩,⟨⟨(R u16 Z570 16),Z4687,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1488 93),(R Z5663 u36 36),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u79 Z2424 79) 109),Z6983,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3718,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z967 84),Z4959,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1845,Z6096,Z1845,Z1845⟩,⟨(R u113 Z2720 113),(R Z7553 u116 116),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z292,Z4004,Z292,Z292⟩,⟨(R Z1196 u88 88),Z5109,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2069,(R Z6456 u88 88),Z2069,Z2069⟩,(R u124 Z2983 124)⟩,⟨⟨Z475,Z4395,Z475,Z475⟩,⟨Z1402,Z5493,Z1402,Z1402⟩,⟨(R u45 Z2300 45),(R Z6736 u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3216⟩,⟨⟨Z599,(R Z4757 u32 32),Z599,Z599⟩,⟨(R u93 Z1528 93),(R (R Z5716 u32 32) u36 36),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2492 49),Z7030,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3543,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z767 79),(R Z4827 u32 32),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u93 Z1592 93),(R Z5774 u36 36),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2524 49),(R Z7115 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z178,Z3774,Z178,Z178⟩,⟨(R u29 Z1056 29),(R Z4991 u32 32),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1940,Z6200,Z1940,Z1940⟩,Z2778⟩,⟨⟨Z353,(R Z4079 u32 32),Z353,Z353⟩,⟨Z1307,(R Z5148 u36 36),Z1307,Z1307⟩,⟨(R u44 Z2139 44),(R Z6548 u116 116),(R u44 Z2139 44),(R u44 Z2139 44)⟩,(R u124 Z3030 124)⟩,⟨⟨Z507,(R Z4532 u32 32),Z507,Z507⟩,⟨(R u84 Z1444 84),(R Z5545 u36 36),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2335 45),Z6913,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u124 Z3296 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3595,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4863 u36 36),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5964,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2575,Z7312,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z233 65),Z3850,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1119,(R Z5019 u36 36),Z1119,Z1119⟩,⟨Z1971,Z6280,Z1971,Z1971⟩,(R u120 Z2869 120)⟩,⟨⟨(R u16 Z370 16),(R Z4145 u32 32),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1345,Z5182,Z1345,Z1345⟩,⟨(R Z2186 u108 108),Z6612,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u124 (R (R Z3102 u108 108) u116 116) 124)⟩,⟨⟨(R u79 Z544 79),(R Z4587 u36 36),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u29 Z1469 29),(R Z5615 u36 36),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2382,(R Z6965 u116 116),Z2382,Z2382⟩,Z3318⟩⟩,⟨⟨⟨Z88,Z3675,Z88,Z88⟩,⟨(R u84 Z925 84),(R Z4910 u32 32),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1763,Z6052,Z1763,Z1763⟩,⟨(R (R (R Z2649 u36 36) u56 56) u60 60),Z7514,(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R (R Z2649 u36 36) u56 56) u60 60)⟩⟩,⟨⟨Z277,Z3881,Z277,Z277⟩,⟨Z1154,(R Z5091 u32 32),Z1154,Z1154⟩,⟨(R u39 Z1999 39),(R Z6404 u88 88),(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u1 Z415 1),Z4315,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1380,(R Z5455 u32 32),Z1380,Z1380⟩,⟨(R Z2238 u108 108),Z6705,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3179⟩,⟨⟨(R u44 Z575 44),Z4733,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u93 Z1493 93),(R Z5670 u36 36),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u44 Z2446 44),Z6996,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3725,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z971 84),Z4967,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R (R Z1865 u108 108) u116 116),Z6115,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2743,(R Z7635 u88 88),Z2743,Z2743⟩⟩,⟨⟨Z296,(R Z4011 u36 36),Z296,Z296⟩,⟨Z1204,(R Z5117 u36 36),Z1204,Z1204⟩,⟨(R u120 Z2075 120),(R Z6476 u88 88),(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R u124 Z2987 124)⟩,⟨⟨Z488,(R Z4429 u36 36),Z488,Z488⟩,⟨Z1406,Z5508,Z1406,Z1406⟩,⟨(R u109 Z2314 109),(R Z6818 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3235⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4762,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1532 93),(R Z5723 u32 32),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2506 113),Z7054,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3564,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u79 (R Z772 u77 77) 79) u80 80),(R Z4839 u36 36),(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5782 u36 36),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2528 49),Z7149,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3797,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u93 Z1077 93),Z5000,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1946,Z6224,Z1946,Z1946⟩,(R u39 Z2801 39)⟩,⟨⟨Z357,Z4087,Z357,Z357⟩,⟨Z1319,(R Z5155 u36 36),Z1319,Z1319⟩,⟨(R u44 Z2151 44),Z6564,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u124 Z3034 124)⟩,⟨⟨Z511,(R Z4536 u32 32),Z511,Z511⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5576,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u45 Z2339 45),(R Z6926 u116 116),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3300⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4871,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1735 u36 36),(R Z5984 u88 88),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2579 49),Z7493,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z256,Z3857,Z256,Z256⟩,⟨Z1138,Z5027,Z1138,Z1138⟩,⟨Z1975,Z6352,Z1975,Z1975⟩,(R u120 (R (R Z2889 u88 88) u116 116) 120)⟩,⟨⟨Z380,(R Z4151 u36 36),Z380,Z380⟩,⟨Z1350,Z5424,Z1350,Z1350⟩,⟨(R u44 Z2191 44),Z6625,(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u79 Z550 79),Z4615,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u29 Z1473 29),Z5641,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6972 u88 88),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3682,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z934,Z4919,Z934,Z934⟩,⟨(R Z1789 u36 36),Z6068,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),(R Z7533 u116 116),(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60)⟩⟩,⟨⟨Z284,Z3885,Z284,Z284⟩,⟨Z1170,Z5097,Z1170,Z1170⟩,⟨Z2030,Z6420,Z2030,Z2030⟩,Z2964⟩,⟨⟨(R u65 Z446 65),Z4334,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1384,(R Z5462 u32 32),Z1384,Z1384⟩,⟨(R u44 Z2246 44),Z6713,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3195⟩,⟨⟨(R u44 Z580 44),(R Z4741 u36 36),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1500,Z5678,Z1500,Z1500⟩,⟨(R u16 Z2455 16),Z7004,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3732,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z988,Z4973,Z988,Z988⟩,⟨(R (R Z1870 u108 108) u116 116),Z6128,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R Z2757 u56 56),(R (R Z7654 u88 88) u116 116),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z300,Z4043,Z300,Z300⟩,⟨(R (R (R Z1227 u20 20) u32 32) u56 56),(R Z5128 u36 36),(R (R (R Z1227 u20 20) u32 32) u56 56),(R (R (R Z1227 u20 20) u32 32) u56 56)⟩,⟨(R u45 Z2084 45),(R Z6492 u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2991⟩,⟨⟨Z495,(R Z4471 u32 32),Z495,Z495⟩,⟨Z1410,(R Z5522 u36 36),Z1410,Z1410⟩,⟨(R u109 Z2319 109),Z6888,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3259⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4802 u32 32),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1536 93),(R Z5736 u32 32),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2510 113),Z7085,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3574,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u16 Z788 16),(R Z4850 u32 32),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5841,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2532 49),Z7206,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3810,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1095,(R Z5006 u32 32),Z1095,Z1095⟩,⟨Z1957,Z6240,Z1957,Z1957⟩,(R u120 Z2815 120)⟩,⟨⟨(R u16 Z362 16),Z4099,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1327,Z5160,Z1327,Z1327⟩,⟨Z2170,(R Z6580 u116 116),Z2170,Z2170⟩,Z3051⟩,⟨⟨Z532,(R Z4552 u32 32),Z532,Z532⟩,⟨(R u124 Z1452 124),(R (R Z5598 u32 32) u36 36),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2359 109),Z6949,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3639,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z905 u20 20),Z4887,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1751,Z6000,Z1751,Z1751⟩,⟨(R u49 Z2591 49),(R Z7503 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z264,Z3873,Z264,Z264⟩,⟨(R Z1143 u88 88),Z5040,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u39 Z1983 39),Z6368,(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u49 Z2895 49)⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4163,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1356,(R Z5433 u36 36),Z1356,Z1356⟩,⟨Z2209,(R Z6668 u116 116),Z2209,Z2209⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u79 Z557 79),Z4655,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 Z1483 29),(R Z5657 u32 32),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2411 109),(R Z6977 u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3343⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3691,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z957 u20 20),Z4954,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1813 u103 103),Z6081,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2708 113),Z7542,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z288,Z3976,Z288,Z288⟩,⟨Z1190,Z5103,Z1190,Z1190⟩,⟨Z2045,Z6440,Z2045,Z2045⟩,(R u124 Z2975 124)⟩,⟨⟨Z469,Z4352,Z469,Z469⟩,⟨Z1395,(R Z5472 u36 36),Z1395,Z1395⟩,⟨(R (R u44 (R Z2266 u36 36) 44) u60 60),Z6722,(R (R u44 (R Z2266 u36 36) 44) u60 60),(R (R u44 (R Z2266 u36 36) 44) u60 60)⟩,Z3207⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z4749,(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R u29 Z1508 29),(R (R Z5710 u32 32) u36 36),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2485 u80 80),Z7013,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3455⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3738,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z1029 84),(R Z4980 u32 32),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u109 Z1905 109),Z6156,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2770,(R Z7665 u88 88),Z2770,Z2770⟩⟩,⟨⟨(R u79 Z328 79),Z4052,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u29 Z1267 29),Z5137,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2110 109),(R Z6512 u116 116),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3015⟩,⟨⟨Z499,(R (R Z4515 u32 32) u36 36),Z499,Z499⟩,⟨Z1416,(R (R Z5532 u32 32) u36 36),Z1416,Z1416⟩,⟨(R u109 Z2325 109),Z6893,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3264⟩,⟨⟨Z714,Z4812,Z714,Z714⟩,⟨(R u29 Z1566 29),(R Z5742 u32 32),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2514 113),Z7091,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3538,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z720 u77 77) u80 80),Z4819,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 Z1583 93),(R Z5768 u36 36),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2521 113),(R Z7108 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3765,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R (R (R u84 Z1041 84) u88 88) u116 116),Z4986,(R (R (R u84 Z1041 84) u88 88) u116 116),(R (R (R u84 Z1041 84) u88 88) u116 116)⟩,⟨Z1930,(R Z6188 u88 88),Z1930,Z1930⟩,⟨(R u120 Z2775 120),Z7775,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u79 Z340 79),Z4075,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u93 Z1293 93),(R Z5143 u32 32),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2133,Z6533,Z2133,Z2133⟩,(R u124 Z3026 124)⟩,⟨⟨Z504,(R Z4528 u32 32),Z504,Z504⟩,⟨(R u84 Z1441 84),(R Z5540 u32 32),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2332 45),Z6908,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3589,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u16 (R Z802 u15 15) 16) u32 32),(R Z4858 u32 32),(R (R u16 (R Z802 u15 15) 16) u32 32),(R (R u16 (R Z802 u15 15) 16) u32 32)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5938,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2557 113),Z7286,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3830,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1111,(R Z5014 u36 36),Z1111,Z1111⟩,⟨Z1967,Z6260,Z1967,Z1967⟩,Z2828⟩,⟨⟨(R u16 Z367 16),Z4120,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1336,Z5177,Z1336,Z1336⟩,⟨(R Z2183 u108 108),Z6599,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u124 (R (R Z3099 u108 108) u116 116) 124)⟩,⟨⟨Z541,(R Z4568 u36 36),Z541,Z541⟩,⟨(R u124 (R u84 Z1457 84) 124),(R Z5606 u32 32),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u109 Z2364 109),(R Z6959 u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R u124 Z3309 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3651,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z922 84),Z4903,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1760,Z6024,Z1760,Z1760⟩,⟨(R u113 Z2616 113),(R Z7510 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z270,Z3878,Z270,Z270⟩,⟨Z1148,Z5056,Z1148,Z1148⟩,⟨(R u39 Z1995 39),Z6392,(R u39 Z1995 39),(R u39 Z1995 39)⟩,(R u113 Z2927 113)⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4184,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1368,Z5448,Z1368,Z1368⟩,⟨Z2235,Z6692,Z2235,Z2235⟩,Z3169⟩,⟨⟨(R u16 Z571 16),Z4691,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1489 93),(R Z5665 u36 36),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2435,(R Z6986 u116 116),Z2435,Z2435⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3719,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z968 84),Z4960,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1848,Z6099,Z1848,Z1848⟩,⟨Z2731,(R Z7568 u88 88),Z2731,Z2731⟩⟩,⟨⟨Z293,(R Z4006 u32 32),Z293,Z293⟩,⟨(R Z1197 u88 88),Z5110,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u120 Z2070 120),(R Z6460 u88 88),(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u124 Z2984 124)⟩,⟨⟨Z478,Z4403,Z478,Z478⟩,⟨Z1403,Z5497,Z1403,Z1403⟩,⟨(R u45 Z2306 45),Z6740,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3220⟩,⟨⟨Z605,(R Z4758 u36 36),Z605,Z605⟩,⟨(R u93 Z1529 93),(R Z5718 u32 32),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2493 49),Z7039,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3545,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z768 79),(R Z4828 u36 36),(R u79 Z768 79),(R u79 Z768 79)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z5777 u36 36),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u49 Z2525 49),Z7120,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3793,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u29 Z1057 29),(R Z4992 u36 36),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1941,(R Z6212 u116 116),Z1941,Z1941⟩,Z2780⟩,⟨⟨Z354,(R Z4080 u32 32),Z354,Z354⟩,⟨Z1315,(R Z5150 u36 36),Z1315,Z1315⟩,⟨(R u44 Z2140 44),Z6552,(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R u124 Z3031 124)⟩,⟨⟨Z508,(R Z4533 u32 32),Z508,Z508⟩,⟨Z1445,(R Z5546 u36 36),Z1445,Z1445⟩,⟨(R u45 Z2336 45),Z6916,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u124 Z3297 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3596,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4866 u36 36),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5968,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2576 49),(R Z7335 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z244 u77 77),Z3854,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1120,Z5022,Z1120,Z1120⟩,⟨Z1972,Z6284,Z1972,Z1972⟩,(R u120 Z2874 120)⟩,⟨⟨(R u16 Z371 16),(R Z4146 u32 32),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1347,Z5192,Z1347,Z1347⟩,⟨Z2187,Z6616,Z2187,Z2187⟩,(R u124 (R (R Z3103 u108 108) u116 116) 124)⟩,⟨⟨(R u79 Z545 79),(R Z4588 u36 36),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u29 Z1470 29),(R Z5616 u36 36),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2383 45),Z6966,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3677,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z926,(R Z4911 u36 36),Z926,Z926⟩,⟨Z1765,(R Z6056 u88 88),Z1765,Z1765⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z7522,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z281,Z3882,Z281,Z281⟩,⟨Z1155,(R Z5092 u36 36),Z1155,Z1155⟩,⟨(R u39 Z2001 39),Z6408,(R u39 Z2001 39),(R u39 Z2001 39)⟩,Z2942⟩,⟨⟨(R u65 Z434 65),Z4319,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1381,(R Z5457 u32 32),Z1381,Z1381⟩,⟨(R Z2239 u108 108),Z6707,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3181⟩,⟨⟨(R u16 Z576 16),Z4736,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1495 93),(R Z5671 u36 36),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u44 Z2452 44),Z7000,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3726,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z979,(R Z4968 u32 32),Z979,Z979⟩,⟨(R Z1867 u116 116),Z6116,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2751,(R Z7643 u88 88),Z2751,Z2751⟩⟩,⟨⟨Z297,Z4023,Z297,Z297⟩,⟨(R (R (R Z1223 u20 20) u32 32) u56 56),Z5118,(R (R (R Z1223 u20 20) u32 32) u56 56),(R (R (R Z1223 u20 20) u32 32) u56 56)⟩,⟨(R u120 Z2076 120),(R Z6480 u88 88),(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u124 Z2988 124)⟩,⟨⟨Z489,Z4447,Z489,Z489⟩,⟨Z1407,(R Z5510 u32 32),Z1407,Z1407⟩,⟨(R u109 Z2315 109),(R Z6821 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3237⟩,⟨⟨(R Z615 u108 108),Z4763,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1533 93),(R Z5724 u32 32),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2507 113),Z7082,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3566,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4842,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R Z1654 u88 88),Z5796,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2529 49),Z7150,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u84 Z184 84),Z3799,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u93 Z1082 93),(R (R Z5002 u32 32) u36 36),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1948,Z6228,Z1948,Z1948⟩,(R u39 Z2804 39)⟩,⟨⟨Z359,Z4088,Z359,Z359⟩,⟨Z1321,(R Z5156 u36 36),Z1321,Z1321⟩,⟨(R u44 Z2152 44),Z6565,(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u124 Z3035 124)⟩,⟨⟨Z512,(R Z4547 u32 32),Z512,Z512⟩,⟨(R u124 Z1449 124),Z5579,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2356 109),Z6931,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u124 (R u120 Z3301 120) 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4874,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1736 u36 36),Z5988,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2588 49),Z7497,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z261,Z3861,Z261,Z261⟩,⟨Z1139,Z5028,Z1139,Z1139⟩,⟨Z1976,(R Z6356 u88 88),Z1976,Z1976⟩,(R u120 (R (R Z2891 u88 88) u116 116) 120)⟩,⟨⟨Z383,(R Z4152 u36 36),Z383,Z383⟩,⟨Z1353,Z5426,Z1353,Z1353⟩,⟨(R u44 Z2197 44),(R Z6656 u116 116),(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u79 Z551 79),Z4616,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u29 Z1477 29),(R (R Z5653 u32 32) u36 36),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2394 45),(R Z6973 u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3683,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z936,Z4920,Z936,Z936⟩,⟨Z1799,Z6071,Z1799,Z1799⟩,⟨(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),Z7534,(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60)⟩⟩,⟨⟨Z285,Z3886,Z285,Z285⟩,⟨Z1172,Z5100,Z1172,Z1172⟩,⟨(R u39 Z2032 39),(R Z6428 u116 116),(R u39 Z2032 39),(R u39 Z2032 39)⟩,Z2965⟩,⟨⟨(R u65 Z447 65),Z4343,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1385,(R Z5463 u32 32),Z1385,Z1385⟩,⟨(R u44 Z2249 44),Z6718,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3203⟩,⟨⟨(R u44 Z581 44),Z4742,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u29 Z1505 29),Z5701,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2482 u108 108),Z7008,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3733,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1017 84),Z4974,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1871,Z6132,Z1871,Z1871⟩,⟨(R u120 Z2762 120),(R (R Z7661 u88 88) u116 116),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z303,Z4047,Z303,Z303⟩,⟨Z1254,Z5129,Z1254,Z1254⟩,⟨(R u45 Z2095 45),Z6496,(R u45 Z2095 45),(R u45 Z2095 45)⟩,Z2997⟩,⟨⟨Z496,Z4487,Z496,Z496⟩,⟨Z1411,Z5526,Z1411,Z1411⟩,⟨(R u109 Z2320 109),(R Z6889 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3260⟩,⟨⟨Z671,(R Z4803 u36 36),Z671,Z671⟩,⟨Z1552,(R Z5737 u32 32),Z1552,Z1552⟩,⟨(R u113 Z2511 113),Z7086,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3575,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u16 Z790 16),(R Z4852 u32 32),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5842,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2553 113),Z7207,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z189,Z3811,Z189,Z189⟩,⟨Z1096,(R Z5007 u32 32),Z1096,Z1096⟩,⟨Z1960,Z6244,Z1960,Z1960⟩,(R u120 Z2817 120)⟩,⟨⟨Z363,Z4103,Z363,Z363⟩,⟨Z1328,Z5163,Z1328,Z1328⟩,⟨Z2171,Z6584,Z2171,Z2171⟩,(R u124 Z3079 124)⟩,⟨⟨(R Z533 u15 15),(R Z4554 u36 36),(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R u84 Z1453 84),(R Z5599 u32 32),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2360 109),Z6950,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u120 Z3305 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3641,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z906 u20 20),Z4888,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1752,(R Z6008 u116 116),Z1752,Z1752⟩,⟨(R u113 Z2612 113),(R Z7504 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z265,Z3874,Z265,Z265⟩,⟨(R Z1144 u88 88),Z5042,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u39 Z1984 39),Z6372,(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z401 u80 80),Z4164,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1357,Z5436,Z1357,Z1357⟩,⟨Z2215,(R Z6672 u116 116),Z2215,Z2215⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z562,Z4667,Z562,Z562⟩,⟨(R u93 Z1484 93),(R Z5658 u32 32),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R Z6979 u88 88),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3704,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z958 u20 20),(R Z4955 u32 32),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1814 u103 103),Z6084,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2713 113),Z7543,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z289,Z3979,Z289,Z289⟩,⟨Z1192,(R Z5104 u32 32),Z1192,Z1192⟩,⟨(R (R Z2056 u36 36) u56 56),Z6444,(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,(R u124 Z2976 124)⟩,⟨⟨Z471,Z4367,Z471,Z471⟩,⟨Z1396,Z5476,Z1396,Z1396⟩,⟨(R (R u44 (R Z2267 u36 36) 44) u60 60),Z6723,(R (R u44 (R Z2267 u36 36) 44) u60 60),(R (R u44 (R Z2267 u36 36) 44) u60 60)⟩,Z3208⟩,⟨⟨(R u44 Z585 44),Z4750,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u29 Z1509 29),(R (R Z5711 u32 32) u36 36),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z7022 u116 116),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3456⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3739,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R u84 Z1036 84) u88 88),(R Z4981 u36 36),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R u109 Z1906 109),Z6164,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2771 120),(R Z7666 u88 88),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z329,Z4063,Z329,Z329⟩,⟨(R u93 Z1281 93),(R (R Z5138 u32 32) u36 36),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2115 109),Z6516,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3017⟩,⟨⟨Z500,(R (R Z4516 u32 32) u36 36),Z500,Z500⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z5533 u32 32),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6895 u116 116),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3267⟩,⟨⟨Z716,Z4813,Z716,Z716⟩,⟨(R u29 Z1568 29),(R Z5745 u32 32),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2515 113),Z7092,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3531⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29448 ok29448)
