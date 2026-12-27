import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s30795 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 11274838056) (lf 90119) (lf 90119)) (node (lf 385069) (lf 6641602571436743295004) (lf 385069) (lf 385069)) (node (lf 9003002017000365523092) (lf 1044936279022436408) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 13798732086116386390070)) (node (node (lf 25840603750407) (lf 963886874261880899) (lf 25840603750407) (lf 25840603750407)) (node (lf 105015642742935) (lf 7896026211044618059816) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241820701) (lf 140754334613612) (lf 6241820701) (lf 6241820701)) (lf 14093884496544902529118)) (node (node (lf 10551960982613777399830) (lf 7822284257551779889168) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523341855) (lf 698134917183275016) (lf 8523341855) (lf 8523341855)) (node (lf 7852630117) (lf 8707691946493453205524) (lf 7852630117) (lf 7852630117)) (lf 3522847)) (node (node (lf 3825541157) (lf 105564793733166) (lf 3825541157) (lf 3825541157)) (node (lf 15772262603) (lf 85222083919892) (lf 15772262603) (lf 15772262603)) (node (lf 1135037413930598572) (lf 9002983993249698086980) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3490139))) (node (node (node (lf 882795696851353736) (lf 14362001475) (lf 882795696851353736) (lf 882795696851353736)) (node (lf 3691421747) (lf 9372080982320913285148) (lf 3691421747) (lf 3691421747)) (node (lf 14967038103) (lf 1130531062973005892) (lf 14967038103) (lf 14967038103)) (lf 140204310323415)) (node (node (lf 9731956877) (lf 105562780467216) (lf 9731956877) (lf 9731956877)) (node (lf 1405158271937314856) (lf 9297969755648862617644) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 6510338135) (lf 6789140484234552836104) (lf 6510338135) (lf 6510338135)) (lf 17249050849)) (node (node (lf 105563720745104) (lf 98966515908636) (lf 105563720745104) (lf 105563720745104)) (node (lf 17248559289) (lf 1130531058946473992) (lf 17248559289) (lf 17248559289)) (node (lf 1892455) (lf 747687703466000420) (lf 1892455) (lf 1892455)) (lf 3391797)) (node (node (lf 128104447385737) (lf 139650057355316) (lf 128104447385737) (lf 128104447385737)) (node (lf 1062970472097464516) (lf 1130537656955863062) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040911023) (lf 140753998102608) (lf 16040911023) (lf 16040911023)) (lf 3211625))) (node (node (node (lf 11342585993) (lf 963857187447791646) (lf 11342585993) (lf 11342585993)) (node (lf 93091568025198314593337364) (lf 7896125284738862252062) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709622493385) (lf 129752774836304) (lf 123709622493385) (lf 123709622493385)) (lf 17248985273)) (node (node (lf 117110136348821) (lf 9371648630159615164432) (lf 117110136348821) (lf 117110136348821)) (node (lf 94905178124558540946620442) (lf 7822338317239982850094) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1843297) (lf 1044909887320621064) (lf 1843297) (lf 1843297)) (lf 3449251)) (node (node (lf 99517413531813) (lf 109961766567966) (lf 99517413531813) (lf 99517413531813)) (node (lf 125908377247941) (lf 828747552983023628) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892519) (lf 1107975676206120996) (lf 1892519) (lf 1892519)) (lf 3506497)) (node (node (lf 3020251149) (lf 112163608428616) (lf 3020251149) (lf 3020251149)) (node (lf 6510223433) (lf 1130531060825522212) (lf 6510223433) (lf 6510223433)) (lf 16577880243) (lf 3277175))) (node (node (node (lf 9887797121270329483274) (lf 1144013269854871604) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 31339772698647) (lf 6715398561528040243240) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827019) (lf 1130537661385048152) (lf 1827019) (lf 1827019)) (lf 2089211)) (node (node (lf 1269787) (lf 7822194185559232315408) (lf 1269787) (lf 1269787)) (node (lf 4094074925) (lf 9371954894725486215220) (lf 4094074925) (lf 4094074925)) (node (lf 876611) (lf 972854491232206860) (lf 876611) (lf 876611)) (lf 3195157)) (node (node (lf 100617059377319) (lf 123156577386536) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933703852041) (lf 882790748645785614) (lf 48933703852041) (lf 48933703852041)) (node (lf 68726792478797) (lf 1153040263003439142) (lf 68726792478797) (lf 68726792478797)) (lf 3375445)) (node (node (lf 3154436111) (lf 138552827412566) (lf 3154436111) (lf 3154436111)) (node (lf 102762974726248130400632900) (lf 1130522264866586662) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 139104664576213) (lf 3441023)))) (node (node (node (node (lf 548883) (lf 11677491246) (lf 548883) (lf 548883)) (node (lf 532527) (lf 9297942725255005323292) (lf 532527) (lf 532527)) (node (lf 65426915254295) (lf 1071957876786708536) (lf 65426915254295) (lf 65426915254295)) (lf 17114783987)) (node (node (lf 10671497359) (lf 1008923970718318659) (lf 10671497359) (lf 10671497359)) (node (lf 9076653869361651925158) (lf 8265006128515753967656) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305045) (lf 140754334629998) (lf 15101305045) (lf 15101305045)) (lf 141304358953199)) (node (node (lf 12819095695) (lf 9298059812248247402512) (lf 12819095695) (lf 12819095695)) (node (lf 17114341567) (lf 738675560167014408) (lf 17114341567) (lf 17114341567)) (node (lf 6778560549) (lf 140747421122580) (lf 6778560549) (lf 6778560549)) (lf 3260709)) (node (node (lf 57728185999397) (lf 117659421818926) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535388872717) (lf 1062934734143586324) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135037413527748780) (lf 1153055658179723332) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3408225))) (node (node (node (lf 1543626759) (lf 17046683683) (lf 1543626759) (lf 1543626759)) (node (lf 16308953267) (lf 7084324430306089467934) (lf 16308953267) (lf 16308953267)) (node (lf 53332287348821) (lf 1098986071620747332) (lf 53332287348821) (lf 53332287348821)) (lf 17249001717)) (node (node (lf 1543675923) (lf 117657408552976) (lf 1543675923) (lf 1543675923)) (node (lf 106115288719529) (lf 9298023798844391161900) (lf 106115288719529) (lf 106115288719529)) (node (lf 6376054815) (lf 6789149491433807593480) (lf 6376054815) (lf 6376054815)) (lf 1157564759124213952)) (node (node (lf 123158188490896) (lf 112160655638556) (lf 123158188490896) (lf 123158188490896)) (node (lf 680003) (lf 1130534357481406472) (lf 680003) (lf 680003)) (node (lf 7986864231) (lf 828752496758816804) (lf 7986864231) (lf 7986864231)) (lf 3178809)) (node (node (lf 8560118005452542083208) (lf 116560447045686) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8707854107422429315212) (lf 747687708499165220) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 909421) (lf 1153052360986968152) (lf 909421) (lf 909421)) (lf 3285391))) (node (node (node (lf 109962438246537) (lf 900814488306475052) (lf 109962438246537) (lf 109962438246537)) (node (lf 134702322573477) (lf 9298122870339612098590) (lf 134702322573477) (lf 134702322573477)) (node (lf 1008925627905638600) (lf 134150821412944) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 17248887001)) (node (node (lf 30238650327059) (lf 7822131135164449013776) (lf 30238650327059) (lf 30238650327059)) (node (lf 2056383) (lf 8265105211006091182126) (lf 2056383) (lf 2056383)) (node (lf 1585320401457348688) (lf 1153040260990173192) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3383707)) (node (node (lf 125906229469349) (lf 123155906297886) (lf 125906229469349) (lf 125906229469349)) (node (lf 1761481) (lf 1044920335097200652) (lf 1761481) (lf 1761481)) (node (lf 15638257833) (lf 8707908128071660404772) (lf 15638257833) (lf 15638257833)) (lf 3195205)) (node (node (lf 7315234829) (lf 138551887888456) (lf 7315234829) (lf 7315234829)) (node (lf 1728595) (lf 1098968479434702884) (lf 1728595) (lf 1728595)) (lf 68727329415253) (lf 3187075))) (node (node (node (lf 112710479126669) (lf 963875879145463872) (lf 112710479126669) (lf 112710479126669)) (node (lf 65425170161703) (lf 8264925063722461151272) (lf 65425170161703) (lf 65425170161703)) (node (lf 2056403) (lf 140754334449752) (lf 2056403) (lf 2056403)) (lf 14020088513050675347548)) (node (node (lf 1302683) (lf 7379481334988652527632) (lf 1302683) (lf 1302683)) (node (lf 8389107757) (lf 9298077853035035983936) (lf 8389107757) (lf 8389107757)) (node (lf 1892581) (lf 1153052355886694412) (lf 1892581) (lf 1892581)) (lf 3293463)) (node (node (lf 126455515512999) (lf 98967589650476) (lf 126455515512999) (lf 126455515512999)) (node (lf 14564270277) (lf 1130531059349127182) (lf 14564270277) (lf 14564270277)) (node (lf 7315497005) (lf 972878680488017976) (lf 7315497005) (lf 7315497005)) (lf 3359063)) (node (node (lf 131403384971431) (lf 139654889193596) (lf 131403384971431) (lf 131403384971431)) (node (lf 119311307530437) (lf 1071947981182058534) (lf 119311307530437) (lf 119311307530437)) (lf 16980549813) (lf 702640711203520528)))) (node (node (node (node (lf 1351817) (lf 12214362166) (lf 1351817) (lf 1351817)) (node (lf 368681) (lf 9298023790048298139676) (lf 368681) (lf 368681)) (node (lf 103367511432038939215151126) (lf 107757508788251) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17114783959)) (node (node (lf 1187857) (lf 1144052852273938499) (lf 1187857) (lf 1187857)) (node (lf 9076653868811560468630) (lf 9371846801737359360040) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832804045) (lf 140754334695542) (lf 14832804045) (lf 14832804045)) (lf 9445881521099197104318)) (node (node (lf 15100797085) (lf 9298077826646756917264) (lf 15100797085) (lf 15100797085)) (node (lf 12819226783) (lf 828747552714588168) (lf 12819226783) (lf 12819226783)) (node (lf 15638241445) (lf 1153011674626949142) (lf 15638241445) (lf 15638241445)) (lf 3211559)) (node (node (lf 7046766601) (lf 100067638165556) (lf 7046766601) (lf 7046766601)) (node (lf 100344237589254090412032012) (lf 140754333892628) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8523735087) (lf 140751984590928) (lf 8523735087) (lf 8523735087)) (lf 3514795))) (node (node (node (lf 40133315338247) (lf 918820090991370268) (lf 40133315338247) (lf 40133315338247)) (node (lf 64325255864371) (lf 8264916051025648255006) (lf 64325255864371) (lf 64325255864371)) (node (lf 1549291054346977364) (lf 140750642249755) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 17249001705)) (node (node (lf 29139004465171) (lf 6198808649475800924176) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953526453) (lf 9371846803936382615596) (lf 12953526453) (lf 12953526453)) (node (lf 17114603743) (lf 1153012773199069192) (lf 17114603743) (lf 17114603743)) (lf 3219847)) (node (node (lf 417827) (lf 138548935098396) (lf 417827) (lf 417827)) (node (lf 97926681115943860034904130) (lf 1130538755527983112) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16577798375) (lf 7969876235535350530084) (lf 16577798375) (lf 16577798375)) (lf 3359035)) (node (node (lf 3154485291) (lf 139650191573046) (lf 3154485291) (lf 3154485291)) (node (lf 1826959) (lf 882795697320525860) (lf 1826959) (lf 1826959)) (lf 893009) (lf 3195253))) (node (node (node (lf 1155085) (lf 1144008871808360492) (lf 1155085) (lf 1155085)) (node (lf 828761849185206420) (lf 6641602578033813061672) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 680011) (lf 17181139024) (lf 680011) (lf 680011)) (lf 1153056760913526968)) (node (node (lf 10256632915856606773254) (lf 7379454313390888255504) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1400987) (lf 7527136372163099492404) (lf 1400987) (lf 1400987)) (node (lf 17248821465) (lf 1153055654153191432) (lf 17248821465) (lf 17248821465)) (lf 3293449)) (node (node (lf 1368103) (lf 95668786282536) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 1071941932861472780) (lf 1646665) (lf 1646665)) (node (lf 1049465172316979368) (lf 1153051257985663012) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3408201)) (node (node (lf 95119165653132) (lf 123158993305676) (lf 95119165653132) (lf 95119165653132)) (node (lf 16309215443) (lf 140754334023716) (lf 16309215443) (lf 16309215443)) (lf 13724936101522781798484) (lf 3416479))) (node (node (node (lf 13758734477) (lf 963880277192015939) (lf 13758734477) (lf 13758734477)) (node (lf 93696104730989123407855638) (lf 7084360464600666636328) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956932425629850) (lf 1130534363923857512) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141304224719085)) (node (node (lf 10478164998020038606860) (lf 7379508356586416799760) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362592303) (lf 9298122893429356281928) (lf 4362592303) (lf 4362592303)) (node (lf 1990887) (lf 972855590743834638) (lf 1990887) (lf 1990887)) (lf 3440925)) (node (node (lf 2751782949) (lf 112161729380396) (lf 2751782949) (lf 2751782949)) (node (lf 14564270217) (lf 1130538755930636302) (lf 14564270217) (lf 14564270217)) (node (lf 139104127639757) (lf 1153049060304551992) (lf 139104127639757) (lf 139104127639757)) (lf 3539287)) (node (node (lf 855780147877691534) (lf 7526983236581629083676) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134705007239381) (lf 140748629696550) (lf 134705007239381) (lf 134705007239381)) (lf 139104664461525) (lf 900799095143686160)))) (node (node (node (node (lf 1613965) (lf 13690830883) (lf 1613965) (lf 1613965)) (node (lf 4362412049) (lf 9371864809538799108124) (lf 4362412049) (lf 4362412049)) (node (lf 14564384919) (lf 972885282054144068) (lf 14564384919) (lf 14564384919)) (lf 16577650871)) (node (node (lf 5435957263) (lf 94567664025616) (lf 5435957263) (lf 5435957263)) (node (lf 35737953558569) (lf 7379481350381815316524) (lf 35737953558569) (lf 35737953558569)) (node (lf 14832738461) (lf 639585919246123016) (lf 14832738461) (lf 14832738461)) (lf 141304359002305)) (node (node (lf 12953297041) (lf 86871887822876) (lf 12953297041) (lf 12953297041)) (node (lf 4362592313) (lf 137997836746760) (lf 4362592313) (lf 4362592313)) (node (lf 16443547845) (lf 140747555340310) (lf 16443547845) (lf 16443547845)) (lf 3326247)) (node (node (lf 128104447402149) (lf 116560312827956) (lf 128104447402149) (lf 128104447402149)) (node (lf 130305886871749) (lf 1044920335768289302) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203773485231) (lf 1071986461069115472) (lf 140203773485231) (lf 140203773485231)) (lf 3228003))) (node (node (node (lf 9740205152083120300038) (lf 783713201077731358) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 64325255864341) (lf 7379508364282998194206) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441764553) (lf 118757658394704) (lf 119311441764553) (lf 119311441764553)) (lf 16577798329)) (node (node (lf 1243022086335799314) (lf 6715317483540607893520) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 499739) (lf 9371765740242601426990) (lf 499739) (lf 499739)) (node (lf 14967038111) (lf 7969876220142187741192) (lf 14967038111) (lf 14967038111)) (lf 3293443)) (node (node (lf 88255274414894044227608610) (lf 95668115193886) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 11953940565911115702338) (lf 698140415009931276) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1958119) (lf 1044925280483409956) (lf 1958119) (lf 1958119)) (lf 3350935)) (node (node (lf 15772016811) (lf 117660629778496) (lf 15772016811) (lf 15772016811)) (node (lf 44535388905489) (lf 137999715794980) (lf 44535388905489) (lf 44535388905489)) (lf 7986896979) (lf 3342709))) (node (node (node (lf 42333143965709) (lf 963865983540813870) (lf 42333143965709) (lf 42333143965709)) (node (lf 1098979476296204436) (lf 7895981175048344272936) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1810635) (lf 1130531064315183192) (lf 1810635) (lf 1810635)) (lf 1153055660596461752)) (node (node (lf 12215107735) (lf 6641602564839673528336) (lf 12215107735) (lf 12215107735)) (node (lf 4362575925) (lf 9371846808334429126708) (lf 4362575925) (lf 4362575925)) (node (lf 827459) (lf 738667310071709708) (lf 827459) (lf 827459)) (lf 3244301)) (node (node (lf 88858040197222780681601030) (lf 109962437656616) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57730333745221) (lf 738675560569667598) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726059) (lf 972868784883367974) (lf 15906726059) (lf 15906726059)) (lf 3391821)) (node (node (lf 129753983254668) (lf 123159530176596) (lf 129753983254668) (lf 129753983254668)) (node (lf 64327403610181) (lf 1130511269750145062) (lf 64327403610181) (lf 64327403610181)) (lf 13724936101521842143284) (lf 3539325))) (node (node (node (lf 17043571204107) (lf 963882476215304259) (lf 17043571204107) (lf 17043571204107)) (node (lf 135802102669479) (lf 9297969753449839362088) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389402717) (lf 140754334580840) (lf 8389402717) (lf 8389402717)) (lf 1153060609606975708)) (node (node (lf 14832345229) (lf 7379517363785671557136) (lf 14832345229) (lf 14832345229)) (node (lf 4228309023) (lf 9371909871923351961676) (lf 4228309023) (lf 4228309023)) (node (lf 7315726437) (lf 8560027921910960783380) (lf 7315726437) (lf 7315726437)) (lf 3359007)) (node (node (lf 7046766631) (lf 138550008840236) (lf 7046766631) (lf 7046766631)) (node (lf 7181279307) (lf 747682760227078164) (lf 7181279307) (lf 7181279307)) (node (lf 139104127590573) (lf 972885277557784644) (lf 139104127590573) (lf 139104127590573)) (lf 3359067)) (node (node (lf 1071961176664227982) (lf 6346436651858344083484) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9003002018649834406084) (lf 101165472284728) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2023543) (lf 1134986279256612880))))) (node (node (node (node (node (lf 548871) (lf 11543085091) (lf 548871) (lf 548871)) (node (lf 3154452497) (lf 7379472334386467536924) (lf 3154452497) (lf 3154452497)) (node (lf 9003002018649834291348) (lf 1130531062167699512) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 13798732086116386258998)) (node (node (lf 9961376916589078724614) (lf 1008922871206674499) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 135802505322663) (lf 8264961092519480180776) (lf 135802505322663) (lf 135802505322663)) (node (lf 8389369933) (lf 1099009161364930670) (lf 8389369933) (lf 8389369933)) (lf 14093884496544902398014)) (node (node (lf 10551960982613777399822) (lf 9298023783451228373008) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575607) (lf 698136016694919176) (lf 12953575607) (lf 12953575607)) (node (lf 7315693605) (lf 1153022669609173012) (lf 7315693605) (lf 7315693605)) (lf 3178789)) (node (node (lf 2751766537) (lf 109962840309806) (lf 2751766537) (lf 2751766537)) (node (lf 1925323) (lf 972862741596012564) (lf 1925323) (lf 1925323)) (node (lf 1067481769849749676) (lf 1153040265016705092) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3539291))) (node (node (node (lf 1006706695) (lf 15033172003) (lf 1006706695) (lf 1006706695)) (node (lf 92487031301390908245950482) (lf 7379454321087469649950) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16577650839) (lf 1062957274601717828) (lf 16577650839) (lf 16577650839)) (lf 140204310323383)) (node (node (lf 9731956873) (lf 109960827043856) (lf 9731956873) (lf 9731956873)) (node (lf 106115288719541) (lf 7527136367765052981292) (lf 106115288719541) (lf 106115288719541)) (node (lf 8523620447) (lf 738665111048454152) (lf 8523620447) (lf 8523620447)) (lf 17249050817)) (node (node (lf 123155906789520) (lf 100066027552796) (lf 123155906789520) (lf 123155906789520)) (node (lf 140750441922744) (lf 1062934733338279944) (lf 140750441922744) (lf 140750441922744)) (node (lf 7449944167) (lf 7969741127546529169444) (lf 7449944167) (lf 7449944167)) (lf 3424565)) (node (node (lf 828755251310133384) (lf 105565330604086) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 990904631520952460) (lf 1130538756467507222) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114718383) (lf 8781695132953935151192) (lf 17114718383) (lf 17114718383)) (lf 3260777))) (node (node (node (lf 13490069641) (lf 1008893184392585246) (lf 13490069641) (lf 13490069641)) (node (lf 101716973740197) (lf 9298077834343338311710) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101272277) (lf 138004547862608) (lf 15101272277) (lf 15101272277)) (lf 16443580633)) (node (node (lf 14295670933) (lf 6641539514444890226704) (lf 14295670933) (lf 14295670933)) (node (lf 1564851) (lf 9298077843139431333934) (lf 1564851) (lf 1564851)) (node (lf 12986944728738600517712) (lf 1071931485487497224) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3482023)) (node (node (lf 11611218085) (lf 112160789856286) (lf 11611218085) (lf 11611218085)) (node (lf 14295867589) (lf 882790748511567884) (lf 14295867589) (lf 14295867589)) (node (lf 1908841) (lf 140748494864420) (lf 1908841) (lf 1908841)) (lf 3522881)) (node (node (lf 7315234859) (lf 116561655005256) (lf 7315234859) (lf 7315234859)) (node (lf 53331750363153) (lf 1062939682415673380) (lf 53331750363153) (lf 53331750363153)) (lf 16309182643) (lf 3309943))) (node (node (node (lf 11611021453) (lf 954863182198366262) (lf 11611021453) (lf 11611021453)) (node (lf 65424767508519) (lf 7084333443002902364200) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056415) (lf 1130538760896692312) (lf 2056415) (lf 2056415)) (lf 2056435)) (node (node (lf 237595) (lf 9371720687753653223440) (lf 237595) (lf 237595)) (node (lf 4094074909) (lf 9372080995515052818484) (lf 4094074909) (lf 4094074909)) (node (lf 942147) (lf 1062926485121794060) (lf 942147) (lf 942147)) (lf 3277077)) (node (node (lf 127005338443943) (lf 138549740404776) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729796874249) (lf 85221681266702) (lf 57729796874249) (lf 57729796874249)) (node (lf 8389501029) (lf 1153051258119880742) (lf 8389501029) (lf 8389501029)) (lf 3391829)) (node (node (lf 7449468967) (lf 139652339056726) (lf 7449468967) (lf 7449468967)) (node (lf 102762089264516544363790356) (lf 1044926383417786406) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 139104664576181) (lf 3506559)))) (node (node (node (node (lf 9518817198302440800262) (lf 12080021539) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 385041) (lf 9371729701549977747484) (lf 385041) (lf 385041)) (node (lf 65426781003799) (lf 1130537659237564472) (lf 65426781003799) (lf 65426781003799)) (lf 16577880279)) (node (node (lf 11745239183) (lf 1135024762163740739) (lf 11745239183) (lf 11745239183)) (node (lf 9076653869361651925142) (lf 7822320299542938452008) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305037) (lf 1130538762775740532) (lf 15101305037) (lf 15101305037)) (lf 9445881521099734106334)) (node (node (lf 8191210140077751713934) (lf 9371846788543219826704) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292335) (lf 1130493675550572552) (lf 12819292335) (lf 12819292335)) (node (lf 15906709733) (lf 1153040261795479572) (lf 15906709733) (lf 15906709733)) (lf 3309861)) (node (node (lf 57727112224777) (lf 123156980039726) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928820162573) (lf 1130533258775068692) (lf 59928820162573) (lf 59928820162573)) (node (lf 1957999) (lf 1044953867785797712) (lf 1957999) (lf 1957999)) (lf 3440993))) (node (node (node (lf 2617368583) (lf 17046683715) (lf 2617368583) (lf 2617368583)) (node (lf 133053122248883) (lf 7379472335485979164702) (lf 133053122248883) (lf 133053122248883)) (node (lf 48934106603593) (lf 1130537660042870852) (lf 48934106603593) (lf 48934106603593)) (lf 16577896681)) (node (node (lf 3422724115) (lf 123154966773776) (lf 3422724115) (lf 3422724115)) (node (lf 12953526455) (lf 7527172396562072010796) (lf 12953526455) (lf 12953526455)) (node (lf 8523603999) (lf 747672310303211528) (lf 8523603999) (lf 8523603999)) (lf 3162371)) (node (node (lf 303139) (lf 116558702215196) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 1098963530357309448) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 8560118002699601379364) (lf 7449927719) (lf 7449927719)) (lf 3211577)) (node (node (lf 1044936279962468488) (lf 117659958689846) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1062970472097415308) (lf 1130494776941264932) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 909417) (lf 1153055659521900632) (lf 909417) (lf 909417)) (lf 3457393))) (node (node (node (lf 1006739467) (lf 918828887084392492) (lf 1006739467) (lf 1006739467)) (node (lf 134702322573461) (lf 9371909846634584522782) (lf 134702322573461) (lf 134702322573461)) (node (lf 778333) (lf 138005084799056) (lf 778333) (lf 778333)) (lf 17248886969)) (node (node (lf 47830836371475) (lf 9297870661063897497616) (lf 47830836371475) (lf 47830836371475)) (node (lf 1466539) (lf 9298122879135705120814) (lf 1466539) (lf 1466539)) (node (lf 1585320401457315920) (lf 8781695088973470040072) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3178761)) (node (node (lf 12148121765) (lf 138549069316126) (lf 12148121765) (lf 12148121765)) (node (lf 1892553) (lf 1130531059214909452) (lf 1892553) (lf 1892553)) (node (lf 15638241481) (lf 8781695104366632828964) (lf 15638241481) (lf 15638241481)) (lf 3260741)) (node (node (lf 59926403915789) (lf 139651399532616) (lf 59926403915789) (lf 59926403915789)) (node (lf 5839167571) (lf 1130537657895387172) (lf 5839167571) (lf 5839167571)) (lf 68727329415221) (lf 3219847))) (node (node (node (lf 112711552868493) (lf 1008911876090257472) (lf 112711552868493) (lf 112711552868493)) (node (lf 65424633159703) (lf 9297942731852075089960) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728667) (lf 1062977065811017832) (lf 1728667) (lf 1728667)) (lf 14020088513050675216444)) (node (node (lf 1286173) (lf 7527055287578597376016) (lf 1286173) (lf 1286173)) (node (lf 8389107741) (lf 9371864829330008408128) (lf 8389107741) (lf 8389107741)) (node (lf 1925349) (lf 738668409583337486) (lf 1925349) (lf 1925349)) (lf 3326231)) (node (node (lf 126456052383911) (lf 100067101294636) (lf 126456052383911) (lf 126456052383911)) (node (lf 15638012101) (lf 1062934733740933134) (lf 15638012101) (lf 15638012101)) (node (lf 68726792429645) (lf 1098979471933440056) (lf 68726792429645) (lf 68726792429645)) (lf 3408215)) (node (node (lf 105015105872015) (lf 6346391615862070296604) (lf 105015105872015) (lf 105015105872015)) (node (lf 134704738771155) (lf 1098969578946330662) (lf 134704738771155) (lf 134704738771155)) (lf 16443547861) (lf 711647910458277904)))) (node (node (node (node (lf 1613961) (lf 12885426211) (lf 1613961) (lf 1613961)) (node (lf 4362444817) (lf 7822338307344378200092) (lf 4362444817) (lf 4362444817)) (node (lf 14564384979) (lf 107762542051396) (lf 14564384979) (lf 14564384979)) (lf 17114783927)) (node (node (lf 9346855575561) (lf 85771570872336) (lf 9346855575561) (lf 9346855575561)) (node (lf 1515577) (lf 7822338313941447966760) (lf 1515577) (lf 1515577)) (node (lf 16980353237) (lf 5239505895649074839560) (lf 16980353237) (lf 16980353237)) (lf 9408965512754617893054)) (node (node (lf 12953313425) (lf 9298113855443775946768) (lf 12953313425) (lf 12953313425)) (node (lf 17114325167) (lf 1130504670667014152) (lf 17114325167) (lf 17114325167)) (node (lf 16443613413) (lf 1153022669743390742) (lf 16443613413) (lf 16443613413)) (lf 3227943)) (node (node (lf 57728185999369) (lf 105565196386356) (lf 57728185999369) (lf 57728185999369)) (node (lf 100344827885064449117683724) (lf 747682760361295894) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 69826438324271) (lf 1062977062656868432) (lf 69826438324271) (lf 69826438324271)) (lf 3539297))) (node (node (node (lf 40134926016521) (lf 954848888547205148) (lf 40134926016521) (lf 40134926016521)) (node (lf 64324987412501) (lf 9297933719155262193694) (lf 64324987412501) (lf 64324987412501)) (node (lf 1549287205854937160) (lf 140750642962500) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 17249001689)) (node (node (lf 46731190509587) (lf 6346382602065745772560) (lf 46731190509587) (lf 46731190509587)) (node (lf 12416622761) (lf 9371900847131911159852) (lf 12416622761) (lf 12416622761)) (node (lf 15101321375) (lf 8560117987306438590472) (lf 15101321375) (lf 15101321375)) (lf 3227907)) (node (node (lf 1351717) (lf 139648446742556) (lf 1351717) (lf 1351717)) (node (lf 11953868503918762827842) (lf 140747891343368) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 1908967) (lf 8560172045895129923620) (lf 1908967) (lf 1908967)) (lf 3391803)) (node (node (lf 90068884478223274941366282) (lf 109964048269376) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1958031) (lf 1130511269615927332) (lf 1958031) (lf 1958031)) (lf 860241) (lf 3228021))) (node (node (node (lf 15944059559947) (lf 864786790463569966) (lf 15944059559947) (lf 15944059559947)) (node (lf 1098979476296319140) (lf 7379472340983537303592) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 104576584825608356753915930) (lf 17180876880) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1153056760913395896)) (node (node (lf 10256777044238822162438) (lf 7527028265980833103888) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 2056363) (lf 7527172400960118521908) (lf 2056363) (lf 2056363)) (node (lf 1153045214564942040) (lf 639588118269378572) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3326217)) (node (node (lf 30239724216359) (lf 98967321215016) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933703852101) (lf 1098963530625744908) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449976939) (lf 8560118003799113007142) (lf 7449976939) (lf 7449976939)) (lf 3457353)) (node (node (lf 129753983303844) (lf 138552156323916) (lf 129753983303844) (lf 129753983303844)) (node (lf 133055269994707) (lf 828753601303609382) (lf 133055269994707) (lf 133055269994707)) (lf 13724936101522781798452) (lf 3441021))) (node (node (node (lf 112711552966797) (lf 1135017065582231619) (lf 112711552966797) (lf 112711552966797)) (node (lf 101717107957927) (lf 7379508369780556333096) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810525) (lf 1099005862830047336) (lf 1810525) (lf 1810525)) (lf 139104664527069)) (node (node (lf 85837127663780156267462668) (lf 7527082309176361648144) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362592287) (lf 9298113888429124780108) (lf 4362592287) (lf 4362592287)) (node (lf 1990891) (lf 140747018469390) (lf 1990891) (lf 1990891)) (lf 3473693)) (node (node (lf 31338833174565) (lf 116559775957036) (lf 31338833174565) (lf 31338833174565)) (node (lf 15638012041) (lf 140754333843470) (lf 15638012041) (lf 15638012041)) (node (lf 139104127639725) (lf 1153051259327840312) (lf 139104127639725) (lf 139104127639725)) (lf 3211609)) (node (node (lf 1071961176664260774) (lf 8264852999531353325596) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704738771141) (lf 140754334040102) (lf 134704738771141) (lf 134704738771141)) (lf 139104664461493) (lf 918813493921603600)))) (node (node (node (node (lf 1351829) (lf 13690830915) (lf 1351829) (lf 1351829)) (node (lf 532521) (lf 9298113862040845713436) (lf 532521) (lf 532521)) (node (lf 16577650899) (lf 1130522266879852612) (lf 16577650899) (lf 16577650899)) (lf 140204310421719)) (node (node (lf 1140957193) (lf 95667175669776) (lf 1140957193) (lf 1140957193)) (node (lf 35737953542185) (lf 7895990184446622285868) (lf 35737953542185) (lf 35737953542185)) (node (lf 16980353181) (lf 1153002877594271752) (lf 16980353181) (lf 16980353181)) (lf 17249067233)) (node (node (lf 15100780689) (lf 92369446043676) (lf 15100780689) (lf 15100780689)) (node (lf 1441187619047702584) (lf 972862740790706184) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443547813) (lf 1153040261929697302) (lf 16443547813) (lf 16443547813)) (lf 3162411)) (node (node (lf 101716168335497) (lf 117659824472116) (lf 101716168335497) (lf 101716168335497)) (node (lf 130305886871693) (lf 1130531059885998102) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943791) (lf 140753326932048) (lf 16040943791) (lf 16040943791)) (lf 3260771))) (node (node (node (lf 1188989886728839174) (lf 864777994370547742) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 64324987297813) (lf 8264952079822667284510) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564384981) (lf 138003205521488) (lf 14564384981) (lf 14564384981)) (lf 16577667257)) (node (node (lf 1243039680132456466) (lf 7084252365015470014480) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 1007677) (lf 8265006131814288850990) (lf 1007677) (lf 1007677)) (node (lf 2089183) (lf 8560172030501967134728) (lf 2089183) (lf 2089183)) (lf 3318163)) (node (node (lf 10773348923201055662114) (lf 98966650126366) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 117111747322053) (lf 738675560435449868) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040911015) (lf 1062939679261327396) (lf 16040911015) (lf 16040911015)) (lf 3375425)) (node (node (lf 128654538801323) (lf 123158187999296) (lf 128654538801323) (lf 128654538801323)) (node (lf 6510223437) (lf 972867689868099620) (lf 6510223437) (lf 6510223437)) (lf 16577896691) (lf 3162487))) (node (node (node (lf 42334217707533) (lf 1135002771931029550) (lf 42334217707533) (lf 42334217707533)) (node (lf 1499191) (lf 8264916056523206393896) (lf 1499191) (lf 1499191)) (node (lf 2056413) (lf 1062968269717995608) (lf 2056413) (lf 2056413)) (lf 1024123)) (node (node (lf 14362591383) (lf 7084324422609508073488) (lf 14362591383) (lf 14362591383)) (node (lf 4362575917) (lf 8265060178308352278580) (lf 4362575917) (lf 4362575917)) (node (lf 827427) (lf 8560027917512914272268) (lf 827427) (lf 827427)) (lf 3162383)) (node (node (lf 88859811120685952419553314) (lf 112161460944936) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 48933166948361) (lf 747682759824424974) (lf 48933166948361) (lf 48933166948361)) (node (lf 9224444023324234301610) (lf 1044926379995037734) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3457357)) (node (node (lf 1433647) (lf 138552693194836) (lf 1433647) (lf 1433647)) (node (lf 48933972254741) (lf 91269867634726) (lf 48933972254741) (lf 48933972254741)) (lf 16980549875) (lf 3359103))) (node (node (node (lf 17043571204103) (lf 1008918473160097859) (lf 17043571204103) (lf 17043571204103)) (node (lf 100617327796375) (lf 9371756729744811786280) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321693) (lf 1071986464089030764) (lf 6510321693) (lf 6510321693)) (lf 1153060609606910172)) (node (node (lf 990878240020267148) (lf 7822239221555506102288) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8523341879) (lf 9372081013107238862932) (lf 8523341879) (lf 8523341879)) (node (lf 7852597349) (lf 8707601874500905631764) (lf 7852597349) (lf 7852597349)) (lf 3408159)) (node (node (lf 31338833174537) (lf 139649520484396) (lf 31338833174537) (lf 31338833174537)) (node (lf 5167996939) (lf 1130504671472320532) (lf 5167996939) (lf 5167996939)) (node (lf 130307497500845) (lf 1044942872669454404) (lf 130307497500845) (lf 130307497500845)) (lf 3391835)) (node (node (lf 8781505959233624260750) (lf 6641584557038233780252) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8117540287063797563540) (lf 138001057972280) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 69826975260759) (lf 1143993478645571600))))) (node (node (node (node (node (lf 548875) (lf 11543273516) (lf 548875) (lf 548875)) (node (lf 385065) (lf 9371720694350722990108) (lf 385065) (lf 385065)) (node (lf 1761367) (lf 1062950677531951160) (lf 1761367) (lf 1761367)) (lf 13798700558169410289718)) (node (node (lf 9961448974183116652550) (lf 1135023662652096579) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 135801968320663) (lf 9297978760649094119464) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241755165) (lf 1108016360619688046) (lf 6241755165) (lf 6241755165)) (lf 14093884496544365527102)) (node (node (lf 10671546511) (lf 7527172381168909221904) (lf 10671546511) (lf 10671546511)) (node (lf 12953575599) (lf 698139315229851656) (lf 12953575599) (lf 12953575599)) (node (lf 7852564549) (lf 972858889278717972) (lf 7852564549) (lf 7852564549)) (lf 3195173)) (node (node (lf 7046766629) (lf 112161863598126) (lf 7046766629) (lf 7046766629)) (node (lf 1679437) (lf 1044920335634071572) (lf 1679437) (lf 1679437)) (node (lf 1135037413930401964) (lf 1153049061109858372) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3318163))) (node (node (node (lf 1543577607) (lf 15033172035) (lf 1543577607) (lf 1543577607)) (node (lf 12282405043) (lf 8264898036627138740254) (lf 12282405043) (lf 12282405043)) (node (lf 9076798002144061571222) (lf 1130533261996294212) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 140204310192311)) (node (node (lf 9731940489) (lf 112159850332176) (lf 9731940489) (lf 9731940489)) (node (lf 101717107974313) (lf 7822284272944942678060) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510338079) (lf 8560027915313891016712) (lf 6510338079) (lf 6510338079)) (lf 141304224555201)) (node (node (lf 123158188507292) (lf 105563585773596) (lf 123158188507292) (lf 123158188507292)) (node (lf 565315) (lf 1130533257969762312) (lf 565315) (lf 565315)) (node (lf 7986815079) (lf 8560036937906308562980) (lf 7986815079) (lf 7986815079)) (lf 3359031)) (node (node (lf 1044936279962468516) (lf 109963377180726) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1062962225558880396) (lf 140747555692566) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1144045712696983726) (lf 1153049062452035672) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3309929))) (node (node (node (lf 13490266249) (lf 1134993975838007326) (lf 13490266249) (lf 13490266249)) (node (lf 134702591025331) (lf 8265096195010743402526) (lf 134702591025331) (lf 134702591025331)) (node (lf 14564368585) (lf 130852286480464) (lf 14564368585) (lf 14564368585)) (lf 16443580601)) (node (node (lf 116560313417877) (lf 7084261372214724771856) (lf 116560313417877) (lf 116560313417877)) (node (lf 1564843) (lf 9371864819434403758126) (lf 1564843) (lf 1564843)) (node (lf 12986944728738600517712) (lf 140746615816200) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3514795)) (node (node (lf 125905692598437) (lf 116558836432926) (lf 125905692598437) (lf 125905692598437)) (node (lf 15369609413) (lf 85221547048972) (lf 15369609413) (lf 15369609413)) (node (lf 13282128667113555558440) (lf 8560262117887677497380) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3547567)) (node (node (lf 3020201997) (lf 117661166649416) (lf 3020201997) (lf 3020201997)) (node (lf 5436416017) (lf 1130533259848810532) (lf 5436416017) (lf 5436416017)) (lf 9224480056519836713138) (lf 3342711))) (node (node (node (lf 13758505101) (lf 963870381587324982) (lf 13758505101) (lf 13758505101)) (node (lf 65424767508503) (lf 7379481348182792060968) (lf 65424767508503) (lf 65424767508503)) (node (lf 1826971) (lf 140751984590875) (lf 1826971) (lf 1826971)) (lf 2056427)) (node (node (lf 253979) (lf 6715398548333900709904) (lf 253979) (lf 253979)) (node (lf 8389107765) (lf 9371846814931498893376) (lf 8389107765) (lf 8389107765)) (node (lf 548899) (lf 1098955282677628940) (lf 548899) (lf 548899)) (lf 3162391)) (node (node (lf 127005875314855) (lf 139649252048936) (lf 127005875314855) (lf 127005875314855)) (node (lf 57730333745161) (lf 972862741193359374) (lf 57730333745161) (lf 57730333745161)) (node (lf 8389501005) (lf 7969876246530466807864) (lf 8389501005) (lf 8389501005)) (lf 3424597)) (node (node (lf 7449468943) (lf 138553498501216) (lf 7449468943) (lf 7449468943)) (node (lf 102762974726248130400632852) (lf 1130531060959739942) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16980549861) (lf 3539327)))) (node (node (node (node (lf 1155209) (lf 12080144436) (lf 1155209) (lf 1155209)) (node (lf 4362444841) (lf 7084369465202851627036) (lf 4362444841) (lf 4362444841)) (node (lf 12618104422856315822162) (lf 1130538758749208632) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 16577880247)) (node (node (lf 11745353871) (lf 1144031961552699459) (lf 11745353871) (lf 11745353871)) (node (lf 9076626847213796245654) (lf 7896107275837910876200) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16980386013) (lf 140754334679156) (lf 16980386013) (lf 16980386013)) (lf 9445881521099734106302)) (node (node (lf 10671595665) (lf 7822338300747308433424) (lf 10671595665) (lf 10671595665)) (node (lf 12819292319) (lf 747682759421771784) (lf 12819292319) (lf 12819292319)) (node (lf 16443580645) (lf 9003074038853966594068) (lf 16443580645) (lf 16443580645)) (lf 3326245)) (node (node (lf 3825541129) (lf 138550143057966) (lf 3825541129) (lf 3825541129)) (node (lf 59928551661581) (lf 1071941933398343700) (lf 59928551661581) (lf 59928551661581)) (node (lf 8523735147) (lf 1071975465952673872) (lf 8523735147) (lf 8523735147)) (lf 3473761))) (node (node (node (lf 2617434119) (lf 711654507528044572) (lf 2617434119) (lf 2617434119)) (node (lf 1482805) (lf 7527046288075924013086) (lf 1482805) (lf 1482805)) (node (lf 53332287348809) (lf 1107993270875504708) (lf 53332287348809) (lf 53332287348809)) (lf 16577896665)) (node (node (lf 5570224147) (lf 138548129792016) (lf 5570224147) (lf 5570224147)) (node (lf 12416639145) (lf 7822320301741961707564) (lf 12416639145) (lf 12416639145)) (node (lf 15101321431) (lf 7969741112153366380552) (lf 15101321431) (lf 15101321431)) (lf 3187075)) (node (node (lf 319523) (lf 117658213859356) (lf 319523) (lf 319523)) (node (lf 46734412161093) (lf 1130537656016338952) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798631) (lf 1153022670682914852) (lf 7986798631) (lf 7986798631)) (lf 3277113)) (node (node (lf 1044936279962452104) (lf 123157516910646) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1958091) (lf 828752501791981604) (lf 1958091) (lf 1958091)) (node (lf 909393) (lf 8781713156148537688168) (lf 909393) (lf 909393)) (lf 3482023))) (node (node (node (lf 2885787659) (lf 954857684640227372) (lf 2885787659) (lf 2885787659)) (node (lf 134702591025301) (lf 9372080983420424912926) (lf 134702591025301) (lf 134702591025301)) (node (lf 761931) (lf 135250333057104) (lf 761931) (lf 761931)) (lf 17248755897)) (node (node (lf 47830836371463) (lf 9371657637358869921808) (lf 47830836371463) (lf 47830836371463)) (node (lf 1466523) (lf 7379517383576880857140) (lf 1466523) (lf 1466523)) (node (lf 1585320401323098192) (lf 1153049057083326472) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3211529)) (node (node (lf 125906229502117) (lf 139648580960286) (lf 125906229502117) (lf 125906229502117)) (node (lf 1892567) (lf 1062934733606715404) (lf 1892567) (lf 1892567)) (node (lf 15638241449) (lf 9003056033251550101540) (lf 15638241449) (lf 15638241449)) (lf 3293509)) (node (node (lf 130303739125901) (lf 116561923440716) (lf 130303739125901) (lf 130303739125901)) (node (lf 14430150867) (lf 1130538757407031332) (lf 14430150867) (lf 14430150867)) (lf 68727329300533) (lf 3375485))) (node (node (node (lf 11611119757) (lf 1135012667535679552) (lf 11611119757) (lf 11611119757)) (node (lf 93694038668630720082395158) (lf 9371729708147047514152) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2056395) (lf 1130533264412213352) (lf 2056395) (lf 2056395)) (lf 14020088513050138345532)) (node (node (lf 10478164980977407000588) (lf 9297942718657935556624) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564735) (lf 7896161332227578953792) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 8560027918612425900046) (lf 1990885) (lf 1990885)) (lf 3375389)) (node (node (lf 126456052433063) (lf 105564659515436) (lf 126456052433063) (lf 126456052433063)) (node (lf 13490495625) (lf 1071941932995690510) (lf 13490495625) (lf 13490495625)) (node (lf 68726792429613) (lf 140749837041720) (lf 68726792429613) (lf 68726792429613)) (lf 3424599)) (node (node (lf 131404458746023) (lf 6641539521041959993372) (lf 131404458746023) (lf 131404458746023)) (node (lf 134704470319301) (lf 1130537658029604902) (lf 134704470319301) (lf 134704470319301)) (lf 16443547829) (lf 774698305241579536)))) (node (node (node (node (lf 1220749) (lf 12885450816) (lf 1220749) (lf 1220749)) (node (lf 532525) (lf 7896125283639350624284) (lf 532525) (lf 532525)) (node (lf 14967054551) (lf 138001863278660) (lf 14967054551) (lf 14967054551)) (lf 16577781975)) (node (node (lf 1140973581) (lf 86871082516496) (lf 1140973581) (lf 1140973581)) (node (lf 35737953558581) (lf 8265060171711282511912) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832803997) (lf 630578719991365640) (lf 14832803997) (lf 14832803997)) (lf 17249067261)) (node (node (lf 15100797073) (lf 9371900831738748370960) (lf 15100797073) (lf 15100797073)) (node (lf 17114325151) (lf 882790748243132424) (lf 17114325151) (lf 17114325151)) (node (lf 15906676933) (lf 1153029266813255702) (lf 15906676933) (lf 15906676933)) (lf 3260711)) (node (node (lf 101716168335525) (lf 109963242962996) (lf 101716168335525) (lf 101716168335525)) (node (lf 100344827939109294114947084) (lf 882790749182656534) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826438291503) (lf 1071984262045827152) (lf 69826438291503) (lf 69826438291503)) (lf 3162467))) (node (node (node (lf 1188972292932182022) (lf 1134992876326379548) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 31339638464533) (lf 7379481342685233922078) (lf 31339638464533) (lf 31339638464533)) (node (lf 1549291054346977352) (lf 140750642700356) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 17249001657)) (node (node (lf 46732801122323) (lf 6420169578360718196752) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953526441) (lf 7379508373079091216430) (lf 12953526441) (lf 12953526441)) (node (lf 1827031) (lf 1153022668803866632) (lf 1827031) (lf 1827031)) (lf 3260675)) (node (node (lf 29140078370853) (lf 92369580261406) (lf 29140078370853) (lf 29140078370853)) (node (lf 11953940561512800755778) (lf 140754333794312) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15638257831) (lf 1153029267752779812) (lf 15638257831) (lf 15638257831)) (lf 3506491)) (node (node (lf 11745468587) (lf 112163071557696) (lf 11745468587) (lf 11745468587)) (node (lf 130856783528078) (lf 90170356006948) (lf 130856783528078) (lf 130856783528078)) (lf 1657385143260479568) (lf 3277173))) (node (node (node (lf 42333143932939) (lf 900815587818102830) (lf 42333143932939) (lf 42333143932939)) (node (lf 1098979476296319124) (lf 7527046293573482151976) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1827037) (lf 17181925456) (lf 1827037) (lf 1827037)) (lf 1108019664322756792)) (node (node (lf 10256777044239291965446) (lf 8264898028930557345808) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 2056347) (lf 7822320306140008218676) (lf 2056347) (lf 2056347)) (node (lf 843877) (lf 666609716033650700) (lf 843877) (lf 843877)) (lf 3178765)) (node (node (lf 30239724199943) (lf 100066832859176) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729796874309) (lf 140754333827084) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040960235) (lf 1153022670817132582) (lf 16040960235) (lf 16040960235)) (lf 3244363)) (node (node (lf 129753983303820) (lf 139651667968076) (lf 129753983303820) (lf 129753983303820)) (node (lf 1744981) (lf 1130504672680280102) (lf 1744981) (lf 1744981)) (lf 13724936101522781667380) (lf 3473789))) (node (node (node (lf 918828892453732493) (lf 1144024264971190339) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 105015777091751) (lf 7822230227550390878248) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510321749) (lf 1130537662458789992) (lf 6510321749) (lf 6510321749)) (lf 9445872513900345131228)) (node (node (lf 10537312397) (lf 7822230214356251344912) (lf 10537312397) (lf 10537312397)) (node (lf 8523358271) (lf 9371900864724097204300) (lf 8523358271) (lf 8523358271)) (node (lf 133056612319460) (lf 1153040261392826382) (lf 133056612319460) (lf 133056612319460)) (lf 3490077)) (node (node (lf 3825541159) (lf 117659287601196) (lf 3825541159) (lf 3825541159)) (node (lf 1044953874296242312) (lf 738675560972320788) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 130307900154029) (lf 1153052358839484472) (lf 130307900154029) (lf 130307900154029)) (lf 3277145)) (node (node (lf 1071952929991475342) (lf 9297870667660967264284) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134705007206597) (lf 882806692436803640) (lf 134705007206597) (lf 134705007206597)) (lf 139104664330421) (lf 954842291477438480)))) (node (node (node (node (lf 1613973) (lf 14227767363) (lf 1613973) (lf 1613973)) (node (lf 335889) (lf 9371900838335818137628) (lf 335889) (lf 335889)) (node (lf 14430134423) (lf 1044942872669356059) (lf 14430134423) (lf 14430134423)) (lf 140204310421687)) (node (node (lf 5435957261) (lf 98965710602256) (lf 5435957261) (lf 5435957261)) (node (lf 1405154423445291048) (lf 7084360466799689891884) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 9298167940976408625308) (lf 1153003977105915912) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 17249067201)) (node (node (lf 15101075613) (lf 94568469331996) (lf 15101075613) (lf 15101075613)) (node (lf 12953575609) (lf 1130522262853320712) (lf 12953575609) (lf 12953575609)) (node (lf 15369543845) (lf 1153055655092715542) (lf 15369543845) (lf 15369543845)) (lf 3277107)) (node (node (lf 128105521160359) (lf 123157382692916) (lf 128105521160359) (lf 128105521160359)) (node (lf 130306960629957) (lf 1062934734277804054) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114718439) (lf 140753461166160) (lf 17114718439) (lf 17114718439)) (lf 3309923))) (node (node (node (lf 9740205152083120300038) (lf 900806791725080606) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 93089501971846011145191444) (lf 9371765731446508404766) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15101272279) (lf 127553751547984) (lf 15101272279) (lf 15101272279)) (lf 17248985321)) (node (node (lf 12147990677) (lf 7379400270195359711248) (lf 12147990677) (lf 12147990677)) (node (lf 516123) (lf 9371810776238875213870) (lf 516123) (lf 516123)) (node (lf 1826975) (lf 1153029265873731592) (lf 1826975) (lf 1826975)) (lf 3350935)) (node (node (lf 10773348927599102173218) (lf 100066161770526) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 125907840344261) (lf 1130493675819008012) (lf 125907840344261) (lf 125907840344261)) (node (lf 2023655) (lf 1071946878650286116) (lf 2023655) (lf 2023655)) (lf 3408193)) (node (node (lf 1417261) (lf 138551351017536) (lf 1417261) (lf 1417261)) (node (lf 53331750395921) (lf 1130522264732368932) (lf 53331750395921) (lf 53331750395921)) (lf 16443662547) (lf 3211639))) (node (node (node (lf 42334217805837) (lf 954862082686738484) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424767508531) (lf 9297933724652820332584) (lf 65424767508531) (lf 65424767508531)) (node (lf 1810587) (lf 1130533263338471512) (lf 1810587) (lf 1810587)) (lf 1040507)) (node (node (lf 14362787991) (lf 7379472327789397770256) (lf 14362787991) (lf 14362787991)) (node (lf 4362575901) (lf 9298113875234985246772) (lf 4362575901) (lf 4362575901)) (node (lf 942183) (lf 1153022669072302092) (lf 942183) (lf 942183)) (lf 3211535)) (node (node (lf 88859811084653856798556166) (lf 116559507521576) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259970569) (lf 1130494775464869902) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 140748629082150) (lf 1941613) (lf 1941613)) (lf 3490125)) (node (node (lf 3154468879) (lf 139652204838996) (lf 3154468879) (lf 3154468879)) (node (lf 64327403610133) (lf 137999850012710) (lf 64327403610133) (lf 64327403610133)) (lf 16443662549) (lf 3383707))) (node (node (node (lf 25840603766799) (lf 1135019264605519939) (lf 25840603766799) (lf 25840603766799)) (node (lf 135801968418983) (lf 7084369471799921393704) (lf 135801968418983) (lf 135801968418983)) (node (lf 6241820749) (lf 1099008061853302892) (lf 6241820749) (lf 6241820749)) (lf 1139548161054703836)) (node (node (lf 1302559) (lf 7379562399781945344016) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 9371954913417183887446) (lf 4228243487) (lf 4228243487)) (node (lf 7047258181) (lf 1153011674492731412) (lf 7047258181) (lf 7047258181)) (lf 3440927)) (node (node (lf 57728185999399) (lf 98967723868206) (lf 57728185999399) (lf 57728185999399)) (node (lf 12175328511995280900106) (lf 882790749048438804) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 139104127393965) (lf 140750642348100) (lf 139104127393965) (lf 139104127393965)) (lf 3440987)) (node (node (lf 4362461229) (lf 8264898035527627112476) (lf 4362461229) (lf 4362461229)) (node (lf 9003002018649834406036) (lf 972878684984377400) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 69826975162455) (lf 10469531676))))) (node (node (node (node (node (lf 286739) (lf 11677319203) (lf 286739) (lf 286739)) (node (lf 4362461201) (lf 7895990175650529263644) (lf 4362461201) (lf 4362461201)) (node (lf 48934106587159) (lf 1130533261190987832) (lf 48934106587159) (lf 48934106587159)) (lf 13798732086115580952630)) (node (node (lf 96217938927759) (lf 1144030862041055299) (lf 96217938927759) (lf 96217938927759)) (node (lf 7010591510958326464662) (lf 9371765736944066543656) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389369885) (lf 140753461534830) (lf 8389369885) (lf 8389369885)) (lf 115457101795695841518534718)) (node (node (lf 12819095703) (lf 7822320286348798918672) (lf 12819095703) (lf 12819095703)) (node (lf 12953575583) (lf 698140414741495816) (lf 12953575583) (lf 12953575583)) (node (lf 7852564517) (lf 1098959680724140052) (lf 7852564517) (lf 7852564517)) (lf 3227941)) (node (node (lf 31338833158153) (lf 116559910174766) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928820162629) (lf 1130531059751780372) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298226494919463764140) (lf 1153051260133146692) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3375457))) (node (node (node (lf 2617319431) (lf 16912449603) (lf 2617319431) (lf 2617319431)) (node (lf 16308936883) (lf 6641602572536254922782) (lf 16308936883) (lf 16308936883)) (node (lf 1777753) (lf 1071964473856475204) (lf 1777753) (lf 1777753)) (lf 9372058511608756486326)) (node (node (lf 79724123619464) (lf 116557896908816) (lf 79724123619464) (lf 79724123619464)) (node (lf 12416639157) (lf 8265006130714777223212) (lf 12416639157) (lf 12416639157)) (node (lf 8523604055) (lf 1153011673687425032) (lf 8523604055) (lf 8523604055)) (lf 17248821441)) (node (node (lf 123158188507280) (lf 109961632350236) (lf 123158188507280) (lf 123158188507280)) (node (lf 614467) (lf 1071941932593037320) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 1153012775078117412) (lf 7047274535) (lf 7047274535)) (lf 3424567)) (node (node (lf 1044928033423917192) (lf 112162400469046) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1062970472097464460) (lf 140754333909014) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7449976913) (lf 1153051261475323992) (lf 7449976913) (lf 7449976913)) (lf 3342697))) (node (node (node (lf 110512261177481) (lf 1144001175226966046) (lf 110512261177481) (lf 110512261177481)) (node (lf 99517816152213) (lf 8265105202209998159902) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101272265) (lf 138004682096720) (lf 15101272265) (lf 15101272265)) (lf 16443449529)) (node (node (lf 1237015) (lf 7379409277394614468624) (lf 1237015) (lf 1237015)) (node (lf 1564827) (lf 9298113871936450363438) (lf 1564827) (lf 1564827)) (node (lf 1585320401457348696) (lf 8560262102494514708488) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3547567)) (node (node (lf 12148088997) (lf 117658348077086) (lf 12148088997) (lf 12148088997)) (node (lf 1026937276964864197) (lf 972862741059141644) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 15638257865) (lf 1153040262869221412) (lf 15638257865) (lf 15638257865)) (lf 3178821)) (node (node (lf 7315234853) (lf 123158724870216) (lf 7315234853) (lf 7315234853)) (node (lf 6510223377) (lf 1071946881670430756) (lf 6510223377) (lf 6510223377)) (lf 2007157) (lf 3449251))) (node (node (node (lf 95118293082253) (lf 954868679756505152) (lf 95118293082253) (lf 95118293082253)) (node (lf 65424633258007) (lf 7895990182247599030312) (lf 65424633258007) (lf 65424633258007)) (node (lf 1728715) (lf 140751984877656) (lf 1728715) (lf 1728715)) (lf 2072701)) (node (node (lf 1286299) (lf 7084333429808762830864) (lf 1286299) (lf 1286299)) (node (lf 4094009373) (lf 7822338327135587500096) (lf 4094009373) (lf 4094009373)) (node (lf 106994141370981130044981282) (lf 140746884251660) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3277079)) (node (node (lf 127005875364007) (lf 95669054717996) (lf 127005875364007) (lf 127005875364007)) (node (lf 12101532535098593321028) (lf 1044920335231418382) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 8389500973) (lf 1153029269094957112) (lf 8389500973) (lf 8389500973)) (lf 3473749)) (node (node (lf 96218744414351) (lf 139653010145376) (lf 96218744414351) (lf 96218744414351)) (node (lf 102762974726246480931749908) (lf 1062940781927301158) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16980549845) (lf 9664225296)))) (node (node (node (node (lf 1220745) (lf 12214255651) (lf 1220745) (lf 1220745)) (node (lf 3020234769) (lf 9297978754052024352796) (lf 3020234769) (lf 3020234769)) (node (lf 12617996333166656897046) (lf 140754334187576) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 17114783975)) (node (node (lf 95668115996815) (lf 1144037459110920259) (lf 95668115996815) (lf 95668115996815)) (node (lf 9076653869361651826838) (lf 9298059825442386935848) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101304989) (lf 140753998405750) (lf 15101304989) (lf 15101304989)) (lf 9445881521099733975230)) (node (node (lf 12953313437) (lf 7896125277042280857616) (lf 12953313437) (lf 12953313437)) (node (lf 17114325175) (lf 1130494775062216712) (lf 17114325175) (lf 17114325175)) (node (lf 15638241477) (lf 738672807629848598) (lf 15638241477) (lf 15638241477)) (lf 3162407)) (node (node (lf 7046897705) (lf 139649654702126) (lf 7046897705) (lf 7046897705)) (node (lf 100344827939109294114947140) (lf 1130537656821645332) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523735143) (lf 1098997064119550032) (lf 8523735143) (lf 8523735143)) (lf 3490145))) (node (node (node (lf 1122313) (lf 900805692213452828) (lf 1122313) (lf 1122313)) (node (lf 31339638579221) (lf 7822194193255813709854) (lf 31339638579221) (lf 31339638579221)) (node (lf 53332287332425) (lf 1130538759554515012) (lf 53332287332425) (lf 53332287332425)) (lf 16577896633)) (node (node (lf 1220629) (lf 139647641436176) (lf 1220629) (lf 1220629)) (node (lf 106115288703145) (lf 9298059827641410191404) (lf 106115288703145) (lf 106115288703145)) (node (lf 1843423) (lf 8560036922513145774088) (lf 1843423) (lf 1843423)) (lf 3195139)) (node (node (lf 352291) (lf 123155772080156) (lf 352291) (lf 352291)) (node (lf 55531042086981) (lf 1107970729612066824) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040927463) (lf 882795692287361060) (lf 16040927463) (lf 16040927463)) (lf 3309881)) (node (node (lf 1400875) (lf 138550679928886) (lf 1400875) (lf 1400875)) (node (lf 1663119) (lf 1130504672546062372) (lf 1663119) (lf 1663119)) (node (lf 893033) (lf 1153055660864077932) (lf 893033) (lf 893033)) (lf 3178869))) (node (node (node (lf 5033287691) (lf 963864884029186092) (lf 5033287691) (lf 5033287691)) (node (lf 134702322458773) (lf 6420241649148895789096) (lf 134702322458773) (lf 134702322458773)) (node (lf 778315) (lf 138005219033168) (lf 778315) (lf 778315)) (lf 15638143161)) (node (node (lf 47832447049751) (lf 6346436645261274316816) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056371) (lf 7822239241346715402292) (lf 2056371) (lf 2056371)) (node (lf 17248821469) (lf 1153051256106614792) (lf 17248821469) (lf 17248821469)) (lf 3260681)) (node (node (lf 1026919682631073957) (lf 94569274638376) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 15436792008) (lf 1130533258238197772) (lf 15436792008) (lf 15436792008)) (node (lf 15638012073) (lf 1153049058962374692) (lf 15638012073) (lf 15638012073)) (lf 3342661)) (node (node (lf 130303739076749) (lf 117661435084876) (lf 130303739076749) (lf 130303739076749)) (node (lf 16309199059) (lf 140748495478820) (lf 16309199059) (lf 16309199059)) (lf 68727329169461) (lf 3391869))) (node (node (node (lf 13758603405) (lf 1144019866924638272) (lf 13758603405) (lf 13758603405)) (node (lf 93696104730989123407855654) (lf 6715425583125804515368) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1663131) (lf 1071984265065775208) (lf 1663131) (lf 1663131)) (lf 114852565098911132447113276)) (node (node (lf 10478164998020038606868) (lf 7084360451406527102992) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362592311) (lf 9371900858127027437632) (lf 4362592311) (lf 4362592311)) (node (lf 1925351) (lf 1153022669206519822) (lf 1925351) (lf 1925351)) (lf 3391773)) (node (node (lf 1384489) (lf 109962706092076) (lf 1384489) (lf 1384489)) (node (lf 15638143177) (lf 1130534357884059662) (lf 15638143177) (lf 15638143177)) (node (lf 68726792233005) (lf 1153040264211398712) (lf 68726792233005) (lf 68726792233005)) (lf 3490135)) (node (node (lf 131403384938639) (lf 7084261378811794538524) (lf 131403384938639) (lf 131403384938639)) (node (lf 117112149942421) (lf 1130538757541249062) (lf 117112149942421) (lf 117112149942421)) (lf 16443416757) (lf 864770297789153296)))) (node (node (node (node (lf 1351821) (lf 13422362691) (lf 1351821) (lf 1351821)) (node (lf 368657) (lf 9298077833243826683932) (lf 368657) (lf 368657)) (node (lf 16577667287) (lf 972885277557686299) (lf 16577667287) (lf 16577667287)) (lf 16577781943)) (node (node (lf 1140973577) (lf 92368640737296) (lf 1140973577) (lf 1140973577)) (node (lf 31339772813353) (lf 9298167911833444024360) (lf 31339772813353) (lf 31339772813353)) (node (lf 16980353229) (lf 1152998479547695112) (lf 16980353229) (lf 16980353229)) (lf 141304359002337)) (node (node (lf 15101075615) (lf 9372080975723843518480) (lf 15101075615) (lf 15101075615)) (node (lf 1581121) (lf 85221278613512) (lf 1581121) (lf 1581121)) (node (lf 15906676901) (lf 972859988790345750) (lf 15906676901) (lf 15906676901)) (lf 3309863)) (node (node (lf 92919941079177) (lf 112162266251316) (lf 92919941079177) (lf 92919941079177)) (node (lf 100344827939109294114897932) (lf 85222218137622) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114718443) (lf 140753058463824) (lf 17114718443) (lf 17114718443)) (lf 3195235))) (node (node (node (lf 1188989885118226438) (lf 1144000075715338268) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 64325255864357) (lf 7895990176750040891422) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709622509781) (lf 140754334285892) (lf 123709622509781) (lf 123709622509781)) (lf 16577798361)) (node (node (lf 46732801187861) (lf 6641530507245635469328) (lf 46732801187861) (lf 46732801187861)) (node (lf 516157) (lf 7084369475098456277038) (lf 516157) (lf 516157)) (node (lf 17114587351) (lf 882780299124572168) (lf 17114587351) (lf 17114587351)) (lf 3285391)) (node (node (lf 10773132750418941878306) (lf 94568603549726) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 11953940565910847266882) (lf 698139315498287116) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16577847527) (lf 972867685371740196) (lf 16577847527) (lf 16577847527)) (lf 3522875)) (node (node (lf 15772000427) (lf 116561118134336) (lf 15772000427) (lf 15772000427)) (node (lf 5436448841) (lf 90168208523300) (lf 5436448841) (lf 5436448841)) (lf 7986913395) (lf 3309941))) (node (node (node (lf 24740957921293) (lf 918829986596020270) (lf 24740957921293) (lf 24740957921293)) (node (lf 1098977826827436180) (lf 7822194198753371848744) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1810643) (lf 1044953871208480856) (lf 1810643) (lf 1810643)) (lf 1153056760108089528)) (node (node (lf 118209782210711) (lf 6420241635954756255760) (lf 118209782210711) (lf 118209782210711)) (node (lf 1126004372394033306) (lf 9298059832039456702516) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 942181) (lf 8707529812508821061644) (lf 942181) (lf 942181)) (lf 3195149)) (node (node (lf 56628540203047) (lf 105564391079976) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120437257) (lf 698140415144149006) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726091) (lf 1153029267886997542) (lf 15906726091) (lf 15906726091)) (lf 3375437)) (node (node (lf 1062944631225090188) (lf 117661971955796) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 64327135158293) (lf 882796796832153638) (lf 64327135158293) (lf 64327135158293)) (lf 13724904574675183108148) (lf 3506557))) (node (node (node (lf 1171471) (lf 954875276826345539) (lf 1171471) (lf 1171471)) (node (lf 101717107859607) (lf 8264952085320225423400) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321741) (lf 1130538761970434152) (lf 6510321741) (lf 6510321741)) (lf 1153060609606975724)) (node (node (lf 14832345237) (lf 9371756716550672252944) (lf 14832345237) (lf 14832345237)) (node (lf 4228309039) (lf 8265105227498765598796) (lf 4228309039) (lf 4228309039)) (node (lf 1876069) (lf 738671708118220820) (lf 1876069) (lf 1876069)) (lf 3522845)) (node (node (lf 2751782921) (lf 123156845821996) (lf 2751782921) (lf 2751782921)) (node (lf 1663051) (lf 1130493676355878932) (lf 1663051) (lf 1663051)) (node (lf 139104127590605) (lf 1153055657374416952) (lf 139104127590605) (lf 139104127590605)) (lf 3342681)) (node (node (lf 1071961176664260750) (lf 9371657643955939688476) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510330671253) (lf 1130511270958104632) (lf 121510330671253) (lf 121510330671253)) (lf 9298262528114529304756) (lf 963849490866397200)))) (node (node (node (node (lf 1613989) (lf 14362001443) (lf 1613989) (lf 1613989)) (node (lf 532497) (lf 9298122869240100470812) (lf 532497) (lf 532497)) (node (lf 16577716439) (lf 1044942876092203076) (lf 16577716439) (lf 16577716439)) (lf 135805995245751)) (node (node (lf 5435957257) (lf 100065222246416) (lf 5435957257) (lf 5435957257)) (node (lf 1405158271937331240) (lf 7379508371979579588652) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1826911) (lf 6125057697579801018376) (lf 1826911) (lf 1826911)) (lf 141304358772929)) (node (node (lf 15101075601) (lf 95667980976156) (lf 15101075601) (lf 15101075601)) (node (lf 17248559295) (lf 1044920334828765192) (lf 17248559295) (lf 17248559295)) (node (lf 9003074085041038983332) (lf 6789149506826970382372) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3375413)) (node (node (lf 128104447402121) (lf 138550545711156) (lf 128104447402121) (lf 128104447402121)) (node (lf 130305886822541) (lf 1071941933532561430) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203773452463) (lf 140753863868496) (lf 140203773452463) (lf 140203773452463)) (lf 3178857))) (node (node (node (lf 1188989886728896521) (lf 918821190502998046) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 93091568025198314593337380) (lf 9371810767442782191646) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564384969) (lf 138004279394384) (lf 14564384969) (lf 14564384969)) (lf 17248985305)) (node (node (lf 14295474325) (lf 7822122127965194256400) (lf 14295474325) (lf 14295474325)) (node (lf 1007679) (lf 9298059828740921819182) (lf 1007679) (lf 1007679)) (node (lf 17114587295) (lf 972852292208951304) (lf 17114587295) (lf 17114587295)) (lf 3416479)) (node (node (lf 10773348927599370608674) (lf 105563719991326) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 13758963909) (lf 747682759690207244) (lf 13758963909) (lf 13758963909)) (node (lf 16577781927) (lf 1098968476817162276) (lf 16577781927) (lf 16577781927)) (lf 3440961)) (node (node (lf 3020251173) (lf 139650862661696) (lf 3020251173) (lf 3020251173)) (node (lf 5436448785) (lf 1044925283906158628) (lf 5436448785) (lf 5436448785)) (lf 16443662515) (lf 3252619))) (node (node (node (lf 9887652997286160605194) (lf 963869282075697204) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 34638441930775) (lf 6641611585233067819048) (lf 34638441930775) (lf 34638441930775)) (node (lf 1827027) (lf 1071975468972752984) (lf 1827027) (lf 1827027)) (lf 2072827)) (node (node (lf 117659959279767) (lf 7527046280379342618640) (lf 117659959279767) (lf 117659959279767)) (node (lf 8389140541) (lf 9298167918430513791028) (lf 8389140541) (lf 8389140541)) (node (lf 843843) (lf 882782498147827724) (lf 843843) (lf 843843)) (lf 3244303)) (node (node (lf 88859811120682653817520134) (lf 117659019165736) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57730333810761) (lf 1130504671069667342) (lf 57730333810761) (lf 57730333810761)) (node (lf 8389501035) (lf 8560262118987189125158) (lf 8389501035) (lf 8389501035)) (lf 3539277)) (node (node (lf 7449468971) (lf 123159664394326) (lf 7449468971) (lf 7449468971)) (node (lf 64327135043605) (lf 972868789379727398) (lf 64327135043605) (lf 64327135043605)) (lf 16443662517) (lf 3408255))) (node (node (node (lf 25840603750411) (lf 1144026463994478659) (lf 25840603750411) (lf 25840603750411)) (node (lf 135801968418967) (lf 7379517376979811090472) (lf 135801968418967) (lf 135801968418967)) (node (lf 8389369941) (lf 1130537662727225452) (lf 8389369941) (lf 8389369941)) (lf 2089087)) (node (node (lf 52228882882575) (lf 7527136352371890192400) (lf 52228882882575) (lf 52228882882575)) (node (lf 8523341871) (lf 9372081014206750490710) (lf 8523341871) (lf 8523341871)) (node (lf 7047258149) (lf 828743700665794580) (lf 7047258149) (lf 7047258149)) (lf 3490079)) (node (node (lf 57727112241161) (lf 100067235512366) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679563) (lf 1130511268542185492) (lf 1679563) (lf 1679563)) (node (lf 1135037413930598604) (lf 8560262135479863541828) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3473755)) (node (node (lf 3154485265) (lf 6420241642551826022428) (lf 3154485265) (lf 3154485265)) (node (lf 9002984002601856041108) (lf 1130522266074546232) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 69826975031351) (lf 10603749406))))))
set_option maxRecDepth 524288 in
private def p30795 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f2c3c287490e2e3afc13082631a1e35042118eca9d7f04b40af852d1d7d3b562118d0e81ab0354769cd290d9f192c6a140d59a763b2469b853301aa37c42a7834f080a1b3c768cd430c7a34fc766c3d907ba34bc750c01d19ed39a637786fa866b06e416b40d59d9234dc2998bb9176a2edc06a8d0f066a34bc1b5834f01ae108420e8959128205844c185a905fa082469e8d4313660eb434e86a708e2272c4e38473095638da19ac335007e181e7348748866b0c9419b833507b60e3475040d584b63b2469b8025007a1b3436986d10d961f2c39c87850f921d243bb87c50e5e1b9414f8ecd1a821024219843501aa11d425282f31d9e350a301c60709ba180a767cbb70c7a34fc2db86050c0614a471b4ecd8a661864765c62b069e34fc1b58eaf1a5d3b26299836f069e106420b8d0f1a82009401e86d30da21b2c39c87850f921f1438b872f0dca3b24690812d0a5a09ac0af4ec98a660dbc1a784171a8210646878ec904b609946f8819d1a513b26763864f1a513b1e299836f069e10646878025082e35042098415080a2ee45da829f01aa034c18b80fd015233dc76386050a5234f41d684711a86134407b81249d8f16dc3218d3e9d8b14d43b74ec3825a0984739ce7300793b060f0815c9d7f350475ec6311a853aee0d489589d7318d46a14eb78c9a350a75ac46107413ace27985a49d63078c0ae4eaf864a1414756c3d9066d3aae25182f51c6d3aa61e684249d4f16ec28c84f49d4b0f6c19b4ea38a4a16dc27d8605080a102469b8541069e0d441b48e9d06e234bc3d087a519460c943e58785004a1d24368833700720f7c04d8ea199ee005466c4e9f97722ed4750834706fe11c41ce8e9e9d43145474fc5af1a753a761a883690a8a13f46974e9b8f0a1b42147c53d069d0a3614682c3051d39460958e509d331c4c74bc7bf0dbd3a5620c834e9d2704b40bd815d1d2339c401d4e8f8a4e00b40af46e7825a02a4130815f01a61c543d486e69bfb12e42124aa1862637f22c4c2df05b20b6c55045858b1213ac2c243ef87de11c2746c93f12760a5449e4e8b86160a1a744c4e909d61692743c7390f4d3a1628a8dde9cc30b0473087cc9d0714fc0b647e1860a381a39bc2c10e8a1cda3e3c2710fc21c9e3e387269d030f744cc4e7f879e171273ec7cb0f611a2634485a49cf7098c0af4e79803a0ff273bc7090f6b1ea43da4e758a7613d2739c15f1ce31d0c3654e6f833639b629d81689cd700e4382c7051cd31f2c3664e678e861e7a732c1b503e12e3e6058235171d398e1f087d30ecb1f1c3b24e618fba1cc23e7c12b1bce04fa35fc7cf0d7e397e3c484c69cbb0b7418d4e5b864a0cd272cc45d08de0e8a72bc26314fd04ee095813a8cd3196c3344e559152227c06788948b7b198c2de4e53864a13f41aa83348b7b16f42384e51846a13fc09e4e4f89fa0d642a24e4d8bea19e2725c4bf062a1a42724c49106760e8a723c3090cc2182434e868e9c8b0ba42b7866c9c831e3c3c887408cf7198418484b10d3e1a3c29b848d0cf611362aa86b0872f12c47204393872611341cb4e438cbe124c2f3867c9c83198434f8e3f86121a42208c4110d821bf271ec0e3098e0f740774e3b892e19ea71cc3830cca12ec2cb8691058a156a358c65f0cf219ec2dd851309e91abe00586b10d5d38de26486851c6b1f6c3c34e3386261a4a718c50f068d1e8e28881990aa11dbe13b819d02d51b3e01f84330ede1b3a396c4ff02751ade20b834e87eb0fb41fa84708d5b1ca439686ad0d6e1eec3d18e2f8c0a135c2a24e2d88e238ae093848f024138a611482d69c4f12441d34e258eea1caa711c2391a7d03ee07380fa8d2719843494e218f521cb270fc515073a0d1a5b7c49108e11ede0da81d08dc31f2c37046bb8d761eda5b6cb6f16da11c270ec7850e99386e07b84708eeb1f2c382470d880a10ca35ec6bd0e191dbe3d487748df31dbc37c4e198a7215040f94e178916380a706ce0d0df138562c581f68d931be43648e138f0e1322708c66102da14ec29f86929c1f24fc08889249c1b1f743c34e0b82860742704c08d1c0f06d40fb4e0589220fea701c37f0745380608b811d123137fe6f584c89bfb198425d85a30d2137ee087891e9bf315040b646d98f7e1b62371c7a90dc537de24583a29beb197c33d4df38f961d226f8c54102d537be3c387698fba1da26f6c6ef0f1137ae6dc87888edf1f743e6476d8f221dba360c6c10ed937a64a689bf021e24ca6f3c74d0f0a1c2a6f2c49707511c8e39187c70de1378e0da8dce8d1b19843464de18e921f2c3d048e9843e08244744ddf8aaa16026eec1b503e5376e36287d69bb301443d5c55d1ba9030e061834308051b0e36187aa9b930b9c6e44dd78fb61f326eac1b503a9374e32f857d0cf936f632d8dbc9ba336fc18d471b8e7a1bbe3e886ee83671ab438d81b29b9f05040e847218fa21c826e6c3cb0821372e05785c707f9372624385670cd9371e1128dc5836a0b5a6e1c0e3090e03ba6e0c215043e23726dfcdb90e7936f6243866a8e871f2438746c78d8e1d0a3cac6ad0f2a139a6ddc3cd07f936e63e887ce9b6f1cec6dac7dd0df136ce3f186ff8f221bfa3edc7dd0fb536c602881d48deb1f6c3ee873a8d8b1b1437a44cd81c611ec16e80ee8997039425282f30201112e266844b0995) (ReplayFast.packedGroup 6 0xf42a18acf084e3a4c1ba8d29035a0d940c88d0f004a257c01d84090da235043c2872f0b5634f41d98ceb012e388c69085271d85388e29e8df102d2096c2cd829d1d4e388a749cacf194600f42a181ad03220d944ac4acf9a6e3adc5674d39825a3ac2567cd371a72328c01e8191159e10fc20a8413087625641ae8e9f1a5d2b3e69b8d39194600f40c88acf1d5a11141b48d2f1c663a4a75ec5ab1a793ab601e85ab1a7a34ee29c834e959f34dc69c8ca3007a06447568acf004e00940118d211a1e33ac2a08169011a036a567c03d06a2064401d8acf1a753ab601e895906ba00746974713812e1c4c6754acf8da61ce43d38ace9d570a146f84acf807a06445674e9d804e00946908d0f1d0f09dc6f84e798a4e3b02719c63f1a8534ee6a086331a8514fe29f8ebe9a7300f42a18eb7035933660e682d6959f00f42928e9c91e71554338857e8f633a1c36946cf8b4638ca01ecd390d9e00f2387c41f1d591b9e38787c90d9600d21d8c3b108e1079e211834e81ab025c01a403d9a520354690817501aa348475e8d410a5a34a469c8533007a0d441a786b7080a04b46a1863d1a7e16dc30287c10f521c540f346db805a1b9a218c49107f9100e69f8d2919ee09641ff8239159d079e0af815b0056078c76b40d59a5203540f38ed91a7e003c67b82590472004c69f8d371a5e0f6420141e781aa34dc69c8533007a0d441a784051a522edc651835b1a5e3b6469f8ecd1d7a35042db81e70b160ecc675818d0046025c01a86cd0da61b4436587cb0e721e143e487b10eee1f1439786db086223cc04281db02da096c302860309aa11e42e848f380963ba2301c6031d560a7a45bc4a31c6d079e75e8d4119463b6469c80d51a6e00f41ad8d2f06a214cc1a784b51a523b741328d0f083a39e469c8d2901aa328c76c8ebd1dba096c299803d06a20d3c6a082651a1e107425a816d1a7a34dc1ad8d2f17722ed41d781e7011611c400c88b71c3e34ea45bcca319b2026c69f8d2907ee12542488cf704b208e447988b703a2017446c4edd9a8234f42948d3f0b6e34e469b803d06b634bc2998351069e101430287c50e721bac775841d1a1e00740128edc9dd7350469e85291a7214cc01e8351069e101469f85b70c0a1eec3e487291a6e0d6c69784b51cf234e401e83510a660d3c25a8bb9176a0ebc238818d053a08b411c8cf701ee0fdc0624ed99db234e2774c01919b139e61da845906fe39e471840078a52001a773c31702413af675e8d3881ab035469c4ee18f921b6a389c10501b51b7e0f0815d0e261efc36f8ee5010a012c7704d3b8b5234ea772c0951dc3003466c479781160122398c7dd0e620b02003c5530c0a1ef43e287cb0e721e5c37584e7000e034a76fc54d09e93b561ee84329d8304b40bb8ec09d9312bc2694ec78a1615542c14e9399ee34a469f825904721b961ef8a74807b00f46518d390d9e0dcc0078ed90dc939ee30c828c880726641ffc3ff08ae100a35dc013001e34bc67b850504720f7c19b86bb0bad1b9667b8d291a7e096411c899483d71f24372403d9a7200f477081eb00323b7a26dc4db09aa09840af41eb8d9e3b240f5474d86fe0ed2386c12d1cf51ade13182611daa35020f5c6cf1a523af46a0874d03b61adc0f58d208d6f009c2968e9283d734a4299874d0e1a025c675816b03d6079c12d809b19b23b94687802500761b3436986d10d961f2c39c87850f921d243e2872f0dca3b1c35b4ee597722ed4771c27b05ad1d3675e8d411a52025c6758091011e0414687802504ca00ec36887850e5e087c14f470d9a8615242a7809b19b2192431e8d371a7e1c343b980190f961d346974ee18136336276eccf71da702a40694ed181ea0482767c53306de3a5235bcd370d6e00646974ead883611c2739c4b508e11d363a486b7864a026c66c833707b6005467b43198a620dbc35b403d9a7200f475684db09aa3af46a083191a423b4c01382631ce50c6675e83190e9a34a218cc5351d7a3b3c69d8edd1a6e00fc36986d10e721e143bb87c50e5e350429a831904b63b4218cc53509ee0c642a8836b1dbf350c697863d0a0a34fa76ecbb9176a0dbc321834f1a7e12d4209843b0a0a34bc7188e1f073211c276dc60909e93b3e2808eda850716fc16b427d84fa0a0c16b403d9a723ab401e476f86d615423a6c6451a7e193c69b85350ede343c3a68d2f06d60d3c76684b51d52270a3a6c0251d9d1aee35d874c9d9f3abc30380369d9306346944ead831a3b4a06ac6491a8500f669c80d51d9234dc7678d290c8a34fc76e8d21004e00f436686d30f961ce43a487771d593b7631c8d410a661dbc0ce8d0f0812257c1a489589d9f3b2469b803f0d9a1b4c36887cb0e721e143a487770e2e3b3c690812d004e3ab469f862b1cf63502756c5330e1a0dac69783251d591c361a78ecd0e193b3e7648d37007e1b4c39c87770a663b3c768c16b0a9e0d3c2028ed108653b6e69f8ed98c7a350a18cc319053d3b3e7648d371d7a350401f86d10f0a1cbc36987390f8a1ddc36687cb0e9214cc285825b053e0c642a8836b1a5e350c192833707b218f469f43198a66153c1a78319080a350c3018433086a128c23a8ece9daf34f41d98cea9d9704b40138e7b8a5a39ea75fc27902d5035669c80d51a423b4c0138ec91a6e14cc01e86cd0da2)) (q (ReplayFast.packedGroup 6 0x1e9e74b86b28f470fec23383a28f3f14543b1479d897e042a3cdc3891cb51e6628585508f2316cc676478f807a34ec3c2c5b30b5a352a3c1c3891ca51e061c489c08eff16cc2d88d488efb153431b86430b8a13d23bdc0851d3205723bcc18f02ea34923bbc6e300151dce2a0834e8ebb14cc1a7475b88f638f23acc0271d81136e01684da8e5b04ac39647558cb639123a9c65f1c9919ee33d83968e93380470740c38922030a077c0e301dd040e07281028cdf196c3374139825604e209fc12b027d04de0958136827b04ac09e40f181c603c2079c0e301e503b607180ec86630c941984333864a0cca19cc32506710406072810082b304b40ac415d825a05720adc12d02b51a1e32e86868d07197434146818cba1a023a2c65b1b9119ae32d866a8cdb196c33646858cba1a12380c7450e011bde3a286f68d771e4435d47398f221e3a39ac7910eb91b4e39c86d28d231e1434846e98f0a1ba2399c7ad0eb51cbe3d687528d731f4435c46b58fa21ad2392c7d10eb11b3e3ee86ce8e3b1f7439242238f52088a38cc7a90f810df63df837c8daf1f2c36b46ab8f921aaa273c79d09cd1c5e3cd84e68e1b1e6427344538f06114a375c77d08a51b7e3bf84528d9f1de422946bb8f02114a35cc77b08a50df63aa837c85831cd416046b58e660b02111c71d0445002e35a800a8d671acc00546ab8d56002a348c6b900151a3e27985808d17198c73f467d8cbe38ea33cc1891ca119de3308e3e8ceb14d43d145c58cc617122adc6610d15133e330868e88e7198434844358cca156a219c65f0cf1108632f8676883f197c33a410b81d2042a1fbc65f0cf90a7e1758dbc851f12ec36741e78a7a079a12fc6611c9507b624b8dd281ff0b2c1628288807b03fc14f825f051e34a401e818f007a07b407f825f0a82079c6a08525053e0d3c20c841f1a6d097e01e8d210a4e03fc14f83f7083234dc12f841f8026003c6978cf708070d6439743f79d5a07b614f800f03d90a3e0cd8e8683db0a7c1b88d37051e34842a081ed007a0db4697835119ee0f6c1fb87490f961dcc2198405083e34dc6978cf707b603fc14f803d0a4a148c6a08d3d159e10d414285a3080616ec313441f807a03fc397816f1d0e063c694428f853e003c147415f8a4e04b438b815e851f0d4401e829f06da34bc29383711a6e33dc0bc872e84bf05e401e41ed8692096c06e80ff9a1e00f407f80291cf103fe14f800f007a097c694829f083e34dc1478d411a1e099429281ed0a8203fc1a8834f080a33dc05480d30dd61ce43e286050b6e38b220fc29f04be03fc01e83591945106e22c83b484bf07b414f803d176a2ee43bb8ebc83db343c690803d1cf200f40bc829f005a149c09686de81ff1c3469b8d0f053e00f469480ff1a4204b4293817d04c23a3c38c87390f4e393c65140ff807a34a40c7870d1a6e343c14f80ff0812099421087390dd63b4c0078cf681ff00f4694818f0a821c3469b8d0f1a821aec1a78611083e106c30c89cb1bf2269412f879f0116350c75e8ceb1a1e2ee45da8bb70b1607b41d6810b08e2250423980ff1c6e133c4e3479f853e00f44518ee50026003c6758d2f19ee07bc39785231a791aee6a0829f06da34bc6948d430c5234fc01e84fd064a063c14f879f0a8a137435d479f8e1a34dc3d087cb0e923aba386ceb7007a0a7c1478d410a4a388c6878d290e1a348414f828f1a82099401e85251c46063c2a2879f0f921eec7518e2d9c6634fa147c371082e0a3a6e3c30b1b8d1dde0cd8e6f0a7607a40f687769c470a7c01e84fd1947004c6974acf833614fa3bbc16b04e60b5a3b1c37f074d1cbe7278de107ed1c360be870d0e2f399c2a2471387c21b463c486b78fa21d8a1fbc32509fa3a921f7c3f707dd10862928420866f0c9419b46ad825a057a301c093007110d61428e8288431e9c3e28e2e853f0a7c6518acf0e2610d4687841d0846108401e8d410a4a0d940c88bb9176a180c39c86d3007e024404b8ceb020a350c1d783211c59180e01e87a71d2510d601e83650322009401d803d06ca064475f429f99462b3c3898405007a0d940c88543176e34a40d686d11a1e108c6a0829f1be2348401386b70e1a1c6439c8434853f00f42028d290da2343c2118d410a4a0d940c88bb704b61ab414f84350e721b4c10f803e886b149435687770f8a10cc21a85ab08ea180a368c03d06ca064401286d11a4204b429386b71d22057a368c025007a0d940c88df10076096c01e840506ca06445db86d30da21ce43c287770f8a1cbc21984350b5611d430186191a811c4e01e8ca3159e0d940c887170e263a747508d0f1d0e388a750ce9d007a0d940c88ea11c4734847488e2300793a866f882791a8210244af47138e2e00f46518acf06ca109c0c88543034e15041a783751d42343c75887390da61c4c01f4eb19d7200f2750ceb11d413afe36987391d731e9c75c8d410a4a3a4e2a284fb1d253ac6012803d06ca064401d86d30e721ddc75c8d4108123b54749cd3f0c82350a38bc03d159e109c2a18e9306ea007438b4e798b563b5a711c5ab1cf23b5a38bc03d0a862b3c65181ad06ca388c38b802700463484675854102d207bc75e4717807a06445dc8bb500761b443c287170b5634f429c83b319d639e46908df102d20a0413d8e9f83d20b5a711cca319ee) (ReplayFast.packedGroup 6 0x53c5f38c050a6a0a9c0b5438798462e241c386cd1be61f0463e86431712308c62d8f41176d0e1e04d83871e923d4c62d4e238306399c3858e9b1c4a2e761ab8c40826f2d3400f8013003a2db45e18b231712060c04d8137070e316c7a48b9d006a009c7118be69ea73b3c5ce4f49804a00d21c3ce2506c2310209bcb4d03061b343ba813b1c5a04dc2838c6b180a191463e400185a20754000838705a207540008f531e913d8e025809500c13d4e0e482d103aa11bc22e83a71ea62c5a1c3cf4908de117400983a9002607241c34f4988de1174580801300220ea45b68386800300047a44f5d813e2d1206ace2d0e163a6c1d980d516c500067ae8f630306140c6a0870b1d361c1c36c809b039200d4000802300c20e2c7b2c3b316c53d8e0e482d103aa11bc22e8f63003e0ea41c3c38712e13d8e2d8803c9ec3143c2a84f5f9602027458b4f5d8b5216c46224f5b813e026c5a24f5984ee03627abcc2706ae31127aac4a51e553d4e1c589709ea32fe41288f4f846a25a27a6c36318253cf620b828a96db2db479e8b4c96db07140e48bc296b72d6c0f281e117d12d6e237846508ba11ac5ad81e316d93d2e5eb81e116c13d262d88b449e8f0bcc18d43879e8e0e2c1c38b429e8f2d141c68c129e8b3d140b8818316193d165d4817716113d0e7a1818502f22ea27a1cbbf02e22f8a7a0c38918813cfe2d58b509e7b071c59d475389261d4a79dc05d01e13ce628a851307f11cfe25c861901ae1092393c2ef04da0c6c393873e8be7128c32e80e308f61ae22f1c5e30be613d279bc47b00ad3cd623d80571bda131a799c47b00ae3cc66f684c89e5f0074796c06f01f51186233846108493cae0818f299c1a131a02bc2e700ae03c251fc4a3094a28fa793c37f07513c961ab8355199936166be8cbd06c63612791c4950d423c862f384329dd3196c7744f1f893637d278ec5430ca93c6e2d181f49e330c4c0fcc611096e133a0fac1f9058a07d278bc611051d1d5623b8ec10ea93c560b0828c9dd33ba43364f1382c23c4607f81f29e1f1a846fa4f0d862611ca782c48d1e093c2e0f3877305113bde77b87d29e131644783c30109561a12766c0af1d993c163528df49d6713c47594f03890619b22e0c5c10455385603b8e149e03145c0a74eff872a113c2614efd89061d5277dc6a11df317a42194ef78eca0f9277ac69109cd3bce17a86829de30b942e7866a9ddf06d404585a3062607da776c5910d093bae11282549dd31aec3eb4ee58bf2031c1464edd87fa119c1d34e919d220e3a37ec7270df93b663ed86849daf0bac243855d0cd93b560a082529da70d3427a4ecd8b8e0952761c15304dd3b063eb873909853afe03581d49d7b022c3f04eb986021a0c75bcdb302053ac62ae83949d5b0b2c0e94ea5879a0fe2751c2c503a503ce02e80f29d430c140fb43eb87d611c274fc5ff0d0503ce19680f31d273a4c1c94e9d87620e3a74cce93072103ce170847d00ba02dc0794e97810e07da749c7330de51db63b687e29d231cd43eb4e8f8a36053a741c7d50e660e5273fc1d11cf306dc2bf4e73803a0fe2737c0c70bf20a2a736c16103e1399e2848d409c9b06047264e5386e61d726a5cdd3046e352a06ac02301a9394669f8705007d39366e98de71d5d392e6a0809b1cd5391604d8e6b1c5938fe25884ce8f830f7c3e04e3d86b6348209bc235026d38de0c18507047638da3b7c50f0edd16fe2df822a9c7709dc0b54e37827a1c2c719ce9b006938be3b5840c9c5b13fc6a046038046180a712c09b007d388e20c83690ee5105620a841308e1383e2848d209a730e541d8c7330dbd0ebe1d783b08a5714ac69c4dd3846e374a700c5091cb5374e283813c8f3714243cd4dc9870210d26dec5330aa13536112828a9a97389414e4d498a8205a2355c6ab0daa01826a1c0a3009135060e2813a9a7f08d409e46ad805a09843564d3d88aa109269bc52f0aa134ce1e68e729a5f12443b14d298a12348411a8d258e9e1af409e4d2187b60cda150ce250541343e07a812299f3142409d8de7066d33de0e288989503226c45081fd113123d636c86b28f9712d43a6479185260a341308a808757009c0bf803a874b0e9422c83aa8f1f150404581688eff07bc736477b861a0a2a36bc5db09e909ce3bd827306e61e3a1b8c30306450db626386b90f1109d6112825084e71e3c1b8836d0dae15040cd81691be209cc13a803d0b661e145e08bbf1d3d0db63c7803d0f221e3c02186d70f9637c42a0816906161e3c1b6803d001e1efc6998cf901320f6c47a8cf91a660f6c01e80990dae229c3bf85eb0bba07dc676c1b909e923d667c8d2b1a9a0ffc12c88f499d7117c23383b48f2316cc3c84cdb881222a23bfcd3319f20f6c45383ff0bd6177473a85550efd328e25e810a91eb08e447a479186e20dcc6a246d78dae1dee01e878f06e61e4236bc78f007a1b5c1b985b31a491b5e01e878f06a20dcc1b6800d013216cc0f0802b1a66336c0258389010a1b746f986d71cb6018426a82110ef52ee62608124976f0f6c1994bb586fe0e82567c0eb0fbb130409147d18d9e1bb23e5c0450f1d1f2627e815e8f8b0dfc72447c18a0a0cda3c7c75d0f1d1efe2d9803c8f771d0c35647ad897a0c3408547a983c205723d3c7a701091dee0f0877a8ef31de469581791a3d))) (q (q (ReplayFast.packedGroup 6 0x2cbc1c48409121d1e06070878111e619243cd8b1b162e0d4c58a48f381c21e045998c3306ae31423cdc79b18320d5c61c479b86b60d8460947818f020dbc163879b0646117423284d301ce03a4092479b961a1e041b780e10f362d045a18b47031a23cc3668df31d5e18f45a9479b961a1e041b780e10f36304c5fc8c39031a23cc3668df31d5e18f4624479b961a1e041b780e10f3623f62d68c268f371e6c47cc5ad18bd1e6e1c485ad1812063447986cd1be61e6c5db8bc700362e3246fc1d10b091e0658680350cea038416881d116ae237c237845d074623cc366877511f2161c3c0803c91f32ec40e2896e91bf2d14291c5ad16a106fe2558eb881c300d423782d108ca007c1b5801d03a21dcc1da8b0d1eb6148c07081bf11be25bc0e2803d0b5a2f1a46fc2cd04a22cec59b8b41046a26520dfc46508d6067474386390849038600e836b003e119416383190d26193c07480770a82038407382cd04a21eec0b6808b118e22f446e88f1121623e417182210cba0c0425581030df61ad40df81c11675148e01a82d1003e07445868f5b003a148c5a28b3b166e0d845a38ecf1672009471b864316a5148e232846f06d60ed43b9801d003e0b34291803d1702071446f8ec51ea1237e46f846508d62e5c21280251c6e18ac62448df9d9e2e5c0128e370c863122291c01d003e0b341b085231bf235240ce82510f762eec5c18bfd038a3d3a3ddc2c7059a0c64767828a8a47007c04585ad19ee2f1a01ac035162e2b043dd8351006a2c0458b809d0a4614cc6418e4b1cb11eee3dd8035162e2c0429185330002142c237845d08d62cfc2aa88df003e0e8c58a801b1906160c1c48b0506de050c58d83fb1525237e0008523167e155401a8b01162e0274285846f05a211740e888fd11bd2cfe01a8b0d962e2b062d68b268f7700d45868b171602148c299800108de0b44163845d08d605d47a28b11003e006c32783a3162a2c141fd8b1b07120f6c13581f3164e078c560426b8a160b34235855509ea191431c85c4806b148c237845d08d600d40bb818d1e8a2cfc5ed8bd3003e006c32783a317ae0fec5bc8bdf07120f6c4e640359eb6148c29980010a1611bc22e8035167e009c13587bb07462d0c01c86cd0d9637cc3a1852b16a21554641857f06de2d1c75784f50bb62d4a3ddc26b006a2cfc0138f5b1c962d4401c8e710a5509ae01a8b3f168a3d6c1ab8b431c961b9c5a840359eb6148c2998be9190e007c01a8bdb17520d845ef801d1d9e2de45c980251c6e190c5f540359eb62fa42918533190e392c0138e45188a0d8462f83191d9e00d46428b9f0d9614b413587ba9c970b4400f81d10a4614cc16383b30ede029c0f881a3056a2a02722cf5b0dcd321e1a88f5b08de11741d18c831eae1b9c6434e238b5a304a643cbdb06ae2f5a373c0270dce14aa641c0010a160b442aa85831c1615425f4cf5b0a4614cc000850b08de1174166846b190e0e8c5f485550afe13d42ed85c50c6210ca5f4ce2300362fa401380390d9a1b2c6f987430a5631146138b8d07121f045db8c830c86317a711ce2317b62f5c5d48e2d9cce38966f3879a9c47009c01c86cd0d961dd43a1852b178e399c6134c879eb6148c168801f06d6074447e8c87004e2fa2643cc8717d32f6c2d68be8990f00e43658743003e14ac5e381c51c96294c28381a30c8a320a47ec36b0a660ecc3b780a703460ad447e452381aa0b445a48b1f187a2f8c04d81770b5a31bc2918c1f003e07445df81a7038a323c46745238b5a31bc013817701360e241ab80390d9a1b2c6f987431cb613543ac852297333d645cc48fd9b8223f25abc183031a2eb2383c2a704a9161e0c18e668a470ecc5b340d580022d5c2aa852306a20b44166846b16ca145400f81d101aa2c045848b17038a0614716835f0e0e2c6c36c8539076634ec58184171ec60e1427a83470b0e17842e240d58a462d9400f8b5703220d8c5a280d500792d965b2835d1e992d9658b835516292d5e2918e2306c62e72301c05d11ad148e643846f08ba2d9400f83a30002145c5f88f5b0322148c71285550afe391430186cd1be62d5c2d98c1318a21f043388c489c8b16cc61c4e258b662e762d58c4496cb2fc429187bf1c4a064472285ab0046317c1d98b6496af007c00d8b810f062df2301c603007200945ce8b569c4b064472285ab004600945ce8b9f16af0ecc5ab4e238b562c9a647c3b3014d31ee0c28e2c8a47148c5f88c7b0b66304a63dcc7b190f16cc5a24c7b98f6007c3df4c7b832238b42d5870b1d3631ea291c00117e2064464386cd1d3637cc3d285231c9d321e5f881910b5631ee2d98b45188a180c7b24bf18b662c5a479c03f1c4a3d72291c5270a4a148c27e85b31d5e396c1c28c490a262fc464288f3191d2fc628985bb0c52321c5f88c6b8aaa39d25f3c5250a892e76074841901b52db60a581d095270f6c54948df8746160a1c3c50b059a11ac2aa877d0aa1053e1318a6e826f02741c488de800300040a78b2300220b440ea813718462d345b68c4108ba11bc1d4838912e1053e00082d103aa04dc6118b4d1c462f0c00d814f18d60e1c1d985ab18f50e1e00082d103aa04dc6118b4d1c462f0c00d814f18d60d740c88b6b0c061b346f987831881053e6118e231786053c5ce8386829f14440b78177031a) (ReplayFast.packedGroup 6 0xc401a8017002a2dd400c8b7d0a1200bc459800108de039c232803f0d9a37cc3ba8e0102760e140de8ec701a601d2479cc13170200f45fc8d2918712366299846f08ca0b3418c8ecf06de0e1c32783b504a21eec6fc808b1146027c5c0803d189a2e5c5fc88bd846a099456641eb806200bc2998035002e005400c88b3000211bc073846517ae2de45d4850917b6027c01f86cd1be61dd46908337027a2f7c05b836f070e22f4069c0a1076900c60178035002e005400c88d9006200bc01a8017002a006445983570f362e0401e8ecf0c9e14245cb8bf91e921c1469f403186ae22cc5c0803106ae0d443ae84050f3600f418c8ecf0a1231345cb80a90c9e2fe469f82650e0607ac06948d9806a006446c809f1825236601a801700322ec400a8b7d005e1e6c7678b95004a38dc3218c28805f00bc01a88d900322d9446c80350032307c1ab8c3c91b3236401a88f3002e2efa479c03511ea23645f188b3004e006460f88f300721b343ba8df3005e039c0998509034e0cdc09e8015170a02dc48d48f591b200d400c8c1f116603a400a8017170a2efc28488f31ca223d46008025173123d646c80350032307c00b8bbf0a1200545c288b3007239443668c011be61f046908c730c8e315a479c09f187923662d9803511b2006460948d98b6623645ce83b3012e2d8a46cc035002a16cc5c088b3006a005c2d98001007e1b346f9877511b21f045ce8555007a31243968513037a160a46cc38511b20e7c609468988d61a24358446b88ca0b1c166846b0b8a19c426748d989fa396a344c5550d11235e6ff866c916722cc46b88cf0322060c5df48d791661e5c01a8b1f002e061458448b39166233e00b803491671e5c4598b0903022c443258b329167060c5ab864b179d22c61ed89a88f2f003401a4001800231023c1c2d101ce01d43bbc01703a500060008b4d00321ddc5e18c230a121e0c5b58001169a1e5c048800d16460d5c01188b100721b346f980151712394471e87c1180a316c3238c7c91631ddc0c18bc28f2f1ddc0008b4d05a21e060e987808f0b1424735813a8f071ddc0008b4d05a2074c050878188de039c22e807500320e823bbc001002e2d32000c0510001181e25581028a47121c175866c866736dc18d419b97e22c7a09bc7770175011607380e9024500d601a80010666181c0228137187a067c2914137806a00440228b450666181c09b877f16c6025401a8013182600042aa846f08ba0e8c16880e708d607443c1803d030a295400788b114a60cb42c18a570a26100209bc0350666004c0228b4508de11741d182d10336065c0e88783007a2fe407382cd001e01045c0825112e208d4500805911b10116237845d006a0ccc00983a305a2039c3c2809d0f2e067c0cb81d100820114467813706aa1e0444c4137983e2efc0e281368f2f16cc000833308de117401a80130746181c291878505a2307c1c4801103a22efc0e289708f0b0ccc30380010f0a16cc2918b488f0b00d4199819f11e5181e30387851e7e2d223c2c0350666004c3038785032e235c16881d108de11741d1809d032e004c0738041008a233c459813706aa1e5a3c2c6070f0a235e62285ab18791e1601a8011006a0ccc303878508de117400983a305a20b1c0e88d4903ee23cc459808b026d22ce7118c268f0b00443c287828f2f07145df478591e607143c24607806a0ccc16882c7033e14d40b4860703ed1e0e5a281c500791e064598b428c0f0dcc3cb43338666161c19980a300690cce168878103a20ccc01a800111ea181c5ad88d711f223f463d870b1c3a004c3c18f4a91fb2d9c0f08be291f32ea40f08b5891af3b1c0098e588c0f0ccc47a809d058e0b440f8878103a200d4000846f08ba004c1d188f911fa3d0c30381c517620d545df46078c0e235a47ec46f08ca23f247cc33311ea027416382d103e21e040e88035000211bc073846508ba0e8c47c8f4311fb3b1c1da48f99162233c0208a6491eb0b443c081d1066600d4000846f08ca11741da8013074623d2469c6950865233e48288bd00ba2372458c045008622c4469805d119d23d676388f38b662d22459c1c517611e060088034866700d4008833317b62d1401a82d1058e074401e81c502e2028c0f88b6303c2181e0208a4e86672d142c38b63012a0cca2c3c2d1058e03a404783b303e50cce5ed8b45006a0b4416381f116c6078400881d1007a071446b412b846e2942070c08b014d03563038332806b03540708c3d006a16b4637403581aa038458f8f5b187a2d2401a800108de117409583a3183e0e242c38bbf0f021dfc05388a48f03155428b81430b05161e1ab8e250b0d04ae000855501aa03845a482d10a2a007c0e88bbf025607142c1801d170a2c7c7ad8b4901ce0e141a183b3014e2d9c47088b30fda008c0258f63016623d2070c03500020b44166846b0a1603842aa8e750a4606640e885830b02396419f87730c1614fe2ed85c48a47142c2aa8e750a8211bc22e82cd08d637c43b7860d074617142ed857e81c300d423782d108ca0b1c22e846b01c20e8c3c0819d1d0e3524327853f03ee10943c788f31eb6148c61c8b9719b63132291c8fd08ca11ac21288f90a4616b4642452392160e24291490b921e10242d68b9e91e71194235842508de11741d18b01162e2c545838f5f1636)) (q (ReplayFast.packedGroup 6 0x349a708c6c50d99383e0a580bd04a137fe10f89ba9b9b00340e84dc9811a07c269fc1b503e2377403b858b1a7e181a3c7c14d0f1d343e1288d0f1b9d36de00782589b6716445ca8d3f9b663c1a692c6130f3534861ec8d6699ef129c59b4ced8122049a66dc06d03a1321e30c8c8581ae0a2a5c1c4951705320e241838b0cd931f60398bba98e702440944c45844a2fe46e38663188931be2488edc98bf26b414c896098b712fc18a8e10989b0b7c3354c498c4a1a4a622c2251b8e0c2c3328b44870f2f6c1c38258988305040ec4c338bda052412c4af7877e2bda0dcc1b9086930b60a38250985301440784c2785ba0e72611cb6b0fc9307e6d9810098332c1473781009827115c23383a898132d5c54a4beb85ea2faa602cf071c2a181a5cec5a317393006161825097fb19940db82d697f305342f6825297eb162c5f8c0770f952e562558b9497d71f343ec8be9921e2daa5f1c5f91e392f7e3098bb096fb01cc5be4bdb829a17b412c4bd7890e19b25e9c2fd02052f0e24382eb178603ba5e7cd5d1a3209846b64bc9817a3cb25e3c07d05fa2d9a5e1cddb053d2e362488b8c977f0b2c12381d0977712643b14bb780a21b325d8c4bb099d2eb61658252975311fc3364227844e17125cfc253003609525cec3131c1110d61c1843496b7124419d8b5b07f116ee17484870b762d325bec49901f5188e3118b7c973305ac0f941bb870206ea5cbcced05ad2e5603e810296872d0c12b4b9385ae06dc27a4b8d86760e82121c24305ad2e2625f83150d252e1623f85670cd92e0e06080fa9703167c27a4b7d8c3a13d25bcc1b71b912d262228b4896eb184c1474b6b8d8e0c6a5b3c4a902052d96039876296c701cc0ea4b61819e12a40804b5b88ce0e825acc0c100e603ea5abc5651e052d4e22280c116912d460a481ac969b121c02b433d867a147a5a4c33b07fd2d1e3a284871bb6015a5a2c4f51682059c1444b438596075a5a0c60d0c2e13d23bdc2250ef52cfe0a081ac967712d41da4b39836a074a45bc65d116d1b9e0bb86e682bb0d640ae47078bde1c1a549c51915252cde17f8eec8f3f0dfc3cf47bb89421eea27dc4fb17cd0eae1b283aa8f5300ac3d442238262088a0d9c12f03650df6193837c961b0b9c5864b0589562c12566c2fb15992cce257874c91e712bc47946cd85d61b32365c4bb0d952cbe2458762965711fc778476f8a661dba593c35b1d5d242e25e890a9647126c2194b15860236d43ed84ab160a04042fc80c708492c4623b83bb09912c362428f3a961302fc07d4707844a03043834b0789561f346da87db020607947834b0586021a0a581c2eb090e1bbc6dc80ef1d9a0a7a580c1611d152b362538e9e958312c418784ce95270d1c24c8f2e9403120402b490f895636d43ed810104ca1a0a1cec4850739242e188808d021523f625184c68f3f1e7c1d148f981ce019c6e3845b01f523d6250847b098d1eb606b87ac91e7122c26944118822040246cc3b508b2134a09bc04b026d1f86252865d099222dc3c3858b1b6a1f8403b8102917b0dfc24b857d074d1f2626387c19c6a1a0a3ddc4291b991e761858e6c8f3712fc18a84ce8f2f17a4210478f9d5a094a3acc2b302823ab476a46cd890e03c2365c59d0c1e156a344c0f10b771bdc3ec866c8b0f15f433e44d58b2e13d2237c4c1024d11963648102873b016407843878bbe13d21b7c60f1db50ae618a879c833b0e641ce84708337144c635417d85760ae436f415f89220dfc699415d82fa1f22018c33b06e900be130815e800300040ae819b005e11bc2328031076900be1b7802f0f2e2c6c58b819b006a006458a835302ba2c0c04c88b3002e00545848b051a520674588419b8f2e00bc0cd415d88ba161c22e815d0f2e00bc593836f163600d44598b170032005400b8b15160a2c241a98509070e2cac2d58b1f0c7a2cca22ec0a1006900fe284803e86df1e5c017845d06de066a22ec45d005e00d400c84d516ca2c7a26ac035002a005c18c8b2f16122c147678b07059a193c58887bb04a2099411a899088bb00bc01a82cd08ba2c7c7678b0706322cbc3278017002a2c443dd8b09160a094445e445d805e2fc21c3c7c1047634920f5c5090275057607481ef011d00fe72d8de7027500c6299803505a20b1c0f583b303e100be01a802f000211bc23285330062054401f836f070e0ed40508586807f009c2998017002a0064000850b11661e6c01f815d16ea2e0404f80390f0a1b3436581bd1be61d0c700852b070a3b1c5c6415d80321e6c01380171166000401d86cd0d9637cc3a1852b08ba027c0ae8e3d1cb62eec62f83850f0a06f4763415d802e22cc00084d50a1205745e381db03d5117601e8e0f187107ae285845d0aaa13d42d2868901a715fc0388580807f1e6c01388b300022df45d88c13013e00ec3738e370d96309c61487430aaa13d42dd8c2d0a5a1d641d98b60806307ac018802f006a005c00a80191166000446c803f013e23cc3258c50807f00040178035002a005c01881eb11b2006445980d3033a23d401f86cd1be61dd43c78bf51c1e2eb23c7c0350032005c3c78bb10f822f2431e8bce8f1f22cc3c78dd3185218f461948f598322eec5fe85091ca11e3e2848d3e84d7227405b8892833b14cc459800105a20b1c0ce826b1a9207dc3c7889681a7) (ReplayFast.packedGroup 6 0x27ca56dc5130bed2a263e68744847b279c7ab8eed047a2a22512c49500da2c2211ecef5047a2b6c59180e70cbe0c746d981b5060a0b5c38fcf970b7d08f677a8eed15b636cc18283230526043c7ca821d036a2a5c5128a8305ca2b7c110871f0f9a08f46044db395b6043c4c582ff1b652b6e10e8ada9f7f3edc07d468785f61a1a5cac2ff17293de67bc892e9d5312e47544ef59dda3bd27dec30b1ed13a3e7478f0108413e561818f949f7708841204eed82de3bb27dcc07716753ede00d81d09f6b12d458a423d80e62df40e880af026608f27d9c0e702bd3bb610f8eec9f63035c4854faf85be19b2776ceed19da3e1c7254f9786063e5a776ceed15b536ce4f38db313153eb66ef85551f213eae2ed84329ecb3d6437d4dc39eca370a7d4c5170afd090617182411ec53e3e3088f8e9f4f15740ec4f8586121a747c245c38b8608aa7d2c2951ebd3d9e1828f6695b72b6c4b04f8984520a2269fc161061634fa11fc221047d308e17a8c228e4f088439347e58fca1a1264bcf89013a027c64b4f8999ce026c6624727852a1c9a56dcadb18e53d462fb865097af0cb41b34adf9b6a1f6c6024adb925e3d447258adb060a3e4a56dc31d1f4a2f5c56f8adb1ebb0bac7ae4bd79f4a2f5c1718f8897af2f5c0a18b389f4b06d47d1c0711c151a062c5868097af1bdc3ec82e30aba2f5c4f24fa180e23752018c54f088a00c2343c4a70d0d3e7e2f381ec9ee3370c14f80af1ee13e763778f629f370b945ab4f999ec6376c59547e585d61f7c3f28b6b9eb22daa7cbc6a31f2b0aac1914f2189263c827c9c6a31f09090605b82409bcb050c03881d887db03a432f84bd092e0dfc23881ed0afa0fb40388de49f2313a42d24f8d9f1a277a7c7c43b1d513e360af89d09f1706741fc4f83892e3e0a7c4c39d13a13e1e1828f85856a0c8a7c1c5770bca107a624c30f189119f624b867d086615c42bb86d69f030c0c15483229eff14cc27a4f7d8bce107a7bdc6951a493de605b89d89eef153c0d54f11861605841548f770dfe1f8c5828f070bf2162c7884f7785520c042558607020201dc0638b0196021e727bac30f0c263dce34e84ce9ee3171c7624bdf861e2f7a580c2cb16013dbe18786130d3a2ec27acc2eb1eb1055e02881569edb1a7455047c785f617fc3e38acc84f709ec0f84f6b836a1ddc6ea468b845217743454f699b6a1f6c60c82cb18093d9e0da8dd90fbe1bec60245a78b4e19b2702ce0508ce39227b2c23b053d17ae2f586589ec70b8c24080b701dd3d7e177831a9bb30bac24386ef1b723762602c30118093d7671e8ddb16ad2d8617c8b609bb31b346ec866c9eb706d478ec3111e3935c637780ee8317062c6b84f598dde36e46e186fd84720a7a138c0cf095209c437e81009eaf0c744ce4723860a0c8a120c72304813d4e2f584f48bb306140c18cb28bab005c00a825089af176426b85d4970316645c04f51842e25da487c2fb121e1bb27a7c4ab060204027a6c301121d181e18086069e9712441d4846708013d2625f808d1e8b0dfc2d183b498bf317c4dd4f438b1601dc0fa4f419be207d2702c33b1c093cfe28985809847308c342441b88aa106a136c6fd04d93ade783830109563ada343c5ff0d0d2d1611285ed0bbe2d1219ac66506693cee2cd85a109e93cbe27785809b931f6c6e4865d05f203946da87db0c0e099c03b8731035e07da78ec08d1ccd0c7610b831c9e071244762426785f612ac582826702013bd610e821714b5399e0fb8e6703e1234e2f488d28d270c5425f869308460ae2358c49b1e3e1ac42aa825e9de317a434a8b229ddb043c4dd4bc989322f2276ec00f001a03ea616c0bd18593b6e1da83831da5321e1868c86818317bc24a80c0983312ac1808db50fb6306228dc2510a36095276ac55d0ec503060608ec485831bfc1604ecf88a20e3a766c16d034906ee0dd82d69d8f0c8c183812282af1574697415582ae055477a4ec5887636ea75cc4b902153ab6309828a9b7f36fc14f4cd78ad2335a751c05919a932161128c84874312441d0431d863a25da74fc6c50fc53a2e38d831a88230f2c25484109513087c10e8a8884930b2c12481d28d631e6c12f85370d613a1e0fb8c6b03e139c6751832299b3197c24d8b231e3e09341228cd901f539be00f8e6d80320742735c14b19b5188e0a58dcc870f12ec23984cf0b2e188a18ec387063a0c141888cec9c7b0bac1ce4dff831a06440bb8d529b93162c7834d0f85d6370a18ecdff070e0c741c38307058a0b0c0488d0f1c79089e1e8860b0bbe089a687c1411a1d307e18084ab183e3c1a1c3cdff0562392c0da8091070e37246e78e4580da048a6e4c3871c96024409180e7188a37c46e443879c96372472281b51b9e05040e98163011a381c2aa8015070d39167258dc901d206d472281f7188a399e29d816a9c8b02347254dc99b9239141518e4b1bba168c7334e459c963724191869d1c8a399e73389e69a7f0c0469f4e67935a39ac4a44e45844a0a247228e669cd70be469f4e67844a0a1a6e4ce4b036a372272dc32d1af138460288e108d130bac24386889ca32c4c0c78b209c97082c4c54e458c32036a71ec98b040625825acc49516b136ce6d989489c4b12ec36584d508e5388e2548301159a033c60f4e1585fa36ca123c24705ad349e6aa8cb1030e)))) (q (q (q (ReplayFast.packedGroup 6 0x153428785110a9618e429886370c620ce420f8eb5198e0d6c7528ca70c3205cc0b58d26883f18c431b841f204e0ce220fc3390a1e1444318841f030234d220fc41f154e159c2b290330a1e144427b86390c5618c41a987ce954f153428585110c7214c43188d6302d618647294339a06618c431b86391ade143c19c8d66883f086c20f82a113792a8e01e8d6b153b08ec67f441fa0660a84287850b0a2218e431586370c621e5c7be8eed1f06107c246821b04222a745528aa7154610bc1968d811aca08dc69850338a96142c2a682a11366082410a821b14ca3dac5295031885223d2813c511204d3f460f38df11a3609846b04d219a4235da779c4a31fa23bca738cd6f06730d4c6b642a18c6218ac31c85110a160a8419c8e70a05312942648e35160939c67388421042225e2813c1811a8d3ad68188cbc9d4b3a94653817319693a963b98d2691ab119c22c83f888bf117c26943398c6218e4288850b05423a9431886370c7240a431584f70a961444285850f0a9a0a8419c88d48f83128c3e043398ace0ce48168eb512de25dc216842f12ea409c4b943398ace0e140248e71206622642b38033197a329c65a8cd107b208dc19c50338ace25ba818cd35030e359a814c50b0a2218e431890290ace159473889708f9f00f46be8d9f20560f6419cc7cf067140be1e083c7120940ae01e8d9f046e35b2814c2a10a16144431c86311d49358e6b98d5102e6358a752cd730302354273bc7730c3237c246ac2a10a2218e431b863111a9331e6b78d47030e332246acd47030235ba150c54d0a16144431c862b0c6e18c4814902b11e618c431b862b0c72152c288850b0a1e1534814902b062e13dc1508e770ace235466383171cee159c46a8e7114a6295c21684911d4a296246ac23d14b62354816c06b03b10a861c28d831b5640b42e78d6f1a8e0c5c150813ca05b351c6d58d6f1ba6379e6f38338a057256c2b283171cef36bc6b98d51046e0a846e944d79cee135a814c54d0c56142c318842112c53ad62458eb509a5409e2488ea4a04b1a94219448f891e03ea6ddc489086e36ea811c487098637ac14f50218d4637d27bcc6951ef1407e3518f208d1b0c4c346501d88f6224a2f8c5770be20fda80dc43d02453bde59585cf1ded406617180eea02f0bfc3e44e09862238225a9c5ef16a52aa616e8aa88373166c0dc501585a200042ae81d48fc30c043f04ee985be3ba23c8c0c70f211df62a4877c91af11e446b5013936610bc4db4e8b85ba3a2a3c7c50d0f1d2c1e1788b069db3128c76c84c6a023272c21689e295730bd417882ef1571403e25e80890e9940364ae8cc7885e256265cccb906aa331a805c2e701e140263778ff095530b9c5544e8b9d1603c272fc4a3094a12845254a2980fa28a2466c4a3094a233272ec4a51cbd36c66ed8efc992b1bbc58186cd059636c2649c2f31cb92f4e03e8bd2812f025c04a80991929027604f809d1925383670684c8a00f150427a4fef820602642644fed9fda228a7f4cfef114532b67f48cc702f232b2802c4e9069d400e233845907f93f467e887e28f831f042644ed99db21e1a800c4c71bde103a7ffcdf90f5a1dca7fec47708ea27327fdc171030632aa7fcc49b07ed3fde17a88b69feb0b2c1128b9895530bac5544d7986ba35e27f9c07116860e92728ce51031a06446014ff185ba03c27f7c42f114d3fb621688a8921b11dc23a890c9fd7143428882529fd305dc0c88d5e828f051c00e82589fcf26dc21489b89fcb276c21489e09fc711e423a89da942711ec23b847514252d0e00f8b429bff023409145e38bc60fda3e4c4a30f9132ce6ff8cb302f2063c6544cb39bfe32bc0ba8cb29fc3190412b4a1786020be44d8491188f211ec23b8a1687e311e423b891087d70fc41f54a1b88f211ec23a8a1a9fbf1bbc5864fdd8a2a0d1a555c00f04ad1876187861d1f110e361c68aaa9c1b38340804f29894a3ca40804fdb8942131a5a1c019003a2d0a7ecc34f09e20f4a7ebc4c102513f5623c8c4c9fa711e423b8ae89fa31ce42644ab785fa0be455b4fcf894a0bcc2324a2985fa3d52462c8c503fe28a2761c2f71d852bce23c847708ea2bca7e6c067024d3cae25282f31e5533b62608cec9f971ce42254fc9840e084c4b34fc589421032602c7db1b6a06d41858c049ea7115c2e24e699ec639a45b045dd8bba3d4a7c0c37f00d6389a7bec4931ef93de6365867c84ff03a413f810a83bb3de47e48f951f8a07747c08305011606d47334fc983ba25827c6c01f1e02005c1d24f81840a262a7bcc1dd12c208444bb41dd9f0a0772584cb371bae2d5a0eec2b503b90bb6089894883bb3e047e28f8d133a279c19183050226046458489491f92161c4c589ad0442197419182ed125e27441718f21090a3de407786ed1b6a1cc40ee86069f1b26740898323060a279c4f2894909563e3459b898a9f1b0b9416482c70fbe1f8c6dc86ff135a2d5c5958b611f1a27627e4c9771f8f08044c54fc5847a22aa7e1c161011607c27e0cdd70cd9392e02883a8847b08f45508e4a8e0b142c6ef413b80761c1409d4f5785520abc1154ef5855a058407f879c84ff09fc16b40938126339a619c2b3186517060a18cda84ff09fc2e04eed8af21794210427185f20a5c11082709b6717e4604c22105f209c2584c0e301ca) (ReplayFast.packedGroup 6 0x1c6e38d80ee9aa3089415182549a830bfc76c4d3585ea1f22698c7891b722caa693c3bd099134863518d1d85620c8a68dc48d09621a5c2694ce3877e338a68ac18502e2357a689c3051cc9344625684d281073b840414d0b9f961f5a681c6d107c533fe25b847099f312ec0cc4cf581163bd2677c4a505f2383266ec427098d311e6238d0e99a336c45864ccf8f12112a663c12f02621ad203ec2fd00f932c62438e910a45327602c8e9899371ccc1c74c7185ea0c6a623cddb0a452e8e2e380af1785140e02886888277140c09d45598aaa15640fb41e389d213bc2c1415b84c6078c0ad47cf8032007407d474b85d2159c23c866c8e8f15547c8857e8db31234812451d8db21d2c28e87470f9e30fa5c5c2eb1ba2148a598c5ad18e107ce598826303e51b663a585b30db11d2e3a585b117451d2e3a5874718da16cc5d1474b8e962e2a5f7ceaf1bc2393a5d1c6650cbe1d2c5f787471745306e2d88c6c97f730542d98c2097df3ea46214ba38b5e30fa5c5c6650cbe3ea2594c5af17151ece0bc818f17a91ebe6f784c48f2b2a3c54585cf14e505ee0bd8eca8e9711b422d801707451b663a3874a800b1ebc3d987950db2001403041f396522c3c16982c903e605e40f18a608c4f198c330853d0c4d2dbe6f88f3d0ee52c762d78c42954f1994331900694fb2c641af8b1c8f9f14e435647b598420d5c61f474f8c9a31623a5c51d0a7231c42d68c3e8e8f1444395c6650cc63dfa394c35d0075189e20b86268e1317fc6068bef04c22e8a369c6d318360d5461d46d386b20d7c60a46ad8b56311a28ec6650cc6147427a462b8b662fea2a7c5b3187515162d98c4a8a770eec2b288d68a5714bc29d81a68a0b0f6428285d68a4f149c2a2427b859609ea26ec8fd1c823d7a26bc591116d01f61e3807d09ad136e174856711ad135e252847908c9107e25288d6871340cc298855086a3123477d43318dde36e439c82a18eb60a7a0ccc3091ee505661bf8b6e8277071c0c1813a828f00dc31586370c620a840a3815903320cc40cf8d5c866318c40a386370661066631886370c5600dc1508147033205646be419986a2079c31886370542051c1c4819903420cc21c4c6310c6e18ac01b82a1028e05646cf41998c6218dc31580370542051c0ac8d9107b205bc0cc823709ae34620ccc6310c6e18ac01b82a1028e00f40acc16f06a20cc40d0819f03ce06641c48dab1a8e346c130802d1ba61c0c3a1852b02b236a40f083b319e90e261a98d891a6a34541308d4a8333355c1a98d60828f0a841a880370c7218ac31b863109b613740a38dab1ac2067c33a8cc91a8e079c20f809f004a007471b8d0a828f13741b0854f028e06840cc8cb0828f004c1b083511962329c3b98237028e00741c48c9b1b763a0226ec16f06a2367c6ae819f0cea331401e81e71ba6107c00c870b004a325c71944db8c6218dc315854f09ba136c00f8d4689b718c431b862b0a9e137426d83610ba3007c01e44db802618c431b862b0a9e137400f8ca689af098414e872909ae1d0c26d454f9b56367c1b0801319a1137601b86310c6e0d440f3841f04c20a840b78d4a89af1cac3948e7d0e86135a20fcd191a360d840098c9c87130f044ce4339827214c4331866509e90cc61988cbd19920d4c662433186620d841ad8d7c8663360c1ab8d90854304e429883510aa104f61c083a6806f04f401b86390c6218dc6b78013196a0d846b6413d8c6218e401b862b06d635dc00e801f04b2340c696823b132900de31c8631054232d401b809f1ad900de31886391ace18dc6b7862b1aee0a8465a8b270e9e1b4c09e83311aaa00dc0128d1303ce153c7554331804e05dc01c42a1827a18e431586311aee359c28286371ade348409c85311ada0a8466e838906621d3c35e833906e6154219cc16f0342350469642a18c6218e409e862b1aee359c28286371ade348409c82a11ae6005c6968eaf0e8e1d2c3a787430f6a1af419c816f0a9e067c67c8d55037a107c6ba852b005a079c356441f8e86377c33385d1076613743d48cee867314c41b98798854318c431c85b11ad904f631c86311ace18dc73841398672142c28886390c5618c4150872b0eea04e46b98d511ba636ba09cc6310c5618e427b85110a1e40cc19c841f05421cac3ba813d027234d209ec353027904e66b38d89046e071c09c42a183d60ce42a6850f0a22152c31c862b0a6218c4729861902d60a840f38d671b1234d468a87091aad0a8620f83392066144427b86390c5618c41a982a10e0604f601e902b02791ab668e8d131ba63442150d033083e0d4c3a185310a9a07ac729861902d6152c19c82a10c7218c4356470984c208dc14e46ad83ce357468c81e7005a2f3c53e820902b1135e2eb84dd0d59107e28586370c6236442d88da683d718c431b86390a9607ac6b783390a9a14443158d471b56352c12d8fd083d70ce4819854d0a1e142c288854b09ee18e4315863103d6107c3848cd1194e32d41ec823709ae374a384c6310c5618e427b854b0a22143c2a690330672142c0f58cbd083f0d6c69a8d891ace08dc09e8d4b0e061c2412d87430f6a174c26e81e71be2355c3568d1483d707ac667835b1b0d07ae0f5835b1ace362469a81e71a2a352c12d82611be2355a0f5c5670aca329c6688cbd07b2379c0f54339a066)) (q (ReplayFast.packedGroup 6 0x27c28e8bc1180608d40078b86813f14745e08c0303020b3c59081ad0276094c63a823714e61ed428e8bc1006e29440e2809e827714740d68b211782300c0c08c3f027e056c5f2813b148a31da0adcaa70a26306a09fc3610c7e316209dcbe50a3a2f04601818703ce2e6c13086291a9631d204fc019169500fe28e818503222c2a01cca7d06c60d9461d402f8a3a2c2c0e38b24804700bc0118039007e306c61f403f807216cc58e402d8a3a00fc0168bc4807f071c0e28b4e807300dc332865f0a2a160201bc51d05a639b2011c02f0a3a00fc5e08c3f184200dc0de803916420d5c04f81830f0a008c5b483b3166100e6169851d1b9900de017803f184230fc012813b005e00fc01280370c9a14745e081831642003c5c38c2108b611a462c83fb07b608445564037805e00fc6108c3f006e00945988c3f0c9a316428e8bc11c5a2d2c332845b0cbe19842348ddf1f5a161479f8f39070a31d400683d916422a2c04f81a7007207bc0118b68807f00dc012851d0b6600f40c28c150a3a00f4332865f027e2c641ae803f037a161479f8385189638046f987a109f618d4627403f86ba147401e86650cbe00fc39683850e1615fc70e851318962c9c3268c3a827f003428e82d308da116c32f83a311bd00de0178bfb005e009401b85af0b6230fa09dc3530e9d00de28e8c43178a31b40c283550c8231b428e86650cc6147c63f80370a4213d201bcbef0c9a3172017c64b004900b60e48b3c804b14745e88037004a061463c4025806e0e345c8802d1922009428e8bd108b6197c16784690a6619146468257047600bc61b840107be2b74395850b190204ec3278c68827716dc28385050f721af42b3813e806f056c63c803718d2193c0124037806e30dc09d835318a904ee0168c91006e04ec63c85330cca198c27a8c37084e116c234850d191a0fe41ec854d151504ee28e8bd1186e142401286630cbe14941ac8bef0806393c6468b910f4209346f98337002a0f5456d81ca806f00dc2998c790a5a00b401b85410a662fcc09d8013166900de0168c91005e31e428e8bd109fe00dc5f387a10eea004c59a872d02762fcc55385151d4904ee28e8bd1192231e427f8be70f4a3a6c1d540378a7a00be33286630a1e13d2016c0250526056c01b8c78804b14745e88c0f005a2cd40c3813b02ba31e427f817b0c4e079c6348ba706ca00940178bf3035a39da0bdc31902ba324463c8c0f0a3a2f440168b35030e2fcc0d4817b148a1c441ae8775186e19e400e8b908633057409d802d0a3a06b46f8415d82ba0ce4329850d0e5505760ae86371921057609d8c0f0a3a2f440168b35030e199416784690c8632346e987030e8605ec5f985350efa05aa09dc02d166a0c6463c815d154e14745e88c0f030e096c6a58c8d0a3230dc1ae8513190215043028ba7004a04ea302c1e71d2a195a18cc15d154e1504607851d17a200b459a818705920b3c286850f191a30dc6e9870b1c3a2c9c63483191d2a0a2a0aec2c9059e0a240f38286805b303c016815d0c0a14745e882370c863232302c15d005a14745e88c0f0302116c16784690c8632341298605001e004c5c88c3708021b92302c665059e11a43be415d98f2056e2d98c54805b31a40168bf302b6181429e815d154d18160168bf302b6051c0168bf302b631a429ecc790a5b0d7c62a415b954e1dcc231846902b6109409c8c790cb2144c2d78c8082b72a9c27b81e702b60576286865282b7303c648851d17a2060463c8be70f421dd463d867916aa00545c8402d82b62e9c0168c0f04c21994331852d0a7a057409c84f482bb31a4607866518f219640ae8ea7186d14b65d3815118d214745e88c0f0302118c2348c91084a10243ae81a50f21056e607815b0e2a1c640f38c910a5a098c32b86650cc61d7429984050c0a16dc646850d09e9056e28e8bd10302079c648852d02b61ea464483b316e5291616482cf0bf20a2472b438d8a3a2f440c1800f1669072e61b8c810a3a2f44169846d08b62d540eb83a903960e32518c2251b8e175480a4531859609420f5c53103d61542517cfe71375035628b8c6a8073035401c49f3945e27ca30ec61d170128be5228a31147602dc02e8cd693d727ac7b18a2e9f53266c818899c9f230bcc7944f7f8b560d9a7bec2251831390623d88fd1c823c527b9c3c708953cf604383111c0d3a5e1888e969e4b12c42ad4f1585ba31c277dc6a30b0d35361818d4c9dc3128c59b4ecb878e3ad617f84d69d5f0c146ee4ead80ce07426ccc4a31a4d19de34c86769aa71a8c3cb4d4d85463532653c3210359064e0c98189194d1de63bc8181030a05c46a94d939b3216ac6c94eab8a3a2ef45d983d917953a960e38c809d331afc3364e819ff600f2657c18302e206146574d1f9a3e05dc6504e71810e1eb2732c2b51d8d38de17d88b69c673f047834e0d8afe2ce26f3c4a5098937860358e169bb7407c0924dd188f63b626d8c3011db136be6cb85af1b3536ae7928d8481db01440764da985ce07240784da78a3a0b4c0e94d8985be2d5a6c3c2ad1e29360634e81269aef1a545ef4d75877640ba6b9c7330f1935be720831a9ad73f7c3c44d67862a07e26b2cdb516c1300660083229ac717a43518b229ac301a45c14d5f893201a407d437185460dc26abc49711a53556112830f1d59) (ReplayFast.packedGroup 6 0xb3c169851d0046094c128802d03a2006431f863d09fd00b6167851d04a20054167851d04a6171c12886650cbe0c14191863d1e7e17b40168507017a1412283c51d0cca198c0d2816309e91416057865f0a0a003c728450594ba2f0c4fc44ff801e0dd227ec2251462198c28e8da70336094a199c333020113ee2be8b6289bb196c23f86b889ab197c0af4463885a0f0c22541e583ca133a226c4a10311100e310861b09e9100623d88fc87f712bc212845709a50fd62528bd287cb126c05f8f2c87b7126c2be8b6487b3128c23a86bf16550ade30885db04d20ada1d5c4290796131436883e486ab06d41aa438d836a381c1aac1f11baa03540e8433989621a7c18484ce866f0b7438d8f1486331bbc6dc8f70859335cc1c742b7896e156a144c6ef1b72343c6e5866a850f12c424684cf03ca11ca134c59d09a9098e25d8e46849b10cc22a836f099d05fe27e802702fe1ca43d8852684773eac7768df503e715cc27a41e58a6e11346fa41e18c262b020e5c52f0f3107262aa853909e9071e2de83f50bed06a62e883a4831311d426341379a1e04dc366409f8956027a0bdc6ed0f9a05aa0a7c4871d16053c5c5416b8d9a148c0a7c0510aba2cba04fc3011b6a1f6c303868500ee162c599403b87961284207403989760e0c2cb83b4805f00ec3d884fa804b12dc308855a800b00142eb40238072008c3198024804705ac0a78023005e027c2a1851d034a05ec6a183b303120d8c35641898a3a150c0d282cf05920a240f98b1282f72f741b18d43161d05ae0a78023005e027c3d98039084e150c012851d05a60b2432f8661059e18cc31f828904a606940f8816b02f606245af84d103c229b45358a6914be2984531847905ca13720c4c51d059e094c0c4895482f70b4c16481f10a3a0b3c12984270cbe19845ea8bab17da2d7411b84d114e229e453d8a5f14ee0bd40f284791db105ae16982c903e214742a181a5059e094c14487b30d4e05ec0d48bd517562fb411b8a77078205aa0d4c51d059e094c32f8661031230345af826903c229b45358a6908f216ac76c41898a3a098c5e68c8b16e208dc0f08a5e82f7147416782530cbe19845378a85150e2a0c17285af02e5053e04f802f0a86008c28e81a5004600bc04f814e82e711e42518e98813f0094011802f013e00e20b5c65f0cc2297c53c8a7b14ee0bfc23c84d6827f0f2c095c47f1ded027e2a1851d05a60b2422d865f059e15045538e9516de18fc0d6800d0f3e07442c280130a3d00e604f802300722a9c28c802f0a8619540178023013e00e455385190a3a0b3c12985150ee604ac231865f0cc211a40f3813f15ae2b6430c8df912162ce451c8a9f162a0ba43e68efd15a60d045c28ad4827f2a9c28c8515027e151411b85af180d04fe28e85af1789027e017854f005e14743df802f004618ac01c87730a8204ac01785430046147433284630592197c33084690312027c0d68df11a922a3c548873f0c32288c32a8b15168a17743e68a7316562a2a04fc02f00722a9c0958023027e027c2a281891a52144c0078b28813f14741698c2b0a26027c0e381d312dd04fe28e82cf0b8e08dc1298994825700bc369802f00722a9c28a85af0255027e28c8513184900e6017809f007204fa0aecdd71609053e3d98958827f008c01787b30a86147404f8eba82771b1c7d2409f8026008c012802f013e14742a181a50f6604ec31486d30cc22a4416482cf050e29fc2318469084a1c24546413b80460b24167802f013e0a1c28e8543034a1ecc22d865f08d2094c1fc813b14fe1e546058bed04c22e8209dc6d3005d027e28e8543034a1ecc22d82cf08d2003c128801307f604ec0ad8a7503ce027a09dc00f08d2116c00983fb0a3a0b3c12882d308da198c32f85f70a26074c006802d075203ec5288a5714aa294c4fc832d016e2dfa095cc5d06be310a04fc2cf05920a2428e82531d5604ac09d83d918162fb404f8c8a82770b3c164828917fe2f8404f8c6282570b3c164828917ee2f64617809f82e6053a017c09f004a04fc3248663004a008c0ae863d0a3a1994169813b0e56143c28581d308d2116c1fc851d0cbe05ec017816b02562ef45e58bb306b61e520b5c46908b60fe432f8c0b02d61e52095c12b038e31746128c7f06b63932095ca5314a208dc615835b18c100be0bd851d16262c2c017812b165905ee28e817b16260604585417b8a3a060c0c68bae82d72ffc5fb835b1625057628e82cf0c7a094a0adc51d02b62ebc5e5823916ed056e5c7823704762dea09fc09f0046009433282d30cc60b2422d82cf08d2003409f80c70c92056c29a819f09ea05a4024816b001e143c2858feb01460fec0fb858b0ee6035c0ae82d30a3a0744330802d12f5057622d846d075203ec169851d03a2197c60f815d0dda1bdc3ed87d902f60adc2c48685094606a44f986a7155227ba0d4ca4305d228b20bdc65f02f606a45218745145906a632f8b57005a28ca0bdc9f116ae27d20aec45b01f60b4c28e81d1005a27ac513415b804a008c09f82c9059e056c318828882b7056c06c811500921534395415b8cbe198406c872b0a9a1aa40898048827f009432480250c6211a423184251ca504ee2a48ede813f008c012851d059e027c09d813f04a2003428e8bc105a62d2c0e881c512d104fe007809e8277))) (q (q (ReplayFast.packedGroup 6 0x157478748579092215632e882a90970d444304849890a039419483270d761b3c3f1875714863c1c415483186260a1a416c40d105a295c16f840d064a0c9c424882f10622d5c2b283b71d21212617980e5081a21242b2884b146621fa425c209042a103442485651096215c777821f0fe5212610a80e506520c9c77484ab043e082441e88490fe621fc42b8eef109521261928327076e32c241ec8550fe221d47778848905b0c94193883d107e20b41db8a52881b10343ff811514dd235616f848311a929a61df8a68896712cc2694a6f94de1f9a53cc6ef176d29b6536881a94ef08946434a6f843e29ba46ac5651d222d5a1e7c33b079e171c5ad88d50aba140c7244a758ffe04443fe4a7385ea0b7c19b855b0b2d29c62e3866d0aba2d6a537c815022e10343ff4a6d864a0c9c1df8a5294d71fbc33d87fa94d30c941938c27090a3272522c4471d911036223840d091a3b24350840c94870c9419385a90b5a0e3a337c7fd02361f9a1d8c3b1072113761948327090a016469c4031808e00c2220c2df1e8d10363378827081a110432d80e5148a137437d8a4313f1137622082f309ba0402522c827081a20ac522844089bb07841a48811019e2082220c441102a047c08e87e70ffa1374337c4a914a11376175847f0cb60394194832709ba1b3c37d86ed0f9a2f4c68780570d9a20241ee880500a21eac3374a6187ba0a7a220c81d14c2110440a8a638d3e20aa530c81514bf12ac32d80e506520c9c08f811d0ffa1f9c2438f5d0d9e05ec40d4a5d890615947744a33895628ca52bc487090620c252ac5650a45294e2b28cb0881b1034528c3491041291618080e51466290e24387fd1473046c4004a338cb60ca419386bb1dd21f8c2d48684881b209c20684870ffa047408d88d9902a200610f87e68dd712c434d84d2881b196c25480e506520c9c22986eb0d761c0436087e316c2103c2068811018e17e40f0882b0c0e01dc0f0882b088e2cdc78388090b1612bc6c388d910021a9c10d881494630ca43b8c0cf081e1dc43808b60945b03d47db45219a2a1482513c0fd01d637a213cc225054a30b213bc65504ee09e42304a2393e228166f6860493f70d3424a80e70692008c6998383017d27e619383290d711e8e1858f1287f30bac46b43cf89222f0c14f80af0fae38443d143a18922179c46a83f907420f3c4fac57109e927ce18582a91e2527c623b8d9893df0c8401649eb8612125c0f248fd8562407c06248df862637723f2c5a911ad1efe2ff8d348f730f1c79947b5932a249c05b89c28aaf144c2ab84f485070a0c2194181811204a20bac1750302327a3d9c61117111ec62ae868886bb36146d58d9706ba33123d4c06917751e9e2b28b8a8f4b128c3c747a1894a1e3a26bc2ff08f2135a3c8cdb502f51e3e1e384da8f0b11e47608b2a88e70c4c239477d9b6a1f6c7a78ee5160910de1e6843708491dde1888622828b051459c40bf8bba125405f8ec48eeb1a8c33e43f7892e0fda3a7c1ab00220692140c2811dc51996014804b0f4d17ae1e78158827304e42f541478ca6051c32c44b389660482167c0632029027618581b502b61d3c04e82ce89fb0bd425187e48337076400f83a4813b06d40ad806b00a202743a1879d03350e361dd8ff68337258c0cd856512b5066e344891a82b7369c332830b1c0e06d40f886631cea142c1c6815b014a39420adc30b0cc60e340288da71c0e06d40f8819b0aba147475684fd0e861e743ba801502b51dd653c868913f51d3e185822900c60e323a1c0630cbe0c2c0da90151c520e32396c4b70c221a5418984ce8e573ebc2d884c88e2b0a9c38a403b885200ea13dc2c304f5110624484408a0f124c2834729854e35522f8c4970be1078634d81e08e4f15d45bc471b8a3a2f020aac2eb1ee104b609681548e330b8c6e1471586162d12388c4b51db51c2e7ee8b428e130b64393470381ce3362372c2a718891b4e285878e848714741214387861e0e1a35fc15f00ca0d0c72c46778612079634c81e50ced1af632f8fb28d5b1a5479046798982191680f81268c8308544a7463786121a740fc453d869214f2316c5f919f118ae6b784c6850f1a5c14346278afa3afa311c65f05ad18861858fc28c37121474541719a3e05c40c18ca88c0b0b8c1ce4473896211ca26bc3c709ad176616e848501dd175e2148f288ba30ecc5c4455b8b8e156a2dec63b0c5a09622cec6c71e29165e6df831a8b13181c7a18f068a1310dc284458188f2131a2adc0af1b75153e25186848a8b0cec46a8e488a7b008c0af4537893603ea29ac4a50a5b0ba429d41df8fb61cc40ef86848a4f0ba42b383c111ad11062208ec88a43348c0bc8d448a1f3404686823719f505ae3778db902d514262448d1088bf122422184d287fb117c1fe45078bce3b121f7c4b71f1d0ea61f783a886ab0a5460442d3852a3eea04ec30b036a07dc07382d7045201b41aa409b8286068a04bc097013a326404d8cd2859b016c02c8a04805b0b4c01682cd202a005c128402d860a0c8c3518505036a1ddc282807105a614140e782590a260c140168dc5036a0c8c2bf84ef0aaa3fd4311863d167d14160da8b6c89ff37643c442d3836a00b41828015177e0b3e80a82d6831f0b3c169818f031a3292169c2cf1a56064465042cf83021762016c3050646) (ReplayFast.packedGroup 6 0xa1a368c1ed042a2142360c65f079a179c721843b1f15173e32f80e70b9e057c44345cf82fa223c2528325065211d40c487890d6e087c1f187fb015e357a1d8c40f02fa0c941948b231e42171c1d8888f10fe221c23a858707c2214435b8789042a21bc08c87fb078e043c6f388468763103c2e783b110f2161c10a884e8b9f3c84207817d0dd2173c23a830d11121b4443545cf96463c7c28982b71646171c19483251e421ba41f086b70f121ac40be88890d82173a1d8cb2307623c7a374c8771102219c368c4b713d51b065918f1f0a260f1c15b886902321fda2e7cde7108111f6351869510dd103e0be8325064e103c34a888f08ee0eec2e788871c86157423e838e8b9f11dc1928329064e11f41c7855d1ff2171c1f086d1089511f63928cce881f0e1424d817d1e3e2c8c790855d0b8e1f3c186840f0d620ec44208889094a0afa207c385061a05f41928329064e223c44383e10776326c3b343b18a260ada187c58b01161f2a068c4a501a10c360be82bd110611f443d42bd88ea11dc43b40d181ca0c9c194865b08f21ae43c48580800705f441287fd000611d423b8479103a206c41385e7203e07b442a8814800705f44128329000617e406842658ffe04343f3400382fa2094194800301a33f14360878b1fb5000e001882704ca20ac34a80d084cb05f441284a1080a197413286a3102a210c3ff810d100109960be88251e420ec2068c17d104a128419486b10ffe2ec418787711021000e001881102fa209425083290ed6103c06782650ffe043c15e881480070c3432d817d104a1284194832704b6173c42584e30012000c26f80fd01a21ba43e186008ed705f43f588248b9f05f43f88824861b196c0be882509420c9419485ff102221c440e85cf101a0a9c18680c700761dac35b83e307c202bc2e38eea861b08940be882505160c3442187fe90e305f44128707101a0b94438881505ea05cc2d48ed890870ca4193884290e305f4412865b09420ca4193810f10971ffc421c0e506d90af623c82df05790afe1928329064e30d4618836c857b0ca4193862b057a0afc1b64835821a1fca3fcc215109919de24986768fe30ca425090008fd71b043c584c68fd312fc4f54761897627aa36fc4bb0ced129e354823c8903006400e85368857191c3268432881b0a9c77543b982fa0eec42143b182fa0c94194832706da30c4632836908910e761948fc51bde1132143c10d0ff505f61ce811d02fa0ec43fe417d850e0f540be840d0856205a1d8c3b9050e120407184a7073a05f41928329064e197422986cf0dee1d847b183e307c202bc2e38821101a35441d843b9877220aa253c3b902fa129c25584a91119129e1dc839d022e05f442084a7108d0ee61ce811d07710ec632e80e30dbe17fc4084287850e20541d8811d10560ee608b83b90ffd1b7e19486de877319ec413817d1042196c07284b106520c9c25487fd090e114c3808b611eea20421d8c287102a0ec41dc475f821e21021d8c39d103a1a9c80f844301d6045c08f83b111e620d21d8c8d501c6197419483270762129c22986f7104e38f43f343b18cba05f4206887110820ec43fb47518d4a161a26ec1190ff10e46192832700b212141c843b9823a1ff20bec43d02f90ec61dc84ab090a0ec20bec17d073b0a1c40a417d823a047c08b875114661ff40718485105a05f41c2832506520c9c3fc87e90fd63c1432e84ab0aba3a720bec485022e0c94194832700b20e443af87330dee0e74302817d0c6e13743f8855d09563c1442244dd864e1214192805907221d7c37b86050c6e13743f8c84b11211d4608f8a33081a1fc21d8c32506520c9c07180590761137632e80e30ea21372519ca3311a91f4668784870fa128ce53181170d4a209c52f87fe8fd30a1c20687f30fd229ac3f8882d0ff120d652b8835090a21f22adcdb90dde343c2ad829e91ab23cc40d4437895a10da0bdc09f02f5215e01186be850f200408d82870ffa206c24588d5084e1bac08a88571055235640082871036122c19481150ffe235441581e10dd6204421e882109521dc246ac80102361ff408a88578ffe0a1c40d809f02f6215c413487580461052430c4091609215e350858710ab0854402484986fe122c07484af1216023459985a1069e107441ec02308e120de0af87f490671a842c3482f890e29ca215c81d085620823a8c4ab0ffd173e19283291656173c73146df93f238ba337d005068d0a1e33780e5050e12ac36f88270ea2121423e87fd1e4620723a8c2870cba0c9c194866f09560394367875713f21f7c5218f068dbf0ca41938a5c850f28e41434697864a0c9c46a4287881a0a1c40b42c7911a234c42f4287876e20ac3fe866f01fa0e1416386df095219844168827104212341438697082e10541d68f248dbf19bc07e8385058e13443fe8a690cde121407e8385058e109c072840d064a0ca41938c530d721b7c3a88733042a0e3c10485af06ce20f2337c66f14e91fc61db83bf0fe119be3ff8a690cdd20b6192832714a519be08a87e6858f20b440d882f058e3b9c048866e858f209c68d86a109122154424849f09a50a1e1638286905f20bc41384ab1a3620aa417c82f1a36209a417c82f112220d432e8848905f0394206832506520c9c2468857105e20cc41b83b708fa19743678757071e)) (q (ReplayFast.packedGroup 6 0x3d8c1ee880d0896089c23e8745078209a440d8805102e152c0a6833c8013173c001826511ea2082002c4dd105600143ff83910176109c0018009104e0bac32d85cf08f6038c1948327057e05f422986bb13f21af437b87d70f1202bc366829f0cda132402885c70aba31bc15e417d8cc20e440be80ba877300143ff43918736173c001847b06520c9c00488270cb6038c1b684a10c6e20821c5c439079d0afe2e78003077620b20bec5cf094200244138005000620843ff80e90226057c53687e68013000c2e7847b01c60ca41938009073605f41f98677093e0db20bec39b001200142e7800302fa127c1c589eb0896206c3ff81130f121f9c392839082fb0e6c34c80090006173c23d80e302fa0ca4193836d057e319c1b4863708910e2e24f89eb000a0e2c1dc883e8717127c4f585cf07760af62e78113078e1fca004c4dd105602ec0028677097e1ffa002c0030b9e11ec00480050716103a002c5cf094a000c23d80e306520c9c15e83e10cb60bac22986bb13f21bdc3eb8789053e19b43ad80050176219a1c5c65b104d0af615e865b07c10af600180e3064e0ca42e7847b094a1aec3eb838b057a171c14f83e18012209a1c5c5cf094a002405786bd104d0af600180090ece109c1ff800301c60c9c19485cf08f6129435d87d700120af42ae8523071621f419d843110e60f34216888a8717000c07185cf08f612944fc878916210af600185cf08f61294193832901c6114c37b80f100a2109c80189f90f121aec3eb80091c4e0af42918b1110f90af600185cf08f61294193832901c6114c37b80f113f21e24264838b1035001600180e3064e0ca42e7847b094a1aec3eb829f13f21e2426484530dee03c41c580ef0d8e1c0427284e309be136427082f3057a001418d439b89ba20aa004c00901fa137400180eb02fa049431b882a864b161c1a38fdd061b146421040bb89ba0e6c2e740098b9e002405d8264857712ec33b4009801202ee07e800301d605f46ed40098006173c23d840f0576129426387890dde03bc35b87870ed2199c26e84e30652137c1868a311f8a18043de86e11cfa00247b188871aee218a004c0030b9e11ec271832500120ca426c80bb0ba60f82186c4dd0006173c23d888d061a1a544698797057e319c1b48e1e87e7124c19286990d2e30d41f98c668dd3109c06844dd8ebe000c26e901f0dd21d9e175882689bb0ca419385cf0006128c23d865d01c613741b646e98006173c23d86e90dee03c402880ef015e1d7c2518329064e17cc3c484c90cba038c1b684270d761f5c80f8827053e19b464185c70aba31bc40d475f902a173c251800308f60ca419385f30f1213243ef82f50b5a1a12002c2391b52001236fc5cf09421b7a395c5ef1aa11ba600185cf08f6038c19483270cba128c22942b7856e3d4c1344263861212ec1318e250272133a36fc0030b9e11ec19487af1f890c36440885f0b9e000c7b180b70de21d9418646d18c2a182c27a46c1879a3ed235ec00301c60ca419387d08d2f1a6421945f185ba033c25483328ba31a54358450d80ce03ea001c17d00062092230c5d10571000e00187fc84cb099440e40d188c22cea001c0d10006137640e842f0852294440b44d58a1a142c7fc44c38976126c32f80e70d2a2c8c78f86cb0bb617942ab82b707a611c2068c0d10986209c356882a8987034400188270946109c4fd8e430aba2084216881707420b2440d43a1867617c41a583a085930c94193847707760b24588439b9056207431b826588522082068c0d108f2196c194832701ca129436787870f9a1cac252865b08f2039419383290d9e1e1c26482650232205215ec4a508f20bcc7f74265878e1f9a068c7ff021e043446c40038ffa03442e7800304ca11e432e840f0fce1ffc087821f1029099623c865d021a103c3ff40038006208406885cf0ffa099415e810f0ffe1974073839b09aa103c23a881c8737206c32e8477081d0af63fe826501a2173c073810f108a0af443e865d081e14f423a8884857b034407285cf094619743fe8329064e11dc3678787098a0ef426e4265904e03442e784a30ffa0af4057881504ca1a5c35e83db0ff10c36192832908ea0f8a132c4a30cba0c94194832704ca206c23b84c30f0e1b3c00e8c1084cb206c251865d08ee0ef44218264857b20543fe865f0b9e034407382bd02be357c5be85370936197c251865d01ce0c941948327061a131c1b687890d6e0e6c7fc85c707c21fe21cdc325073e0e6c20a8c16857b034417a85cf0ffa128c32e832506520c9c28382bd09020db476c82bf182e19242d58c1c861b11d43fa830d16fa084c4264697864a0ca423a8d0303110ec624d86de850f0c543128c8481a31ff4001817d050e20ac06886970762222431b886a8763196c23c83b110d2103c3af43b18c6e11e432d8329064e1b041d8883a8d83184431b810d051e1fbc10588528d2f222c31b886c81a3209c10f80d10b9f05f441240d181a211f61dd869681a3034423e86110b9e0a3c10488388b9f20d423c866101ce043410a87ed16fa02bc2e78faf0aba31f22e7c32506521f4c3b283e3106d11f6420810d0fed103e194832707630394252836c850f039c0be83250652126c20783b10d2a11f4447887f111a173c42384b90d82221c23a86d10b8e0f8435b87891ee6) (q (ReplayFast.packedGroup 6 0x15e41a48d75043e1af23dec5bf0ca91ebe1158bfc8d7b1af457745798af21e2e24c80730dbe2df2347c4710692008a049ccc5012633ca2bcca250af2087c4da89930d1e26f23afc1b50b8115e63af85790692012403680968af3126c073878507a201b429b8a2d003606dc0ec85791da51e1632f83ae8ebf13043af81268ecf0d3411d475f8ebe1eb43b381070f0a0d347fc85790ae61b4427a8741059617023c2c0e70bb617942df877197fa3b4a3b3c49b19460b0c162834d04761d9c7fc85790ae61b443a084f48ecf19c4036814303ad1d7e24d865f01ce0ebc1e8834d04761d7c0f98ff88ebf176c2f28671069a01b40a184f50eb706dc0eb474187a2171235ecaeb0d7a2b92364c2d91f49140657989e913aa26844ee83bd0d91001e3ed8b051b6a132c7ea8faf088216dc2808f4d000d1c7e5748ae716562b42381c207131d1b2669884c88d7b10bc72d46af83a207642858e788d1f26dc1de84a30f0a13561a4901283cb0794260868e83cb174c21c8f970872174c1838f930d7a22a43348587039a3d6c26086af09aa079235ec66908723bb435e85d28d1f073409146818bf21a040fa44fb8946278a0f2c9e31d6a26220e6c4390ba6126c3348df5164622a427d81e50a6e039c32f86c90d1e0734391830505ae1c0c21c871f0ba51af618483f28cd3174c351843889f710e42e9811d0e8222a4351901f1f0e3e1411e83c70cd1114e0da8a2c83cb174c0f280f50872126c45486a31f0e1b240da8fbe83cb174c08e8741087222a40f282c506120c7c11e845309f61af2334ce5f0cd21d6c6da8787099211d44eb41e59152079435e46df803a380a0f2c8a90e8210e42e9849b03ca0f6c08e876708a71abc2298e5f0ebe1b7a229ca4108ee114a3b5cce1012a33c23b3cafd1592385452346df8dbe132423b8af88ebf1e1c6da875b87ea26220f2c4bb03c91d0608785d28e2f00645da43df99ca337c1ef8cd48e1b15c45a047019dda0dba370c477085e0cb42628d7307251a361b7868c8dbf27c44e7445388a6292a307c6951dda08ec7d58b810c1e1a32367c6950651147e0468e8689ab11ec23b8a1483f70c4407381b50cca197c046890b050201b40fd84810a6e3cec00d84d50bca15e428f41f38af207ca09dc79305b204ea364c21d042e296235ec20b042e2a6a347c20b043a299a334c20b146d16763c487931eb2167232cc2e301e1194e1fa8db50f0e129423b8d26871313b434741478ca6051c1c4865884df1574609412d825a09ba273c66909cd1ace23c84c91bd63bf2358c4a50d920fd2357c3c715ed10e64f088a9043e10e2355c21512e919963318e288007000c3324137800604da096c00302591a5e00186b28017000c00540078006001a348c0030e19139e00184e68cef000c38b466980061a422e7c0030d5d10e621c88a91372173c08e892d0cd204744968117128e3d9c16389e28cd32d1c4ba43e987d2056230dc023075d182624584470dd5180634d8aa0887310e42e9c8a9043e26e221cc43913bd13961108ec2887310e445489e10b9e174c2728b47173a25d22e9c5cf13c210e445489e3094613941e38479168e132427f897482af1bbc6dc86cd02ae148a2e7c8a904162622272c10f1259138e172853a89c311141e744df88f6287a21cc439024d1376538866a89b31f844ba449f844a2c0a132c2a304c910e621c88a913c63e1410e895e88932eb429885c701ea3e9c334443993be112445484a3087206d418289e108f2251c56f878708fb0f1c2644439887211e42298e151311114e7658a368893277c25188a913c21e3c4ba443994923854565443181b6353209cc44302710fce25d83f2881f1a5477683f3899e182471240c38bea030a1f0c6990d6109ee13d80dc87bb0ac401643b99f3a1e221cec3f9073716a47fb4391884e0cf61e78fec86531b2c11d432780520b2603f82bf8dde36e415f42c78d3e2a8215fc00305d6121c68780f116ae02a43554267860219740728db50fb6099c3984265844a2c0c0044181836a13ea0bec787162105366b58b1081771214180861b121e3fc2004c6fb0fbe2c147a785f9018e3532002c1810f59000e1cd83b90006359c3088b890d2a02ec15f4003829a00142e7833d02fa17e4004800310ce0ca443440098b9e218c1948864800709940a685cf02fa17e400182dd00123d7c14a82c7065222143fc85cf02fa17e41638329064e053434a82c90b0e21da194c42907390b262e783bb05921b7c2ae84290f2e2172163c32704ca13742e7888b10be1a541638797092e15741648878864f0e442e74265829a173c1c880030cb609920bec3b90006173c23d80e306520c9c3cd8b890d2a0afc32d82eb02fa1b3c3c387cd099216c4336417d800a173c25088690b4605f219ec5cf067a0e462508820867b000c1dc8f7b0c262e2415f865b029a09962e7847b01c60ca4193826506d90afe002886d0b46082442d414d829a1ab441342bd8dda1e1c3e686cd190613220bec20910b105361dc80bb800a173c40a847d0412206c7a48808801319841dc80e90006173c23d80e306520c9c39d800901760534413865b0d9e1284410815f08fa206a0a6c6ad001102ee00288148013001440a881d0b9e000c23d83b90e821ce40048d670d2a209c39e8db905d619b42ae829f0b8e1bbc68786111712) (ReplayFast.packedGroup 6 0x1a8c022812305ae12e413f822b0b7e13b42798655033e19d41018e0c8343075c1b881a1011e12e403880131bca15d42bd81050aa116a66c983b38b5216bc6ca41a186e2075c1d9863d0c6215240d085c180e216f60ec81d102960b2c3a043b38056024c26083b28aa30d3436885bc8a2f048c18f8eb887670ad40a181a51ffe048a1b8c1d70056024c260837102fe18c42a685490a2e13d41d987268a2f0f4409181051bf90dc601582b5012613040918fff0135080e038809683af00ac35181d70a9a080c0d0800d04b739fc0ec424b82822eb46e7420383ae152431884c100560ad404982030496093e09181051d51092e01582b503ae18f46ba816f0286068c01e8df904b6092c6b48d4b1b1d092e10580f48407048c3d6816d0135075e01584c10126075c09141eb828606920ebc2b502fe00340a1834d03a23b341658c8682ff050c65340938056024c351849b0ecd00fe01f8b2082f303ec101898712fa263c1ec898c81f7254c4ae896512c640341ec40f5930e10bc4c140c1856a0c8c16285c0812b32ac0bc8cc081271e2c07d802b0562030468e82c3021e0f74049843f1aea025407a8c0104aa073c3218dae812701b404941478092145a049c0fb00560ac40608d1d058a0dc46e781d10126093c1a48146818300ac07d82b1044e039c060807316fa0c7c0eb40c180da03ec01582b1063e03040bf41d7977e2fe43b8417f86920124015810f07ba1fb2060c1411b9e0764298824b1759024e01580fb07ba37e4158810f01822f6c2a883491aea017c0eb8049012607ac6628d971afa05fc6ae45518cae0d24194c34d0aa103ee3c580fb00560ca43918f8701f210ec21f80490c8e193c6ba8d9f1b2e331464b819100320d743ca40f980563e540878f870e460c140da80e70b861854305862f0c722e6479d838301f203d40068ec50692145e6ba805f1b2e33140c8900c8707075428b81d0812b02540478cf2865303ec3f3806d00560c8c16283290c6e07540e887470a2e15fc1c1808f16751f9e4fd802b0c6e0ad410e8af3078e1e163f389508eb719940a540fb8f1603ea2e1c4b50692170c01182d68a0327a44d084e313a903ee1e3802b01f60c144fd8af3036a0ca431b875b094a13243c38adf0a011d6e0158637129a128c4a5894309c624ea07dc9fb01f50d6623c8477158503ee3ad80fb043a254207dc32900560d640a180fa86b30f1c015831f0eb60ca4073863706b225443c28321063e37e425a87790c9218f431885c317fa1d042a580491d010d6601583210c6e050c6fc83588eb70f1c5798329005618dc3588af31d6a253207dc3210fd618dc0b287ed00da023c007875b083603ea3f6c06d011e025a3f5c61901fe336a3f3ceb512c91e16036808f00361e1407d45c38b8603642124359834a19243188549011e01b406c875b01a10ca6087802a856f0b941718a1083f30d941ac8cb6804b07e416180250c223bb415b832886630bac19847d387763ad2198c7df06621f8a3e8c5e9173d1f3e0f987968f870bd41778a3c8bc7125c2f1449388760f3424985e71ce6141a3d7cae315f63d8c5104417882e11823bbc1b50eed1dae34a8d668ebf1b0470946db8db624520cdc07103351c2e45d8f6311dd1b6e46088f71f32245a2dec291084a3c9c135c3d1029500ae0158fd684c309ac4534093885e25144ed807d130d020e6ac82611ad100ae4fd84c1024e00ac049861108c1017e6ba8d908057024c2de8f170e160d2436d8b7d037a3fa46ba841901d638ac07c810501fa33847ff8cf10096356402f802b010516f64fd85bc8db701b407d4465894a11922dec06d012616f436d83490e162df46ba80fb1c5604143b5821f20251c2e30884b709821074093866101ce2e241d68e1a8db710642dec0930c2213042308126812716f404988ae8b7b27ec049878b0b7a11bc48688a507763fdc2c585911c12226a2dec0931141149617a878717d21e4a28ec2951139104e1538a76875f232459588c28523115c69e4279844a0a420a5c57b0aea13d2041c0830da9041e23c84751225026620983ae812b026404a8ce68127041c5e48092821317a40f6410780da041c3d78093080a1474084843f03ae1c2c0a580210b7a1f0c024816f056609e46fc82590c8635d46cb8da11a1234646b68d5d0a4a1b6a385c75f0296012401041d795261c2a084c51d01f6115c260812701261ebc08384b90e7e10943e881090fa6242c1a48df902961f3c16581d71fba35d43f38d7d1b2234245e788b08fcf039c12181d08fa7052c3e147d1897203ec22b842502160b0c3e7c14b1c1e18bc12b46358c5218d412a451d817a024a125c0e70bda092c5fe857e848f1474123445b817a14da083c4c10126049c05e806d020e116a3adc5a50e8e1d6a22dc14b01f6116c11380e7069a39ac16582570bda2e4a3e1c1d105963f8429847af8182024a381c47908ee274a049c78b01251af64d88295134115e659589dc812713040938093121603ac07e85790e0637a2049c4c1024e035c083810500da0d2435e80fb012601243af878588b2039c59d853909033acc3d785a481271304093810500da0d24240878501251af62608127020a01b435e40939aea024a2a5c5470a9613d23c2c4c10d511af600780968903120403680e7093614dc007809708261e12240c9fb0902)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbbc2b28b8b05260a64049895084070824017c02f130107ae3598efd0ade113c741402f805e080a0a1c9b5137a1acc4b6402f805e02240d28fd3137e26f425182ff116e0434264858b124a1e2417586ef1b722cec20d831901de19ac1bb89b707ae17ca017c1a50f6602242c5810d0f5a26d44de892505d633442b28b5712da1f5410286c312ae16d40a180410a8600ba0d2c2810ed607ac142802703490a16044810d0f5a263c251891f130a25fc23d82dd09921e243c986ef0d8e066c7f88f5f0d920144149829912fa25442f4824a817f02fc44d4281841207aa13bc21512cd07ae0f58980840702fc45041eb8ed626d44df81d988ee3ad20e4c20112d906b610289568127010404941a59f92226a0cdc967161a247a0cbc9030d66236a0b6cecf07c502fe0b68027017d05b60138fc882cb089c2f684f4821711947e78ab681f32a047e480bf92da07fc4c040978036005c29b40839d120722015c5db0bca1c42013c4c10056020c0858027036a3e1c240819b0245009e015810b1f2a00ac041810b02da02347c380271be23aba013c02b004e025c041830502160c8c15884c102462a844668045036a16842cd8329017e22bc07c816519b905b608580830056344c7c38df08217042c0158083098205b40cb419f80020a0480a419793f6048a0b6c08d1f62382414885a10b361a8c21d85dd06e2005400c83fe821700ac04183dd02da00ac0418305036a009c3518107115e128c0858165098e05fe1a48fe882cb1e1c3c48adf1b720592085c02b0106009c087808d1f620a440858261018a0d247f48d751a0904ae6dc812a82cb0ebc4654083804e020c102889a82573b5c64a410588ee1f4a041c0270106225a060c5911a81020e0158083098203047324097921a407c1f84083812e020c01581050552023c64382cb1f45025e041802b0982025c08287ad0256048c0078b7c82570aa40b2861900e2050c0d6863d0b7904166fc80968137232c7848916812f020c101809b002206941a6863d0c621702041c105011e04ac01581eb05520c0c0418165032e067c0b6817f001a025c12d417f860613b47448b3b001a07440ec82cb0aae1864145841904ed05b631b802a81071304095802b03d6004415481a50c6203fc04181d082570d24095409783a2076416580970ce207cc1428740825713040f5812b005605b433a86a301061aba0b6c17f005504ae01581eb0552026a082c02b056a127408281eb0c321dec64382cb0056041408786a30972009c1a4814302da329c3248ea9084a227445688a704c23fa41e4812a83d707ac015449d8f5a07ae35182b51bf2050c0d181eb001a153412d448196fa01cc7db443f836a00340d043298cbe3c7c24d83288847064c6664329850607ca16bc5550a5e169212bc51304ad0a861818664846f08dc54e4291860a06d403885511ccd0a062ae8782849f246c4ad8f5d12c5075e3308cfe839f12dc624417992a23b844b2416d828637320a3c5311b9d026648f86cd1319024e04980d8812f0b2c0db828b0c3e13d2049cc5b0135020e3d68e44805f069c295816c804f00ac26080930106009c0da8f871f2a3c7409140278106024c01584c11d8e025c21f84c10056024c0418e650876051c19285870562191c47e80990c9e10846a48d750092009c74081cf012a00cc4e087b51d46249a013c0491b2e33146ae8da11b3e0d74013802e828f00ac260808301263b1c04b843f00560ad4158843b084e18dc0bc40978056020c0a380930982048c0418097005602647ca82b10c6e0c1c074834d0476075c08282908133182c04c41d78902106a04bc0830056025c0a3c4c101263b1a04bc349012e12d4041802b1f2a0ad46fc84c1078e051c1e6834d03ae01140ac41d78cc6052c6d34147809236446ae8cc502ee403204bc349010600ac7ca82b51bf2024c31b8d750092075c74080970a220ca204bc02b056a020c7ca8df91aea012431b809303ae3a0400f84c1028e025c317801b07fd025e1278017012d026630a862f013109260a58b8c813307cc21040838126020c085809883373ec47ad410ba036106448540998126020c80d80990056020c21f843b084e1a8c31b810b03360d340a5822702f1042e041864d0132192431f863300e2050c0f585410b790266041843f00561a8c21d84c1012612740748023013200ac04183070972106408541a180220742041c3490056020c0d08023012613046ff81b51a260114091851705023c720b4c6fb1b6a1bbc6dc87870541020e0d080490406020c1e3824881f70414091408384060b5c0d080fb00460f1c04984c1008a048c082815f069a40340b48d17010639ec4aa42d78342012401586a3012618dc6ba820303ae09266a48cb31d0214446de4203864200aa0ebc9110f0903ee0d080490406068426080930056012431b86a302461eb46fc83211aea075c31e80fb044e1b4c69b871081f7025c00b80151d0203ec1a68f6107fd075e26080930056068402486370d46048c04b8517008a0c7c190802303ae16bc16b824908461952124c2270bda09243a387108b5f0b2c2ea41d78f5a37e465984b9002a03ec1a681d705ae09fc3de41d7836e00642ee83fe834300ac04984c1034237fc0eb455182861eda1b8c305036a37541c185590afd075e68981b50f3a0ad418283dd0046) (ReplayFast.packedGroup 6 0x1b244d080551266019c6e7821b12c901567f8821b00a2373c4b24007877601543c387db160a17e46da860700ee3d3c3c6872f012200ac252802503b6001c0ca852b0a7e15a410a8813134603244fd8349136e26cc00186e08a7f1f6c78389fb069225cc4b7832d085e3dfa295cef50a560854297c21112ad14ae4b684358436253a0cac7930d8e1e243778787032a25b448e82dd1e2a149420bc2931f7a25aa0cacb0d028b0854492400780aa1e1c3ed8b050bf23c1c2c58db50c0e01dc0158025180a381c0fa82c3000e06540da87db1e0e162c1a68df103e610d40a284f4832b0f4429f400780aa1e1c6da860700ee00943ed8f070b1607d460281b5160a17e47a78029080a1304354800700ce1464295852f09e627ec1a48df10cea373c0ca8f508057105c01383bb0056140645784c5842e25ea015c301082e009c25284770982132445b87c108ca1e1c2c585f900ee1314351802b024513166da8f4f018e16141668d9b0b5219240684417894a131458887890dde105c25284c516221e24377802507ba14044d08119203e24cc7b189dc898b0eec02a87870fb600941828adf059636d42c487891b7215bc2628f931be115be1828adf036a129408c83258ade0c9202ac4a51621001e3c38db51e9e1e246dc86ef0a5211dc0038925102626f44d180c900a9001e3c986c70f1236e43c38007135e24c42bfc2dd0a4915be23b84c90d661e247ef89308ad70abc39145619ac6048a2a8c1e30bca176c1158b968a8718dc093402b80562c8a297c0671baa15fc295c1b500ce0e0a28cc1b51d5905b60338dd50a6e1574057816c808f0ab40b080471eed114e03384530a6d091e47c82471d59145e03b87428a2304d467e44f981161d0a262c2ab18310af6175847705791276151802c889f0eec3aa444d88ee1ce439a8efe88330ac411385e90f9e18542998650882f25ec58681191265069e02081a683d707ac488405f878e342c3a5402580be261420b802500be18dc4ea4417882e11d402f80250e06407c4e6441780be3ad40d2c349034907ae80f8a1283b30464494405f8776017c20b844d03b2016c0f5898c872b162c1ca8377167507ae23b81ea83b3113420b81d900be009420c88ec889b105c0ec802712cd1096087894a882f009402f81d9082e07fc20b802712f211dc3588425021e24da212cf5d1239105e20b88ad0833334435984a5112a043c4494417804e22620ecc349004a076420b802500be07644c6811908ee129426487891b72295448f4417822624e20ecc0250c6e017c23b81d9082e3ad4212441788ee129426487891b723ad40cd89fb126629544f441d9804a017c22587890832076408c8db90c6e044c20b4419804a18dc02f844d05620464225878903b21062226c4a503b21402212c1131299106e4a58efd126d10664f489331b723bf4095897a87e30bac1f8441793ee295452643f185ca27b21ebc041014d0c9648e8a5512f10b362b2856912f1017e1a483d708ee009480f805f03361f4c07a419b939610bc4ee405f87760094351834907ae066c013805f18a20fc423b8075064a339c75a82cc87e3197c24d8f1f1646078c2ed855708290c9603a83f119cd066e012834907ae1a8c225901f0232066c3c486ef13ba24cc5868f6312f62684113834d0f9d066e23b8eb502321a8c22587890dde407c4c1898703360cb41928d7c881f015c79986f3089e1ccc2b4839487e30fc402c805b13fd0fc630188b4859b0b34460805d11c50fbe17f893887af18dc012424986fe09221d0c44507410ece17c85f0850b128414243af8642063a041ceb301050eae2d883b286e3106420b43598d2a1c02199c4bb081d0cbe214844c8653198c2f542b785b20ada18cc2f30f85079601381e4855306d43ce41c78a32071a148c2eb0631093634a824c85170b742cb428588ea0eaa101c2f30665020623d84c4804b00940cb8080834b0f044e0419784122612012c3bb004902fe23c82df0c5502e625287df0df61e245828f071e9e181c26385f90b16031c03b86e8810300941dd89b4805f15947d740258172020401280bf005e12944c2898f08ee13247fb878d0e5e16ac4fd8349130e260c07a8bd6805f00bc5dc40bf810200bc49c40b98102260202ac29f0b6e1b3429180550ac215ac27340ad865e139a040c2090101024e49489fb13990206012802f147e26d440989bf127e12d423b865d05fe22dc3e080e5099211942c585930b2a1e1c3c4878d00ee020403f83491b6a1c943978ceb167626cc0808b1506ee109c35c80ad0b7210ec4db832d071e0d9c27c84e6804b024c05f8025017212941ac84c90f1236e44c28d891319009605c8093042a00944b3410b8152000a05fc02f127202e610480939302024c7e9802f0172009c46284a50d62065c47f40b981263f4c01780b9127e0bf425284c90f0e1e246da8db90202031c39483ef0e3e26f427189928173024c7e980bf05fa129408584c9010201fc3c38db5020226d405c84a5028502e67e981bd094a13243c486b70e4a024440989bd13460afc064856509c624944c98067170626dc1a489b320260cb41c7845107c602e4371800a817f00bc49f409393020724012c695004900be10180bf005e06941018093131a0b7c4c2898f0503128c29d409384ee0224086898d05721eb448f898512fe)) (q (ReplayFast.packedGroup 6 0xc667a7810b0c0d070e0638436805f00bc0e189d1136a045415bc21f1149070e01781c313ce26fc10f8115115d070e0e185a30176159417a821f042a224c44f88990412086c3448b8b1136225c0288de30a39070e01781c3022a27920e1c02f0386045449741c3838604544d641c3856e29543ec86c703861594344805119a23c54104811512ee317c6f1898a8387070c15bc1151375070e3648115133900be0e182b7005e0c642d2c9bf043e22ba18cc3190b4726f42cdc21f11590c6618c889f1eba248a18cc595017722847ae8924805f0adc04880bb056e0c64017859793c203262cd89e8805f120c2cb89b11246268c2b280c9005d165e2c489e312662d8437c8a5486330adc18c859713c2166e71189ae8b2f120c2c489ab101e248c4d18565005e1a243e68b071b6a3d3c30380cb00051626711859513710ade49f894d1232252c2b282f519a21a245c589370412086c0288e8d1272378c49a40bb856e02ec4d88923134626bc2b28a55019333443448b0712d6086c028897f1bc6255205dc0c913d226f449880bb0412014402e898d12f206d46e784b58436258a064c0c9137e24cc10a856512f61a24104821b00a2263c6f189648193024425585650b2a204c4928a5505d61a243e68b091b6a3d3c30380c900050ade18c85970d5210f415b8923135e264452a8f990f9a1b044d442b7896a12ac04882b7137a24c44cf82dd052a1b241048c230e7626342c58b15011633aa15bc4ab0b123d3c30385650b2a03244c98813124a0adc3448b090005165e2cb8923135e26b44c88f990a1226a22cbc597137a24c44f2899f090a0a542848337016e276a2cbc5970a1216544db89931f3224922cbc9bb0b2b120c16f8beb005d162637d8db90b123e6c4c9458989061bec6dc802e8adf27946c489ba863326fc49989e906321af43d341c393a2274c4da89d51252269c4a1848703860bac17a8e2312e208245f589cf130a3ebc626855d0b8e15bc4cb8dd50eb201444ad82991d1515be7cc8295105e27322abc3c711d514fe23c8fae8a57128c37686ef0dee1f6c3c487d91e0e169c26442238cba0bfc80b87370bf617f4111449f854e127a183c307066514561848d1c892704640e6445b854e08945cf44598dfe1f8c343440f9f9a2e0a206c06d08b50e561d88122861b022c0b08f1a85df060c6a3424d8d2a17a43cb8eed0ae60932012c2250049088e111867685b706d4310427b8bd210320f1cee111c90696046827b121505467578f6b02ce07ca049c1610d023bd2012c2a70fa1001e00381e3136a0c3400381e3136a0c940128eef000e078c4da830d000e27540a8847b08ea024a0a8c00705de078c4da815105b60b7416c89711252265c033845a82a3009400381e3136a0e544d381a51286054419241a5800e078c4da84a30a4a06942644395800e00940f189b501160bbc3a18325842a25c2177c00705de269c0f189b513a60b7c38184a3064a1f9471b4325800e06920e1ca8905be2fac13381c30a450bbe00381e3136a0bbc186c027114a084c4b842ef800e078c4da80250c32086c67a895a808f2704023895a84bb0f0422541e3800e18dc4ea84a304ba0bbc01388a512e20f1c3c789d30d46407c0878b231e3e27344a185e50bb6078c2ab84750602160c23285551f710bbe08c825d800e18dc4ea84a31252097401388a50f7225c212ec007034a001c0128113128607ac494863713aa128c18287e1099225c43c384db05ce37244e98f97134d07de3518ef8832b11d43e0416d92e22294799892882a3021c3d6802b836a018c7058f1c800f0eec00380250056001c0a880fd02da065412e80eb03ee084c6f441f7800e009412e810f02da05447d8819500b6023423b821313e2268c0fb878884bb05b40038151032a016c23b825d081e24ca12ec16d004a001c0a88fb1032a016c0468477094627c47998789124607de3928569072a38da0cac8af09460534449810f042a22820b6c007004a3ec40468151004e11dc44c896b12f638dc25189f10b161e2459d87251b720ddc22c816d021e087c4b6416d804e226423b84c102522474192902100b23ac20a8c3bb000e009418880871d72031c08681130f5a11dc0a88f1708ee05b410a891d12d625ec07182dd05de38dc32e84a31de6162c26481f70f121e4c0d786c70d6a097478a416d937e24944b684a3029905467778e0702a2162c4df8e37134505460da8e0700c6399c0f8858b1b9e05447fb89a10e1226c2015c5a3011a1a4a003c007005624fc0b68027112a084c49b416d82da3c5c012416d800e009401583bb032a24fc4a684a308ee130426487890e4a1adc1a48215128224dc2498945085e0cb40b68124832b25340ca894a8503085449b4195927e0b7c140402b8c6e00ac0038027126e085c44a402b800e25340128195061a001c49b800709460534015430d8776253425184770232246480f83dd128a24ec1dc84c8832b001c1dd894b0aca252c4a684a307f200ae08c8918800f00ac26081270c6e001a0a1c217115900ae003863707760094015872d028505160a2891c828711dc25284c90f1236e40a18215005e25e2015c02b000d015628a830c80573bbc0124007898200ac093802b094a11dc0128007137e0eec5888fcf0f121e4c03b86ef1b721b1c017821513d225ec3a181b51362) (ReplayFast.packedGroup 6 0x12340d082ed086637d47908513005e1234169802f091a12cc22381ac85db04842468fab1bea10cc2898311036a147a0d0c48d1e4237d4219851303420b4e5228346834306842468a451e4206b212bc925136e02dc4c941ad835a0edc6be832d130e08244db41ad936608244c141a1891a08ec1a881b51cde0d2c0da81ad014a06820d6cf21047610cc2e381ad04ae14cc1ae42579366086c4ac41ad8a92058c1ae81ab055a26944d989c3124e0b4c4ca40998132254410d89808217042c4c0821f1135042e10480bb8416228204cc209035900be017809913a2279405d897719a224bc08c8217115502ee05d809913ca2744017810b05da22ac18e899d1f361f3412b89e7021e0c7c4a48e1513160c660da8ade85db042c08c802e821700bc04c89e513a224bc7ae88ab04ae279c1768f5d0215095e05d869d005d050e68e81dc8177026411e88ab13a2279401780bb12ee334408c892e8177026411e88ab005e046404c823d115600bc089894913ca274449780bb13ce042e7b3810a817702644f2892f13a229543eb86c51a1e02bc2b2868900a200bc550898b03ba02ec1028960813300bc04c8143063225c42b3811f114a16ec12b4319805e02640a18585023e04742b2807500ba1a246718892828f200c04881db022a0c6449b405d80ba016c02c891c80bb224c02e88988287026408f8143028e0b3608b8942828f22940a3869f13aa38544c28f6704af04744944147823a2294494814713aa3d9c70a8984828f2294550820b1309050e04c811f028e050c04c811f023a095a163c20b115d095e12b82c7123e385444942c79eba042a12bc2570533247c12dc20b1125095e7ae8a55115e1f346da81e10c6e227c5b088a8849f081444b41438132047c0a18147862e045c3a48f5d1129050e0da83050132050c7b38adf0f9a3e6c0a3811d13de24820a3c099060a06d40a18adf0f9a3e6c7b3811f0e4604744498921055e08741274143823e02640a1869f115e3d7408e89328287047455088af1eba24ca085c4ab0aca0bac52a868916121f343eb88071b6a1b147a786070216343a04cc09912f2047c0a1409984ae051c4f4811f0132274c4568e15131a0c140da8adf0dda04741908931005a18144cf4257823e22b44e98257059a16141df8d9a84af047c456809d13a6047c456814713d2045c08e894b1262121402c81b50e460c1456f86ed0cb2267c157821d12c5051e08f88ad058e0276105898c8133045c4a5402f805e02644de809d042a25e204ec9bd013a0366104898c817705046e78c4104b60b2c12b409d937a3bbc2cd4099805e027404c89d10ade1f64363820913162dd4104898b0aca0b7c4d68f5f0d92087c10a8c5f133a22ac4bb8141036a14640e88503125d026604e802f01b202ec0f08098827302a409b40998a3a0c9416f811b1252121c04c866d0aba065c08d8929134e0c4c258869b1e32133c4e785f916c20ecc1aa86fb052632544cb40bb805e078405d4111842a08244b340bb805e027406c848305be2d5c3eb87d90d8a1b1c10480990176045449c40bb822a24f47af821505323a3449b89350282046c3db8c29123102663ec86c704121f5c36282df042a086c2208293022225fc4b380bb12a21b2448f809912fa03bc0288141015e051a088c7cd1b6a04444b58b610d363c644ba411182360b7c3ec86c708821f5c36287cd1b6a044407780af06260a4c258869b1e3211cc267859906de2f6c1c98f99052a04e44d4439393222d844cd411192462d8434d8f191259036615b82df16ae1f5c362820901b20fec1c989391136309c088891e87f70b7c5ab87d70d8a0fec44a8899161a044444943fb85be2d5c3eb86c5184e084c48e8111126d0e4e06c821f173a22520a2c21f1131036616f8b570412087c44d80d903c2227a06cc7cd1b6a2d84454869b1e31027601789bb136a02744928f5d1142169c0f089b514aa1f3407e8db513462d844dc869b087a184406c83fa813b046c04e40d1842e228204ec8a10c02082c4c0402f805e02744f389bf043e046c457409d805e02744f2811b0b45027601780eb013a05144dd84370e9226d44d1858911420efc2b280d10eae1f347cd899313f626dc1a489b3065a0e4c02880bd091d03466da87db1e9e181c5828f07018e01dc2fc858b087a034221bc0eb0e92228421b84b5842e25b221bc8a11c2a260469f821d12ad051604e802f056e10dc10f889f115616540888894813b00bc04e811b13750276017809d0236274204ec10d05ea085416f8b570f9a082410d87d90d8e0c6c149809d023625242ca89ac813b02ec04e8fbd0236252205dc11b131500be01780bb137e275449989e919a23d744bd88af0412263c0da821b0c42259205dc02f017626f44f2821f115a08544bc8145022a252a0a2c209131a34fc25a40bb828a10dc05d89b4886f087c10a88990412086c44d88971a7e0aa40468894828b05144dd89b5124a295466887cd12da10dc2d3c115127d10de3ed8c051e1226020a2c14513a208544b884370a3b04544a144378412261469f82db8436256a0a2c2df05ea15945ab82150f9a1f5c3ec820904361b14363831b0526027416d8919028a247c69f891a85b7120c34482db01dd027621b8115010e02744bb4437822a262a16dcdb5012210dc7de893705b624d221bc939100e))) (q (q (ReplayFast.packedGroup 6 0xb1c23d82ff0156035c17f847b0872120c14340ab81560bfc23d84210bea1d4c0f68669050e10b41d0896e81570bfc23d80c30156035e24b8287098207dc51740ab88f610e406b80ab090710a476588a681870bfc23d8421050e109c061442185fe11ec1438371884e09347f683cf11590966074853d004e09642808497049a3be435188a084b3009c12c897b04b227a45a388ae84b3009c23d84a304b208041b883311dc10dc676588e0850f164476c4259915a093623d8eca844710a44ee415f884e10b41e789ca81570bfc32e81b105ce11ec07188f51db2405c0b987870f121e4c2c985ff0ada1cc43778cc7044602ac07740d7887212847f28f3511590016002820912f900161048421000a035c086891e81af001c16e89851312128406b898f062a053429d8967049a263206bc98909420b7423d82f5077614ec3e0898d004a092a01dcacd12fd0016210810d0412247c1048421000a035c0e78315076e031c0078987131200ec6f788f481af022425e83e70e9a14e41a78065067e0e9201cc427131a26241e7842d1305003e4c38429131100161048421000a035c62d8661097203a4044874d06920a1c0af8039069a0dc43cd80f502ca089c0328269001e30cc1c980a7002209643258521042a293a1c9c34d02963fca002c10d07260c5c2608004872712e407480890e9a0d242c58ab908f6008c0af80f51db2263a152cb0d12e90a1e18a83b70692079a13cc2151239073e248839281af0c543d681cf050e189406b8279054a1dfa239c3e707ed05562488154801f003c053446b9bde00ea22cc44509b9115e1a18f4a88ab17fc566876d0f7511462ff87c0888318343454437922a2b3447d4421862e042a1c0c31504990d662f78f0285f326b44f385ff13bd070607282f90cb62d8437d86ef0d6a070436641a9807a3c040d443299f020ca40a5426d86fe12447138e851c05054e110815316c2033c136433b888a0cec7248381074a3cfc2a2427f9dae3e020fac1f503f309fc0fc823a84ff0d4c1af8361197507d665c8cbe83ab022c79d81f4836f1a5432f8315097e1e6c1ac8573036e09fc05081d4828f051c015841980d622f2201c37d0d2d0fee0328d2e876f022465143b3862203a425e890b06fe0edc1d9439380ca0e4a0a3c14712ed0fbe1828d20828f051c7e383051f2608444b04347868e357a1f3c089097a020c3a643e3810e1eb425e837f076a019469d83bf867e380a1dbc41d08e10ece04480dd19450e4e1a18e0286971f2c041834a871f125c3b1879f0e19075e25b849706fe1d3401c8065074e1e7c134840307a211ac0eb435d89760d560458f4486a31a547c1867d09de167c346434b80ca1d8a1a3c0690dbd0cce2bb85e280173884005432d815a0f8a190c695064104c634a813081e71a5407943218626183c22a8f0d099e16641ac41f3836a0c4c3a180a108ba37541c1866503e62e040b388de85871be45b041319dda1b2c19986cf058604c471c86d7084104c622b857303e619cc1ac85c4825f04bc098873085a70c041f742cd9232033c49142a985d60ba448e428985ca0bac49042838b2238ca0e4c2090391092e4bf85ff131109161858161055a2d047c4420d92360a6c490414385d60a22068c1411b9e092c5d18530805f083444b402b805e034401586a3048a262c1828142848b1a8c11e88ab02261a8c4a481dd040225dc7ca84190a2a26b44ef89e704572d842c88458833f06d4150816700da07cc6ea402b81a226ec015821f115500ae068802f033e08ac4dd8089043608244b0898b055200aa115c9bb024a0824229898a833f03440a3c9bb042a25da079cf210985034601780d1023a03cc0a3867b023e0d4480f819f130a275449488a5132e27347b186ed1b6a2e54166419fa03e04741a8811f01e6051c36c85c71e0a1574352848d033e0efc522820b123e260c4be898700b20cb47498604833f224c44e8261114e1214522901905a6228c37986f1065a1ccc3b2838f08a20f9a0a8c20b1271051e36c8f050a261a94246865f023e0c140da8723033e188c14182451e76054411540f381e6051c4b882011309051e079867b0d4a3c1436c85130b06155408e811f00ea051c4c781a1840225ea0a3c05d19d21644190889a81e7047c07988a5042e25c2079c6a5023a047c03a805d01e60c8444c40f38d4a3c1436c85130b06047c2ae830509e6085c10880010646225c7ab833481a300bc0d080d101e604460e4898081e70444068c14712da03440a389b512da15a424683510d42264c08d8925095e29144d984d3076e03cc22189b6828f0c940a3814486430efc67342db852a248a0a3c11505b61a841a88215123a24dc4b4814712f6078478c896b12ea0a541d9414786a225a408a89370d42051c78a86c9052625ac7de86ed1ec63c844b942db8236051215bc4851fe1051e16e873b0e7a36d43778485161a17640a380f0828b08540a241a1856e00bc35081a1032e26d215bc2db06420adc4da42db805e1a841a3832105b626d21a3c02f091a04540da8831064227544a184af0c42134c4d38e23087a273a190c02f0d42068218fc207115d08ee6bd8d8b06b633020d0c02f091a0684522811b0216046c169848d047610cc25785a109a6367432185ab1b2d0bb610f895685a70edc1df88a2835b087c45141a1805e) (ReplayFast.packedGroup 6 0x1e1c24787db19ee25321b8c32d056212842608561099e0dc41818225096e1bb43c3832f09861cac38380af096613242428d0f05aa224a1b8c4cf094210141fa80c91b6a11e43c3848f065e2c442168493089a1354115837102bd13565ac8b53040225ba267c8951296135c4a641378f0e1e246da8c190dde04045b38829126627a406680cb026d130e4538e1513b912de6da8c19178e22ba259c47908f624c2249c4111289123e17e84a1098e3ca43c380cf0fb633dc4d84485878e22b21cac4c107290fd65b083f5113d10364d18e23137d016601d800f000a0164206820909421014260893f102626f403e8485124a0adc1758427085a28bc29d89b3079e26d2242c93f137a11e417e84050982103c5178f290182031c06789bf0e52268a206c059000a13042068124890724fc5b089a288d713044b689bd09b60f1c1dd84790e9622844da87d71ac21ce451784c6845724cc1158922889b269c71189d4833711d4214819a882326a471189dc868f2c444e6419b9e52033c095c9a3042a25aa02cc1c9001d00ee00780050076016420881e5128e1294226812b13c20eec2b283f9033504ae22681e5128e12944e7849300d60d1c196892d056211ac4f18ee11d6a1f7c1e0812b15e21f147f2446b898e03043c4812b15fd11362268105065a278a226c1e50832273a208c00f00b2078e10089748337046449641079b7202e202cc41100b200ec00780070232129431b82bf03c611e4083834903363ad478483c113860cc4493410783c611e40038637057e0464048810700ee1f2c2c58d41126620a415b41e3800e18dc15f81e303ee11264ed842f069227220f1c0070232041c03b81d70f96286c2c58d4113d1041e17e84a502063d5437f847b08ea1f8c7848a1c813714ac07740598076003c002844d0982011431b80070a7a01640bf82d508f211d470a8afa80b313040228007089a14f402c8449020d016631b84c1024611340038499008a009c17e84a51452131c7948787018e0d243ed80230136016444c88af03620ba413381e2889b07dc0034449894a2f4c6da87871ee5104601d800f000a104431b800703ee252c08c82b1129a3b843ef8db90e9624dc09589188823082c44a434b85d612947aa8f29098e37b404c416985d605a21a3c47909bd0c5623a80c08507159c174828285ab0f1c35842b788f60bf42528f291eaa131c014807f0f1236e415b42bf8a7a0b5435f42b78e8a0afa0ebc49703ae0d2a01dc005001e00ec5dc82b705a708244dc42b78072001a14ec209127d002e16e847b05e6129458883bb0f0e1e243c98fcf1b6a1bbc363821b09962d8415b831b0052032c14e804b001509ee1dd8556827318b420841098b5a16c47194099805204e4077400f801e25f201cc499068d003e04c80051272003c0038985131212941588b110f0e36d45b0897f0606089460c832d131d003e0fb898d08f224e4158832d131e0b4c0848119123e0bac2958d0f04f60c5401c800e862b02bc23c80b906b236e4530898684f704640fb898d08f2263c25284c707261f2413d824a8213263423c84a511360c541e380272052132412581090f0d0cb618483a084f71e243c382b10606089424f8c19141504261818f7c813300142608125000a24e404c8109131e09ec0038989001e388c383897e84f7001404c84c10842003c07ac34901e9042649c84a513023bc44c682df0a762f244c24099927212940728981100e0264778898f0cba04240038985131211dc5888e231f2236c47958d350f1225fc01480cb0b1e163420585fb0d6e09ec383836d015e261c1bd832c821324e404c8981021209da04cc4a513020bcc4c6827708f20b7c2c080bf043e14ec3c482931136261404c8db900d205042248dce8087010c05344219ac2049a1c9cdb117ea3d5218ac89b12ce1e3c4c640c381ce14f2055c47908ea2b1a02cc303044a3534061870e807711bc002c005015600ec0898980807702ac4be831501560e4c21080071136263c4c283c7007626347ae8dfa8077262444d8d631aa6407c48f855d001e016422687e3004a00ea210c1f7131a226c4c7847909460f1c087891f168e13244b387870f1207943ed849f00750ede50589ff0f4a28220fbc49703ed0e4e2108314870337b479b4315815600144c040ab862a044c055800513250c56055820b113909a63bc8011196502ee3c4832e815702ac00280bb022604344928315076e031c2418381137a0bac13489b9094214ec4da81cf136e11ac8184269800e1ecc11383930bda09a2241c113039111ce23c83c707f213242ae878914f2304a236c53b12e109be366852300a209ba05dc0ab084202ea22dcb4712e5017e02f891c88430c541d0c2b10d3a0c8a12dc201113102ee00280ba81570014055825b02260434492425b8156001405d810f04b50a1e214892a837711d476540c388da06ea055c0ab000a030c06b85e90226128c77087e30e7211cc58889b4818702ac00280c3000e035c08989bd136a26e414389b709460cc41978acd0f12127c4d142878bde128c15e87db08b6096656689a2818702ac00280d705fe044c4de847b0946403c2c586850fbe36e425e853901d21d144b68329018507b63a5896c81af044c4df40c38982403c2c58ed909aa28ba055c0ab058e11ec7658eb507762292055c00504b2)) (q (ReplayFast.packedGroup 6 0x2e004822d00760d1c777831106b20024116803b068e06d40088025000e002c72f80671b9e0dc411383d70b2e02f616f853a804b002401280bd16f90096260835900490dc649f821b12690c46004822d00760d1c0da862706b2004426083210016019c2078dcf1ffa0dc42498429065e1e1c6da848306223cac5b08077136236c42c58f4086e3001c4dc821b12bd002e00382b306e20df411383d700160e4e06783bb19dd0df61b882b31286253449f893d07760bd42284371800e397c4a389cf137226ac4f1892d0afe2c421acc009045a0f7401d434780120044116803b09820f740934311929a1efc49e400b901e002c49142a9934e248c586896a83ef251c21689408337088c4f1404f928a10a44a3404b81ca131c3c38db50f120c0476c87c90c0e3d3c66385530a5217ec205869106da013c1be402580220492004c011004a012c004816306e21284003819b08d60b7c10a846c83370aa429d824882c725e410a89bc801308b401d8f6d004a012c00883710942058c0cd80090e06001c1a381190e0e08ac1888cef03ed0d1e012804b00220dc42508163033608b401d83050562113c71181f7044a30643c3832f068d07de250844d0a5a25aa0cdc4a1045a00ec18289d3033605f20b1c943129614b449b40098022012c012822d007607dc0038e5f067600240b183bb13a90cee4a18919029a24da196c493142e175a188c4a5019e39543c7896a83370ac46da8b61135e08947b78c1913d1012e5e4801109820494116803b002207dc012804b1cbe066c00489e312f627a4499874b0ace149c34487d71396014439c833b065e2772004c311055200244ba891d1c4609944b54009845a00ec182874b0ace1f346dc81731b6a1f6c0048f4f160a10246e489aa862308b401d801103ee00944f0893112f20324112800908621bbc181832d015e18d20cdce5f1296246449b894d128e0aa42b3852702e625042138429079e2512025c025045a00ec00881f709660c44252819b12f624744bc880306020bac04d852b015e0d24078835912de25cc1e08169085e02cc23283f9116e408c7a7804b0ac6154c2c785c90052139a0cdc011062212940cd89e90a4e0d244e5419b8966066c25984a50726109c1a489c9085e0f043af89da87270c041c94311929624dc4a684a30a4e0d244a041f7860a0e8204dc47905d6026a0cdc1070e950096116803b00220fbc0cd81f71de200940038e5f066a001c1eb822716221e1c3ed821504b225d2113c007089a273a0fbc22d007600441f78bb8833717a400884c11aae07dc18883f70ae200941d18421081a089c20983d705e6278c0cd89dc8827104c4ba8e2312d5104e10a83d6844f089c769440d80220cd21ebc40d13710ece1a48926874707dc0088bb88703106c4a14371800e251c4e789750a6a278219ac281127d0a9600389cf054a24b2199c94312322c3449b432d86160a8c191431189d213ac199408187020202159c47b08ee24a2153cd710f1107ae35589b882c725ec4ea86b313d1052610a8898802300440038149054e08b40b1803a829308b401d808d0022001c116803b062203a448580dd0dca08945cf85e903d606e438a4011845a00ec2608311029200445e482b3010e0894153841312163c2c021c06500850b2e19a871485670a9c1b8401197920e8c260832d056204a4116803b010e0acc1888e6700ca0b2c053801115550e8e116803b09820cb415883b302510cb65e4822d00760524196856b098204a4116803b010e01941eb432d979208b401d83a3090a021c188832c890b08b401d83a3076717b42ef8f3b201d0e8e116803b062205242608371864604a20a4c22d00763d24116803b0292044c26081370d5101660328058829308b401d8149054e08940748311066a1c545cf425992d62b344bd425184b226fa0b2c429085a270a0a4c149045a00ec202816381ba242a0a4c22d007602340b186310c5208b401d86691792130409481f7056207941888251029236dc6534149845a00ec188814906e21b420b1c22d00760234260822d007619a45e4812903ee0ac411381e506220ecc12881630caa15242a683a282c707dc158863d03d61d3c0b181b902c90946733832d059607ac2ea83a5003e007412843b3845a00ec18884c1179204a4158863f0c920cb43a78163076600446db43b38cd208b401d831109822f2409482b1044e2d441d1c4f506e315640dc432d9cce0b2c5cf42ef85de3322192c91b12b62c344a7430385ce11ec0774249864a26d209bc65f026d08ae1dd83c7114907ae2ac8f3e826f125c076c3e30765016600983a280770014007803b00b20cb415884a1080a0dc404881eb04560c0c11281190966123c1ea872b090a02bc21882fd0c2e183409b84c7085a03b425084c7085a2c441fa8009093e08044948927049224721fac9d502be24ca076c4b313d224c41fa89c900121f1437780ec891f12cc202848f096e130c00480c1093e0a1a261c8291266088c15b44b793d23f94060448f8942252c4a68919128a0cc467b444f89422754111844f12f50fd64f4810513a508ae250811909660fd424280c9091e08ac213842d05d612dc1e7853b089912de4e58e2313491216259894b129a24640828eb50182250c1e08427079e25020f5c1f71ac61a8c80f81eb1f2a0fd6249832f0852) (ReplayFast.packedGroup 6 0x40c80f841b0052089c20880f3072610a406089b0827710a40604103800e0aca079c98f12fe040c4c340bd932e269c4948e69139900a67cb8025804a021c07e8431136a129458887871b6a120c004899309c626f46bb8028804b002404384a5027600944cb80bd133d009609d80f3010e00a425282d9050200940b18b75134d058e04384a505b204ec140802502c6138c4d7416381e62dd4014413b81e6021c1798009094a001c09d8997133611dc1dd8b11042a11943c3896900ee36d43a18b61132104ee07980870052129400382d90276273c01289a703e6092209dc087094a0eec588813b08ee021c01480f305b20bcc2528465099201dc3c387931b6a1b1c2658f47018e0a4c14d8163042a0c844b5416383e62c0432040f3832e03cc04384a5091d03ce003849f001200a404381630126129416c8025036e03cc24941b7894a06dc0fe8d7712d5065e104800e82c704c4014c087094a001c0048197005227544f189bf134211dc17982d9004a26c41dd84e3042a11944f4851712f500a60cb8087094a0c0401489b5086211dc71189a307762c443e087870bf2301467a80478a5e25b2014c1970012021c25280070052103c0b18997139e089c16c822f0e761e1c7a384c7053610b402341638052002404381630212267a0b1c029032e021c252828105ba0aec084816285bb042406442bb810e1294602817c845f0df47de829306e100a604381970052089c27c82488053021c0cb8009000e00a44cd8e23132213e4049c21512d100a604384a5000e0b640148b11042a1e1c2928975180a26aa014c2d908ee021c01484530126021c252817c8127388c1be8371042a105a014c08b0052024c13c4029810e388c23b830103b6129404884f9101e00a20cbc22f010e0c0c2368197020a11dc2358087094a0244403802987762c4423287c10f0e1e246da80290995021e0038009010e0b744a189471276128415d84e312960c344a6811906420cea186c2dd1286001c4a384a116221e2437787870fb6002449d84e31296021c15d8acd127a13e408c83328577021c08c82dd1272001c4a384a11286002449d80871232041458884e3129a1e244a586ef1ec60aec4a242dd8226021a15cc4c313a90a06003844f0845021e0048007010e0ae44a18947127e24ec25082dd1272138c4a5845305010b7614e82b9821a021a159c46b13c505e64db83d71379021e2608125056600240038179010e0c344c98921132e266c16e83bb042a12844b4853b1e7a267c2c5839b1fee0ae44d0430d810e001c18689b50862249425084e3162205344de878712da1d0c3ed80dd05720942186c007071a1aac1c68435049209e42508b11029a1e243c986ef0d8e1b244b5821b061a0c9221ac38d04f2021c124809389422c443c387890fb61bbc586897b04b2024c21a438d973a0e32227c4e313c10e3679e858b0566001c2278423071a278a227c49d1e7a162c15984a1096e113c1dd8ff70987138c4f444b7810e001c1cd890a893b3cf42c580870566001c494892d0942138c1dd89311fee0e6c15c893282f30dec0bc811102f2001c0f1849302f212840e481b7930a05344b34179801205e424e89b50862128427181b713791276003849d093f08244c4449d8942123c00481b68927082448f448f841212164c284e3131905e6117846b02f211b64da8105130111ae0038989020a108a0bcc22f08aa0acc0bc422f889a263a0bcc4a102f20eec0cb417985ea197416c80e309921e1c3c487930fb61bbc36380f101de31c4028829b045e05e439b81af1c151156494891f020a24ca227c9d509fa274a0f1c1e3131104fe09f89b6889b08244df439b8e8603721bdc03b000a24ea118c2dd01c608c404286ed0f9a1bf42664231845e08c45e141df85c61e245b58792810b0bfc32e81de8053197401480e50816032c35c837b010a173c36e410985be11e425281090736235a005c429001510c600389b8833f039c0cf422b845600aa211c007139d07e621381f8848b13b4122430385e60c0a210c0630a09106e7fe802a882703a43bb440f8e0600aa01dc22d007504b617b812c87df28b4062439d88f60e72198c3bd1e6238f2131c74b07de04ba0b4c69d04c502ce252833102d20bac23a809b166e14ac3038f4f0166000c366440d85c611d405b82a68813163420143ef86fa1f32153c4a5054e131a09fc0b7027d0f761808f55081206fa11fc2e1026a08fa1b8c4a306e1041e0838b2a86cf10b43c6872f0f0e1da47e28be306cd042623c810887af34c419743a380de1f121b8c2f50c5508fe14b823e86070c0417e8abc848f0ef412342e78fbe1bec3c48371098d0b0611082c116c104be252847b098e0304054c7871b6a3d3c3c486ef08f60b9c181900b015236d407280678cba0c0409780668743014480487de86fb36d43ed837190c23d3a012c295004906a609a81a886b3014432c431184420a543e34247940a1322101c5ad09f9064e56686f50d9104fe214813e83171e1c3c487db1b720964566874b135d040e067845481331f343eb8db50d8a04046da865b01ca040c0978098830f152c32a40679e9e000c3034025819e080a008c011084632d2008c011031634b2008c1870326353a005c475065e0f2c3894009801208b401d834700221304005849d024a0c2c0da80e7048d)))) (q (q (q (ReplayFast.packedGroup 6 0x5f6098817d0052174c25088a1144a06c4113c78f12d9078e5be81b507dd05f601481310ba617440be84a103321e2c0d883d70f1e2a920d8c0290ba226f20ccc9b509c626f20bec90307ae240205dc6ef017504e609c89250c0a26d209cc70b120104c6014846e825b00a47eb40cf80522ee204ec35d004901d6004899f12d22d1c087892080b700244cf8969113a1e8449d40299eda00a202ac21712f1014e0da8dd5202a1d6a014c053013a014c1d88029000a1f72014c05300b61fa41f0802900aa0a6202dc05b013a014a02dc39500a501560298699061203ac31b901f019e1fa40898307045601d41f9824100aa179402d81e2819f014c0be8ace813b1d8401240538262044c098810f019e009c21c84a10262001411684bf061212cc09c83c70d3a34947c281990bf2027414483f309ee132427183d711ae1e242ae855f0dde014c48f8485130e03c41bf83410922392a029c22d0512128426483d70f0e1e2438e80531236089c49140539b7219ac2e585c70dde3d6480c80f1015e02c4119805100a604b44d38457135104e644d8f85049d04c606781390232009c21c84a1026224e44c6889b08f20f1c26487870d3a36d45b08bdf12fd04c606781390232009c21c84a101ce00ec3308131036201f41e3893b07ae138c17289451286235c24a8b7d00e6157425d837f075106c608c8027087222741eb814d944a229a098c0cf027204640138439129622b45e382d51b6a103c7f1878700e6118c0984139898206c409c800f123e24e47cc89870246003c25281cf090904e60d8803b0d3a18dc7c28f950fba00941598139125a266c0e78f9913ad04e60128f85007605344c881cf0271053601283d7039e24ac0a689a88567081449a422f925a0f3c4e241b1896600ec4c6894b1262267c16a88ad004a18dc7c28f6f039e27840a689ae819f033c08780cf036208bc48f8967168e044c44d422f819e044c0678005036212fc07486610402247444c8f991eba25cc4b883430a7a056421c84a108e506c60678979042e044c45640cf8d3a12ec0cc85f917be18dc00482b30362033c4b4899f1276266c1178990819f037c0678201126d033e067820100fa046444c41b1801212cc0d8892112d2267c49d880b13360bac0ff84a505fa0adc3a5842901310ace49c898d12fe26244b3822f85861d2a0d8c009045e252c49b83f1127a246432d81b104420bdc3a580e31cc108be06f80cf040225d448e896b16c23d9460440cf85fa25e44f089af03620b840678ba5045d0aa61a3889c852f128427d405780ae3d8c55942738dde1962124c0e90a7902062a3865680b7128402d820b12ce261c214808080b708b40628929123a24ac02d83de8483096c44d422f81ca0b02113c29709c907ce051827283b302dc4ae41b784420a5c120415381da049209cc00f05ee00ec1bd8999019e10a409c414d82a60a5c0a641539cd225720a6c2fd02a504fe086813f001206dc09f8005001224840a6899f094200941ae900f1342162c17a839d0a9e16c43ef8db90a7d06de0898992829b04fc0028137004904fe08681b7029a009408981cf027e24920dbc087004a0d740a68025039e0f5c0cbc209130d021e086814d0cce03a40128113097a403c29c83d7010e24944db832912da09b42b38502810f053401283d7201e14e42c58405032e0d3c04384fd09c22772043c90b018e044c495808709220f8a0cbc3d70cce1284012838501e60bc424984fd03be27741fa8580829b0534012817d06ba044c4c68209137905f67bc802482c701ac2be8dd4829b04340898405004a05344de89e909660bd40c98209135e263480783e30b1612447f28ed8829b00940b189bf126605f4213842d044605344e5417d804a125c32f88f50f121bbc7b189dd1f3e25ec0fe80ed131d058e012840502c6109c216817d1fce26cc0a6c5e7029905f601284970cbe128417a900f01da0f9c2c584930ec61a1423d83a082c7009424b865f02c6249423d80c101da26020b1c025092e197c17a900f01da162c6e88492829b01942a241318f8a2722081c427079e07da079c98f123e13f44c64087924a24cc1888922804b001c04384a5005203cc012810303b2040c05e802502623db44c24131817a00940818009132e00a44e9869d07ae273440c808701220adc21384bb17be05a40cc89a7052636ca081c0090052009404384a50206267c29d81190511040e05e8029004a021c252869d09c612945888bdf0f0e35944d740bd810e02f401484a5000e03ce0048281133502f60048029081e009404384a5017a0c14079899713420e4c58889910f0e0aac7b440f38052021c25282b9004a02f408c80250052021c04880f313a624a41318f6712e103ce25280f309c624c40a6897881e70c1425281b515be05f205ec009017a265c4d08105001d02f60148087094a0ae401280870052129424280bd0232115205ec0870052103c04881051032274c2c88f090506307c3ef80cd05920f72014c025010e129400380f30232002435680290846266c49689d707722c42014c0f3004a1ab40048119010e00a405e84a502622c443c387891b6a1bbc5b082a881e7009404384a5000e024407981db203e3e5c08c841b044e040c4f1892d16220eec05484d88207002407e832d08220e4c1668429081a2642079c025010e) (ReplayFast.packedGroup 6 0x2760428081001e128c005800501d2044c80e88930172027429e901f115a055c3c48391098d02e644982e3203a08b413080b901dd021604084c118e6020400782ff0016001407480290176021405e8087201e162c2a787df1b722cac06184fd0925030e4dc853d136d02f60058005001e020405d808505fe03a444988a11f32077c20088a7084e14f419e408585ca11e417f84a3005202f4452889311420af40718231010a0cdc119828a8177002c05d8209000a00a445089bd010e02240eb89b8817700a405e809c8103002c0878081001e135c05d800b0102024400780e90186073429e8207037626da061c0bb0102030c10383e51379030e2028081001e081c09840bb8102003c103846c8103002c087800b021a0824450400f8052003c163802901ae002a007c0810052002c00280bb001e24cc7cc89dd09220bc40ef80c313c6057c47a40c380160014172822d00520f34148843b0e7a1cfc35e831a818300a405e8667000e10e4250847915ea1b6c1988a1c817700a404089e9001611340148efb12f607fc08988ae8103003c005803b000901fe05d8f62807700ec01480bd000e24cc4ea88af052e091a01dc02908f611dc50c400f801600a4086831f01d603f40148de88017003c49c807f001e002c01d8025018603d44a5808112320afc23c802502060302040c00b001e020207ac209203e24fa061c9451276020409d891881731bb43ed8ee08103046414e407f80fa003e005807f0102003c05c891f018611e40128091057e262413180cb12ce36e413f40b9823204244c0400f810201fc005898d0172247c061847b001e00940488419057e259c4c480cb0dde04bc80c8659084e10b405780511c0a260a061c00f130e090420680f5131102e608c8981004a106413b4081820a01fe005808102a202e401d802501860afc1ea82eb08f2196c17e80e5004a0594065807f1b72331c1a58459085a26520b2c0eb08f20094048881f056e3ad421383c1045d030e01d80910186266440580b2818711e47cc807f13ae3ad41e080c281730544040800b007602e2083c2bf125902e623c8107017201fc0b2892d1d6a0d241e0892682cb009407381190a7a0b4a083c921041204644c940b988f20b9403f80b91256041c49640b9804a11e408c87a90aba19b46dc8b070172065a03fc025070a01fa0a8c081001600ec0a88025012200a44d088291f320adc4ee842702be0f3c42b89e282a3002c014893302321132040c00b039e06840be803b0102054423d89e113b6267c7ce80b882a3009401d815103ae01dc30386ff0fc63c220a8c9d7133604ee7708e9f1ec5020623d81510276090404089da827704ec4cc4081804a11ec06586ef0052090432c841100a203041c782ab0eea1a8c213808102c906860058025005227a420c81a0839f073c005802512621064100891c839f002c1048025023226f41ed81c8832f13045768a2f062905461048405026313045178315136d04b60f1893a819f25141eb893a8197129417340c38692270a055c02908f611d450e4045801e2614511891e80170114005815080fb00a44a64045912a002e00480cb00fa011400580cf03ca04b421c80ab094a00a409880c3076d02ae18080ab078e22dc2c58bf108c904b600580cf098204b409141318f72259a096c4c1039a049c06cc34d0ee9033e02283c70196197403e800f00160e1425280cf131a11e4172841f0992012e2b1878706fa012a067c6790196011403e800f019e261c1eb898c819f033c23a8986819f10141e383010f82087c1258f971301032e082807d808a385402282d500fa11d406540cd805224ca065c0290982032c32289e8819700a44ee404591362274056800b019622a42528b370fc61ce40228475203a039c29e88a906923fa412e8906808b130406080cd008a14f445440cd82fe22a2065c0ad00160e1406788ad00ff11e4172865d05fa12940728b370b2203043ef87e3183e38cc2038cc7019a032c1ee855f0d7601fc20140cf819e40741ed825a819f129459b87e30e720cbc2c88c1f0fbe1bbc32e80e50182101c35d8377019e226445381fd203e2282067c4970afa0e9c02880730cb23e7c45f40ad805222ba005c4a5000e033c06c800f04f6002c32d866708f20b9421c84c90f0e1e246dc866b0cda1734056837d09c6012a056c00f0052138c562400b820a261400780071446002c0e68a06801727c43c38db51e9e09ec180847708ca01e403d88b70f8214a40078a230cba129407280290bf60df4065840b06da0de44c6880708aa087c24d846d0d46407c21989870b8e02b400541058052263a06cce150ca600a44ea40cf9136027601488af020a2292014c00901b2027401480cf043e2272014c029019e264a06cc0cf001e082406780290076264a067c0cf013a04b2067c0d902623e640968025019e073c0cb4131819e04c424940d9825a00940678f7901b104b6098812c819f04c401484c1025204c40148925019e04fc4dc876b137a3e640be89b6848310a420640cf8262033a0f1cf99128905f60e78024826300e40984069893201a436f850c826304c40a2817c836312841eb878f12e504c651281e5094204c41eb81b102fa08b410481e3130d06c627189cc826305f410f81310ba222b20bec17d007300e4012417d82fa009c0148f1701f1)) (q (ReplayFast.packedGroup 6 0x2c0028923124a24743518f870866246c2e3823e8073016c251803901120794005847b098e1e2437790191ec6098479a897280eb002c449403980ea00e203fc2f505b2002c0028d3506e23b642fc8293041a162c3d1403980b6128c01c808900fe229c4db8f351df625ca044c07b00723bec00588930016020610b891c80eb0c5c03d404f8052013a02dc03900b601ec03a86ef0f12112c1e380d9115101ee0058fd680eb016c039805783ca002c055802900ae22ba039c00b0199016e00580291266013e03f89dc8073002c0038a13007210e425084c70f121bbc02780070872002c05c83d71256229c51189cc809f002c01487af07ae030201cc00b1426003c25184c70f0e1e243ed86ef00720b6417a8d3506e23b642fc82930536162c0258acd001600a4027821f086e01fc45c404f800a1e8c10f88968073002c509800f0946131c3c486ef0072012e00581e5054900e60058a13001e128c26387870fb62b3401c8923113e288c4d34039801e3e5c01c403b834a104a01cc00b1426128c26387890dde04e2007c03b0017003c10f804f012e128c007809100e601ec02d80730016013c04b84a3001e024401483c7007211e43c784c90f12062c6dc8439165627ec4b94039812e013c005800f078e00e400284a300e601ec182809101ce25e44d782e1009610e4087894b0a7a3f8c05e404b812e002c027800f094601cc03d8029009500e62518039050101ce005804f012e0024007809103ca0f1c039899f132211e417d845080e7003c04881e5009e025c2518005078e00e4039807505ca1eac46b4075801e02440f2804f005226f4025c0c9084900e6251840f09921e1c3ed8acd135e138c4d3400b801e024400580750289002e02780970946003c048807500f6016c00783c7001e025c251804f00ea01ec00580910102043c01c89fb087100e61c2809709461974007803908f20b943c788d70992012c49b4081801e025c251804f00ea01ec0058fe309921e246dc810f00721e3c59589728073025c0278009000a25e44a58f1100de00e44b1407b844e26f203ac00b000a01560da84808017003c10f804f081e025c251800f012208ac26487891b7201ec00581ed1379002e155807b00aa013c20780970946003c048822b09921e246dc80750b0a103c2518091045613243c387db000e00141858b050efa30642fc8167045206e41a785dd001501ee00780910456013c20780970012001403d89930fc2022203dc005036a013c20780970946003c048822b09921e1c185819915be043c4a584e3128501d6087838080ab013c0078091000e073402a821f01010156027840f012e128c0078091045613243c38007039a0014185807b00aa016e03a805a80ab06c402a407b809e025c00281b5021e2b7c00480cf129501e61098219129d013e007821f000a003c0278181018602ec007804f012e0024048809d203e1a8c3ba8079132224ec711807a80f32c8c2e3800f01220e1404b807900f70d340e64079878e01e449e894505f617fc0ca4079878e128c32e802901ca0c047118411101e11d41e582850852119445b836d016a01ec03c8408817b37247094089821e24ea027c00f0122001c0e680970176013c087802904a202244da404f801e024400381cd0456126c32f80970012039c00280bd060a407c351902108362c8c2a886a3203e0014182849b012e06d47c987231f7e1f8400b842b087e24d402782ee817b24fc71189a28177003c05d80bd0187043c25a40bd83f6001205dcf97013b33b400740978052025c4a68a27043e003a04bc00f094a027401489e9012e1e3c4bd4097805200244d0809d13d20b9404b800f000a06d45b1855d078e107a04ec00f0052001404b81810989025e2528029001226844ea84c30052003c0488007039a275423b84a5077a13243c38db516c226c400284c501fa024426081270616039c0da8665033e3abc79d806d0705022671a89f0807305bc0d4400f8072003a042c1091391020600481791325004610a896e801f039c00888a9000e003c456853d005222bc15488a702fe0f62007c0810022079444c80050d463e1c0074011810202240428899010200a44578011114e407c4568479019636e43a540118552021444c8005010200a44578e23113e3c4444b813505560f5c21488ad09361a8c04b8b231a8e3b7432180108113043c44a4085829a020400281b5060a00a4457832f0f0e043c56f88948103228404288a102922284040814c810b07940a44081805222bc1548193113e0bd416c800508ea10a41b88d351db20a4c14d85f90b161e8c44b4045857e2782007c211112d002e2228186800b0204251800b097a003c00280e9010a0224089809d017a079405d8045123e0f1c23d82e309921e1c3c487db0dde36e4566865912fe01441f687c5131a008c4c1866b055605642e383c904de0cac1f48366817b259c3dc891e81770214007800b000a247c03f8986813b002c089809c8113003c044821f1301022604280810946003c0058005011202ec45a88e711da080c1ce40bb800a00a4012900f1302162c0794089801e002c044813f11350226007800b013a009404481d713110276007889a810b002c087800b021a042a040c105001f02740428081001e02ec80f84b31d9502ee12681bb125502e64988f6313b5) (ReplayFast.packedGroup 6 0x2c018891b0f8a01ac0274039801624ac01c8056801f001c001800f00a6016c02f807300ba10e40f2847b094601d424882910f1211f203acf9908b5017621684a3084e019c02e83cf168e25ba033c47b094600141e3806680e7016c0018007001e014c02f8f99094601cc0f284391f32229c44c838b0a4e228a039c427080a3fb41e788a680bf128c456805f03ca1ee44bc405f915a10142168fe5139211ec251800b000a13043dc821f078e25e44de84c90fc21e1c3c4894b0fb61bbc0748acd203226bc057809d05563e545a48d130c52030202dc00f000e02ac03a82e50946002c3c783c711ae02e448e4053801e001c029805f1446016c20784a300160014115816d00cf13fc264405f800e003c029805b0946138c452405b93a6288c45640538946002c49884e31251003e0038003001e01cc05a80ad00a607940148b4712f5014e014815f0445012e1be804b0f89001e0028053060a001c0128163092e1a8c80f8f931f2e0c8c21982930b8e002c02d807d042225747dd895480b7246c027c2111239001e02986a3000a3e1c001901f00b6013c0f28e8f1f2e017c00384970866171c0058067094601ec3dc807d92d6253c0db897280f7031444c889704c21442033c02912f608444b2405f809e0794014819b1152128c3dc8974809f1284214804f114e288c4e6858700bb10a44b987b9114d016e029901f0006002c14381e50102224a02bc2871259014e03d8025092e197c00580050982054a025c6ed06b100e621783b28007001401c804b0006015c32e84a300a6038c23d82e3098e1e1c3c486ef0cb23d8c028805b00ba017c17d82211db21cc42c581af1d2e030a02ec4a308f6131c3c486ef1ec636e4012802900ba02ec7ac80871c8226dc0aa89b880b7014c23d80570946131c3c486ef1ec61e1c17180e30cba000c0258039000a016c02f82fb04423b64398858b035e3a5c80f894480bf044c49e405b80a611ec02b84a3098e1e243779019015e3d8c3c986c70f0e1f6c025803900b62b3436489b70a0e26e202dc005004a058c0954053800600e402980390096000c02b805b0946019c17d800b1262017c49240678946002c5078a0d05ea017e16d80be80b7009424b80050cbe002c076891880af01cc02d8039004a00a44f48f9900be015c4ee405b8072000c01284970cbe001401480ed1299000e02580390122000c033805b0122019c18084a50016001449184b31262131c76c8f5505ca1e1c292858b00ee099c49281af1d41019e25280e5000a076c23d82e3054e131c05887870f12019c139405b8072000c0258025092e00140b1800b124601f4492805b08ea407c495407d8016388c4968005004a058c48e82e1094a149404481891255000e0258039094a024400281db005201cc23d82e3054e131c05887891052285c3778f551e52000c32c404b8072024400281db0096128c03e80e308f60b8c26387870f121bbc32c90191ec60144058806700fe02f408980c3804a25144a584911daa05ca05ec00503b60244071847b05c61e1c3c486ef0cb240640588067005202ec0438e71137216744f040bb927e16744a5407f800a076c01c80910096128c03e80e308f60b8c26387870f121bbc32c90190162019c01281631f2e00140148335010e39c40f540679b6a019a03ec03900fe01f4029409780d63752029c00b00a501f603f807d00960014251800b05563ef43c384b3098d01fe03e804b001612cc04b407d80720094025800b00fa24ac03f810681130afc012407f801600140128163123a04fc48c807f124a3c44108891a80ff002c002802502c609e203ec04b001611d403f8f971249014e0898918809700e403980530096009401489e900ae017e23d8005005223d43c486ef1b721964291874500a215746ea897a809701cc025803880a7014c01c8073009600940148057857e278a029c03900e6009424b800502c611ec47a87890dde1964028802912f6101401280050116380c05381c5003e07ca025c005009e00a44ee89e3081a39c44a640398072022402980570946017c23d84c70f0e1e243ed86ef00fa02ec05e84390096124414840bd80522b3412c8f37113d01f6251847b098e1e1c3ed88ad135e3cd456681e512f101764de89af052a390202bc039011201cc23d80b50176015c21c8007079a10ec24881430f12131c252824900f9014e0448039001601ec02f847b05c602f425184c70f121bbc6dc8659203201440578053017605cc38c829f00ba15742e380c31e6a25c47a58b49003e25bc1e1803c818736e43a5889880a711ec25184c70f121bbc32c805105560014185800b098222b45118f3513a625e47d081b500a615ec278861702ce3a1c060c0fb051902f601c808900be11ec05a80bb00ae10e400383cd0876124439f81431cba01f205dc00503ca13fc47a40b5805227a202fc0b505ca01cc0b980b900ea002c02f40b98aba002c0028fa10aca24a205ac0890157002c498409d836a0a840b3814b1f41025e03f8924811300e480f807a80af00a425088af1e6a25ea01cc00b0072286c00280570946131c3c486ef01120b8c32c90191ec6014405c826102e62d342ae8dd512e50226005803900ae24ac0058a1b0946131c3c486ef07b202e202bc03900e6013c02b86f70fb200a42bc89e880b7128c26387890e42))) (q (q (ReplayFast.packedGroup 6 0x44493800f138a27245b089a502f60322068c057022e2502066c6ed1b6a015c08b894100ae19ec4e5860700ee015c353800f0cfa14e4599402b80ae1a9c015805680c7047c02b4059823e10e2008c057023a26cc005c05900163de4007400b801e0824031892700b206b4066800b00ae28d455f82f3002205ac0a7873d0526034410d8ab5015a2992027c43d009d002e00581bd1b82015c02c84b106aa003a005c21f00b2015c005811b1145002e02b88310015034602b86c901a9002e49380d101ae1cf407280e311ba06d410d88d1001623c46e7814100a21ec40e9400b80ae1b2400540d7924e035c072c9091dde2aba06bc0d701c73bbc00840d79b72015c6c4816b120903460688b9d00b103560f089a480b301644e540d180b22ac448581e7051d01d669d8b3280b3086c02c8075043e234203ac00f00c6249c03a805900ae087c4748849118d01d602c807501aa1bb439d87cd043e0854649890911ba0a4c3668d0f053e014411c80d111e1035604f805680eb016402b821f042a20cc46e4063801e03ac02b878b00e901660078215019a015c245837f00c628ac035820900b228d2031c37f00ae122c10a806302f6082406a806500b3016407040d5957e106454c406380c6015a064c0c900ad031622183fe80ff017403d80b7010101d610a8a0302363702005c9a51282002c0d680638236249a005c1ad05e6085407280230122003c4b7806b202a08244c18dc7132a002c14d81e112b234fc4e5404f8dd6122c007404d8d3a025a025c4870506038a00dc11f0232012c0da82cf00360c1404582ab03e2056c13e404b8226006c02680ed0bf2012c044404d8c26006a025c05d010e017c0ae874480370aac08f801b13e63af4022400789160dfc003401b8096006c007404b83d203fa00dc065006a018c185866500361e7408f804580a60086108808680370194031811f0136044c2c581190036028c0f7828d018e01d40d1802107f60e94062833f068a34dc30e85f704d20114025804f03b2143a010c1a30aba1c1474282690042013406b804a80eb3e3400f81ab0e0a0e92031c30b036a0b3c03186651baa07441c180d503a9013e03f8c1f00e9006e08182a3044a175400d8035009d040e151822504aa09d418588cf05950056081810f0212005404c86610f66184425c80e908c20eb420e847101ef12640074015802a040c29b806f001d0056081801d002a03dc701800e8207003c086810301d2049c29e8080824f3e6402e4103820601ea086c05b0212024c35180f4821303cc01d4107813600ea082c09b0009040e079800481f715dc4fa40f5825203ce0798113019d03ce07680e9097a04340798f3d0b4201740078421065201ec7cc808081e7021c10a811300f903b604d805a81c716447848c1f1d6e0c9c3ef40d9882a3f6206bc0af188d00ae015800e819f01f410480848073080410a8038819b045402b40cb8d36097a064c1e11395030e5a3805c81830ba45d4404f860a08941658252808b013c2b48567008a0fdc0264005800a00ea041c37f095e020c1da40bf89161c5c59740bd888605a205dc4e91e5d02e62458bb4816b1174059c035119e0b44000855d0f0102c60fe8084815b01ac06840ab800a01ea054c3ab0b5216b42d98dac813b01ac1d2801f2059000e00182f88137000c0a340998006129a04bc00303b9024e001823c8113000c4a44087800625da042c0031315020600189d880ff000c51d407d800626ea03dc003133901d60018ae080e7000c41140678006277a030c0031359017e00189e680bb000c497405b8006279202bc003138d014e0018960809f000c52d404d80062a5a025c00313f901160018a948077000c455403980062aea018c3010956156c3ef86fb160a04042fc81c2805710f44794029830a060c590402781160482012c48d0d42134a007c0030055002e24382df0cb6324c745828b17161cec39e855f0aca1bbc68782330e62013403086d5041206ca004c1f503f2002411d83571afd00261b18d78800f12bc2384005863a000e0048027001e044c00384a3000a003c0058027000604fc4c9899b073a0f041a48994800b003c01380250006001409b899e801f001c251800f001611ec013809100060014405893b060200a44cf82eb01663d9c04c874b12d100a60138003001611ec2518025012200140ed84c102c625a405484c9078226541a48fa9203e2662007c0290006003c4c98109127500a60018027004a00144cf899302c6024a013c0310016009c0148003168e25a2018c0070016009c033802980060aa2013c00b08f6001c2518003000a267c15483c70f72087c4b48993004e1f8401d893a8017000c0058920801f00a44d0400780522684001c031008a003c01280070006109c02583cf057e00940028029052e013c21683c10a4e0fe401c8974809f013c0488005138a04fc0fb808504c626cc7b3896e809f00a4808404b806201147cc800f004a001401489dd0946012c4eb834913860f0429383f9007225ca025c00f005200c40228f9913ba02440058005027e04b404d82630212095c7b38972808b00c4007800700060094027804b139210b4022404b804a013c022847b009e00a44f48025027e012c4a5404f88923f9201cc55d012d00c6001800f0016009401c8031124e10b40834031804a) (ReplayFast.packedGroup 6 0x3c02682e5002a022418084ab009e0174073853d01022cac3e687db166e1a0c34280850bf2162c1828319008a27cc6e48060809f0224015809101d6018c70a80871ece0212015c07d01260c5c015804f0d5100ae18b8091005500e601c8057187a035458b405781ae033458f403980722c6a015c02b0251015602780f300aa03d400a800280ab00ec087802b013101461bf800e807330e40688c56805b022c599401181760d3a005cda501a23642002c0051b0636440718cc8800b00146be80d719790016058800b1989000e01680670072004403080031c460222001c02d0072019c0088061159a1f7c6dc86ef001e000c77d805b021e044c02e85230aba01741758487001e001407880ef00a234bc03f4011805a004402a808900ae242c041808480ab03f4001802d001e3bec02d803900be00ec0918e1500aa021202fc0730122046400d805d00960212001c02d010e000c08c809b0226017402d8089090e00e402f801b0506021202fc02d0072000c089808900ce388c0304003800600b401d808700ce00e480f805b00be022470a8e23008a0214788806080c7030c01d405f821e030a001c02d0076021c040805f021e022401680390cfe021c00880930d46016c174847f0ace19b414187cd010a1f6c58285f90006361c022405f805a00ec02f86a30186016a02fc0b5005b003c24586a7148a047c08b802d011e01d2016c00f0d4e12bc22f848b148a047c01680bf00c60e2401183d3000e22cc6288f8701ca225a016c117023e017a008c011022e036a008c011020a1a8c04b401180b6004402b810f0076001402e80c300f6021c7cc8081001e12441a180711c05004603980df0112004401680910232006c02e808500960132016c00f0076048c02a820b0109004603380890952037c0638087005a046400d805d010a1d1417e80108107082c01d4027811a009a035c0e901ce1174090405f8066013e33f804c806700cc0da800f00e2074400f8e1680670004007858711e6111c027878b0066017c03b808300e22cba019c049112a24d407280331989017e0078eb70c0e164437d898d02d6247a027c00f0f16048415a8323058a3e8a026c00100be00e4300804d023e02bc026869b001e01ac04e85750af60dbc71f82c503a2007c6f0404d8d36003c02688f30f16048418483390c760c8a026c00f01f2029c1cb403980be00040658087009e00e434e83091a3a0132027c087009e00c6018807c809f003c067835100b60c4c027806701121a7408c801b1a3a0174030807b044202f2067cf6d0076084c03e40cb8002017c065803b1b02024a065ceef016e014c7c280ce816f0814042405f8002017c5ce80b701e6021401d80930d3a082403e405f80be02dc043405f80be02de00780cb014f18240278d3a80bf03cc016c2170075000600089bf00be00b44bd80b70122082405340b780021692053c0a7131d00b60008215137d000602f811d1266003c08a830502221d4408f81b513d204347b5855d0d12000462380510a7a02dc0e889a1048600b2088c11112f504564c782c7023e017a088c05f0222017c08e8933168e018c4f4410d93c604344a684a900be0474499800f0ea227a408d8305036a04547b5816b00ee15742bd86fb1d0e00045b086651361046e4f488af129a017c007898f0f222f4a08ac10d129a278c18281b51c3206d4182800f00be1d444f4811d12663dac0b5855d02961bec0008665142e2d9a088c11f115d043608b805e814f003c457806b021a029c0098de0821b022c45740c9855a03240b08de50e9e15240a54063801e1a840238f05022e19ec08f8f8700c502de4ee80b71265018e0478082808f003c023809b0076024c351804507b604a2023c00f1066011c4a7810d023e08544ab4047801e20cc02380630422087444c4047801e20cc10d8046821b003c4198897042e253a084c145096a2282081c21d05d9040611a8d0680f301e44ab820f12d903fe3b781cb176903ee32588f281db385c007400b86b6002a019c033001503961e2800a81c70d5c00540d786c2002a06ac365001503461b1800a819b0d7c00540c989e6091205ec2eb038102c61a9800a809f013c00a85431e2e03cc0588637001e01a409240b1816218dc03e40b18162021a05ac093007502be08881c904ed018e08f809a801300241ba800a80b3046401d4057822a03ca015c07d001e00ac042818100630854043402b8076081c03e40118df20402005c00b1366015c08b80311282015c4ca80630022272c33d83390bf2032431b8f85134a10e413889588023018c4518011124e00ac7b189c3001e015c008892700b205ec4e44059801e015c32f86a51e0a1b642f080fb1c2a260c25788f306fe16841f580b5166500c60318031128201641588011124e00ac4e188a3140225bc0168e151305016602b86a70a2a272a018c941006201643a989c90062250402c82a3044a00ac00889271a1e02bc28d8265070e272a02cc0570022249c34f805904ca272a02cc0bd00ad00c601580570022249c01880af1a1e016405ec6a5139101660088927005600c40578d0f0ea62722018c94100ae122405e8031139601642f7844307f901664d280570d4a388c02c4031817a250402b8011124e36ec2fa89c90062272a05ec057056202f2015c6ed1b6a00ac06680d100ae)) (q (ReplayFast.packedGroup 5 0x4c013805306fe00dc1b48029082a1dca01fc037004e014c7018003001a0022014c029007e064438d40538c9e01b2013c16f00a61dbc0b78053006e000470180030a1637c46a4830b009600dc0208025008601bc013855901a5014e0238037031e004c0068e02808f007c00b40338006017200bc017004100c6001805d001d00960018024802300dc02d819d00ea0362001c0030c9a011c0298055009a00c4011867f005a003c008803301d23f640034031801e00dc21580038006014c023875c8007011c02980310ee606ac001802d00be011c02980310ee632ca02fc103112d00c6006805f006101ce006802080d701cc551405f80d6014c02a80470cde00dc1a78d3b09e2017c1e9861a80d7014c02a80470cde000c69d806b00bd000e029800280eb0e647ee405b8032016a039c2370201000605c800080db03ec0004069818a0002019c0330001001e0038000804b0094000406790920002031c5090001018604f800080bf2ccc000405d91e6000202dcb2f000101666fb800080af12b4000405588860002029c43d0001012e2578000808f111c0004045822e0002021c6a7000101062698000806f122c000402d8002003c0218b33005a122c05083be805b0004007848b00862ccc02080a11c06028c22e802d009602a42578091006e008c0ce80af008e01142d685b31b46035c6654045808a356c6ca86e71981011e2a0826b0ee501162d58d8d01aa330a01bc001001e0dfc24588750002007c00783430ee60d3c7ec81a7000e011c01b80ba8087000400780530002003c24580431c06004c6474043800201140078041073e010c21e8d3a808b00040078041073e111c021c0a50011010600780450086000400780450916015407f804100ca038202ac045001e00b60168000808b00040078045009a19fc16b805380ca2cba022c0010096003c2458045166614cc3ae80a1004611743b1800707a2052c057404b823e0002022c00f00022ccc1b580a11c2d010e04580428023000400880be805f01e444c802f114100ee2688000805700ac5be800e80630084007402b800201b400e80ec8043385c0004015823a00060188045002a041c02d805d0056000403d8003001e00ec7cc82bf0101000602a808900e60054083805b00ba000c01080010096021402b8f67010d008602e8015020e016c007803b00420abc056808704020d74042402180a6016400a803b1dde008202cc0b700a5015e00a810700b6121c175800f00aa022401d8567040238cc1878084809f05c40c68174808b005402c403180aa003c0188125002a01a401d402b80aa049200ac02b0156024c351805b0006) (q (ReplayFast.packedGroup 4 0xf400689928027012c1bf868e8017002c00d4011801e004c016801900220c5c1a480670215006601680110292004c01680110002082444b802d1136005e48580c901b9004e0168011062e04840168011042a00ac44c4011805a002c450400d826601aa005c043006100260258024800b0014001800f006e005c00580390012012c1bf883d06863f62005c0130015001602880050026003402c800e800b001400180170072014402b800f006e008c23883d1006e0d340a58071074d00160168005056a0422003c9bd0ace25b2002c0050086005c007802d0006012401c8023000e0d341e8802d006e002400c879f00220422002c02d0092001200dc02d0241005e3258030801701cc00740058006001400b800b0036365c06b8ccc803703540668cc48017001400b800b1991005e3ae805700c6010401b8e30802300dc27a814b02790006000816f0ede0cfc01180010096009c00b80550021005e00d8001002632b465780170052035c00f8ca48053356c0bb8094802f32b406681910129000601b8e03001a0004019803b001100060b780170002006c29980530f320dcc0274027806a0194059401b805a006c0b78541004e352471d890b024200ac017401b82de00fc009802700a6011c6a48df1009600dc00d80b300520ebc0204029807e) (ReplayFast.packedGroup 3 0x3c0008003008a019c1a48005002e0022002c001008a0012001c001008a001a000c003000100260818010800f00b40854005805a0422001c21f002100060058015127e002c000804d0022005470a89808003002c00a8001001e0134008804b004a039403087cd00560e8c0014001805a002c00a804d000a174c71189a30016005402680050056003c00480610f9a0004001c9bd000e25b406089b68003012c016800300ba0dfc0048015088200042fc8629037e01dc1da826d1e763b441a08068800300044ab80db1b0d00160078009002a039c07b801308ce11a402580e701ee0d245e4800500de008400e801f038e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30795 : (runProg 6 (evenMask 217) (s30795,get4 s30795 0) p30795).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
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
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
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
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [12] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h24 h56 h64 h66 h76 h80 h88 h94 h99 h103 h104 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s30795 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4059 u12 12) u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5089,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2187,Z6510,Z2187,Z2187⟩,(R Z3021 u60 60)⟩,⟨⟨Z317,Z4651,Z317,Z317⟩,⟨Z1403,Z5357,Z1403,Z1403⟩,⟨(R u45 Z2336 45),(R Z6688 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z747 u16 16),Z4852,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1569 29),Z5954,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2527 49),Z7243,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3467⟩,⟨⟨(R u24 Z1000 24),(R (R Z4968 u12 12) u76 76),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u109 Z1905 109),(R Z6202 u104 104),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2782 u120 120),Z7751,(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3739⟩⟩,⟨⟨⟨(R u66 Z87 66),(R (R Z4099 u12 12) u76 76),(R u66 Z87 66),(R u66 Z87 66)⟩,⟨(R u29 Z1255 29),Z5192,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u99 Z2233 99),Z6548,(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3042⟩,⟨⟨(R u80 Z381 80),(R (R Z4740 u12 12) u76 76),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R (R Z1439 u12 12) u60 60),Z5441,(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨(R u45 Z2383 45),Z6795,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u124 Z3302 124)⟩,⟨⟨(R u80 (R Z824 u76 76) 80),(R (R Z4908 u12 12) u76 76),(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨(R u80 Z1651 80),Z6008,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2575,(R Z7493 u104 104),Z2575,Z2575⟩,Z3564⟩,⟨⟨Z1031,(R (R Z4990 u12 12) u76 76),Z1031,Z1031⟩,⟨(R Z1971 u104 104),Z6284,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u103 Z2832 103),(R (R Z7817 u64 64) u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3794⟩⟩,⟨⟨⟨(R u66 Z179 66),Z4231,(R u66 Z179 66),(R u66 Z179 66)⟩,⟨Z1330,Z5279,Z1330,Z1330⟩,⟨Z2279,(R Z6610 u104 104),Z2279,Z2279⟩,(R u124 Z3091 124)⟩,⟨⟨Z504,Z4767,Z504,Z504⟩,⟨(R u29 Z1483 29),Z5552,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2435,(R Z6857 u104 104),Z2435,Z2435⟩,Z3333⟩,⟨⟨Z920,(R (R Z4927 u12 12) u76 76),Z920,Z920⟩,⟨Z1755,Z6058,Z1755,Z1755⟩,⟨(R u113 (R u99 Z2617 99) 113),(R Z7544 u104 104),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,Z3618⟩,⟨⟨(R u24 Z1098 24),(R (R Z5012 u12 12) u76 76),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u56 Z2047 56),Z6380,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u113 Z2934 113),Z3855⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4467,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1368,Z5328,Z1368,Z1368⟩,⟨(R u109 Z2319 109),Z6644,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z618,Z4806,Z618,Z618⟩,⟨(R u29 Z1505 29),Z5646,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2500 49),(R Z7009 u104 104),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3413⟩,⟨⟨Z967,(R (R Z4947 u12 12) u76 76),Z967,Z967⟩,⟨Z1836,Z6130,Z1836,Z1836⟩,⟨Z2742,(R Z7617 u64 64),Z2742,Z2742⟩,Z3707⟩,⟨⟨(R u24 Z1154 24),(R (R Z5045 u12 12) u76 76),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2157,Z6424,Z2157,Z2157⟩,Z2978,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4067 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5113,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2199,Z6518,Z2199,Z2199⟩,(R u124 Z3026 124)⟩,⟨⟨(R u103 Z335 103),Z4675,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1408,Z5368,Z1408,Z1408⟩,⟨(R u109 Z2356 109),(R Z6700 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3242⟩,⟨⟨(R u80 Z758 80),Z4866,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1583 93),Z5974,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2532 49),(R (R Z7271 u64 64) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3493⟩,⟨⟨Z1004,(R (R Z4973 u12 12) u76 76),Z1004,Z1004⟩,⟨Z1937,Z6214,Z1937,Z1937⟩,⟨(R Z2786 u120 120),(R Z7767 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4117 u12 12) u76 76),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1293 93),Z5211,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2243,Z6558,Z2243,Z2243⟩,(R u124 Z3079 124)⟩,⟨⟨(R u1 Z408 1),(R (R Z4745 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1444,Z5462,Z1444,Z1444⟩,⟨(R u45 Z2395 45),Z6807,(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R Z3314 u120 120)⟩,⟨⟨(R u80 (R Z829 u76 76) 80),(R (R Z4912 u12 12) u76 76),(R u80 (R Z829 u76 76) 80),(R u80 (R Z829 u76 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6016,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2586 49),(R Z7514 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3581⟩,⟨⟨Z1039,(R (R Z4995 u12 12) u76 76),Z1039,Z1039⟩,⟨Z1975,Z6350,Z1975,Z1975⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z7829 u64 64),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u76 76),Z4331,(R (R Z192 u67 67) u76 76),(R (R Z192 u67 67) u76 76)⟩,⟨Z1342,Z5301,Z1342,Z1342⟩,⟨(R Z2290 u76 76),(R Z6618 u104 104),(R Z2290 u76 76),(R Z2290 u76 76)⟩,(R u124 Z3095 124)⟩,⟨⟨Z524,Z4777,Z524,Z524⟩,⟨(R u93 Z1492 93),Z5572,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6868 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3341⟩,⟨⟨Z924,(R (R Z4932 u12 12) u76 76),Z924,Z924⟩,⟨(R u103 (R u99 Z1796 99) 103),Z6078,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u124 Z2663 124),Z7552,(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3633⟩,⟨⟨(R u24 Z1111 24),(R (R Z5019 u12 12) u76 76),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2083,Z6390,Z2083,Z2083⟩,Z2952,Z3866⟩⟩,⟨⟨⟨Z288,Z4531,Z288,Z288⟩,⟨Z1378,Z5335,Z1378,Z1378⟩,⟨(R u109 Z2323 109),(R Z6652 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4816,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1509 29),Z5723,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2506 113),(R Z7033 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3428⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R (R Z4953 u12 12) u76 76),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R u99 Z1846 99),Z6148,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u56 Z2750 56),(R Z7705 u104 104),(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3716⟩,⟨⟨Z1187,(R (R Z5056 u12 12) u76 76),Z1187,Z1187⟩,⟨Z2164,Z6434,Z2164,Z2164⟩,(R u124 Z2985 124),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R (R Z4075 u12 12) u76 76),(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5146,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z2212,(R Z6537 u104 104),Z2212,Z2212⟩,(R u124 Z3031 124)⟩,⟨⟨Z353,Z4731,Z353,Z353⟩,⟨Z1412,Z5381,Z1412,Z1412⟩,⟨(R u109 Z2360 109),(R Z6712 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3261⟩,⟨⟨(R u80 Z807 80),Z4874,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1593 93),Z5986,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2552 113),(R Z7319 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3500⟩,⟨⟨(R u24 Z1008 24),(R (R Z4979 u12 12) u76 76),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1946,(R Z6232 u64 64),Z1946,Z1946⟩,⟨(R u56 Z2796 56),(R (R Z7802 u64 64) u104 104),(R u56 Z2796 56),(R u56 Z2796 56)⟩,Z3763⟩⟩,⟨⟨⟨Z148,Z4155,Z148,Z148⟩,⟨Z1311,Z5217,Z1311,Z1311⟩,⟨(R (R Z2265 u12 12) u60 60),(R Z6565 u64 64),(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,(R u124 Z3083 124)⟩,⟨⟨Z465,Z4752,Z465,Z465⟩,⟨(R u124 Z1452 124),Z5472,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2411 109),(R Z6817 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3320⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4919 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1733,Z6024,Z1733,Z1733⟩,⟨(R u113 Z2603 113),Z7524,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3589⟩,⟨⟨(R u29 Z1044 29),(R (R Z5001 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 (R u99 Z2021 99) 103),Z6362,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,(R u56 (R u24 Z2856 24) 56),Z3843⟩⟩,⟨⟨⟨Z247,Z4367,Z247,Z247⟩,⟨(R Z1354 u94 94),Z5314,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u45 Z2306 45),(R (R Z6626 u64 64) u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u124 Z3100 124)⟩,⟨⟨(R Z533 u12 12),Z4789,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1496 93),Z5599,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u80 Z2480 80),(R Z6882 u64 64),(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3357⟩,⟨⟨Z936,(R (R Z4938 u12 12) u76 76),Z936,Z936⟩,⟨Z1818,Z6086,Z1818,Z1818⟩,⟨(R Z2677 u120 120),(R Z7560 u64 64),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3653⟩,⟨⟨(R (R Z1142 u88 88) u94 94),(R (R Z5024 u12 12) u76 76),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u109 Z2121 109),(R Z6400 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z2967 u60 60),Z3875⟩⟩,⟨⟨⟨(R u66 Z292 66),Z4567,(R u66 Z292 66),(R u66 Z292 66)⟩,⟨Z1383,Z5341,Z1383,Z1383⟩,⟨(R u109 Z2328 109),Z6660,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3195⟩,⟨⟨(R Z695 u16 16),Z4828,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1555 29),Z5777,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2512 113),(R Z7145 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3454⟩,⟨⟨(R u24 Z990 24),(R (R Z4957 u12 12) u76 76),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u99 Z1853 99),Z6164,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2768,(R Z7722 u64 64),Z2768,Z2768⟩,Z3724⟩,⟨⟨(R Z1195 u88 88),Z5064,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2174,(R Z6446 u64 64),Z2174,Z2174⟩,Z2989,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),(R (R Z4085 u12 12) u76 76),(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨(R u24 Z1218 24),Z5164,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u99 Z2224 99),Z6542,(R u99 Z2224 99),(R u99 Z2224 99)⟩,(R u124 Z3035 124)⟩,⟨⟨(R u24 Z363 24),(R (R Z4736 u12 12) u76 76),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1418,Z5421,Z1418,Z1418⟩,⟨(R u109 Z2364 109),(R Z6740 u104 104),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3294⟩,⟨⟨(R u80 Z817 80),(R (R Z4904 u12 12) u76 76),(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u24 Z1611 24),(R Z6000 u104 104),(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u113 Z2556 113),(R (R Z7376 u64 64) u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3506⟩,⟨⟨Z1019,(R (R Z4984 u12 12) u76 76),Z1019,Z1019⟩,⟨Z1956,Z6270,Z1956,Z1956⟩,⟨Z2828,(R Z7808 u104 104),Z2828,Z2828⟩,Z3769⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4199,(R Z164 u2 2),(R Z164 u2 2)⟩,⟨Z1323,Z5237,Z1323,Z1323⟩,⟨Z2270,(R Z6602 u104 104),Z2270,Z2270⟩,(R u124 Z3087 124)⟩,⟨⟨(R (R Z480 u2 2) u12 12),Z4756,(R (R Z480 u2 2) u12 12),(R (R Z480 u2 2) u12 12)⟩,⟨(R u29 Z1471 29),Z5531,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2421 109),Z6841,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3325⟩,⟨⟨Z905,(R (R Z4923 u12 12) u76 76),Z905,Z905⟩,⟨(R Z1737 u2 2),Z6038,(R Z1737 u2 2),(R Z1737 u2 2)⟩,⟨(R u113 (R u99 Z2613 99) 113),(R Z7540 u104 104),(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,Z3613⟩,⟨⟨(R u93 Z1083 93),(R (R Z5006 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2043,(R Z6372 u104 104),Z2043,Z2043⟩,(R u49 Z2907 49),Z3849⟩⟩,⟨⟨⟨Z262,Z4399,Z262,Z262⟩,⟨(R Z1359 u94 94),Z5321,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u109 Z2315 109),Z6632,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u124 Z3104 124)⟩,⟨⟨(R (R (R Z559 u67 67) u73 73) u76 76),Z4800,(R (R (R Z559 u67 67) u73 73) u76 76),(R (R (R Z559 u67 67) u73 73) u76 76)⟩,⟨(R u29 Z1501 29),Z5616,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2493 49),(R Z6951 u104 104),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3375⟩,⟨⟨Z957,(R (R Z4942 u12 12) u76 76),Z957,Z957⟩,⟨Z1832,Z6114,Z1832,Z1832⟩,⟨(R u113 Z2714 113),(R Z7605 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3672⟩,⟨⟨(R (R Z1147 u88 88) u94 94),(R (R Z5037 u12 12) u76 76),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2150,Z6412,Z2150,Z2150⟩,(R Z2972 u60 60),Z3879⟩⟩,⟨⟨⟨Z302,Z4599,Z302,Z302⟩,⟨Z1395,Z5350,Z1395,Z1395⟩,⟨(R u45 Z2332 45),(R Z6672 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3207 u94 94)⟩,⟨⟨(R u80 Z712 80),Z4839,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1565 29),Z5806,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2523 49),Z7209,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3460⟩,⟨⟨(R u24 Z996 24),(R (R Z4964 u12 12) u76 76),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u45 Z1879 45),Z6182,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2778,(R Z7741 u104 104),Z2778,Z2778⟩,Z3733⟩,⟨⟨(R Z1199 u88 88),Z5073,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2183,(R Z6502 u104 104),Z2183,Z2183⟩,Z2999,Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4061 u12 12) u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u24 Z1207 24),Z5092,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2188,Z6512,Z2188,Z2188⟩,(R Z3022 u60 60)⟩,⟨⟨(R Z322 u39 39),Z4655,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1404,Z5358,Z1404,Z1404⟩,⟨(R u45 Z2337 45),Z6690,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z748 u16 16),Z4857,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1580 93),Z5958,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2529 49),(R Z7247 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3488⟩,⟨⟨(R u24 Z1001 24),(R (R Z4969 u12 12) u76 76),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6206,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2783 u120 120),(R Z7753 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4101 u12 12) u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1278,Z5198,Z1278,Z1278⟩,⟨(R u99 Z2235 99),Z6550,(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3043⟩,⟨⟨(R u80 Z384 80),(R (R Z4741 u12 12) u76 76),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1440,Z5455,Z1440,Z1440⟩,⟨(R u45 Z2385 45),(R Z6798 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u124 Z3303 124)⟩,⟨⟨(R u80 (R Z825 u76 76) 80),(R (R Z4909 u12 12) u76 76),(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨(R (R Z1654 u88 88) u94 94),Z6010,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u49 Z2576 49),Z7494,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3566⟩,⟨⟨(R Z1036 u88 88),(R (R Z4991 u12 12) u76 76),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1972 u104 104),Z6288,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u103 Z2833 103),Z7819,(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3797⟩⟩,⟨⟨⟨(R u66 Z180 66),Z4235,(R u66 Z180 66),(R u66 Z180 66)⟩,⟨Z1335,Z5283,Z1335,Z1335⟩,⟨(R u124 Z2280 124),(R Z6612 u104 104),(R u124 Z2280 124),(R u124 Z2280 124)⟩,(R u124 Z3092 124)⟩,⟨⟨(R u66 Z505 66),Z4771,(R u66 Z505 66),(R u66 Z505 66)⟩,⟨(R u93 Z1489 93),Z5557,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2456 u64 64),(R Z6859 u104 104),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3335⟩,⟨⟨(R u66 Z921 66),(R (R Z4928 u12 12) u76 76),(R u66 Z921 66),(R u66 Z921 66)⟩,⟨(R u66 Z1756 66),Z6062,(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨Z2628,(R (R Z7545 u64 64) u104 104),Z2628,Z2628⟩,Z3619⟩,⟨⟨(R u24 Z1099 24),(R (R Z5014 u12 12) u76 76),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2048,Z6382,Z2048,Z2048⟩,(R u113 Z2939 113),Z3856⟩⟩,⟨⟨⟨(R u66 Z285 66),Z4487,(R u66 Z285 66),(R u66 Z285 66)⟩,⟨Z1369,Z5329,Z1369,Z1369⟩,⟨(R u109 Z2320 109),Z6648,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4812,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1506 29),Z5652,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2502 49),(R Z7011 u104 104),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3417⟩,⟨⟨Z969,(R (R Z4950 u12 12) u76 76),Z969,Z969⟩,⟨Z1837,(R Z6138 u104 104),Z1837,Z1837⟩,⟨(R u56 Z2745 56),(R Z7626 u64 64),(R u56 Z2745 56),(R u56 Z2745 56)⟩,Z3708⟩,⟨⟨(R u24 Z1155 24),(R (R Z5046 u12 12) u76 76),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2158,Z6426,Z2158,Z2158⟩,Z2979,Z3885⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z4069 u12 12) u76 76),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R u56 (R u24 Z1211 24) 56),Z5114,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨Z2205,Z6524,Z2205,Z2205⟩,(R u124 Z3028 124)⟩,⟨⟨(R u103 Z336 103),Z4687,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1409,Z5375,Z1409,Z1409⟩,⟨(R u109 Z2357 109),Z6704,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3258⟩,⟨⟨Z776,Z4867,Z776,Z776⟩,⟨(R u93 Z1590 93),Z5976,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2549 113),(R Z7277 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3495⟩,⟨⟨Z1005,(R (R Z4974 u12 12) u76 76),Z1005,Z1005⟩,⟨Z1940,Z6216,Z1940,Z1940⟩,⟨Z2787,(R Z7797 u104 104),Z2787,Z2787⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4119 u12 12) u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1304 u73 73) u81 81),Z5212,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2244,Z6560,Z2244,Z2244⟩,(R u124 Z3080 124)⟩,⟨⟨(R u1 Z414 1),(R (R Z4746 u12 12) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u124 Z1446 124),Z5464,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2398 45),(R Z6810 u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3317⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4914 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1712,Z6018,Z1712,Z1712⟩,⟨(R u49 Z2588 49),Z7516,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3582⟩,⟨⟨(R Z1040 u88 88),(R (R Z4996 u12 12) u76 76),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1976 u104 104),Z6352,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u56 (R u24 Z2847 24) 56),(R Z7831 u64 64),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4335,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1343,Z5302,Z1343,Z1343⟩,⟨(R u45 Z2297 45),(R Z6620 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u124 Z3096 124)⟩,⟨⟨Z525,Z4782,Z525,Z525⟩,⟨(R u93 Z1493 93),Z5575,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6870,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3351⟩,⟨⟨(R u66 Z926 66),(R (R Z4935 u12 12) u76 76),(R u66 Z926 66),(R u66 Z926 66)⟩,⟨(R u103 (R u99 Z1797 99) 103),Z6080,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u124 Z2668 124),Z7553,(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3637⟩,⟨⟨Z1114,(R (R Z5020 u12 12) u76 76),Z1114,Z1114⟩,⟨(R u45 Z2084 45),Z6392,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2953,Z3868⟩⟩,⟨⟨⟨Z289,Z4535,Z289,Z289⟩,⟨Z1380,Z5338,Z1380,Z1380⟩,⟨(R u109 Z2324 109),Z6654,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3181 u64 64)⟩,⟨⟨Z671,Z4817,Z671,Z671⟩,⟨(R u29 Z1510 29),Z5724,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2507 113),(R Z7087 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3430⟩,⟨⟨(R (R Z986 u67 67) u81 81),(R (R Z4954 u12 12) u76 76),(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R u99 Z1847 99),Z6150,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2751,(R Z7709 u104 104),Z2751,Z2751⟩,Z3718⟩,⟨⟨Z1191,Z5058,Z1191,Z1191⟩,⟨Z2165,Z6438,Z2165,Z2165⟩,(R u124 Z2986 124),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R (R Z4077 u12 12) u76 76),(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨(R u24 Z1215 24),Z5158,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u99 Z2217 99),(R Z6538 u104 104),(R u99 Z2217 99),(R u99 Z2217 99)⟩,(R u124 Z3032 124)⟩,⟨⟨Z354,(R (R Z4733 u12 12) u76 76),Z354,Z354⟩,⟨Z1413,Z5383,Z1413,Z1413⟩,⟨(R u109 Z2361 109),Z6713,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3263⟩,⟨⟨(R u80 Z811 80),Z4887,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u93 Z1594 93),Z5988,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2553 113),(R Z7352 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3501⟩,⟨⟨Z1009,(R (R Z4980 u12 12) u76 76),Z1009,Z1009⟩,⟨Z1947,Z6242,Z1947,Z1947⟩,⟨Z2802,(R Z7803 u104 104),Z2802,Z2802⟩,Z3764⟩⟩,⟨⟨⟨Z160,Z4163,Z160,Z160⟩,⟨Z1317,Z5220,Z1317,Z1317⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z6566 u64 64),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,(R u124 Z3084 124)⟩,⟨⟨Z466,Z4753,Z466,Z466⟩,⟨(R u124 Z1454 124),Z5493,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2412 109),Z6833,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3321⟩,⟨⟨Z883,(R (R Z4920 u12 12) u76 76),Z883,Z883⟩,⟨(R Z1734 u2 2),(R Z6026 u64 64),(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z7525,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,Z3591⟩,⟨⟨Z1065,(R (R Z5002 u12 12) u76 76),Z1065,Z1065⟩,⟨(R u103 (R u99 Z2022 99) 103),Z6364,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,(R u56 (R u24 Z2859 24) 56),Z3845⟩⟩,⟨⟨⟨Z249,Z4379,Z249,Z249⟩,⟨(R Z1355 u94 94),Z5317,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u45 Z2312 45),(R (R Z6627 u64 64) u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u124 Z3101 124)⟩,⟨⟨(R Z536 u12 12),Z4790,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1497 93),Z5608,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2482 u104 104),(R Z6893 u104 104),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3359⟩,⟨⟨Z941,(R (R Z4939 u12 12) u76 76),Z941,Z941⟩,⟨Z1829,Z6090,Z1829,Z1829⟩,⟨(R u49 Z2682 49),Z7582,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3656⟩,⟨⟨(R (R Z1143 u88 88) u94 94),(R (R Z5027 u12 12) u76 76),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R (R Z2133 u73 73) u97 97),Z6406,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,(R Z2968 u60 60),Z3876⟩⟩,⟨⟨⟨Z293,Z4583,Z293,Z293⟩,⟨Z1388,Z5342,Z1388,Z1388⟩,⟨Z2329,Z6662,Z2329,Z2329⟩,Z3201⟩,⟨⟨Z696,Z4829,Z696,Z696⟩,⟨(R u29 Z1556 29),Z5800,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2515 113),(R (R Z7151 u64 64) u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3455⟩,⟨⟨Z991,(R (R Z4959 u12 12) u76 76),Z991,Z991⟩,⟨(R u99 Z1854 99),(R Z6168 u64 64),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2769,(R Z7726 u64 64),Z2769,Z2769⟩,Z3726⟩,⟨⟨(R Z1196 u88 88),Z5068,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2176,(R Z6448 u64 64),Z2176,Z2176⟩,Z2990,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R (R Z4087 u12 12) u76 76),(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5176,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u99 Z2229 99),Z6544,(R u99 Z2229 99),(R u99 Z2229 99)⟩,Z3037⟩,⟨⟨(R u24 Z365 24),(R (R Z4737 u12 12) u76 76),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1424,Z5425,Z1424,Z1424⟩,⟨(R u109 Z2365 109),(R Z6763 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R u124 Z3296 124)⟩,⟨⟨(R u80 Z818 80),(R (R Z4905 u12 12) u76 76),(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6002,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2557 113),(R Z7382 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3517⟩,⟨⟨Z1023,(R (R Z4985 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1960,Z6272,Z1960,Z1960⟩,⟨(R u103 Z2829 103),(R (R Z7811 u64 64) u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3771⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u12 12),Z4211,(R (R Z165 u2 2) u12 12),(R (R Z165 u2 2) u12 12)⟩,⟨Z1327,Z5242,Z1327,Z1327⟩,⟨(R u124 Z2271 124),(R Z6604 u104 104),(R u124 Z2271 124),(R u124 Z2271 124)⟩,(R u124 Z3088 124)⟩,⟨⟨(R (R Z483 u2 2) u12 12),Z4757,(R (R Z483 u2 2) u12 12),(R (R Z483 u2 2) u12 12)⟩,⟨(R u29 Z1472 29),Z5537,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6842,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3326⟩,⟨⟨(R Z906 u2 2),(R (R Z4924 u12 12) u76 76),(R Z906 u2 2),(R Z906 u2 2)⟩,⟨Z1749,Z6046,Z1749,Z1749⟩,⟨(R u113 Z2614 113),(R Z7541 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3614⟩,⟨⟨(R (R Z1091 u69 69) u81 81),(R (R Z5007 u12 12) u76 76),(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R u56 Z2044 56),Z6374,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u113 Z2921 113),Z3850⟩⟩,⟨⟨⟨Z263,Z4415,Z263,Z263⟩,⟨Z1360,Z5322,Z1360,Z1360⟩,⟨(R u109 Z2316 109),Z6634,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R (R (R Z560 u67 67) u73 73) u76 76),Z4802,(R (R (R Z560 u67 67) u73 73) u76 76),(R (R (R Z560 u67 67) u73 73) u76 76)⟩,⟨(R u29 Z1502 29),Z5620,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2494 49),Z6953,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3382⟩,⟨⟨Z958,(R (R Z4943 u12 12) u76 76),Z958,Z958⟩,⟨Z1833,Z6118,Z1833,Z1833⟩,⟨Z2731,(R Z7606 u104 104),Z2731,Z2731⟩,Z3675⟩,⟨⟨Z1148,(R (R Z5040 u12 12) u76 76),Z1148,Z1148⟩,⟨Z2151,(R Z6418 u104 104),Z2151,Z2151⟩,(R u124 Z2973 124),Z3880⟩⟩,⟨⟨⟨Z305,Z4603,Z305,Z305⟩,⟨Z1400,Z5351,Z1400,Z1400⟩,⟨(R u45 Z2333 45),Z6674,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3208 u94 94)⟩,⟨⟨(R Z722 u94 94),Z4842,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u29 Z1566 29),Z5852,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2524 49),Z7210,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3462⟩,⟨⟨Z997,(R (R Z4965 u12 12) u76 76),Z997,Z997⟩,⟨(R u45 Z1880 45),Z6192,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2779,(R Z7742 u104 104),Z2779,Z2779⟩,Z3735⟩,⟨⟨Z1200,Z5075,Z1200,Z1200⟩,⟨Z2184,(R Z6504 u104 104),Z2184,Z2184⟩,Z3011,Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4063 u12 12) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5101,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2189,Z6514,Z2189,Z2189⟩,(R Z3023 u60 60)⟩,⟨⟨(R Z323 u39 39),Z4667,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1406,Z5361,Z1406,Z1406⟩,⟨(R u45 Z2338 45),Z6694,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u80 Z755 80),Z4859,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1581 93),Z5962,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2530 49),(R Z7265 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3489⟩,⟨⟨(R u24 Z1002 24),(R (R Z4970 u12 12) u76 76),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1924,Z6210,Z1924,Z1924⟩,⟨(R Z2784 u120 120),(R Z7758 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4103 u12 12) u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1281 93),Z5203,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2238,Z6552,Z2238,Z2238⟩,Z3044⟩,⟨⟨(R u80 Z390 80),(R (R Z4742 u12 12) u76 76),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1441,Z5457,Z1441,Z1441⟩,⟨(R u45 Z2386 45),Z6800,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3306⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4910 u12 12) u76 76),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6012,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2577 49),Z7495,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3572⟩,⟨⟨(R Z1037 u88 88),(R (R Z4992 u12 12) u76 76),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1973 u104 104),(R Z6291 u64 64),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2835 u120 120),(R Z7822 u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z3799⟩⟩,⟨⟨⟨(R u66 Z183 66),Z4247,(R u66 Z183 66),(R u66 Z183 66)⟩,⟨Z1337,Z5293,Z1337,Z1337⟩,⟨(R u124 Z2282 124),(R Z6614 u104 104),(R u124 Z2282 124),(R u124 Z2282 124)⟩,(R u124 Z3093 124)⟩,⟨⟨(R (R Z508 u73 73) u76 76),Z4773,(R (R Z508 u73 73) u76 76),(R (R Z508 u73 73) u76 76)⟩,⟨(R u93 Z1490 93),Z5558,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2457 u16 16),(R (R Z6862 u64 64) u104 104),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3337⟩,⟨⟨Z922,(R (R Z4930 u12 12) u76 76),Z922,Z922⟩,⟨(R u66 Z1757 66),(R Z6070 u104 104),(R u66 Z1757 66),(R u66 Z1757 66)⟩,⟨(R Z2652 u60 60),Z7546,(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3620⟩,⟨⟨(R u24 Z1107 24),(R (R Z5015 u12 12) u76 76),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u56 Z2049 56),Z6384,(R u56 Z2049 56),(R u56 Z2049 56)⟩,Z2942,Z3857⟩⟩,⟨⟨⟨(R u66 Z286 66),Z4491,(R u66 Z286 66),(R u66 Z286 66)⟩,⟨Z1370,Z5330,Z1370,Z1370⟩,⟨(R u109 Z2321 109),(R Z6649 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4814,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1507 29),Z5716,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2504 49),(R Z7013 u104 104),(R u49 Z2504 49),(R u49 Z2504 49)⟩,Z3422⟩,⟨⟨Z971,(R (R Z4951 u12 12) u76 76),Z971,Z971⟩,⟨Z1838,Z6142,Z1838,Z1838⟩,⟨(R u56 Z2748 56),Z7690,(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3710⟩,⟨⟨(R u24 Z1158 24),(R (R Z5049 u12 12) u76 76),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2159,Z6428,Z2159,Z2159⟩,(R u124 Z2983 124),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),(R (R Z4071 u12 12) u76 76),(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨(R u24 Z1212 24),Z5127,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z2210 u35 35),Z6528,(R Z2210 u35 35),(R Z2210 u35 35)⟩,(R u124 Z3029 124)⟩,⟨⟨(R u103 Z346 103),Z4691,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1410,Z5376,Z1410,Z1410⟩,⟨(R u109 Z2358 109),(R Z6708 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3259⟩,⟨⟨(R u80 Z805 80),Z4869,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u93 Z1591 93),Z5978,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2550 113),Z7284,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3496⟩,⟨⟨(R u24 Z1006 24),(R (R Z4977 u12 12) u76 76),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1943,Z6218,Z1943,Z1943⟩,⟨(R u56 Z2789 56),(R Z7799 u104 104),(R u56 Z2789 56),(R u56 Z2789 56)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4123,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1307,Z5213,Z1307,Z1307⟩,⟨Z2247,Z6562,Z2247,Z2247⟩,(R u124 Z3081 124)⟩,⟨⟨(R u1 Z421 1),(R (R Z4749 u12 12) u76 76),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u124 Z1448 124),Z5466,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u109 Z2409 109),Z6811,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3318⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4915 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1723,Z6020,Z1723,Z1723⟩,⟨(R u49 Z2590 49),(R Z7521 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3585⟩,⟨⟨(R Z1041 u88 88),(R (R Z4997 u12 12) u76 76),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u103 (R u99 Z2015 99) 103),Z6358,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨(R u56 (R u24 Z2850 24) 56),Z7833,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4343,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1349,Z5312,Z1349,Z1349⟩,⟨(R u45 Z2299 45),(R Z6622 u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u124 Z3097 124)⟩,⟨⟨Z530,Z4783,Z530,Z530⟩,⟨(R u93 Z1494 93),Z5588,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6873 u64 64),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3352⟩,⟨⟨Z927,(R (R Z4936 u12 12) u76 76),Z927,Z927⟩,⟨(R u103 (R u99 Z1808 99) 103),Z6082,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u124 Z2669 124),Z7554,(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3639⟩,⟨⟨Z1131,(R (R Z5022 u12 12) u76 76),Z1131,Z1131⟩,⟨(R u109 Z2110 109),Z6396,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2964,Z3873⟩⟩,⟨⟨⟨(R u66 Z290 66),Z4547,(R u66 Z290 66),(R u66 Z290 66)⟩,⟨Z1381,Z5339,Z1381,Z1381⟩,⟨(R u109 Z2325 109),Z6656,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z693 u16 16),Z4824,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1553,Z5732,Z1553,Z1553⟩,⟨(R u113 Z2508 113),Z7089,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3451⟩,⟨⟨(R (R Z988 u67 67) u81 81),(R (R Z4955 u12 12) u76 76),(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R u99 Z1848 99),Z6154,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2752,(R (R Z7711 u64 64) u104 104),Z2752,Z2752⟩,Z3719⟩,⟨⟨Z1192,Z5060,Z1192,Z1192⟩,⟨Z2170,Z6440,Z2170,Z2170⟩,(R u124 Z2987 124),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R (R Z4079 u12 12) u76 76),(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5159,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u99 Z2220 99),(R Z6540 u104 104),(R u99 Z2220 99),(R u99 Z2220 99)⟩,(R u124 Z3033 124)⟩,⟨⟨(R u24 Z356 24),(R (R Z4734 u12 12) u76 76),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1414,Z5385,Z1414,Z1414⟩,⟨(R u109 Z2362 109),(R Z6723 u104 104),(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R u124 Z3291 124)⟩,⟨⟨(R u80 Z812 80),Z4888,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u93 Z1595 93),Z5990,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2554 113),(R Z7361 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3503⟩,⟨⟨Z1017,(R (R Z4981 u12 12) u76 76),Z1017,Z1017⟩,⟨Z1948,Z6254,Z1948,Z1948⟩,⟨Z2805,(R Z7804 u104 104),Z2805,Z2805⟩,Z3765⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u12 12),Z4183,(R (R Z162 u2 2) u12 12),(R (R Z162 u2 2) u12 12)⟩,⟨Z1321,Z5225,Z1321,Z1321⟩,⟨(R (R Z2267 u12 12) u60 60),(R Z6567 u64 64),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,(R u124 Z3085 124)⟩,⟨⟨Z469,Z4754,Z469,Z469⟩,⟨(R u124 Z1457 124),Z5511,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6838 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3323⟩,⟨⟨Z894,(R (R Z4921 u12 12) u76 76),Z894,Z894⟩,⟨(R Z1735 u2 2),(R Z6028 u64 64),(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨(R u113 Z2605 113),(R Z7530 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3595⟩,⟨⟨(R u93 Z1070 93),(R (R Z5003 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6370 u104 104),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R (R u56 Z2861 56) u64 64),Z3847⟩⟩,⟨⟨⟨Z256,Z4383,Z256,Z256⟩,⟨(R Z1356 u94 94),Z5318,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u109 Z2313 109),(R (R Z6628 u64 64) u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u124 Z3102 124)⟩,⟨⟨(R Z537 u12 12),Z4794,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1498 93),Z5610,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2490 49),(R Z6909 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3372⟩,⟨⟨Z953,(R (R Z4940 u12 12) u76 76),Z953,Z953⟩,⟨Z1830,(R Z6100 u64 64),Z1830,Z1830⟩,⟨(R u113 Z2708 113),(R Z7587 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3665⟩,⟨⟨(R (R Z1145 u88 88) u94 94),(R (R Z5028 u12 12) u76 76),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2136,Z6408,Z2136,Z2136⟩,(R Z2969 u60 60),Z3877⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4587,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1391,Z5345,Z1391,Z1391⟩,⟨(R u45 Z2330 45),Z6664,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3205⟩,⟨⟨(R u80 Z708 80),Z4831,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1557 29),Z5801,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7157 u64 64),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3456⟩,⟨⟨(R u24 Z994 24),(R (R Z4960 u12 12) u76 76),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1870 u104 104),Z6178,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2770,(R Z7729 u64 64),Z2770,Z2770⟩,Z3729⟩,⟨⟨(R Z1197 u88 88),Z5071,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2179,Z6494,Z2179,Z2179⟩,Z2991,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R (R Z4095 u12 12) u76 76),(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨(R u56 (R u24 Z1220 24) 56),Z5177,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨(R u99 Z2230 99),Z6545,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3038⟩,⟨⟨(R u24 Z369 24),(R (R Z4738 u12 12) u76 76),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R (R Z1437 u12 12) u60 60),Z5432,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨Z2381,(R Z6778 u64 64),Z2381,Z2381⟩,(R u124 Z3297 124)⟩,⟨⟨(R u80 Z819 80),(R (R Z4906 u12 12) u76 76),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u80 Z1638 80),Z6004,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2558 113),(R Z7396 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3559⟩,⟨⟨Z1024,(R (R Z4986 u12 12) u76 76),Z1024,Z1024⟩,⟨Z1967,Z6274,Z1967,Z1967⟩,⟨(R u103 Z2830 103),(R (R Z7814 u64 64) u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3773⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4215,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1328,Z5257,Z1328,Z1328⟩,⟨(R u124 Z2274 124),(R Z6606 u104 104),(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u124 Z3089 124)⟩,⟨⟨(R u66 Z502 66),Z4758,(R u66 Z502 66),(R u66 Z502 66)⟩,⟨(R u29 Z1475 29),Z5541,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6847 u64 64),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3328⟩,⟨⟨(R Z907 u2 2),(R (R Z4925 u12 12) u76 76),(R Z907 u2 2),(R Z907 u2 2)⟩,⟨Z1750,Z6048,Z1750,Z1750⟩,⟨(R u113 (R u99 Z2615 99) 113),(R Z7542 u104 104),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,Z3615⟩,⟨⟨Z1095,(R (R Z5010 u12 12) u76 76),Z1095,Z1095⟩,⟨Z2045,Z6376,Z2045,Z2045⟩,(R u113 Z2927 113),Z3852⟩⟩,⟨⟨⟨Z267,Z4443,Z267,Z267⟩,⟨Z1364,Z5325,Z1364,Z1364⟩,⟨(R u109 Z2317 109),Z6636,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R (R (R Z562 u67 67) u73 73) u76 76),Z4803,(R (R (R Z562 u67 67) u73 73) u76 76),(R (R (R Z562 u67 67) u73 73) u76 76)⟩,⟨(R u29 Z1503 29),Z5636,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2496 49),(R Z6991 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3384⟩,⟨⟨Z959,(R (R Z4945 u12 12) u76 76),Z959,Z959⟩,⟨Z1834,Z6120,Z1834,Z1834⟩,⟨Z2734,(R (R Z7611 u64 64) u104 104),Z2734,Z2734⟩,Z3677⟩,⟨⟨(R u24 Z1151 24),(R (R Z5041 u12 12) u76 76),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2152,(R Z6420 u104 104),Z2152,Z2152⟩,(R u124 Z2975 124),Z3881⟩⟩,⟨⟨⟨Z308,Z4615,Z308,Z308⟩,⟨Z1401,Z5352,Z1401,Z1401⟩,⟨(R u45 Z2334 45),Z6678,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3209 u94 94)⟩,⟨⟨Z724,Z4849,Z724,Z724⟩,⟨(R u29 Z1567 29),Z5856,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2525 49),(R Z7214 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3463⟩,⟨⟨Z998,(R (R Z4966 u12 12) u76 76),Z998,Z998⟩,⟨(R Z1894 u39 39),Z6194,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2780,(R (R Z7747 u64 64) u104 104),Z2780,Z2780⟩,Z3737⟩,⟨⟨(R u24 Z1203 24),Z5083,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2185,Z6506,Z2185,Z2185⟩,Z3016,(R (R Z4051 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4065 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u24 Z1209 24),Z5109,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2193,Z6516,Z2193,Z2193⟩,(R Z3024 u60 60)⟩,⟨⟨Z334,Z4671,Z334,Z334⟩,⟨Z1407,Z5362,Z1407,Z1407⟩,⟨(R u45 Z2339 45),(R Z6698 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3237⟩,⟨⟨(R u80 Z756 80),Z4861,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1582 93),Z5966,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2531 49),(R Z7269 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3491⟩,⟨⟨Z1003,(R (R Z4972 u12 12) u76 76),Z1003,Z1003⟩,⟨Z1936,Z6212,Z1936,Z1936⟩,⟨Z2785,(R Z7762 u64 64),Z2785,Z2785⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4115 u12 12) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1287 93),Z5209,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2242,Z6554,Z2242,Z2242⟩,Z3051⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4744 u12 12) u76 76),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u124 Z1443 124),Z5459,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2394 45),(R Z6805 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R u124 Z3309 124)⟩,⟨⟨(R u80 (R Z828 u76 76) 80),(R (R Z4911 u12 12) u76 76),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6014,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2579 49),(R Z7500 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3575⟩,⟨⟨(R Z1038 u88 88),(R (R Z4993 u12 12) u76 76),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1974 u104 104),(R Z6292 u64 64),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u56 Z2843 56),(R Z7826 u64 64),(R u56 Z2843 56),(R u56 Z2843 56)⟩,Z3800⟩⟩,⟨⟨⟨Z186,Z4251,Z186,Z186⟩,⟨Z1341,Z5298,Z1341,Z1341⟩,⟨(R u124 Z2285 124),(R Z6616 u104 104),(R u124 Z2285 124),(R u124 Z2285 124)⟩,(R u124 Z3094 124)⟩,⟨⟨Z512,Z4774,Z512,Z512⟩,⟨(R u93 Z1491 93),Z5570,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6863,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3339⟩,⟨⟨(R u66 Z923 66),(R (R Z4931 u12 12) u76 76),(R u66 Z923 66),(R u66 Z923 66)⟩,⟨(R Z1759 u97 97),Z6074,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u124 Z2662 124),(R Z7551 u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3632⟩,⟨⟨(R u24 Z1108 24),(R (R Z5016 u12 12) u76 76),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u56 Z2050 56),Z6386,(R u56 Z2050 56),(R u56 Z2050 56)⟩,Z2946,Z3861⟩⟩,⟨⟨⟨Z287,Z4527,Z287,Z287⟩,⟨Z1376,Z5334,Z1376,Z1376⟩,⟨(R u109 Z2322 109),(R Z6651 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3158⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4815,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1508 29),Z5718,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2505 49),(R (R Z7015 u64 64) u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3427⟩,⟨⟨Z980,(R (R Z4952 u12 12) u76 76),Z980,Z980⟩,⟨(R Z1839 u35 35),Z6146,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u56 Z2749 56),(R Z7696 u64 64),(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3712⟩,⟨⟨Z1186,(R (R Z5050 u12 12) u76 76),Z1186,Z1186⟩,⟨Z2161,Z6430,Z2161,Z2161⟩,(R u124 Z2984 124),(R (R Z3975 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R (R Z4073 u12 12) u76 76),(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨(R u24 Z1213 24),Z5136,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R Z2211 u35 35),(R Z6532 u64 64),(R Z2211 u35 35),(R Z2211 u35 35)⟩,(R u124 Z3030 124)⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4707,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1411,Z5380,Z1411,Z1411⟩,⟨(R u109 Z2359 109),(R Z6710 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3260⟩,⟨⟨(R u80 Z806 80),Z4870,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1592 93),Z5980,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2551 113),(R Z7312 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3498⟩,⟨⟨(R u24 Z1007 24),(R (R Z4978 u12 12) u76 76),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1945,Z6224,Z1945,Z1945⟩,⟨(R u56 Z2792 56),(R Z7800 u104 104),(R u56 Z2792 56),(R u56 Z2792 56)⟩,Z3762⟩⟩,⟨⟨⟨Z141,Z4151,Z141,Z141⟩,⟨Z1310,Z5215,Z1310,Z1310⟩,⟨Z2253,Z6564,Z2253,Z2253⟩,(R u124 Z3082 124)⟩,⟨⟨Z459,(R (R Z4750 u12 12) u76 76),Z459,Z459⟩,⟨Z1450,Z5471,Z1450,Z1450⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6812,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3319⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4916 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1729,Z6022,Z1729,Z1729⟩,⟨(R u113 Z2602 113),(R Z7523 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3586⟩,⟨⟨Z1042,(R (R Z5000 u12 12) u76 76),Z1042,Z1042⟩,⟨(R u103 (R u99 Z2016 99) 103),Z6360,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨(R u56 (R u24 Z2853 24) 56),(R Z7847 u64 64),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4347,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1353,Z5313,Z1353,Z1353⟩,⟨(R u45 Z2303 45),(R Z6624 u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u124 Z3098 124)⟩,⟨⟨Z531,Z4784,Z531,Z531⟩,⟨(R u93 Z1495 93),Z5591,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u80 Z2477 80),(R Z6877 u64 64),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3355⟩,⟨⟨(R Z931 u81 81),(R (R Z4937 u12 12) u76 76),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u99 (R (R Z1815 u67 67) u97 97) 99),Z6084,(R u99 (R (R Z1815 u67 67) u97 97) 99),(R u99 (R (R Z1815 u67 67) u97 97) 99)⟩,⟨(R u124 Z2674 124),(R Z7556 u64 64),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3641⟩,⟨⟨Z1140,(R (R Z5023 u12 12) u76 76),Z1140,Z1140⟩,⟨(R u109 Z2115 109),(R Z6398 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2965,Z3874⟩⟩,⟨⟨⟨(R u66 Z291 66),Z4551,(R u66 Z291 66),(R u66 Z291 66)⟩,⟨Z1382,Z5340,Z1382,Z1382⟩,⟨(R u109 Z2326 109),Z6658,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3183⟩,⟨⟨(R Z694 u16 16),Z4827,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1554 29),Z5737,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2511 113),(R Z7127 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3452⟩,⟨⟨Z989,(R (R Z4956 u12 12) u76 76),Z989,Z989⟩,⟨(R u99 Z1852 99),Z6156,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2754,(R Z7717 u64 64),Z2754,Z2754⟩,Z3722⟩,⟨⟨Z1193,Z5062,Z1193,Z1193⟩,⟨Z2171,Z6444,Z2171,Z2171⟩,(R u124 Z2988 124),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R (R Z4083 u12 12) u76 76),(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨(R u56 (R u24 Z1217 24) 56),Z5163,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨(R u99 Z2223 99),Z6541,(R u99 Z2223 99),(R u99 Z2223 99)⟩,(R u124 Z3034 124)⟩,⟨⟨(R u24 Z359 24),(R (R Z4735 u12 12) u76 76),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1415,Z5410,Z1415,Z1415⟩,⟨(R u109 Z2363 109),(R Z6730 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3293⟩,⟨⟨(R u80 Z813 80),Z4903,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1606,(R Z5998 u104 104),Z1606,Z1606⟩,⟨(R u113 Z2555 113),(R Z7370 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3505⟩,⟨⟨Z1018,(R (R Z4982 u12 12) u76 76),Z1018,Z1018⟩,⟨Z1950,(R Z6262 u104 104),Z1950,Z1950⟩,⟨(R u103 Z2827 103),(R (R Z7807 u64 64) u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3767⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u12 12),Z4187,(R (R Z163 u2 2) u12 12),(R (R Z163 u2 2) u12 12)⟩,⟨Z1322,Z5229,Z1322,Z1322⟩,⟨Z2269,(R Z6568 u64 64),Z2269,Z2269⟩,(R u124 Z3086 124)⟩,⟨⟨Z478,Z4755,Z478,Z478⟩,⟨(R u29 Z1468 29),Z5521,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2420 109),(R Z6840 u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3324⟩,⟨⟨(R Z904 u2 2),(R (R Z4922 u12 12) u76 76),(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R Z1736 u2 2),Z6034,(R Z1736 u2 2),(R Z1736 u2 2)⟩,⟨(R u113 Z2612 113),(R Z7539 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3596⟩,⟨⟨(R u93 Z1077 93),(R (R Z5005 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u56 Z2042 56),(R Z6371 u104 104),(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u49 Z2895 49),Z3848⟩⟩,⟨⟨⟨Z261,Z4387,Z261,Z261⟩,⟨(R Z1358 u94 94),Z5320,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 Z2314 109),Z6630,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u124 Z3103 124)⟩,⟨⟨Z557,Z4799,Z557,Z557⟩,⟨(R (R u93 Z1499 93) u94 94),Z5615,(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R u49 Z2492 49),Z6912,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3373⟩,⟨⟨Z954,(R (R Z4941 u12 12) u76 76),Z954,Z954⟩,⟨Z1831,Z6106,Z1831,Z1831⟩,⟨(R u113 Z2713 113),(R Z7596 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3671⟩,⟨⟨(R Z1146 u94 94),(R (R Z5036 u12 12) u76 76),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2146,Z6410,Z2146,Z2146⟩,(R Z2970 u60 60),Z3878⟩⟩,⟨⟨⟨Z300,Z4595,Z300,Z300⟩,⟨Z1394,Z5347,Z1394,Z1394⟩,⟨(R u45 Z2331 45),Z6668,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3206 u94 94)⟩,⟨⟨(R u80 Z710 80),Z4837,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1564 29),Z5802,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2522,(R Z7207 u104 104),Z2522,Z2522⟩,Z3458⟩,⟨⟨(R u24 Z995 24),(R (R Z4961 u12 12) u76 76),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1871,Z6180,Z1871,Z1871⟩,⟨Z2777,(R Z7731 u64 64),Z2777,Z2777⟩,Z3732⟩,⟨⟨(R Z1198 u88 88),Z5072,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2180,Z6496,Z2180,Z2180⟩,Z2997,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R (R Z4097 u12 12) u76 76),(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨(R u56 (R u24 Z1221 24) 56),Z5181,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨(R u99 Z2232 99),Z6546,(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3041⟩,⟨⟨(R u24 Z372 24),(R (R Z4739 u12 12) u76 76),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R (R Z1438 u12 12) u60 60),Z5433,(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨Z2382,Z6793,Z2382,Z2382⟩,Z3300⟩,⟨⟨(R u80 Z823 80),(R (R Z4907 u12 12) u76 76),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u80 Z1642 80),Z6006,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2574,Z7490,Z2574,Z2574⟩,Z3563⟩,⟨⟨Z1025,(R (R Z4989 u12 12) u76 76),Z1025,Z1025⟩,⟨Z1969,Z6278,Z1969,Z1969⟩,⟨Z2831,(R (R Z7816 u64 64) u104 104),Z2831,Z2831⟩,Z3793⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u12 12),Z4219,(R (R Z167 u2 2) u12 12),(R (R Z167 u2 2) u12 12)⟩,⟨Z1329,Z5267,Z1329,Z1329⟩,⟨(R u124 Z2276 124),(R Z6608 u104 104),(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R u124 Z3090 124)⟩,⟨⟨(R u66 Z503 66),Z4761,(R u66 Z503 66),(R u66 Z503 66)⟩,⟨(R u29 Z1476 29),Z5549,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2424 109),(R Z6856 u104 104),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3331⟩,⟨⟨(R Z908 u2 2),(R (R Z4926 u12 12) u76 76),(R Z908 u2 2),(R Z908 u2 2)⟩,⟨(R u66 Z1751 66),Z6050,(R u66 Z1751 66),(R u66 Z1751 66)⟩,⟨(R u113 Z2616 113),(R Z7543 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3616⟩,⟨⟨(R u24 Z1096 24),(R (R Z5011 u12 12) u76 76),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u56 Z2046 56),Z6378,(R u56 Z2046 56),(R u56 Z2046 56)⟩,(R u113 Z2928 113),Z3854⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4447,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨Z1366,Z5327,Z1366,Z1366⟩,⟨(R u109 Z2318 109),Z6638,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R (R Z563 u67 67) u76 76),Z4804,(R (R Z563 u67 67) u76 76),(R (R Z563 u67 67) u76 76)⟩,⟨(R u29 Z1504 29),Z5645,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2497 49),(R Z6993 u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3385⟩,⟨⟨Z960,(R (R Z4946 u12 12) u76 76),Z960,Z960⟩,⟨Z1835,Z6128,Z1835,Z1835⟩,⟨(R u56 Z2736 56),Z7612,(R u56 Z2736 56),(R u56 Z2736 56)⟩,Z3679⟩,⟨⟨(R u24 Z1152 24),(R (R Z5042 u12 12) u76 76),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2156,Z6422,Z2156,Z2156⟩,(R u124 Z2976 124),Z3882⟩⟩,⟨⟨⟨Z314,Z4619,Z314,Z314⟩,⟨Z1402,Z5353,Z1402,Z1402⟩,⟨(R u45 Z2335 45),Z6680,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3211⟩,⟨⟨Z742,Z4850,Z742,Z742⟩,⟨(R u29 Z1568 29),Z5862,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2526 49),(R Z7240 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3465⟩,⟨⟨Z999,(R (R Z4967 u12 12) u76 76),Z999,Z999⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6196,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2781 u120 120),Z7748,(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3738⟩,⟨⟨(R u24 Z1204 24),Z5088,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2186,Z6508,Z2186,Z2186⟩,Z3018,(R (R Z4055 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30795 ok30795)
