import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s31408 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3211601) (lf 7674674278363839266836) (lf 90119)) (node (lf 90673421238059478307651620) (lf 112155823800387) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48933166964745) (lf 918821191039942686) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892455) (lf 1130485978969063432) (lf 1892455) (lf 1892455))) (node (node (lf 109960357789828) (lf 94562496643088) (lf 118758396592166) (lf 109960357789828)) (node (lf 12953460909) (lf 86867055984656) (lf 12953460909) (lf 12953460909)) (node (lf 16040648847) (lf 1080987067414741036) (lf 16040648847) (lf 16040648847)) (node (lf 9372026984762366017710) (lf 11006148635) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 98966046916740) (lf 16107724828) (lf 98966046916740) (lf 98966046916740)) (node (lf 9076653869361651925142) (lf 117653516222480) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116066455) (lf 7896071253637961613364) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072701) (lf 91268592222216) (lf 2072701) (lf 2072701))) (node (node (lf 1835200) (lf 918833290969448500) (lf 1835200) (lf 1835200)) (node (lf 4362592287) (lf 918839882200645660) (lf 4362592287) (lf 4362592287)) (node (lf 1826911) (lf 9298059838636526469184) (lf 1826911) (lf 1826911)) (node (lf 3522847) (lf 7231952416195958210572) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7158066364012550996100) (lf 3473755) (lf 129752305074196) (lf 7158066364012550996100)) (node (lf 8707709976289488486564) (lf 138551552344148) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 972891882211819716) (lf 7895990184446622285868) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 15906726091) (lf 16845438984) (lf 15906726091) (lf 15906726091))) (node (node (lf 112159649513604) (lf 112163272884240) (lf 8707746009480191049784) (lf 112159649513604)) (node (lf 31339638579237) (lf 900815587817930768) (lf 31339638579237) (lf 31339638579237)) (node (lf 15101206733) (lf 7379517380278345973806) (lf 15101206733) (lf 15101206733)) (node (lf 16577880275) (lf 1130512371275055172) (lf 16577880275) (lf 16577880275))) (node (node (lf 819742003734659206) (lf 900827138461597726) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953526453) (lf 819741997224149020) (lf 12953526453) (lf 12953526453)) (node (lf 6510288969) (lf 963869282075836468) (lf 6510288969) (lf 6510288969)) (node (lf 1148555359906676926) (lf 7969930263337716285448) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 15369412773) (lf 100066497560630) (lf 15369412773) (lf 15369412773)) (node (lf 17114325167) (lf 131955086163996) (lf 17114325167) (lf 17114325167)) (node (lf 17114587295) (lf 1135039060378615872) (lf 17114587295) (lf 17114587295)) (node (lf 3359023) (lf 8707836057283482812428) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11074117765) (lf 3482023) (lf 7305739397988488773654) (lf 11074117765)) (node (lf 91276186993368266130636814) (lf 131956428505155) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59928820162573) (lf 8264961094718503436332) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057823949) (lf 738675560569667598) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 96217938911367) (lf 139651063988240) (lf 8781623064364780814404) (lf 96217938911367)) (node (lf 134702322573461) (lf 1135006070465789968) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327403610181) (lf 8265042160611307880494) (lf 64327403610181) (lf 64327403610181)) (node (lf 13798732086116386390070) (lf 14496784472) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1261038683465875464) (lf 1144021518340046878) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 2056381) (lf 131952938418204) (lf 2056381) (lf 2056381)) (node (lf 679963) (lf 7896071254737473241142) (lf 679963) (lf 679963)) (node (lf 3514795) (lf 5534689831825006821388) (lf 3514795) (lf 3514795))) (node (node (lf 8486322024707295297670) (lf 105558753935395) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663171) (lf 1144052852273938460) (lf 1663171) (lf 1663171)) (node (lf 843811) (lf 9372081006510169096264) (lf 843811) (lf 843811)) (node (lf 3391803) (lf 108861181181966) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4765048839) (lf 3473789) (lf 7231871364596804927524) (lf 4765048839)) (node (lf 8781505959783715618958) (lf 100059182235664) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8117504253868195217548) (lf 9371846803936382615596) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1648386740300103726) (lf 1130522263658627092) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 10035389090457605750796) (lf 109962102112284) (lf 130855843250256) (lf 10035389090457605750796)) (node (lf 65424767508519) (lf 131954280759312) (lf 65424767508519) (lf 65424767508519)) (node (lf 65427317907479) (lf 9298122879135705120814) (lf 65427317907479) (lf 65427317907479)) (node (lf 16577896665) (lf 7674485120582419595272) (lf 16577896665) (lf 16577896665))) (node (node (lf 1302559) (lf 810743601377476654) (lf 1302559) (lf 1302559)) (node (lf 4094074925) (lf 98961684070428) (lf 4094074925) (lf 4094074925)) (node (lf 9224371956932425629850) (lf 131953609834550) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3375385) (lf 7305586270103599759372) (lf 3375385) (lf 3375385))) (node (node (lf 101166882259080) (lf 918844288233209928) (lf 101166882259080) (lf 101166882259080)) (node (lf 12027736542807803314182) (lf 7084369466302363254814) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1990851) (lf 1144031961552699476) (lf 1990851) (lf 1990851)) (node (lf 3342661) (lf 7969732111551181389844) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204357) (lf 3424597) (lf 9076626827968315326484) (lf 1204357)) (node (lf 90673421238059478307602444) (lf 1135019267223158860) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 48933703852041) (lf 9371864810638310735902) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986798631) (lf 882790748243132424) (lf 7986798631) (lf 7986798631))) (node (node (lf 11476787339) (lf 107214463729680) (lf 7969876242132420296752) (lf 11476787339)) (node (lf 1080969475564880044) (lf 1144001175226662928) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1071978771065159822) (lf 1144046258291195948) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 132507057660081) (lf 1130537657895387172) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12080816260) (lf 139648916504604) (lf 12080816260) (lf 12080816260)) (node (lf 1515577) (lf 139646433132560) (lf 1515577) (lf 1515577)) (node (lf 9076770979996205891734) (lf 7527172400960118521908) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 114852565098911132447113276) (lf 96766150443016) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1351843) (lf 1008905283517022260) (lf 1351843) (lf 1351843)) (node (lf 8523341879) (lf 1135012667535654940) (lf 8523341879) (lf 8523341879)) (node (lf 8523604055) (lf 1080976073640476736) (lf 8523604055) (lf 8523604055)) (node (lf 3260709) (lf 8707691942095406694412) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630585349) (lf 3408225) (lf 6789140491931134230550) (lf 4630585349)) (node (lf 8707709976289488437388) (lf 1008923977362178134) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 972891882211803272) (lf 6715425585324827770924) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 9224444023324234301610) (lf 1130538755527983112) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112161729912964) (lf 117660831105040) (lf 118759604551736) (lf 112161729912964)) (node (lf 64324987412517) (lf 1008901980485435408) (lf 64324987412517) (lf 64324987412517)) (node (lf 16175079633) (lf 1080963977804431406) (lf 16175079633) (lf 16175079633)) (node (lf 68727329169461) (lf 13154607172) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 963870386419851398) (lf 86867056287774) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 499763) (lf 963857187447488540) (lf 499763) (lf 499763)) (node (lf 15101272265) (lf 1144013269855010868) (lf 15101272265) (lf 15101272265)) (node (lf 8523620417) (lf 118756383326216) (lf 8523620417) (lf 8523620417))) (node (node (lf 125906229436549) (lf 131953610481718) (lf 125906229436549) (lf 125906229436549)) (node (lf 11806208975238779568176) (lf 123151745450012) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 12986944728738600517712) (lf 1080976074177347656) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178801) (lf 7674512145478718750734) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221798021) (lf 3211639) (lf 9076626829067826954262) (lf 13221798021)) (node (lf 91277957943850287122137102) (lf 138554572562556) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827885064449117683724) (lf 7379562415175108132908) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507057627309) (lf 1130485979774369812) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9346855575561) (lf 94562496643100) (lf 135253084520516) (lf 9346855575561)) (node (lf 134702322458773) (lf 918834384642424848) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632900) (lf 7896125293534955274286) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880247) (lf 16846274670) (lf 16577880247) (lf 16577880247))) (node (node (lf 1261056277933621256) (lf 900814494413422636) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 2056383) (lf 819750793317302300) (lf 2056383) (lf 2056383)) (node (lf 1810643) (lf 7527172402059630149686) (lf 1810643) (lf 1810643)) (node (lf 3211529) (lf 7231790286609372577804) (lf 3211529) (lf 3211529))) (node (node (lf 12416589991) (lf 963875879145463872) (lf 12416589991) (lf 12416589991)) (node (lf 55530505183301) (lf 7895981169550786134046) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892581) (lf 1135019264605585484) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 135249460641806) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 3383707) (lf 7231952429390097743908) (lf 13355786375)) (node (lf 26941189365777) (lf 5637373968) (lf 26941189365777) (lf 26941189365777)) (node (lf 8707854109071898083468) (lf 1080976072298299436) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203907735783) (lf 738675561106538518) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10134659219) (lf 112155286855708) (lf 130856380121176) (lf 10134659219)) (node (lf 65424633159703) (lf 109956800512016) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151126) (lf 9371954891426951331886) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16510779608) (lf 6789068426640514777096) (lf 16510779608) (lf 16510779608))) (node (node (lf 10551960982613777399822) (lf 963865983540813870) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8389107757) (lf 1135006070465789980) (lf 8389107757) (lf 8389107757)) (node (lf 8389402717) (lf 9298122883533751631926) (lf 8389402717) (lf 8389402717)) (node (lf 3522841) (lf 6125057699778824273932) (lf 3522841) (lf 3522841))) (node (node (lf 11611234443) (lf 963880277192015907) (lf 11611234443) (lf 11611234443)) (node (lf 15503794375) (lf 1080963976730689566) (lf 15503794375) (lf 15503794375)) (node (lf 7852630117) (lf 139654083887188) (lf 7852630117) (lf 7852630117)) (node (lf 3342663) (lf 7231871355800711905300) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 107762072190996) (lf 1204359)) (node (lf 97318390243469) (lf 1144026463994478659) (lf 97318390243469) (lf 97318390243469)) (node (lf 110514274869385) (lf 1134993975838146590) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911015) (lf 936833943771676680) (lf 16040911015) (lf 16040911015))) (node (node (lf 24740957921293) (lf 105557613084688) (lf 114361021104176) (lf 24740957921293)) (node (lf 12282405043) (lf 900814488306286608) (lf 12282405043) (lf 12282405043)) (node (lf 53331750395977) (lf 7379508373079091216430) (lf 53331750395977) (lf 53331750395977)) (node (lf 1085498367919390896) (lf 16845766704) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5838725143) (lf 783715955963707422) (lf 5838725143) (lf 5838725143)) (node (lf 4362543157) (lf 1144031961552699408) (lf 4362543157) (lf 4362543157)) (node (lf 48934106603593) (lf 9298059832039456702516) (lf 48934106603593) (lf 48934106603593)) (node (lf 1139548161054572732) (lf 7305793433487435923464) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1351717) (lf 1135014320561684532) (lf 1351717) (lf 1351717)) (node (lf 12953575607) (lf 963880277192015900) (lf 12953575607) (lf 12953575607)) (node (lf 1843423) (lf 1008911876090396736) (lf 1843423) (lf 1843423)) (node (lf 3227943) (lf 108861046964236) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483200005) (lf 3514795) (lf 6789149499130388987926) (lf 2483200005)) (node (lf 26941189316623) (lf 1135024764781297750) (lf 26941189316623) (lf 26941189316623)) (node (lf 15772262603) (lf 7896017206044386557996) (lf 15772262603) (lf 15772262603)) (node (lf 13429788191944845590604) (lf 698140415009931276) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 25840603766799) (lf 16107462672) (lf 7674737355146901635140) (lf 25840603766799)) (node (lf 33538661720085) (lf 819754091852234768) (lf 33538661720085) (lf 33538661720085)) (node (lf 132506252353737) (lf 7527136368864564609070) (lf 132506252353737) (lf 132506252353737)) (node (lf 16443662517) (lf 1130522267014070342) (lf 16443662517) (lf 16443662517))) (node (node (lf 5972877333) (lf 131952335372318) (lf 5972877333) (lf 5972877333)) (node (lf 516139) (lf 810742494416699420) (lf 516139) (lf 516139)) (node (lf 761931) (lf 1080987067951611956) (lf 761931) (lf 761931)) (node (lf 211114689036352) (lf 129751499767816) (lf 211114689036352) (lf 211114689036352))) (node (node (lf 10847144912193109418018) (lf 1144014371850010678) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12953526449) (lf 131955757334556) (lf 12953526449) (lf 12953526449)) (node (lf 15101305049) (lf 1135017065582329928) (lf 15101305049) (lf 15101305049)) (node (lf 3424565) (lf 7231799294908138962958) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1543577607) (lf 3342711) (lf 108861718052886) (lf 1543577607)) (node (lf 131403519221927) (lf 139654083887171) (lf 131403519221927) (lf 131403519221927)) (node (lf 130305886871749) (lf 1080969475228434476) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127393965) (lf 828743699054944276) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 44531361898505) (lf 98966985670684) (lf 118760544075846) (lf 44531361898505)) (node (lf 9002839869819446395028) (lf 131953609588752) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726246480931749908) (lf 9371864819434403758126) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577781975) (lf 5460866824533992112136) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269907) (lf 94568939421740) (lf 1269907) (lf 1269907)) (node (lf 2056363) (lf 1008901980485435420) (lf 2056363) (lf 2056363)) (node (lf 1827027) (lf 1080973873946099766) (lf 1827027) (lf 1827027)) (node (lf 3162383) (lf 81373255860236) (lf 3162383) (lf 3162383))) (node (node (lf 11879620745) (lf 131954483134528) (lf 11879620745) (lf 11879620745)) (node (lf 125907840344261) (lf 783713202218582046) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876131) (lf 9371909871923351961676) (lf 1876131) (lf 1876131)) (node (lf 3473729) (lf 7231799298206673846292) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11208417415) (lf 3244417) (lf 108862657576996) (lf 11208417415)) (node (lf 1369129474381430800) (lf 138546786828304) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14966988999) (lf 1008900880974118956) (lf 14966988999) (lf 14966988999)) (node (lf 16175194287) (lf 936833944711200790) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161207443) (lf 13086916636) (lf 14161207443) (lf 14161207443)) (node (lf 93696104703966975552176150) (lf 1135017065582231568) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311441748119) (lf 7084369478396991160372) (lf 119311441748119) (lf 119311441748119)) (node (lf 16510550200) (lf 7969660047360073564168) (lf 16510550200) (lf 16510550200))) (node (node (lf 12819095695) (lf 1135002771931029550) (lf 12819095695) (lf 12819095695)) (node (lf 16980123837) (lf 918834384642424860) (lf 16980123837) (lf 16980123837)) (node (lf 6241820701) (lf 9371954895824997842998) (lf 6241820701) (lf 6241820701)) (node (lf 3473693) (lf 90169349013516) (lf 3473693) (lf 3473693))) (node (node (lf 8633859947400709554314) (lf 131954817695811) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430036103) (lf 7527136360068471586846) (lf 14430036103) (lf 14430036103)) (node (lf 6778560549) (lf 1144046261109768278) (lf 6778560549) (lf 6778560549)) (node (lf 3457353) (lf 7305703368091958116372) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1335435) (lf 3539287) (lf 7969930269934786052116) (lf 1335435)) (node (lf 130304007577741) (lf 16106815555) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311039013061) (lf 9298167906335885885470) (lf 119311039013061) (lf 119311039013061)) (node (lf 1108016365720617126) (lf 1130522262853320712) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 42334217805837) (lf 109964249595920) (lf 135251742343216) (lf 42334217805837)) (node (lf 16308953267) (lf 131952938418192) (lf 16308953267) (lf 16308953267)) (node (lf 1513254010118275088) (lf 1080962878292787246) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 7986913395) (lf 1098979474550980664) (lf 7986913395) (lf 7986913395))) (node (node (lf 118208171532435) (lf 864780749256523806) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953526455) (lf 138554572242960) (lf 12953526455) (lf 12953526455)) (node (lf 5973401673) (lf 8265060178308352278580) (lf 5973401673) (lf 5973401673)) (node (lf 115457101795695841518534718) (lf 7674737322161552801800) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12148121765) (lf 864791194952532022) (lf 12148121765) (lf 12148121765)) (node (lf 12819292335) (lf 1144024264971190300) (lf 12819292335) (lf 12819292335)) (node (lf 17114587351) (lf 1080981571198697536) (lf 17114587351) (lf 17114587351)) (node (lf 3375405) (lf 8781587004781436207116) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10000343173) (lf 3342691) (lf 6789194535126662774806) (lf 10000343173)) (node (lf 25841409253391) (lf 1144031961552699459) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388921925) (lf 9371756731943835041836) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104127639757) (lf 1130517865075179532) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9961448981879765196806) (lf 138546787147792) (lf 114362363281476) (lf 9961448981879765196806)) (node (lf 93091568025196665124454420) (lf 98961684070416) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16309215443) (lf 9298023799943902789678) (lf 16309215443) (lf 16309215443)) (node (lf 1135041812513980596) (lf 13959299099) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3825377289) (lf 1134993975838007326) (lf 3825377289) (lf 3825377289)) (node (lf 1564861) (lf 918828887084204060) (lf 1564861) (lf 1564861)) (node (lf 778315) (lf 9372080995515052818484) (lf 778315) (lf 778315)) (node (lf 3293443) (lf 5460875833932270125068) (lf 3293443) (lf 3293443))) (node (node (lf 12282355879) (lf 900827140743299136) (lf 12282355879) (lf 12282355879)) (node (lf 614467) (lf 1135030259721961500) (lf 614467) (lf 614467)) (node (lf 843877) (lf 9371909869724328706120) (lf 843877) (lf 843877)) (node (lf 3408183) (lf 90169483231246) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2617368583) (lf 3375485) (lf 118757322850326) (lf 2617368583)) (node (lf 7010555477762724118670) (lf 1144052856904466556) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306155323533) (lf 900814489111822380) (lf 130306155323533) (lf 130306155323533)) (node (lf 9298240007368015970476) (lf 936833944576983060) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 44533509398541) (lf 105564055535644) (lf 135253218738246) (lf 44533509398541)) (node (lf 31339772796967) (lf 918839882200645648) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106488855) (lf 1135002771931168814) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204310421687) (lf 7969624018563054534664) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10478164980977407000588) (lf 1135014320024813612) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362575925) (lf 819754091852234780) (lf 4362575925) (lf 4362575925)) (node (lf 1728715) (lf 7896125297933001785398) (lf 1728715) (lf 1728715)) (node (lf 3440913) (lf 9076464693983683182604) (lf 3440913) (lf 3440913))) (node (node (lf 101166882275492) (lf 1144019869408149568) (lf 101166882275492) (lf 101166882275492)) (node (lf 1026930679425286276) (lf 7896017198347805163550) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892515) (lf 1144046260438679628) (lf 1892515) (lf 1892515)) (node (lf 3178821) (lf 9002686729286012026900) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4899086345) (lf 13086457872) (lf 135250937036836) (lf 4899086345)) (node (lf 132503030849709) (lf 810734797835190288) (lf 132503030849709) (lf 132503030849709)) (node (lf 16040730767) (lf 8265105209906579554348) (lf 16040730767) (lf 16040730767)) (node (lf 17114718439) (lf 747687708499165220) (lf 17114718439) (lf 17114718439))) (node (node (lf 3557007381) (lf 123151745310748) (lf 3557007381) (lf 3557007381)) (node (lf 135801968418967) (lf 1008918473160097808) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804250415255) (lf 1080963978207084596) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072827) (lf 6789077433839769534472) (lf 2072827) (lf 2072827))) (node (node (lf 1835166) (lf 819754099167117364) (lf 1835166) (lf 1835166)) (node (lf 1135012671898681516) (lf 131953609588764) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 15101305037) (lf 900825484228100160) (lf 15101305037) (lf 15101305037)) (node (lf 3408159) (lf 7969786150348663422988) (lf 3408159) (lf 3408159))) (node (node (lf 26941055082509) (lf 1135017070347386952) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933166964805) (lf 7896107270340352737310) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443547845) (lf 9372081019704308629600) (lf 16443547845) (lf 16443547845)) (node (lf 3457357) (lf 8707655917696434176020) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 7969822183543728963604) (lf 77978150488493595035746308)) (node (lf 90673421184014633310388236) (lf 112163272949836) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 48933703852101) (lf 7896125284738862252062) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449927751) (lf 1130493675550572552) (lf 7449927751) (lf 7449927751))) (node (node (lf 1006739467) (lf 107213926793232) (lf 7674674293757002055728) (lf 1006739467)) (node (lf 16174686381) (lf 963857187447488528) (lf 16174686381) (lf 16174686381)) (node (lf 1071978771065159878) (lf 9298167914032467279916) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 132507192107217) (lf 11007123492) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10000416900) (lf 138549404860444) (lf 10000416900) (lf 10000416900)) (node (lf 9076626847213796245654) (lf 123151745450000) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571270) (lf 1080969475765305396) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389566573) (lf 6789194527430081380360) (lf 8389566573) (lf 8389566573))) (node (node (lf 303139) (lf 98966985932852) (lf 303139) (lf 303139)) (node (lf 8523358271) (lf 105558753935388) (lf 8523358271) (lf 8523358271)) (node (lf 6510338135) (lf 9371846814931498893376) (lf 6510338135) (lf 6510338135)) (node (lf 3178789) (lf 7674674273965792755724) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1089541) (lf 3539291) (lf 135249863294996) (lf 1089541)) (node (lf 8707655931444491223180) (lf 139648916504660) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 936859236700815496) (lf 1080959579623637036) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906726059) (lf 1130533257969762312) (lf 15906726059) (lf 15906726059))) (node (node (lf 918828891447050372) (lf 10939432976) (lf 108863999754296) (lf 918828891447050372)) (node (lf 31339638579221) (lf 918829986595848208) (lf 31339638579221) (lf 31339638579221)) (node (lf 16174948557) (lf 819750795330633774) (lf 16174948557) (lf 16174948557)) (node (lf 16577880243) (lf 972885282054144068) (lf 16577880243) (lf 16577880243))) (node (node (lf 963857191810515078) (lf 918823944785068062) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1515701) (lf 900806791724777500) (lf 1515701) (lf 1515701)) (node (lf 123709622509769) (lf 1008905279020630068) (lf 123709622509769) (lf 123709622509769)) (node (lf 9408965512754617893054) (lf 114358336749576) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 15369281669) (lf 100061195821110) (lf 15369281669) (lf 15369281669)) (node (lf 17114325151) (lf 1135019264605519900) (lf 17114325151) (lf 17114325151)) (node (lf 1843297) (lf 1144046259633373248) (lf 1843297) (lf 1843297)) (node (lf 3408175) (lf 129751768203276) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13221601413) (lf 3228021) (lf 7674674279463350894614) (lf 13221601413)) (node (lf 91277957943850287122169894) (lf 131956429316192) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 59928551661581) (lf 1080963977670213676) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823917) (lf 1130504671069667342) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10671480967) (lf 89620801110044) (lf 129755526299716) (lf 10671480967)) (node (lf 103916265447573) (lf 1144013269854748688) (lf 103916265447573) (lf 103916265447573)) (node (lf 48933972254741) (lf 1080973873409228846) (lf 48933972254741) (lf 48933972254741)) (node (lf 13798700558169410289718) (lf 16846094424) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1261056275651919880) (lf 810742501865848876) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1564851) (lf 1135001672419213340) (lf 1564851) (lf 1564851)) (node (lf 614427) (lf 1080969475899523126) (lf 614427) (lf 614427)) (node (lf 3547567) (lf 6051198665889813790732) (lf 3547567) (lf 3547567))) (node (node (lf 11879637157) (lf 105564055699520) (lf 11879637157) (lf 11879637157)) (node (lf 1728707) (lf 7379472335485979164702) (lf 1728707) (lf 1728707)) (node (lf 876611) (lf 963882476215369804) (lf 876611) (lf 876611)) (node (lf 3440955) (lf 7969930266636251168782) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9597689991) (lf 3506557) (lf 91270471270436) (lf 9597689991)) (node (lf 8781505959233624260750) (lf 105557411463184) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707800064226900869260) (lf 918828887621337132) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1648386740300070958) (lf 10403086356) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 10035389090457605734408) (lf 109955995164700) (lf 134154378182736) (lf 10035389090457605734408)) (node (lf 65424767508503) (lf 1135012667535654928) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426780905495) (lf 9371909855430677545006) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577896633) (lf 78074452492296) (lf 16577896633) (lf 16577896633))) (node (node (lf 10551816850382935736334) (lf 819750800632234030) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4094074909) (lf 963869282075574300) (lf 4094074909) (lf 4094074909)) (node (lf 1810525) (lf 1135007169977679926) (lf 1810525) (lf 1810525)) (node (lf 3408153) (lf 7674521151578461880332) (lf 3408153) (lf 3408153))) (node (node (lf 1400875) (lf 109962102210632) (lf 1400875) (lf 1400875)) (node (lf 98531217821732469624815622) (lf 7379517371482252951582) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990819) (lf 131956428505172) (lf 1990819) (lf 1990819)) (node (lf 3162439) (lf 90169885884436) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335429) (lf 3473749) (lf 7305793440084505690132) (lf 1335429)) (node (lf 97318390292645) (lf 1135019264605519939) (lf 97318390292645) (lf 97318390292645)) (node (lf 99135164195684672269221896) (lf 963857187447930910) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 6912794663) (lf 1130511267736879112) (lf 6912794663) (lf 6912794663))) (node (node (lf 7453250302387237781643) (lf 100066497314832) (lf 107763951239216) (lf 7453250302387237781643)) (node (lf 1466419) (lf 810742494416699408) (lf 1466419) (lf 1466419)) (node (lf 1071978771065127054) (lf 9372080991117006307372) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 132507124990160) (lf 828753601303609382) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1237015) (lf 139646432993308) (lf 1237015) (lf 1237015)) (node (lf 35737953558581) (lf 1008923970718318608) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798002144061472918) (lf 900818887158333492) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664527069) (lf 7674674271766769500168) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1368227) (lf 131953476263988) (lf 1368227) (lf 1368227)) (node (lf 4228243487) (lf 1144019866924613660) (lf 4228243487) (lf 4228243487)) (node (lf 6376054815) (lf 9298077853035035983936) (lf 6376054815) (lf 6376054815)) (node (lf 3309861) (lf 7674728317161321299980) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409392645) (lf 3440993) (lf 7305649325995941199894) (lf 1409392645)) (node (lf 1433647) (lf 131955757965398) (lf 1433647) (lf 1433647)) (node (lf 1663051) (lf 7379508371979579588652) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 698136016963354636) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 123156241842192) (lf 9002983986652628320312) (lf 1171471)) (node (lf 31339638464533) (lf 131953072652304) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085556937) (lf 9297978763947629002798) (lf 123709085556937) (lf 123709085556937)) (node (lf 13724936101522781798452) (lf 16845930564) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 7896026205551422750854) (lf 963859941058854942) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 499755) (lf 131951998779420) (lf 499755) (lf 499755)) (node (lf 123159866687688) (lf 1080981570393391156) (lf 123159866687688) (lf 123159866687688)) (node (lf 8389402689) (lf 8707836055084459556872) (lf 8389402689) (lf 8389402689))) (node (node (lf 8412526040113556504708) (lf 131953609695286) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575609) (lf 16106815516) (lf 12953575609) (lf 12953575609)) (node (lf 15101321433) (lf 9298077857433082495048) (lf 15101321433) (lf 15101321433)) (node (lf 3244337) (lf 81373390077966) (lf 3244337) (lf 3244337)))) (node (node (node (lf 7231862348606289805445) (lf 3228023) (lf 7674728322658879438870) (lf 7231862348606289805445)) (node (lf 91277957943849737030778894) (lf 138554572243011) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100344827939109294114947084) (lf 7527136367765052981292) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127590605) (lf 1130493676355878932) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 26939175854093) (lf 107213926793244) (lf 7969930297422576746566) (lf 26939175854093)) (node (lf 6936804533563976614036) (lf 100061195714576) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762089264516544363790356) (lf 8265060175009817395246) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114783975) (lf 16846323828) (lf 17114783975) (lf 17114783975))) (node (node (lf 237595) (lf 900827139401121836) (lf 237595) (lf 237595)) (node (lf 1466539) (lf 864786790262095900) (lf 1466539) (lf 1466539)) (node (lf 1810635) (lf 900819986669961270) (lf 1810635) (lf 1810635)) (node (lf 3293449) (lf 7305577262904345001996) (lf 3293449) (lf 3293449))) (node (node (lf 11879637129) (lf 1008911880586788928) (lf 11879637129) (lf 11879637129)) (node (lf 97926681115943860034904130) (lf 1080958479172468766) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925349) (lf 1144026463994544204) (lf 1925349) (lf 1925349)) (node (lf 3375425) (lf 6124994653782087483412) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10134610055) (lf 3408255) (lf 101166076067876) (lf 10134610055)) (node (lf 35737416622097) (lf 117653515763728) (lf 35737416622097) (lf 35737416622097)) (node (lf 14027415751) (lf 9298077842039919706156) (lf 14027415751) (lf 14027415751)) (node (lf 16175194343) (lf 828747553654112278) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013707411) (lf 112163272884252) (lf 135254426697816) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 963880277192015888) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511405016791359471638) (lf 1135039059170656302) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16510779576) (lf 7231790284410349322248) (lf 16510779576) (lf 16510779576))) (node (node (lf 10671546511) (lf 1008901984982138926) (lf 10671546511) (lf 10671546511)) (node (lf 8389107741) (lf 1144013269854748700) (lf 8389107741) (lf 8389107741)) (node (lf 6510321693) (lf 9371909859828724056118) (lf 6510321693) (lf 6510321693)) (node (lf 3375389) (lf 6493992581253686394892) (lf 3375389) (lf 3375389))) (node (node (lf 15772000427) (lf 963880282359513160) (lf 15772000427) (lf 15772000427)) (node (lf 13490512007) (lf 9297978755151535980574) (lf 13490512007) (lf 13490512007)) (node (lf 7315693605) (lf 1080987070233313366) (lf 7315693605) (lf 7315693605)) (node (lf 3375433) (lf 7969741118750436147220) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1335431) (lf 3408215) (lf 9076680871163843870740) (lf 1335431)) (node (lf 130304007577765) (lf 1144026468625399884) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311039013063) (lf 1144001175227105310) (lf 119311039013063) (lf 119311039013063)) (node (lf 16577781959) (lf 1130517864806744072) (lf 16577781959) (lf 16577781959))) (node (node (lf 42333143965709) (lf 107215269134352) (lf 8707800048277673082928) (lf 42333143965709)) (node (lf 12148170899) (lf 94563637493776) (lf 12148170899) (lf 12148170899)) (node (lf 44535388905489) (lf 7527082325669036064814) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507124760752) (lf 1098975073886666779) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 5838921751) (lf 810737553727979550) (lf 5838921751) (lf 5838921751)) (node (lf 106115288719541) (lf 131956428505104) (lf 106115288719541) (lf 106115288719541)) (node (lf 5973401685) (lf 9371846808334429126708) (lf 5973401685) (lf 5973401685)) (node (lf 1139548160517701820) (lf 7674728314962298044424) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10773132750418740527108) (lf 1144013272338382900) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953575599) (lf 1008916274136809500) (lf 12953575599) (lf 12953575599)) (node (lf 17114603743) (lf 131954280923200) (lf 17114603743) (lf 17114603743)) (node (lf 3260711) (lf 7969930265536739541004) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630683653) (lf 3539297) (lf 7674593214670058078230) (lf 4630683653)) (node (lf 61026184060967) (lf 1135024762163740739) (lf 61026184060967) (lf 61026184060967)) (node (lf 1925323) (lf 8264952087519248678956) (lf 1925323) (lf 1925323)) (node (lf 139104396091627) (lf 828739305504964620) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9961376916589078724614) (lf 16106676240) (lf 7969885260326791331908) (lf 9961376916589078724614)) (node (lf 64324987297813) (lf 864790088797028368) (lf 64324987297813) (lf 64324987297813)) (node (lf 1080987069898653896) (lf 864786791604420654) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16980549861) (lf 13288128539) (lf 16980549861) (lf 16980549861))) (node (node (lf 3825393673) (lf 131951999082526) (lf 3825393673) (lf 3825393673)) (node (lf 1007679) (lf 819749693805658140) (lf 1007679) (lf 1007679)) (node (lf 1007709) (lf 9298167918430513791028) (lf 1007709) (lf 1007709)) (node (lf 3162371) (lf 130851011411976) (lf 3162371) (lf 3162371))) (node (node (lf 10847144907794593103878) (lf 1144014369366499382) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 869299194305118384) (lf 1135024762163740700) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101305041) (lf 1144024264971288648) (lf 15101305041) (lf 15101305041)) (node (lf 3506485) (lf 7674521152677973508110) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2617319431) (lf 3449251) (lf 7969930271034297679894) (lf 2617319431)) (node (lf 131403519221903) (lf 139654084452478) (lf 131403519221903) (lf 131403519221903)) (node (lf 112713566560397) (lf 9298023798844391161900) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298240007368016167116) (lf 828747553519894548) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 44533509398543) (lf 98960543219740) (lf 8707836089169320017990) (lf 44533509398543)) (node (lf 9002857884217955877012) (lf 1135007169977434128) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726248130400518164) (lf 963865983540953134) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577781943) (lf 5534653800828964536328) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269899) (lf 94563637682220) (lf 1269899) (lf 1269899)) (node (lf 2056347) (lf 131953072652316) (lf 2056347) (lf 2056347)) (node (lf 1827019) (lf 9298059833138968330294) (lf 1827019) (lf 1827019)) (node (lf 3211535) (lf 8707529812508821061644) (lf 3211535) (lf 3211535))) (node (node (lf 12416491657) (lf 1135012670153392192) (lf 12416491657) (lf 12416491657)) (node (lf 1026932878649893058) (lf 7895990176750040891422) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1925351) (lf 1080987069562224716) (lf 1925351) (lf 1925351)) (node (lf 3506497) (lf 7674521155976508391444) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355901063) (lf 3277185) (lf 114360215797796) (lf 13355901063)) (node (lf 1369129474381414416) (lf 139646432673808) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 16040730823) (lf 131952938745900) (lf 16040730823) (lf 16040730823)) (node (lf 17114718443) (lf 1130517865746268182) (lf 17114718443) (lf 17114718443))) (node (node (lf 14161436819) (lf 117658683621404) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407757334) (lf 1144024264971190288) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 122610110881991) (lf 7379517383576880857140) (lf 122610110881991) (lf 122610110881991)) (node (lf 16376332472) (lf 81372987424776) (lf 16376332472) (lf 16376332472))) (node (node (lf 8191210140077751713934) (lf 1135014320159031342) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12685058221) (lf 100061195714588) (lf 12685058221) (lf 12685058221)) (node (lf 8389369933) (lf 1135039059707527222) (lf 8389369933) (lf 8389369933)) (node (lf 3490077) (lf 6789149493632830849036) (lf 3490077) (lf 3490077))) (node (node (lf 1417261) (lf 131954818703432) (lf 1417261) (lf 1417261)) (node (lf 8486466154191170060422) (lf 864777995511398430) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443613413) (lf 9372081014206750490710) (lf 16443613413) (lf 16443613413)) (node (lf 3375437) (lf 7674638249566820237332) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1597579) (lf 3359067) (lf 114359142055956) (lf 1597579)) (node (lf 130303739076749) (lf 16107724884) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455598217) (lf 1135039058096914462) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976939) (lf 9127026696) (lf 7449976939) (lf 7449976939))) (node (node (lf 81000834017446539126980612) (lf 112155286593552) (lf 7674728341350577111096) (lf 81000834017446539126980612)) (node (lf 16308920467) (lf 1135001672419213328) (lf 16308920467) (lf 16308920467)) (node (lf 1513262256791060496) (lf 9297969756748374245422) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 16577896691) (lf 1130537659237564472) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615985488007) (lf 864777994370547742) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953526455) (lf 139654083887120) (lf 12953526455) (lf 12953526455)) (node (lf 53332287332425) (lf 1080976072835170356) (lf 53332287332425) (lf 53332287332425)) (node (lf 1148555360443678942) (lf 7969885227341442498568) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 11611185285) (lf 864791188510081078) (lf 11611185285) (lf 11611185285)) (node (lf 12819292319) (lf 112155823800348) (lf 12819292319) (lf 12819292319)) (node (lf 14967038111) (lf 9298122889031309770816) (lf 14967038111) (lf 14967038111)) (node (lf 3391789) (lf 9002947933666353479692) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074084997) (lf 3244397) (lf 7231916392896497319958) (lf 11074084997)) (node (lf 61026049810471) (lf 1144031966183538774) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928820162635) (lf 7379517379178834346028) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104127639725) (lf 972854491231772684) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 96217938911371) (lf 138551552344080) (lf 8707800059272789360708) (lf 96217938911371)) (node (lf 93091568025198314593222676) (lf 963869282075574288) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14430134419) (lf 9371810776238875213870) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 13959651408) (lf 2023543) (lf 2023543))) (node (node (lf 5972860937) (lf 1135014319085289502) (lf 5972860937) (lf 5972860937)) (node (lf 1548467) (lf 94563637493788) (lf 1548467) (lf 1548467)) (node (lf 1007711) (lf 7379562420672666271798) (lf 1007711) (lf 1007711)) (node (lf 3318163) (lf 6493893502061884063756) (lf 3318163) (lf 3318163))) (node (node (lf 12282290311) (lf 918839888039215168) (lf 12282290311) (lf 12282290311)) (node (lf 680003) (lf 1144037459110920220) (lf 680003) (lf 680003)) (node (lf 827459) (lf 9371954905720602493000) (lf 827459) (lf 827459)) (node (lf 3424567) (lf 7674638246268285353998) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764852231) (lf 3391869) (lf 129752439291926) (lf 4764852231)) (node (lf 8781505959783715651750) (lf 86863432089616) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306960629957) (lf 7896107278036934131756) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298226494919463764140) (lf 1130517865612050452) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 44533509398537) (lf 105557613084700) (lf 118761215164496) (lf 44533509398537)) (node (lf 31339772796951) (lf 105558753935376) (lf 31339772796951) (lf 31339772796951)) (node (lf 65426915254295) (lf 1144009971320127534) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204310323383) (lf 5460875831733246869512) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10478164998020038606868) (lf 1144008874291871788) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362575917) (lf 864790088797028380) (lf 4362575917) (lf 4362575917)) (node (lf 2056403) (lf 1080976072969388086) (lf 2056403) (lf 2056403)) (node (lf 3457297) (lf 6493929530858903093260) (lf 3457297) (lf 3457297))) (node (node (lf 96768164659336) (lf 1144019866924638272) (lf 96768164659336) (lf 96768164659336)) (node (lf 1026932878448541828) (lf 1080962877219045406) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990891) (lf 9372081008709192351820) (lf 1990891) (lf 1990891)) (node (lf 3195205) (lf 9076473705580984451092) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9740205138888510980100) (lf 89620801110032) (lf 7969876236634862157862) (lf 9740205138888510980100)) (node (lf 12953460911) (lf 819741997224149008) (lf 12953460911) (lf 12953460911)) (node (lf 16040681671) (lf 1080981569856520236) (lf 16040681671) (lf 16040681671)) (node (lf 140203773452463) (lf 792723697592205339) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5704491029) (lf 123158389325852) (lf 5704491029) (lf 5704491029)) (node (lf 135801968320663) (lf 131955086163984) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164807) (lf 7379562419573154644020) (lf 135804116164807) (lf 135804116164807)) (node (lf 2089211) (lf 7674521149379438624776) (lf 2089211) (lf 2089211))) (node (node (lf 15033958558) (lf 864790095440904244) (lf 15033958558) (lf 15033958558)) (node (lf 1564735) (lf 1135007169977434140) (lf 1564735) (lf 1564735)) (node (lf 16980386013) (lf 7896107289032050409536) (lf 16980386013) (lf 16980386013)) (node (lf 3440927) (lf 96766418878476) (lf 3440927) (lf 3440927))) (node (node (lf 59926672416805) (lf 1144024264971190339) (lf 59926672416805) (lf 59926672416805)) (node (lf 40136939708425) (lf 1080973872335487006) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547813) (lf 1144052859924365436) (lf 16443547813) (lf 16443547813)) (node (lf 3490125) (lf 8781442893991406600212) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 1106053) (lf 3375445) (lf 101165002326036) (lf 1106053)) (node (lf 90673421238059478307651596) (lf 131955086876748) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535120437257) (lf 1080976071358775326) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927719) (lf 1130494775062216712) (lf 7449927719) (lf 7449927719))) (node (node (lf 9597722763) (lf 98966985670672) (lf 7969822198936891752496) (lf 9597722763)) (node (lf 132504104607917) (lf 131951998779408) (lf 132504104607917) (lf 132504104607917)) (node (lf 999913480043151502) (lf 9371954890327439704108) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 132507192107185) (lf 11006861348) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12080816274) (lf 138546787147804) (lf 12080816274) (lf 12080816274)) (node (lf 9076653869361651826838) (lf 16106815504) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191327264458147414166) (lf 9298023803242437673012) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389566557) (lf 7674638242969750470664) (lf 8389566557) (lf 8389566557))) (node (node (lf 319523) (lf 98961684193332) (lf 319523) (lf 319523)) (node (lf 4228309039) (lf 963875879145439260) (lf 4228309039) (lf 4228309039)) (node (lf 8523620447) (lf 918839882737614912) (lf 8523620447) (lf 8523620447)) (node (lf 3195173) (lf 7969822179145682452492) (lf 3195173) (lf 3195173)))) (node (node (node (lf 872488965) (lf 3318163) (lf 6125057705276382412822) (lf 872488965)) (node (lf 8707709976289488486540) (lf 139646433132611) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 972888033719779464) (lf 9297942734051098345516) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040943819) (lf 1098963530357309448) (lf 16040943819) (lf 16040943819))) (node (node (lf 112161729912970) (lf 5637693456) (lf 114361557975096) (lf 112161729912970)) (node (lf 64325255864371) (lf 95663149137936) (lf 64325255864371) (lf 64325255864371)) (node (lf 15101206729) (lf 7896026214343152943150) (lf 15101206729) (lf 15101206729)) (node (lf 9224480056519836713138) (lf 1130522266879852612) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 963870386419851410) (lf 918821190502998046) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1581241) (lf 918821190502694940) (lf 1581241) (lf 1581241)) (node (lf 15101272279) (lf 131953475616820) (lf 15101272279) (lf 15101272279)) (node (lf 8523849825) (lf 8707800026287440527368) (lf 8523849825) (lf 8523849825))) (node (node (lf 125906229502117) (lf 963870386754863158) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581121) (lf 1144026463994478620) (lf 1581121) (lf 1581121)) (node (lf 6510338137) (lf 918844280784126024) (lf 6510338137) (lf 6510338137)) (node (lf 3457327) (lf 6493920524759159963662) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11074183301) (lf 3277173) (lf 7969822184643240591382) (lf 11074183301)) (node (lf 91277957880799342247591950) (lf 1135030262339436640) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 100344827939109294114947140) (lf 9297978762848117375020) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104396091597) (lf 16845488142) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11745353871) (lf 86865915133980) (lf 130855037943876) (lf 11745353871)) (node (lf 103915996881045) (lf 864791188308672528) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327403610133) (lf 9298059828740921819182) (lf 64327403610133) (lf 64327403610133)) (node (lf 17114783987) (lf 15838961772) (lf 17114783987) (lf 17114783987))) (node (node (lf 1261056277933637652) (lf 864785697394393132) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1564843) (lf 1144008871808172060) (lf 1564843) (lf 1564843)) (node (lf 104576584825608356753915930) (lf 9298023804341949300790) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3383707) (lf 6493920523659648335884) (lf 3383707) (lf 3383707))) (node (node (lf 12416508069) (lf 105558753960000) (lf 12416508069) (lf 12416508069)) (node (lf 1613893) (lf 7527046288075924013086) (lf 1613893) (lf 1613893)) (node (lf 942147) (lf 1008918473160163404) (lf 942147) (lf 942147)) (node (lf 3473723) (lf 114358739402766) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10134560903) (lf 3539325) (lf 6789194542823244169252) (lf 10134560903)) (node (lf 1450033) (lf 109955994845200) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898132620) (lf 7896125292435443646508) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203907735787) (lf 16845537300) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1204243) (lf 109964249595932) (lf 135253889826896) (lf 1204243)) (node (lf 30239992635415) (lf 1144019866924613648) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151174) (lf 1080987067548958766) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577667257) (lf 5534689829625983565832) (lf 16577667257) (lf 16577667257))) (node (node (lf 10551960965571011592206) (lf 864786796906020910) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8389107765) (lf 1008905279020367900) (lf 8389107765) (lf 8389107765)) (node (lf 6510321749) (lf 1144014369366638646) (lf 6510321749) (lf 6510321749)) (node (lf 3424537) (lf 7969669056758351577100) (lf 3424537) (lf 3424537))) (node (node (lf 3154485291) (lf 109956800512067) (lf 3154485291) (lf 3154485291)) (node (lf 12027736550504384708614) (lf 7527091324072197799966) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8929278100447367282850) (lf 1135030259721961556) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227975) (lf 8781388850795878055956) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1597573) (lf 3490133) (lf 7674728321559367811092) (lf 1597573)) (node (lf 97318390292621) (lf 1135019269370642508) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912455614661) (lf 1008893184392724510) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577847527) (lf 891797947497889800) (lf 16577847527) (lf 16577847527))) (node (node (lf 1155085) (lf 100060054863888) (lf 9076680886557006659632) (lf 1155085)) (node (lf 3691421747) (lf 819749693805658128) (lf 3691421747) (lf 3691421747)) (node (lf 1071978770662473870) (lf 6715425586424339398702) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507124990128) (lf 16845684774) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 5838659603) (lf 139651063988252) (lf 5838659603) (lf 5838659603)) (node (lf 3825655861) (lf 131955757334544) (lf 3825655861) (lf 3825655861)) (node (lf 1777753) (lf 7896107282434980642868) (lf 1777753) (lf 1777753)) (node (lf 1139548161054703836) (lf 7969822176946659196936) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1400995) (lf 131954483036212) (lf 1400995) (lf 1400995)) (node (lf 8523341871) (lf 918844280247222300) (lf 8523341871) (lf 8523341871)) (node (lf 8523603999) (lf 9371864829330008408128) (lf 8523603999) (lf 8523603999)) (node (lf 3162407) (lf 7969876222341210996748) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483134469) (lf 3473761) (lf 90170020102166) (lf 2483134469)) (node (lf 26941189349415) (lf 131955757334595) (lf 26941189349415) (lf 26941189349415)) (node (lf 7181279307) (lf 7527082324569524437036) (lf 7181279307) (lf 7181279307)) (node (lf 68726792429613) (lf 698139315498287116) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 25839664226315) (lf 123151745310736) (lf 129754720993336) (lf 25839664226315)) (node (lf 64325255864357) (lf 1135002771930857488) (lf 64325255864357) (lf 64325255864357)) (node (lf 132505178579145) (lf 9371765740242601426990) (lf 132505178579145) (lf 132505178579145)) (node (lf 13724904574675183108148) (lf 972886377069330459) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1543675913) (lf 963857187447791646) (lf 1543675913) (lf 1543675913)) (node (lf 1007677) (lf 1144001175226662940) (lf 1007677) (lf 1007677)) (node (lf 778333) (lf 9298122882434240004148) (lf 778333) (lf 778333)) (node (lf 211114689265760) (lf 8781623031379431981064) (lf 211114689265760) (lf 211114689265760))) (node (node (lf 1368103) (lf 131954483052598) (lf 1368103) (lf 1368103)) (node (lf 12953575601) (lf 138546787287068) (lf 12953575601) (lf 12953575601)) (node (lf 15101321425) (lf 9371864833728054919240) (lf 15101321425) (lf 15101321425)) (node (lf 3375413) (lf 6124994650483552600078) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1105927) (lf 3252619) (lf 107762206408726) (lf 1105927)) (node (lf 97318524510375) (lf 138554572824700) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827939107644646129676) (lf 864785692092792876) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127590573) (lf 747682760227078164) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 44531361898509) (lf 95668450738204) (lf 114362497499206) (lf 44531361898509)) (node (lf 9002857885867424759972) (lf 963870381587218448) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726248130400632852) (lf 1080976072432517166) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114783959) (lf 16846340214) (lf 17114783959) (lf 17114783959))) (node (node (lf 253979) (lf 918828892922937388) (lf 253979) (lf 253979)) (node (lf 1466523) (lf 900815587817930780) (lf 1466523) (lf 1466523)) (node (lf 2056413) (lf 7896107283534492270646) (lf 2056413) (lf 2056413)) (node (lf 3326217) (lf 7674512144379207122956) (lf 3326217) (lf 3326217))) (node (node (lf 12416508041) (lf 131954281570368) (lf 12416508041) (lf 12416508041)) (node (lf 97926681079912863791333380) (lf 9371720695450234617886) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 1080981572004003916) (lf 1990885) (lf 1990885)) (node (lf 3408193) (lf 6493929535256949604372) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208351879) (lf 3441023) (lf 9076626836764408348708) (lf 11208351879)) (node (lf 35737416605713) (lf 123151744991248) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040730827) (lf 9371864818334892130348) (lf 16040730827) (lf 16040730827)) (node (lf 17114734831) (lf 828744803063103510) (lf 17114734831) (lf 17114734831))) (node (node (lf 14161191059) (lf 10939432988) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 1008916274136809488) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038389123694614) (lf 1144046258425413678) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 135256306548920) (lf 7305577260705321746440) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 12819095703) (lf 131953073610798) (lf 12819095703) (lf 12819095703)) (node (lf 12953559221) (lf 864791188308672540) (lf 12953559221) (lf 12953559221)) (node (lf 6241820749) (lf 1080987068085829686) (lf 6241820749) (lf 6241820749)) (node (lf 3391773) (lf 6789140486433576091660) (lf 3391773) (lf 3391773))) (node (node (lf 11745452171) (lf 963880277192015939) (lf 11745452171) (lf 11745452171)) (node (lf 127008023060679) (lf 9371765731446508404766) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852564549) (lf 9298167937122211463254) (lf 7852564549) (lf 7852564549)) (node (lf 3408201) (lf 6789194534027151147028) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1597575) (lf 3424599) (lf 7674737328758622568468) (lf 1597575)) (node (lf 103915728511117) (lf 117653516222531) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912455614601) (lf 1080981568916996126) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781927) (lf 972852292208517128) (lf 16577781927) (lf 16577781927))) (node (node (lf 42334217707533) (lf 109962102112272) (lf 118759067680816) (lf 42334217707533)) (node (lf 16308936883) (lf 963864884028997648) (lf 16308936883) (lf 16308936883)) (node (lf 53331750395921) (lf 810743596075876398) (lf 53331750395921) (lf 53331750395921)) (node (lf 132506990543024) (lf 972878684984377400) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 47832447049751) (lf 810734798842003486) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639157) (lf 1135030259721961488) (lf 12416639157) (lf 12416639157)) (node (lf 53332287348809) (lf 918833285667848244) (lf 53332287348809) (lf 53332287348809)) (node (lf 2089087) (lf 7969876220142187741192) (lf 2089087) (lf 2089087))) (node (node (lf 10773348923200854310916) (lf 1144013269854871604) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953575583) (lf 131954817695772) (lf 12953575583) (lf 12953575583)) (node (lf 15101321375) (lf 1135012667535818816) (lf 15101321375) (lf 15101321375)) (node (lf 3309863) (lf 114358605185036) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630814725) (lf 3195235) (lf 7969741119849947774998) (lf 4630814725)) (node (lf 34637904994319) (lf 1135024766928781398) (lf 34637904994319) (lf 34637904994319)) (node (lf 1663115) (lf 1080962878158569516) (lf 1663115) (lf 1663115)) (node (lf 132507057873101) (lf 882782497342185484) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9961448974183116652550) (lf 16107724816) (lf 108864805060676) (lf 9961448974183116652550)) (node (lf 93089501971846011145191444) (lf 900818886352863248) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1728595) (lf 7896071250339426730030) (lf 1728595) (lf 1728595)) (node (lf 16980549813) (lf 13288824902) (lf 16980549813) (lf 16980549813))) (node (node (lf 5972877321) (lf 131954482855966) (lf 5972877321) (lf 5972877321)) (node (lf 417835) (lf 864785690750451740) (lf 417835) (lf 417835)) (node (lf 761883) (lf 1135039059573309492) (lf 761883) (lf 761883)) (node (lf 3195139) (lf 134149546344456) (lf 3195139) (lf 3195139))) (node (node (lf 10847144912192639614982) (lf 900825489529700416) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 565315) (lf 1144031961552699420) (lf 565315) (lf 565315)) (node (lf 15101272273) (lf 1080981571735568456) (lf 15101272273) (lf 15101272273)) (node (lf 3522869) (lf 7969669057857863204878) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4764803079) (lf 3187075) (lf 114359276273686) (lf 4764803079)) (node (lf 131403384971407) (lf 1144052854756982908) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306155323589) (lf 9371810775139363586092) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298240007368016167084) (lf 828743703551475732) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 26939175837705) (lf 100066497314844) (lf 129755660517446) (lf 26939175837705)) (node (lf 9002857885867424645268) (lf 1144014369366392848) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 1008901980485746734) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 6493884492663606050824) (lf 16577650871) (lf 16577650871))) (node (node (lf 33537050976269) (lf 131952939393068) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227824150015983770) (lf 1135002771930857500) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056415) (lf 9371846809433940754486) (lf 2056415) (lf 2056415)) (node (lf 3244303) (lf 8781316788803793485836) (lf 3244303) (lf 3244303))) (node (node (lf 12416589961) (lf 1135012667535679552) (lf 12416589961) (lf 12416589961)) (node (lf 918844288368394372) (lf 1080959578684112926) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1990887) (lf 9298167931624653324364) (lf 1990887) (lf 1990887)) (node (lf 3522881) (lf 7969669061156398088212) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13356032135) (lf 10938974224) (lf 118758262374436) (lf 13356032135)) (node (lf 11879702701) (lf 774706000279355408) (lf 11879702701) (lf 11879702701)) (node (lf 14027382927) (lf 1135001672419541036) (lf 14027382927) (lf 14027382927)) (node (lf 140203773485231) (lf 10403102742) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1220629) (lf 117653516083228) (lf 1220629) (lf 1220629)) (node (lf 135802102669463) (lf 112155823800336) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415303) (lf 7527091336166825705524) (lf 135804250415303) (lf 135804250415303)) (node (lf 1024123) (lf 9076464691784659927048) (lf 1024123) (lf 1024123))) (node (node (lf 15101075615) (lf 1144009973803499566) (lf 15101075615) (lf 15101075615)) (node (lf 16980091061) (lf 963870381587218460) (lf 16980091061) (lf 16980091061)) (node (lf 6241755165) (lf 1144046258962284598) (lf 6241755165) (lf 6241755165)) (node (lf 3522845) (lf 6789194529629104635916) (lf 3522845) (lf 3522845))) (node (node (lf 26941055131685) (lf 1135017068199903304) (lf 26941055131685) (lf 26941055131685)) (node (lf 1646665) (lf 7527172388865490616350) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 1135039062526099552) (lf 15906676933) (lf 15906676933)) (node (lf 3391821) (lf 7969786154746709934100) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1335443) (lf 3391835) (lf 118757188632596) (lf 1335443)) (node (lf 130304812884109) (lf 138549404860500) (lf 130304812884109) (lf 130304812884109)) (node (lf 119310502109321) (lf 1144046257351671838) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449960523) (lf 10402988040) (lf 7449960523) (lf 7449960523))) (node (node (lf 112711552835717) (lf 112161125400592) (lf 7969876246530466807864) (lf 112711552835717)) (node (lf 8929043885775664726162) (lf 1144008871808172048) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1513262256791027728) (lf 9371756733043346669614) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 16443662547) (lf 1107986673805738040) (lf 16443662547) (lf 16443662547))) (node (node (lf 118208171532423) (lf 900809546275553310) (lf 118208171532423) (lf 118208171532423)) (node (lf 1515703) (lf 1144052852273938448) (lf 1515703) (lf 1515703)) (node (lf 6510288981) (lf 9298077846437966217268) (lf 6510288981) (lf 6510288981)) (node (lf 1148555360443678910) (lf 108860778528776) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 15369347237) (lf 900819991971561526) (lf 15369347237) (lf 15369347237)) (node (lf 17114325175) (lf 963882476215304220) (lf 17114325175) (lf 17114325175)) (node (lf 2089183) (lf 9371909865326282195008) (lf 2089183) (lf 2089183)) (node (lf 3457325) (lf 9076734909961325903884) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221568645) (lf 3244399) (lf 7969786155846221561878) (lf 13221568645)) (node (lf 61027123585063) (lf 131956428505123) (lf 61027123585063) (lf 61027123585063)) (node (lf 59928820162629) (lf 7527091331768779194412) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307900154029) (lf 10403020812) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10671480971) (lf 139648916504592) (lf 118760409858116) (lf 10671480971)) (node (lf 134702591025331) (lf 1008905279020367888) (lf 134702591025331) (lf 134702591025331)) (node (lf 16309182611) (lf 900815588623450158) (lf 16309182611) (lf 16309182611)) (node (lf 69826975162423) (lf 16846028880) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 5973155861) (lf 1144003926154002462) (lf 5973155861) (lf 5973155861)) (node (lf 1548459) (lf 963864884028997660) (lf 1548459) (lf 1548459)) (node (lf 680011) (lf 7527136373262611120182) (lf 680011) (lf 680011)) (node (lf 3326211) (lf 6789041407241773760524) (lf 3326211) (lf 3326211))) (node (node (lf 15503646887) (lf 918839882200670272) (lf 15503646887) (lf 15503646887)) (node (lf 1614019) (lf 138554572242972) (lf 1614019) (lf 1614019)) (node (lf 876647) (lf 1135039060915486792) (lf 876647) (lf 876647)) (node (lf 3506487) (lf 7674728318260832927758) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2617434119) (lf 3416479) (lf 130851950936086) (lf 2617434119)) (node (lf 8781442908838841073806) (lf 94560953008144) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130305886822541) (lf 1080973873275011116) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007367613317292) (lf 972858889278283796) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10035244958226898321416) (lf 107215269134364) (lf 8707836094666878156880) (lf 10035244958226898321416)) (node (lf 65424767508531) (lf 963875879145439248) (lf 65424767508531) (lf 65424767508531)) (node (lf 65426781003799) (lf 8265105211006091182126) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204310192311) (lf 5534662808028219293704) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10478164998020038606860) (lf 1144008871808360492) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362575901) (lf 900818886352863260) (lf 4362575901) (lf 4362575901)) (node (lf 2056395) (lf 9298077847537477845046) (lf 2056395) (lf 2056395)) (node (lf 3490065) (lf 6789077436038792790028) (lf 3490065) (lf 3490065))) (node (node (lf 101166211170440) (lf 1144021520621748288) (lf 101166211170440) (lf 101166211170440)) (node (lf 1630279) (lf 9297969747952281223198) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 131955757334612) (lf 1925315) (lf 1925315)) (node (lf 3260741) (lf 6125057704176870785044) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13490004103) (lf 86865915133968) (lf 107763280150566) (lf 13490004103)) (node (lf 16174686383) (lf 900806791724777488) (lf 16174686383) (lf 16174686383)) (node (lf 13624729743) (lf 9298122878036193493036) (lf 13624729743) (lf 13624729743)) (node (lf 16040911023) (lf 828752501791981604) (lf 16040911023) (lf 16040911023))) (node (node (lf 5704687637) (lf 16107462684) (lf 5704687637) (lf 5704687637)) (node (lf 7010591510958326464662) (lf 1135019264605519888) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 118211661586583) (lf 7527136372163099492404) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056435) (lf 7969669054559328321544) (lf 2056435) (lf 2056435))) (node (node (lf 15033958558) (lf 900818892459933748) (lf 15033958558) (lf 15033958558)) (node (lf 4362592311) (lf 1144014369366392860) (lf 4362592311) (lf 4362592311)) (node (lf 16980353229) (lf 8265042170506912530496) (lf 16980353229) (lf 16980353229)) (node (lf 3473695) (lf 8707655913298387664908) (lf 3473695) (lf 3473695))) (node (node (lf 59926403915789) (lf 1144024269602144328) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933703852103) (lf 9298059819944828796958) (lf 48933703852103) (lf 48933703852103)) (node (lf 15369543845) (lf 1130484879457419272) (lf 15369543845) (lf 15369543845)) (node (lf 3539277) (lf 9002803822876323872788) (lf 3539277) (lf 3539277)))))) (node (node (node (node (node (lf 1138821) (lf 3391829) (lf 9002839851673342902292) (lf 1138821)) (node (lf 90673421238057828838834188) (lf 131955087138892) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 48933166948361) (lf 9298077834343338311710) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986798663) (lf 792708304429342728) (lf 7986798663) (lf 7986798663))) (node (node (lf 13624254603) (lf 98960543219728) (lf 8707691961886615994416) (lf 13624254603)) (node (lf 16174817457) (lf 1134993975837704208) (lf 16174817457) (lf 16174817457)) (node (lf 1071971074081079438) (lf 1135039059036438572) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 132507191877809) (lf 16845668388) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 98966046916740) (lf 138551552344092) (lf 98966046916740) (lf 98966046916740)) (node (lf 9076653868811560468630) (lf 138546787287056) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571222) (lf 9371810779537410097204) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389566525) (lf 7969786148149640167432) (lf 8389566525) (lf 8389566525))) (node (node (lf 417827) (lf 963869287243235380) (lf 417827) (lf 417827)) (node (lf 4228309023) (lf 131954280759324) (lf 4228309023) (lf 4228309023)) (node (lf 6510338079) (lf 7896125303430559924288) (lf 6510338079) (lf 6510338079)) (node (lf 3227941) (lf 101164465455116) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409359877) (lf 3375457) (lf 6493992586751244533782) (lf 1409359877)) (node (lf 8707709974640019669132) (lf 139651063988308) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 972891882211819656) (lf 9371729710346070769708) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16040943787) (lf 1130537656016338952) (lf 16040943787) (lf 16040943787))) (node (node (lf 918828891447050372) (lf 117653516083216) (lf 8707800052675719594040) (lf 918828891447050372)) (node (lf 29140480991253) (lf 963865983540641808) (lf 29140480991253) (lf 29140480991253)) (node (lf 16174948553) (lf 8264961095818015064110) (lf 16174948553) (lf 16174948553)) (node (lf 2007157) (lf 13153894427) (lf 2007157) (lf 2007157))) (node (node (lf 963870385950048390) (lf 89620801552414) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516157) (lf 86867055984668) (lf 516157) (lf 516157)) (node (lf 14564384969) (lf 1135006070466052148) (lf 14564384969) (lf 14564384969)) (node (lf 8523849793) (lf 9002947931467330224136) (lf 8523849793) (lf 8523849793))) (node (node (lf 125905692565637) (lf 963870381587324982) (lf 125905692565637) (lf 125905692565637)) (node (lf 4362543153) (lf 117653516222492) (lf 4362543153) (lf 4362543153)) (node (lf 6510288977) (lf 7896125307828606435400) (lf 6510288977) (lf 6510288977)) (node (lf 3506479) (lf 6789068429939049660430) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13221666949) (lf 3309941) (lf 101165136543766) (lf 13221666949)) (node (lf 91277957943850287122169870) (lf 1144037461594194016) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344237589254090412032012) (lf 9371765739143089799212) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104396091565) (lf 698140415546802196) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 783713206178758790) (lf 94568939094044) (lf 134153572876356) (lf 783713206178758790)) (node (lf 134702859460757) (lf 900819985864507408) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327135043605) (lf 9371846805035894243374) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880279) (lf 16846258284) (lf 16577880279) (lf 16577880279))) (node (node (lf 1261056277933637640) (lf 864785690951942188) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1564827) (lf 810743593928343580) (lf 1564827) (lf 1564827)) (node (lf 1827037) (lf 9371810780636921724982) (lf 1827037) (lf 1827037)) (node (lf 3178761) (lf 6789068428839538032652) (lf 3178761) (lf 3178761))) (node (node (lf 11208532105) (lf 963875884313002048) (lf 11208532105) (lf 11208532105)) (node (lf 46734412161093) (lf 774706002963824670) (lf 46734412161093) (lf 46734412161093)) (node (lf 106994141370981130044981282) (lf 131955086229580) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506491) (lf 118756785979406) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208302727) (lf 3359103) (lf 96768029491236) (lf 11208302727)) (node (lf 35737416622125) (lf 112155286536208) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707854107422429315212) (lf 8265060173910305767468) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194347) (lf 1130537656821645332) (lf 16175194347) (lf 16175194347))) (node (node (lf 1543675923) (lf 112161125400604) (lf 129756868477016) (lf 1543675923)) (node (lf 65424633258023) (lf 918844280247222288) (lf 65424633258023) (lf 65424633258023)) (node (lf 103366625961301253300994070) (lf 9298167915131978907694) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443449529) (lf 6493920521460625080328) (lf 16443449529) (lf 16443449529))) (node (node (lf 10551960982613777399830) (lf 900827139535339566) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4094009373) (lf 131953475354652) (lf 4094009373) (lf 4094009373)) (node (lf 6510321741) (lf 1080981570527608886) (lf 6510321741) (lf 6510321741)) (node (lf 3490073) (lf 8707538819708075819020) (lf 3490073) (lf 3490073))) (node (node (lf 11745468587) (lf 109964249694280) (lf 11745468587) (lf 11745468587)) (node (lf 14430052551) (lf 819741999237611550) (lf 14430052551) (lf 14430052551)) (node (lf 1876069) (lf 138554572243028) (lf 1876069) (lf 1876069)) (node (lf 3293511) (lf 6789149498030877360148) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138823) (lf 3539285) (lf 7969876226739257507860) (lf 1138823)) (node (lf 130304007577771) (lf 1144026466477916236) (lf 130304007577771) (lf 130304007577771)) (node (lf 119310502125765) (lf 131951999221790) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911047) (lf 1130512367248523272) (lf 16040911047) (lf 16040911047))) (node (node (lf 42332338626571) (lf 105564055535632) (lf 108863462883376) (lf 42332338626571)) (node (lf 3691405331) (lf 864785690750451728) (lf 3691405331) (lf 3691405331)) (node (lf 1712209) (lf 7084360467899201519662) (lf 1712209) (lf 1712209)) (node (lf 1085498367919390896) (lf 828759092217905179) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3691241495) (lf 774708756708950046) (lf 3691241495) (lf 3691241495)) (node (lf 4362543159) (lf 1135024762163740688) (lf 4362543159) (lf 4362543159)) (node (lf 53332287348821) (lf 1080973873811882036) (lf 53332287348821) (lf 53332287348821)) (node (lf 1139548161054703804) (lf 101164197019656) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1466531) (lf 1135006073083625524) (lf 1466531) (lf 1466531)) (node (lf 8523341855) (lf 109956800512028) (lf 8523341855) (lf 8523341855)) (node (lf 15101321431) (lf 963875879145603136) (lf 15101321431) (lf 15101321431)) (node (lf 3211559) (lf 107761535320076) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630618117) (lf 3490145) (lf 9076536757075279380502) (lf 4630618117)) (node (lf 26941189349391) (lf 131955758227542) (lf 26941189349391) (lf 26941189349391)) (node (lf 1679563) (lf 810742496564248620) (lf 1679563) (lf 1679563)) (node (lf 68726792233005) (lf 666609718919331852) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 25839664226311) (lf 123158389325840) (lf 135252279214136) (lf 25839664226311)) (node (lf 64325255864341) (lf 1144009971319816208) (lf 64325255864341) (lf 64325255864341)) (node (lf 132506252353741) (lf 7379562416274619760686) (lf 132506252353741) (lf 132506252353741)) (node (lf 16980549875) (lf 972886381565771846) (lf 16980549875) (lf 16980549875))) (node (node (lf 3825393685) (lf 1008895937332641822) (lf 3825393685) (lf 3825393685)) (node (lf 516147) (lf 783720896249823260) (lf 516147) (lf 516147)) (node (lf 761939) (lf 9371909858729212428340) (lf 761939) (lf 761939)) (node (lf 211114689265728) (lf 9002983960264349253640) (lf 211114689265728) (lf 211114689265728))) (node (node (lf 10846928735012479320070) (lf 1135007172595253302) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12953559217) (lf 139646433132572) (lf 12953559217) (lf 12953559217)) (node (lf 123709890961617) (lf 131954817794120) (lf 123709890961617) (lf 123709890961617)) (node (lf 3391797) (lf 6789077437138304417806) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1006706695) (lf 3277175) (lf 8707745990788493377558) (lf 1006706695)) (node (lf 97318524510351) (lf 139654084190334) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344827939109294114897932) (lf 7896071249239915102252) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130307497500845) (lf 1130494775867523092) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 26939175854089) (lf 95662008287260) (lf 9002947965552190685254) (lf 26939175854089)) (node (lf 9002857885867424759956) (lf 1008906378532012048) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974708232082422267924) (lf 9298077843139431333934) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17114783927) (lf 5239505895649074839560) (lf 17114783927) (lf 17114783927))) (node (node (lf 1302683) (lf 918841537910636588) (lf 1302683) (lf 1302683)) (node (lf 2056371) (lf 963865983540641820) (lf 2056371) (lf 2056371)) (node (lf 1810587) (lf 8265042165009354391606) (lf 1810587) (lf 1810587)) (node (lf 3244301) (lf 7969660049559096819724) (lf 3244301) (lf 3244301))) (node (node (lf 12416589989) (lf 131954280783936) (lf 12416589989) (lf 12416589989)) (node (lf 97926681115941660810297348) (lf 7379481342685233922078) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876163) (lf 9298122895628379537484) (lf 1876163) (lf 1876163)) (node (lf 3440961) (lf 6789077440436839301140) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355835527) (lf 3506559) (lf 107763145932836) (lf 13355835527)) (node (lf 1369121227842879504) (lf 16106356752) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14027415695) (lf 963864884029325356) (lf 14027415695) (lf 14027415695)) (node (lf 140203907735727) (lf 1130504671606538262) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12013723795) (lf 5637693468) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 131954817695760) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748167) (lf 9372080992216517935150) (lf 119311441748167) (lf 119311441748167)) (node (lf 135256306548920) (lf 7674512142180183867400) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 14966579351) (lf 1135002774548742190) (lf 14966579351) (lf 14966579351)) (node (lf 12953559213) (lf 900819985864507420) (lf 12953559213) (lf 12953559213)) (node (lf 8389369941) (lf 9298167919530025418806) (lf 8389369941) (lf 8389369941)) (node (lf 3440925) (lf 7305649320498383061004) (lf 3440925) (lf 3440925))) (node (node (lf 15772016811) (lf 963880284506996808) (lf 15772016811) (lf 15772016811)) (node (lf 15503909063) (lf 7379562407478526738462) (lf 15503909063) (lf 15503909063)) (node (lf 7852564517) (lf 1135039061855010902) (lf 7852564517) (lf 7852564517)) (node (lf 3424585) (lf 7231916391796985692180) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1204363) (lf 3490135) (lf 108861583835156) (lf 1204363)) (node (lf 130304812916909) (lf 16107462740) (lf 130304812916909) (lf 130304812916909)) (node (lf 119310502125705) (lf 9298122870339612098590) (lf 119310502125705) (lf 119310502125705)) (node (lf 15503777959) (lf 972862740790706184) (lf 15503777959) (lf 15503777959))) (node (node (lf 42334217674757) (lf 109955995164688) (lf 9002983982254581809200) (lf 42334217674757)) (node (lf 12282388627) (lf 1008900880973791248) (lf 12282388627) (lf 12282388627)) (node (lf 53331750363153) (lf 8264952088618760306734) (lf 53331750363153) (lf 53331750363153)) (node (lf 1990771) (lf 16845832248) (lf 1990771) (lf 1990771))) (node (node (lf 100615985488019) (lf 819744752982736926) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416639157) (lf 1144037459110920208) (lf 12416639157) (lf 12416639157)) (node (lf 6510288983) (lf 7896125296833490157620) (lf 6510288983) (lf 6510288983)) (node (lf 8523800687) (lf 107761266884616) (lf 8523800687) (lf 8523800687))) (node (node (lf 10773348927598900822020) (lf 1144021519816441908) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 17114341567) (lf 1135017065582231580) (lf 17114341567) (lf 17114341567)) (node (lf 1827031) (lf 1144019866924777536) (lf 1827031) (lf 1827031)) (node (lf 3326247) (lf 8707800028486463782924) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9463472261) (lf 3260771) (lf 91269531746326) (lf 9463472261)) (node (lf 61026184060943) (lf 1144031964036055126) (lf 61026184060943) (lf 61026184060943)) (node (lf 1679437) (lf 9297969755648862617644) (lf 1679437) (lf 1679437)) (node (lf 132507057873069) (lf 936833944040112140) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9961448981879765196810) (lf 138549404860432) (lf 7969930296323065118788) (lf 9961448981879765196810)) (node (lf 93091568025198314593337364) (lf 918833285130780688) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839167571) (lf 1080969475362652206) (lf 5839167571) (lf 5839167571)) (node (lf 16443547829) (lf 16845946950) (lf 16443547829) (lf 16443547829))) (node (node (lf 5973155863) (lf 1134996726899245086) (lf 5973155863) (lf 5973155863)) (node (lf 94905178124558540946620442) (lf 900814488306286620) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778323) (lf 1144046258828066868) (lf 778323) (lf 778323)) (node (lf 3219847) (lf 135249057988616) (lf 3219847) (lf 3219847))) (node (node (lf 88859811120685952352403462) (lf 900825483422752832) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 581699) (lf 131956428505116) (lf 581699) (lf 581699)) (node (lf 1013431976714764496) (lf 9298122893429356281928) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3359031) (lf 9076473702282449567758) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1543626759) (lf 3219847) (lf 9076734915458884042774) (lf 1543626759)) (node (lf 131403384938639) (lf 1144052852273938499) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724033677) (lf 7527172396562072010796) (lf 114912724033677) (lf 114912724033677)) (node (lf 8855504637150434525356) (lf 1130504671472320532) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 44531361882121) (lf 100060054863900) (lf 134153707094086) (lf 44531361882121)) (node (lf 1499191) (lf 900825483422728208) (lf 1499191) (lf 1499191)) (node (lf 65426915254343) (lf 131953072963630) (lf 65426915254343) (lf 65426915254343)) (node (lf 140204310421719) (lf 7674476113383164837896) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10478020865789331144716) (lf 1135001675037114412) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1548349) (lf 1144009971319816220) (lf 1548349) (lf 1548349)) (node (lf 1826971) (lf 918834385179476022) (lf 1826971) (lf 1826971)) (node (lf 3408145) (lf 9002677717688710758412) (lf 3408145) (lf 3408145))) (node (node (lf 828759099600830600) (lf 1135014321366990912) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8412634141899923931268) (lf 7379508364282998194206) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 1135039061183922252) (lf 1892547) (lf 1892547)) (node (lf 3547567) (lf 82473304375316) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122313) (lf 4496523280) (lf 130852890460196) (lf 1122313)) (node (lf 106114751783085) (lf 783713199668314128) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040845521) (lf 1144008871808499756) (lf 16040845521) (lf 16040845521)) (node (lf 16040943791) (lf 16845553686) (lf 16040943791) (lf 16040943791))) (node (node (lf 5704425491) (lf 123156241842204) (lf 5704425491) (lf 5704425491)) (node (lf 100617327796375) (lf 963882476215304208) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441649815) (lf 7896026217641687826484) (lf 119311441649815) (lf 119311441649815)) (node (lf 1040507) (lf 6493929528659879837704) (lf 1040507) (lf 1040507))) (node (node (lf 1573022) (lf 1144021519413788718) (lf 1573022) (lf 1573022)) (node (lf 16980091053) (lf 1008906378532012060) (lf 16980091053) (lf 16980091053)) (node (lf 8389369885) (lf 7527172407557188288576) (lf 8389369885) (lf 8389369885)) (node (lf 3359007) (lf 7674638245168773726220) (lf 3359007) (lf 3359007))) (node (node (lf 24741897609229) (lf 1135017065582231619) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535120453701) (lf 900806792530427934) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676901) (lf 1144046261780856928) (lf 15906676901) (lf 15906676901)) (node (lf 3440973) (lf 96766955749396) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1597587) (lf 3440987) (lf 8707836061681529323540) (lf 1597587)) (node (lf 6936768500368374268044) (lf 138546787287107) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119311039013001) (lf 7379481350381815316524) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040960235) (lf 9127813128) (lf 16040960235) (lf 16040960235))) (node (node (lf 94567463469188) (lf 112155286855696) (lf 107764488110136) (lf 94567463469188)) (node (lf 1482805) (lf 810743593928343568) (lf 1482805) (lf 1482805)) (node (lf 14027432137) (lf 7084369475098456277038) (lf 14027432137) (lf 14027432137)) (node (lf 16443662515) (lf 891820488761327684) (lf 16443662515) (lf 16443662515))) (node (node (lf 118209782210711) (lf 900806791725080606) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953526453) (lf 774706000279355420) (lf 12953526453) (lf 12953526453)) (node (lf 5973385289) (lf 9371864822732938641460) (lf 5973385289) (lf 5973385289)) (node (lf 1148555360443547838) (lf 9002902895471056437256) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 12148056197) (lf 918834384642531382) (lf 12148056197) (lf 12148056197)) (node (lf 12819226783) (lf 1008918473160097820) (lf 12819226783) (lf 12819226783)) (node (lf 1826975) (lf 1080987068756918336) (lf 1826975) (lf 1826975)) (node (lf 3506477) (lf 118756651761676) (lf 3506477) (lf 3506477)))) (node (node (node (lf 10000375941) (lf 3285391) (lf 96767089967126) (lf 10000375941)) (node (lf 61026049777679) (lf 131956429054048) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388872717) (lf 819749695819005996) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091621) (lf 16845471756) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11745222795) (lf 139646432993296) (lf 8707836088069808390212) (lf 11745222795)) (node (lf 99517816152213) (lf 131953475354640) (lf 99517816152213) (lf 99517816152213)) (node (lf 1089988771729391762) (lf 7896107279136445759534) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 69826975031351) (lf 14496235547) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5973155849) (lf 1144001175226966046) (lf 5973155849) (lf 5973155849)) (node (lf 1548443) (lf 1008900880973791260) (lf 1548443) (lf 1548443)) (node (lf 1007699) (lf 864791189650931766) (lf 1007699) (lf 1007699)) (node (lf 3449251) (lf 7674485122781442850828) (lf 3449251) (lf 3449251))) (node (node (lf 127005875364007) (lf 918841539252813888) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630403) (lf 139654083887132) (lf 1630403) (lf 1630403)) (node (lf 942183) (lf 1144046260170244168) (lf 942183) (lf 942183)) (node (lf 3359035) (lf 107761669537806) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764917767) (lf 3441021) (lf 135249997512726) (lf 4764917767)) (node (lf 8781505959783715651726) (lf 98959536390160) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854109071898132676) (lf 9298059827641410191404) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 972862741596012564) (lf 1957999) (lf 1957999))) (node (node (lf 10035389073414974177288) (lf 109955994902556) (lf 129756331606096) (lf 10035389073414974177288)) (node (lf 31339772698647) (lf 1008911876090232848) (lf 31339772698647) (lf 31339772698647)) (node (lf 65427317907527) (lf 1080981569990737966) (lf 65427317907527) (lf 65427317907527)) (node (lf 9372058511608756486326) (lf 6493893499862860808200) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 85837127663780156267462668) (lf 1144021519279570988) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8389140541) (lf 918833285130780700) (lf 8389140541) (lf 8389140541)) (node (lf 1663131) (lf 9371864823832450269238) (lf 1663131) (lf 1663131)) (node (lf 3522833) (lf 7231799293808627335180) (lf 3522833) (lf 3522833))) (node (node (lf 101166882275464) (lf 918844280247222339) (lf 101166882275464) (lf 101166882275464)) (node (lf 12027664485213765386246) (lf 9371756724247253647390) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1925283) (lf 1135024762163740756) (lf 1925283) (lf 1925283)) (node (lf 3293509) (lf 6789140490831622602772) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13490004101) (lf 107212987154448) (lf 114360350015526) (lf 13490004101)) (node (lf 132504104607919) (lf 918821190502694928) (lf 132504104607919) (lf 132504104607919)) (node (lf 14966907023) (lf 9371909854331165917228) (lf 14966907023) (lf 14966907023)) (node (lf 17114718383) (lf 1130504672546062372) (lf 17114718383) (lf 17114718383))) (node (node (lf 46732801187861) (lf 16106676252) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 1144026463994478608) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068487) (lf 864790090139303988) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056427) (lf 82472499068936) (lf 2056427) (lf 2056427))) (node (node (lf 15033958558) (lf 900827139937992756) (lf 15033958558) (lf 15033958558)) (node (lf 4362592303) (lf 900825483422728220) (lf 4362592303) (lf 4362592303)) (node (lf 138553499295948) (lf 1080973874617188416) (lf 138553499295948) (lf 138553499295948)) (node (lf 3490079) (lf 9002803818478277361676) (lf 3490079) (lf 3490079))) (node (node (lf 90671650296583557193433100) (lf 112161125466188) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535120453641) (lf 9371846796239801221150) (lf 44535120453641) (lf 44535120453641)) (node (lf 1099008066820014244) (lf 698140414741495816) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3178833) (lf 9076590799171296296980) (lf 3178833) (lf 3178833)))))))
set_option maxRecDepth 524288 in
private def p31408 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcdc41887c6a43f03a490f47978f921e5a90fc2fb024d487601c8786a43710bc232521980c602028aec59922b9485e306861f0bc948562cf9213885e120a403c85d100d1db63b683a8a3d71a742b080f1097d0f3e1da83ce836b06140da424f8c46093a8eec18523d608fc8ee5211819201ea0e0c07103160bec0e051d5830a4752907c0d500f547868f08806a3df19fc8ae44ff89fe47ba41cc7970b8e1f2441c447f88fe1582906c3bf00e614041f9520b80d20202245c3a502ed121e2438553091548262f684c70d59481e0b081228ea321543a8483d909a20f23c6c78d04dd09c60c28270a40b05ac09147bf90d21efc19b520386e60b4a8efc18523bd48062c885b6a3ff16e41f051fd85be478a41ac6c3106a1e5a8fdc6d5060547e601c8080a3b701848ed9198a3ef1b5428443d9877a0f628c3c5590aa6140a138c1b304e21e368c3878ca3eb0cf412c51f3806e02028f8c5590a0511761de804308b9475e2178488a33306148cc51cd876e0ba48e691e30fcf475c3f3445d88ba0f5a8f7c4fb0ac147b60b58124a3b7476c3cb51eb8c060f82127c24f041e02240f8485780aa0f82428c6c50bc90f8e02a83e2906b1f2442847df90ae20d42e3473b8e761f7a8f4c0472361479e0c28053233318248cc4e9b8c163a6a8c4c75d0ef11f6e8c487daa3cb061430482e90369478e0c2860b0369478642e88290b51477e11881b2a3bb1f9c8eb81b2a3b71f243f49194a3b300fc8ba43e3876e181c26b83e2a1fb001400a90fc842b00140088102841b08541068354a3af20943ca51d5846606ca8c0c3b50bda13041e743df876e0f7a285c3bf08224602284c5090aa2142a8e9c69b0bf217928e8c5f92305473e1de90fca39b181c27183e28e9720943a543058c2601a41f9430386060d0c18251a9806e46a28e5c7910eab21343aa51c98bc2175427b83f2a38f0024002812085ab001409142d185aa0cec16851c58b2e0f9c28151c38b3a19b438d5133874244ca094c54d0a8e0e7438f412582520044092515b8d9e456a32ec42f0909196632e85cb0cb11c861a083390e412186430879d90821e728e0c1e5048d46fe2fe81aaa37b021404f51bb87320bf28dcc0e9024546de2e485cb0d0146d604a8b9ea36717d488e51b181d2041a8d7c695235b187c32d51ab810a031a8d4c0850145469e0c581c18c2a07028d2c3bd0af20f6a436c2ef10da1eee42987baa3470ef42fe83daa343088411481e90141467e04280a0a33b06340f480209d37015474d519b830a466617081b4a32f004c2f251958c160f861db83e0a3270edc03083e28f131e24422c83f108946460238102a31f062c30885e4a31b43e43a344f181e213c425f518b8b2212123c2c07b0f0a462642b87488f5721343d5518790aa1ea274dc3b707c21f8e03d87e310aa1d1a733ce9b0556399a42fc85f1013214c4045185818e12128c1c3bd083a460601e83d8a2ff179437e86a10ac145f6001878310aa1cca1e6c3b5079945ee01680351e9145e63c1917790aa1f8a0cac18303291e1e03280808d3b1bf434e474f8e9e1e1a34ec69d0ac145d60748102815316841d18720814b029400380a8a2e71bec2cc86dd0e3d45c60a68387021e059a8b7c4ad0d2945b61cb86fb0d8a1c7a389c6fb072e164c38f860d06e215ec389861f0211113e2c9916a88931124298844ea2d71bec1cb8720a2d313a48b3c73f0ef5367e6cf8df70e4e37d28b2c57d0e25458e21986ff0b3a19cc39083450c51042637c87110e261a6c2f985e4820b04140048108a2c3011c1ea4737897611d4282473580061cdc39a515f8df61b1438f85510d491d964298764a2bb0e843914413877e104a8adc39d0e39456614882fea2af05ac06380170245455607481268e471bec39148478bea116c1e9473b8e76211a238c46b08e213f42b051538bfa01241eb515182d6048400b80c6a29f215c3c2441389ee104c1f940eb81d60d52045c1530115453604980951681452e2bc842f094211828a2c725190d44de23a91448eef44dc3bb51498bee195a8a3c6fb0e414516239825ea2871bec0e086110c2a1c8a8a0c18b038144fe1b683b2a27b03a4090513b83ce09d412f5139818a097a89bc869104d44d606281e704bd44ce37d859d0cfe1c82898c18b0c2e0702892c64922491d3e426874e9077213441d512f82ea3012896d12d1bea1924641512d8c8a194464047b58af211823a1c7430f6921c64268870a2571be4389512990ae1f6a893c827102321a44085125895a118a40bc75d10511e6e42e879a902b20c440b473f8e7e2052891c27b07651e2e3ef88250f1544561b79114a2431ec4429876ea23f0c94378471d8df61c7288ec61f0ca9446e3d8885310bd44660f3825a90c743cc4315117831a063c1aa511583ce0892889caef04da3172888c33d04b543fe1be90fe8edb1f343aec85d0ed91d063a0875ca21f06641b9821ea21b0d7c1ad8c5e8f5f21743d7510b87820f0c2b05109896e13a2883c291220b079c1b98354a207052c2bb815a8e8b1d1440884e8a2030dfc1be8ca0a1ff0a3417750fd8bf20f6287dc78321f321543c647d58e861f523d2c8410f491e8643487a090b7217442d50f78f9643d643487768eff20c43bf486790d2219a879c7410ee543c60a5809102ba0384877c76d10ba1d5a876c4330905) (ReplayFast.packedGroup 6 0x3f8c2618b050ce22a92086cfb920c6419c0ec91a30e71025e01583f503aa025c831906b20d241c40ea906b082e04dc83a4097812e3ee2078d1772329025e04b902c81cf1a8425f409783aa00ac03e807f07ea025c0738e871d0641c4831906b00b6465442a91cb0fce1fa483b82d705c21e5c093812520f206cc00b80ef01e2183411590f10b3e19742b080a30c4a0a0c10683a30d01039e04b81d50056105c8359075027a47647f1409780560fd4839809720e2418c7b88059010603348ca87e70fca0b5c3aa812502c202ca04bc1d5005601f41fa9073082e104483780e701d246e4093816105ae025c4f490631ee20164041802f01661d4c3aa91290f220f342dc81b481cf41d48f5906a812f10fc7b8402b9f7241cc015818701ce40b40e587ab20cd015e02b808301a60edc086811101661d4c3a887550f521ffc3f283a709320f8413985c1012e1cd2812c3b306760bf27b4c5ed079d1eae06987aa95d72bac5fc810f1a992bae089811117c5039e7dc80e7030e00ac8398aeb1ed23dbe06990669ed31eac8124aeb81ce00ac81681d5030e00ac83987ab15d600dc040800f1ed2167c32e80a09ed305dc140809e95d703347b48f6f20d23db23d5caeb022604445638a7d04df167c1cd8172830f3ee41378067228640ac8398187007a14ac8a883d489bf0ce4183449b8ce2121a138c4df017109be073907320c600ac816906d03aa015c8338231239606cc3c888030f56034c0c3803d0102003c81780831ee209c413783a503e6028c21b88df02c205fc2d1849aa05f472c069902ea397182c838506da0e6039c0c3803d005641b404051518b561972836d02d042a41ac0978fe281cf41cc015806907e61804816805701ce07548f990671ee2034c0419063205f08c48e9473981a6237a073c30500d20fcc300902d060647cc04091f90046418c7b880cd01061ce40738fe2a05741cc8a8902f204f00f49055025a04a016481591cd204d41a616f87e6810f021c0505061885e1182817d1cb20e93f962fa921a9fbb16840b94f6b8b2616da39cc0591ed61ce481482e920d93dae02c873905be0b848174739830a22340da87390f290b068ff83cc80573ee4160907300ca1e1c01e80370012048c0b0812705ae487c01c90710fce3da42cf865d00553da606980cd1ed6072c7b4402b80ca0b5c90f87e715ce3f740e582fb00553f767b4843f20c10b0683980650f0e00f401b800902460584093839b007248348a18e810b3e12242178fb9058227a60668f708583019416b921f15ce0b0418e9069087e3db2160c30905820bfc0ec826305222ad4532831101f22b5c7ee8fe5050e27a290fcfb91ee20334041921f030f061c838521f87e6450c300906300b206d43c887550165472e201906ea3470584742c31d02493a0630783f293d308fc66148df80b208c40d991cb01711f9e8ca873d8fce478a26fd1cb035d08d6379869b0de1061e1fb906e82ab016c8e640b5a3464652015c3b70216419c7dc8e811d0a41e47b88fe300b6181c041802b07c21f943f48755016a02cc117823502c2048c072873d030e27a426f81670ef21ccc0aa88dea3fb1b7c34d86f2a3d704f47f151dd8aa2156424251d3816a472c0d95151a2a241d28e6d1950c1608c48d1c7e90f2e06ca878c54721e1455e2c8865ca2a30ff483851438c2e0fca87fc6270d0143c62a5848490e7442c8f5486986ce43c242ec03f2449215630191dc90a701248d1484f80d64542426c06b22ad21060c59142907f0ef4915483780e2487a418c05323bd20be1de91d2904b01848e6482380c247f2389c713089d056e0a5815a82c705340b14169829a05a2384c6f50e11064e0c18192832f060c0cb415d829605720afc14b02bd055e0a5815682b3052c0ac43cb876a0f2a3ebc30b21fd059e0a6816682cb05340b241b7830a06da0d7c185035d06ce0c281b2836306140d847198dee1c621f2c3b707c91e063eb87808eeb1f5c3ba47698fae1da23afc7d70ebd2036418882e8ff720c440647c990621fea3b3c8310ecd1cf63e4873c8e9b1f243a64739904a1ce23fcc8410ff11fc642087f08eb721043ad47ef90a61fba3d8c8530f611f1642e87c48e67217439947f590ba1fd23e3c8690f8d1ede43487b6904320fc439481f907e213a401c84d1005000e42a80028b8f20dc2e345459046151240ec81f0a89206e41085448f8f206c2a247c5903a151219bc7c7066d1f0e3e183368f831f1419b47338f820cda001c73300051ce639c80028e7b1cf400151c980e647228f1c06123c50c161df830487c710041f151bf831246fa278c3c309e1470e37d91c2a32b01848ca47218b261c828bdc03122f5459637c9164a2c30ef48b04847877a211a209c07308251a9637e86a483e306340f8471b8df61c6a38fc6fb0e3d06ae0c481aa87ab0ef41ea43db877a0f6a314c6ff0c511c4637c87108e1f1be4387470d8df21c321f9c3bf07e50a760c7829c897f0f0c25f4173829e05ca1ebc3bd07ad0f4e1de83d2a3df16748f7520d8c264832127c18d049d45ce1ce917281531bec054513180ea44c28a9c3bd22a548ae22b83d685830d2c1a282fe84530b041aa422384460cf411452298a961222913c7291a6d48960808017013d488e20b83bf09ea0c12910c61f0ca511762fa845ca20f0e6488347738ee6)) (q (ReplayFast.packedGroup 6 0x58a971c4a90b6d4b86366871aa5bf14942db52dd872e0e8c0bb52d5a5aa1222328c65122c94b6e33985e4a5b3128c90d52d78126057296ad1ab00de120a428c6cb10a14b4e1d185a101521c7c33488509fbb0e8c7ee42d9866a0df41d482d90481116e020821b03550bce228845b0ac10bc6179832f05e14b4602383daa2ab01948aa52cf8566065a966c5270de111562fa845507a54a5e0399296a597127c32e52c9860244c205ac061016921560308854a58f00d42f88194a32f00548cb40b58c1602d2962c653013a19523d5c5f10f554a9607e80fb14bd4a5607c8156a413011c94a46dd8dba0c1a39dc73b24113ad675a83fb1d513a560988e9482a705440a992a4a58700e408152c1971e369404c8c58a57f2a2c04c8ab68f0b17c401a878503294af62af855702a6053c063825309054aee2af854f02a6029404f804308bd4ae6108809ea56f0ec495652b580a601ea959c58d02d14ac630983f2a55f1f341d452ad829e05da955c32107651e36119878d0cc14aa619f8347029e05dc953c32507654a962e785d100414a4e1d389b8883717d401e841b25254a8e1df8482a4e303f493852a195ce299404c8a90a53f197c2414e75825a39d294ec6af0d4939c60968e70a5371abc3884eaf867e0d1c1d94ea395562b843a7c2671531026e3a7809a9d3f3a7c20083fb1d453a7e74f84071d5d49f6022927c8fc701543f183e28bb7176c32d52998c3e463a94bc151029e13dc091529582a2040a20cc5f508324a4e22a83d6a523174c32d528f9a2a03e45cd4c5795222cdc0498c56a51b16d40bc528b8902108a944c72719111f6e1e687db00f505960888164a50f02640ae46358c6a19042f252858b361b5408f85068937129c1f380c509354a0e3dd87ce8c4b1bfc3128560a50315ac8e5527f82320474010527d859249aa93dc3bd0782117a419c63f0c6617923afc56b24ed08263af8832840708241958202a4f3128c8eb527786ce02440ae5275a1723c8c1fd90cca4e707ec15d52718ade1aa4384885f24df12dc28984cca4c30d6c1339260a4db176c35c526b8bf606aa934c53d0872132a933c6a70999098636685990e3d0976130834504b9499636691c2a3df1b348f7526380de0fca930c1e50409497e322845ea4bb06e418152578cde495a92dc7d50a8949662c992578742451a92ac25f0392098a929c7b70f5949462bd912aa49f1aa415b524d86e244aa925d20d22860bfa045c435011541de1b390770d521dd44329236a49307d415a52478b3a45aa922c6cf0e3d490e37b86f51b81490639987b905d548fe3bf87a6a47b06e412d523b835a076291cc7a1048d1fee15b87ad0f661efc3fd8541099948de31785730e1148d603b81dca4670cbc15b52318d6a1c4231bc6430c6e17928e9c37723a548be0cc82caa45b1b54283522b85220b3a912c55308c9487e2fa83d8837706ec17e521186ee481e2bd8710a3ff06b417651eb8f761dea8e9c57b23a547a63ba880ea3ab066416651d38c8e44aa8e6c38d071e2f3a8e5c0f902b5446e88d82b6a3730b4c8d1c34b044146561a28220a31b18bc5de5151851a1efa83cc2a9040d41ae8358446a0ef0d842b6809901fe057a836d063028141ae3fc8770a0cf205443750638eba1d8a817c1b904b140b63138354816701b4059502b8b261c7a095c16b02553da62638f68845708ac427483f8bfa106441f47998f7e1e64102469f8d3e0a727dcc59d0e3d3dc640984e49edf010c1ea4e87881e0f62313c62703e13a0e1ce871e809f0094027921089e717f402483d889df13cc2778560881b103441f4aa5808e473a41fc043107d198e22587f9103511fe23e847e8cc318148ea45bd8cc216f433149e98be20f3244dc4310c5120de14883009003181402980d1047e01ec8c681b28fff168c0c047ab80660aac0cb47a9901220723c5c5470a0d0f3e1fa83ce8ea700ec04047518076088a1e7c5f1032a1e2c1e745c1868a0892234c7b905dd118e231854b08d1135e3058061046602d212bd061085e151c24140b384ae025e308914080fb0e6c180402b80563ee202bc6af0bc900ae03e81cd20e61d4401583f500fa019c04b84d7083a419c069906f00b602cc7b8803720ce015c83540b787220eca059c02f087e02da02bc3dd07ea43c4059805685831e743e040b9802e028205bc49910021ffc8949177058102ce05b80b90b56121202bd07301a641bc02d83b71ee24184041802f087e226c57b849900ae1ffc059902c89af1d448398f6f012e0f74015842100fa170483a906b026e40b430883bd03161d4c83c84d7161a1bbc33385f90bca41ac83a8753027a1bbc7f186b123d11d4e83a883723d5170604b83dd090d025e03e81cd012d02de05c81790b3e121204bc02b00fe170405b8096817310bc04340b7a0d645d48f540018172000405b4751839601f204bc09720d51ce62ab855f09091cd62e986528d43167c0b945c1a0e2105c83a45b98b4605ea24ec5950b6d0bd6217845e84e7168c0bc41878af61c32086d0f1240103963e3876a81671d4400180b301ca481a04bc137205901f60159073012e0fd47dc906320ce0554838841720ea08c4069805900fa40b42d3849d0ffe1d4487c80b9021e06ba03ed0631f72419c11880d303b201f420b841120ea41bc08686050c1241dc83c82f522aa) (ReplayFast.packedGroup 6 0x8140ff8a41147a37dc6f193db0c5a06441c6926f0f7e37ac14582cb015a09049db81ad246902b62cd80ab015e02b40b9811f22ea35b4011828f22fa065aa09d3d1190121861b4923710c24c4aa07c287281d50462cf9278a81f05e41ca913ea81b05e41ca836d19ca502e14383b29ae30e141c68d709b8b0d9c9808dc4a81309a4640540789461a52a02d35303fd4ec63ba93b0a8070e5c1d9540181224eda9ffc397269d4ff62538426a7f717cc34553f9990602445dc53f782961dca9fac4a3091219ac2f286350bf2117a101c7710f3a080a9f9c76b071a43d499a53f18b42442a9f7c6150dd545a62c59168a0c7418c0a453eb8ae24faa9f6c57106ba4fae07d815aa1ef43dc99a53e98df24bbc05485a10c1a4dfa9f3c39307654f9618f93cfa79e0eca9f1c5710292418c0ac5195a32a0eca9f0c0fb24dd4f7e1c9827707654f76006801f02054f6e5db80fb1bc54f661ca83b28db316748a3871f0ce61b629ebc09302b14f561b592d6a7a70dac88153d183023cee79d93cf872a05e29a2c4b90d8e1ac49a253cd8c6e4cf42f253cb896e45a29e4c6150de14f1e14882fc9e770c8c79d532980ca4ca29d8c8650e113cee79d81809f7721043504f3ba7620dcc1d94edf9dbe3cec06b8fba9e0b151c2a5848c9dab3b7c76a80cd1e094f16217848ca7870f9c9e0c59709054efe3ae92e8a72f06641b98039006e4e5a95dc59725754ef608182caa76b15dc98580fb27694eee00380c6a77312fc2b053b7a5d243bc06e52db8b3a1b2c96d9146a76b47a4937506d86d641b488142bf857e0d529d9c7b70ed54eb614893aca7630a040c053af80ca049a9d6c6cf05fd4eae0f081d900ce469a9d4c1e103b2025e0338096a74f00e416853a5874a06026f2c5131bc906ee08d81baa7471edc3b053a18d9e4bba9b6d36d02854e7e2868148a73b147c0a4427984f2079c89cc39f22714426289910885e34e7419a8241048602ac38b82f102e54e7617582ed02161c5c0b980ab04914e6e36a811f06014e6608782eea72f443c1a582caa72b16348b8538ba3ba1412883c29126ce441c37e938a8f131e24356406d8b420e8c036539385260b329c8c79d0ef944e63389138a71f191c975538d8eda055a9c5c291220e0e6437f81be86570cac1d453898122052c9c481ff03220b2c14587bf1bca1dac98053898f3e43cc9808de4a70f183436f53858d76197c38c53838d6e068416853818c92088a969c0a90cca4b4a95dd2bb0a094dfe88581088e47064416640b38eda4b5a036c06d01661c8a0bed2fd02f94df62ce9278a6f719148b2537986ba4b5a9bbc3e7090d4dd624983c708914dce08582fca6e319c42518692a6df167c33880c524f1426e221909aa6db042c18053418cfe4d029b5c34305954da637f81eb06a94d9e1b981a50d6e0b3299ac58d26694d963678fb8a6c7069435b82d0a6c303843a0879ea6a34d446204841818621029afc283033207629aec28b0f7d08ee19a823b05d94d6e1c58168a68f03049a3535983320772990c0b107164c829abc09126324d5693093538f3a1dc29a8d31916ed4d3e2ce866d228d1b6e0f286db26314d363d0876a85e3042c1784841817a0082036c1c1108201b47ee40b3816621040388172a6970234974534986960cf41665347817600829a2c2950d491cee39d80328fa71d9c3e94a3f947e290c2f25343852a1ac48af534187424cfe062913aa2bb1b348ae533d886618a291cc6b70dd544161b99105222e0a542f246dba4721daa36cc6db0db14aee2ac848288cb153c2af92bb08c94cee0218428a673044c2745337877a0efc2105335816205a26e2cba925ae3712113c22705a54cce1aa911703d61792951c3c125454cc687b83a8a65f005c093532d8156042c350532b8b3a1c6a994c0631fb94c9e04481f08e4716841d18722a64b19ec2f246d98db21792991d1d502fd4c4e3179312a643162c0b452e581624b9298fc39b06a94c7608a858b02cd4c6e1b98199050646e28d1c28323454c662bb9276a62f0f442ff41bf8bca4c540df82fe844f0d2c11353158d921b4c2f25313812a0812988c48f00ee038a987c6670cd6179203ec29100f94c1e2538692a5ff0c8c37952f78b2e1222138c05904e149a62c892f6a2230e4c88845318a6249a23f1c4010fc53f962178fe4a5e3160c97852cf8bde4b3a3a7c26b0e9d49c61b2927082cb162c0b251cb86c6472a902c06b2409477e02c91dea50f0d9c94352f98b224c1a976c59125f14bae1ba92eca5d30dac97546cb8b3a1b2a7b4c57925d127a601a89e8806700cc7b4523786d248da743c0471d0d4b462cf92fe88b717dc22d52518bf24b428a1c37124a101d603a9142a37f01248df5217872e45ac90b871ea50f15d4943530d8aea1db4943530b8ade03ec1b5815aa37706e48dd53098d921b4c31a4e838b263a0a983c42f09421222982c579095e16da981c35b04da0ea2980c57124ed4b5e2ba92d6a5ff0e7c06281729fcb3f9423052fd8cde02a297dc11f04dd4be62bc84a10b6d45a68b48166a5ef12a497ac4890a9616da979c58b0222059a888c27f22220eca978c50f221140be1cc902ea5df16841d1871ea5db1ad438751d58cda02a28d1c373064606648d191d4a5d715dc0ae46cb8cf21b2c38d52e9885e128423252e796fe024c6bb52e5821e))) (q (q (ReplayFast.packedGroup 6 0x216c399874118e20ae429a81fd0e1108060f28269015a2d941b482a1054a21845cf88fb0f461e6c1008c978c56501a47dc38d11ee23ec25186950d264c2432f8c8585fe06b412142a984d202b45b282a9188303f45d442a9820a3fb2103c3951881080e1788c3326321dc43ce875b01220da419280ad05520a1c6388c9701f2080c1038331065e4e7c98c87710f3a02441b4941b055a4e2a103c28706d2024498c87710eb61e7463880f9274233a41ca83b306764e2466e876f0f621dac0a586f5190a081c3df81f505721aa466a420781f2162498c877510ca1dbc3b287710f3a1dac433809106d20cd415082a5040e48dc3158ccb0d1a1a54256865f19821c6403c85190d764db2642c0f926321dbc3d887710f3a0244888927284074c643b8879d01220da47ba820318f30cd415081fe98e309a40f281ff26220812154c2f118664c643b788090ee21e74048857727420da4192941519ca09a40f281ff1bee0e348ff828b05520a9c9c48deb24de378a619c3251865310613d83b306760cf48dd816b205d30ce0568c33167e15dc1ca8c81050e0ecc19d941f271203e43b78c79101231043548c70988349bc63842f1864a32141788b3f190202b46198c41051a0d8c143941f061a03e43b787b1056e0ad4353819127561baa178cc85015a0da41788c9716ca09a40f2809126321dc43ce8205262634c43158d190f830a1ca0342f1990a0c941788369194e2ddc9a8826903ca02443b8879d040a07fc6b6862b03220a1c9d4868c85e30da464283250dea02b414693f716a209a40f2830d176e0e141ca82871d1e1f0c39987c10f761e8c3ce82f123aa2eea178c3850b3e508c178819124754fde1468c85064a4fdc1868ce524e70a1c9cf51ff86d21bd40a58773263132161929273188202b4619828d167e0d8c13d941f061a03e43b5876f0f6e1ec415b82b50d4e064464092fd190a1bac0ec83890d7647fa939c32524e60e5413d83b3067a44e4a0a5273a2660c949399425176d50ae3b387b2a4e70c949399425061a35b2a12c39504f650941d9541b81224ec498c876f0f620da410181fb0571080e98c876f0f621dc43ad809106d2080c9d882b9262318ac0c8869526220782101c2ad040549ce13d8325072a0ecc19e9139263243cc048814b06d21bd405680f91eea35b46fb828d0712506c0fa8336a22344441b492732761444619a83690e0641e2176c2ed0e3206b432f9110a73f4c643b787b10eca0da407c941b056e064435381e10de601dc9cf542983c644e2a13c6a70dd5509619e9138a0db162438c424981f241b2122c24906620912a11cb3f16ca07fc100808d0c4e18ac2518463020a2ea48df80fd1fbd3dd67ba885d1fd94a0e94187d6a84303fc927541f8aee472a941d283075150761b1857101fe056a98ec3872639420e2519082a8370d94a0d93188407024498c87030405506e07c94198ede1ec415a51eb822a162c17791eb02cd4f9e13f93e6a7ef07941b49319070a1bd49fb5417a2420adaa0ac0ad1a614ec62bb836b27624ba2a09c58d02cd4c9600c800b014119d633a9324a81f1884246540d859e011416640a3801e0014051540b8036003404f54098b1a0e3c0b352b3871e4aca9e2c77510314e2e3818206a38f471c3c352798ce249e2711ce270e06388a128c25122b502b60568180a10f12249e2849f2419291e1be83a8815b02b413d8a469dbf0f9c2cb938a948f0c8c76f49cb93961c9c523408b83da022a832d08720ca07f47ba54058bee195276fcedf03014fd635f8718a36b0a4435b86b1037d046e2e98654822f046c08b80209dbf02b41b693e698cf0dd49184627a36a2cfc0498c66811302243134ed59daa3b7c06480d11eed4f6e2be91650c724fa28dac09123694ca69948080815b0c8c05653d1897615829e5c1ad05f94ede3bd939b8eca05129c4c39b27354d76641826919cd49161ce9244a6a70b2c2fd82ce82df05bc439531f87360bfa91ac073024d371621784a30912199c9fa41bb873606ea520c291263d1f262c5851327951e7e28f83c7099214f4222479983b2078403391408a87079443040ad830202b45208bb68a7f08143cc879f0a861f2422540ad83024f4452092350a7e0dd4056870f0e2218ac2be8dc5190148d65208ce49b8b0d9c048826903ca3714881d3530409290629f8375148114fe29f81809bcb06b417f453f8a7e503c5db4723861e0ea229fc181281a0db405693d1281e502429f8291059a0b3c0c880f50e46320c9fc836724691c8ea04836b22061dc43ce8c81012207940ff453fa7a25034a07940906da02b49db81e502f24d746b783850e461bdc29d85330a7e37e493b876b10220e5413092ef1bda1aec6f293388e4702441b3814b271203d40ab876b0ee21efc3ce828b0e4607fa9aec1e501220d9c9e8940902961bd498c876b0ee21e740ff81911ada0b341c2935ca76f4f44a078c80a46b0794a028156a357010c8de517d8b3605ca520c179147b0e54a0540ad815a0602316d1ab000a46f2056c6b5015902be3b78765028502b60bc80ad015e053c1b683950df6445c05492ef1486183434d86730d6e1792147c077028502be0bc8395269e02b6a078bb7281e37d40bc8395281a503ca09809106ce07940a593d128120db4353829f0dea15dc98c876b0ee21dbc3d0879d1012) (ReplayFast.packedGroup 6 0xce416651f1a3e21232a3fc0ed020551f62aa855d090551ee1b58c52a8f301e40a34a41829e2902a3bc56b10d151d685e83fb21a151ce2fb865aa8e32bfc2488af2a8df51bc59a826b165d51be1368269169551b630b8634a8d707ec0fc8f96a8d3454c1e991610bf20b42a33c19f008e0b42a32c56b0ace15945cd42278092089aa22c54728894ee62be845e852b0a4c14a45db8b9a176a14ac34f052a4ee2a31c1c10a0551860c4818b03b9517e0498b1ea8bb17442ef865aa5231724948545b800e0014063533386e64ccaa2cc5690ad615945d6509ba136429aa2bc75d250d46e61b991b8a8ab47c424154538bea0f4aa28c29305a5513e01c82d2964b02540488b24844f0dcc0218047044d51361f985d5097d512e0498b34a89309a465a5447892e36aaa22c54b0905510e1f98482a88315a42b385651b9150fe8b085fea87b129c04050858ab2123281ecf031e0e04e47fa4feda07a3c1c0968ff49e074214781813b1fd913962c184e4a65f003c997543ba83a50e68c4931c85d70e2c0a682ea8c971b2c2ce864b0c72458a325c0570c960ce438f4207829603fc103941ca05b053c8168172a83303fca0c941ca86f43d48b842eba1ea1edc3df816304720baaa1ac1f5162549b62f9926d0ca54db61c3936c9f730e5c7dc543386320c7c14e5197a2a2465c2f253bb80c64eec04054318bee06aa816d41b06a9005e00b829720594e0e1919382a85f0e8c9d08261024d42b68568443213d506e17c941aa4530df4914542d802e00440635197a32e006c0635425890211e421054238c9a5086359870ea83703bca0bc6a3053947ae146838723d50a8e2f986b88407052c10182a302bd505632f8ce9871233a299ac38d2669501e14586a718f1310607c8c40a7f31b5409153f786e228f29fac28d18f14fa61ac82b6a7b70a5c94d53d9823e4b4241cc185107206c287bd0f70751446e88d9350a7971b1c9e544b98d8e12e428140a3814647ca9e5c6d10c694ea611682eaa2ff184c8bf539f80761e1a9cdc35110e54e6624980e2a71703f49374c858e321aec642536d8ef61eec9ae536583ca0d84399535d851a0c349cc535186ca1c22998c5c90bee1e62988d26d0cb54a6e18e91baa52b0c3415b526b8a4e447a88ed26b03b92eee88e861f177537963bc877d0e661e941458de504814a0e1bb929aa4e70c2c998524986ee0d5291dc31d05fd48a61859282a3ff06740ec51fd84721efa63cc36318f250728a8c0190026031a888c3a30df6053c88b911122550cd619a828b27960902890c30d05dd444631d93e89c670dbc1408e328f670e148a8453386c6052c3d687b30f7e43cc29991ca9d2744848e54e8fa3960e1414687729cf70d8c07c9419239538ce1cb92a69c0f0d8ca0e9121284137de14c82fe9beb151c91444bd897a1a92436c38919d21afc089886c9bd747f43784de38d721baa6b8c017001202826b6c36f173d346618682b499d316249fa423b84761c620fac1f502f133961f38426816709ac0594cdd8d2a11e43464cd585061924a03465186ee19420fac1f50301332e0c4818b03b1330623c86a0994f1b543784c85866a0a2c6424c7981fe505a638c36f050228f2619c03701412eee2e4868083eb07d4140839506de4a9a5dbc6450e19192e42885358afa192a153c1d90a6a077a0fac18103ea0a9c5d4c371173f0e4c13d92a696a30dc4388464b8c96290e359870c80af15f48b287110c72192c02b4a3d87220c641d948fb837a0c0a153c2a702f1189e2be864525b10a9e1538180858302ac97d42a385560a8c16081fe84070d8410142a7854e475464082a723aa02b4698832519ca07d41538bb703ca0d841ca8371076609940a786f9222e4f6c31385a101f2055c3b8916d0f3a0814315870f0d66290c96d42a783ea0dc41ca82a71902217614392a6854f0c940fa8371147a0a9a3e1c7b10f850a9e5db81f510ba23ec153832506e24f6247dcd71194e0e2467442a7a82a0ec415347a78ee6055a153c09106ce02b41538ca7051a0dc418680f902ae1dbc3d882b70d4e1c442be87a6854f09941538df690bb07d41b8839506320ecc42e8df7071a339242ec265015a34c46fb831919ca0a9e37b809106ce052c05681e5252a0dc43b587710f7e1e7463c820503fe18ac15391650f4f02940828f468e830e3c2c6827b072606e418c87410efe21bc1d9833b067a0bfc9c2825a8e830c6413d838f0b1a4acc0b380ab02160bc6817834b23750ae61ce936483eb07d40bc42a9a7361dba0fac1f503010956129828884030df4981408984aa02220fac20103e9081e3b5876f0f7e1ec492441f597724fe41038d6f015a34cc146832506c6052c6418df5050e0aa418680f919ce055c7ba92fd0ed61dbc6fc87b10dee0e2415a81f50f7d0aa61c28c8303ca34cc146836302960c3407c81570ed61efc719885d1ca9081e5dc93f9274237e437b8325015a34cc1b1814b1906081c673935d03ca0e346fa828701f23dd40ab82038ed61dc43df879d18f1080617893a118660da419286f5072a02b4103820316a22d945db8bbb04d20794143838d07660cec154820105720abc09c82ab10c22e7c47d87a30e663a4c73d8e070a6b00ec93542b9840202b45b282b90d522ea215cc38d03ca09a40568b6506d21bd44308b9f11f61e8c3d3879b0f5e)) (q (ReplayFast.packedGroup 6 0x3a6a020c1f309b617f40298e910c1e3b240208e3f081a3af406d878c8083136c3078ec903e6014c74880d50f1900ce0178349069e03c474b860503be3a3401982ff00823adc02784f3081e382a027c0331d9a0b842ae854d1d56013c141821304223b1c2338e3f0886356a027c12b01d249f437784f72469010674b8e8d0c0a03c401781df00663b348f387950e960b841a7834905fe014c1ee80411d565364014873d1c3204e426a932f024a39940b580451c8a032495c8e3e808318140788e97005e077c74680331d9a479c3ca83dd0e96014c26d86190082084471f80251c32035c0648ebd08f23912020c6eb24fa04aa019c0411d561f640208eab09b618347648555006606242a686ff0aba0d4c1de917f1d6e1b4498a804f025704e4732404f90aa391403580e90255010602086e11c15010601783c509f200a401986ff0aba0d042aa854d0df20d3c0c4804f1d8e084c2f486850cb61a247648ebd08c22004020845b1c8a0b3c035808501d2527227cc3f5241a5362027cecb0bda00cc1a0834f0b7e1cec16780e9009e476471f404f8052110c1e687e10e9a04fc0278ec31c8a13e4902473b8c563b2c1e2855d0a9a06ac02280411cca38fc23382af098e110c68a45bf8052084413a8e3f08860f343f0874d027e013c7618e4509f22132019c053005e1bf437d85c90bf6068c2fe81a11d963aac2df8eb729b2182c01981b505ae383c36f45bf9d563b2c02986fd0df6483428083f50dbe0b5c01981b50b7e1cec73040338f1e44a40198e61a362399270cc02f00f606c61fa81b09c1f13e4705c13f1d851cf639e9192993f0efc8bf4839827e04e473047d987ea13ca078c0f11d2d186e2398ec88bd31bfc37c85e88c0b00bc71045e9842650121f6c4f50dbd09660998e76836313cca6c40f19cee00bc07841af8e4e3552078c1331c4102d605a8e191d620fec75240b5816a382c2008ea0816b0fe42038e0e805f00bc05a83f5273d02d60e88e9103a63a5c1d381c71d1a074c74b8e7705be0d241a881d1007600bc1fa834f05fa486412c8e911c8a08c41a083b3193d00be0e981d1038e0d241a7802f21f23a5c7468e910c3639dc0788eb7016a488c20b8ecd05fe0fb4a5240f1805e071c0788e8c816b00bc87c81d31d2e071c74681d11d22186c73b86fd0df602d4722823100b2477c0d791990c020b5c2f48ecc816b071c0e881d31d22536c1df802f21f23a5c746861b1cee00ec37f83510aba0d4c2aa83490a9a0624240825b1d9202d4302823303621f64170917f1d991f667558ec30bee17ec76584c10d1e335a30dc05d10460b7c3308eb7035e20e476445e98a021b7a05ac4150f0d00be0e88e910fb2074c0e38e971d1a00bc75b91db01690f2e37f86fd0312136c2f28eab0bf600cc76540b5838e3a343ec802f1d6e02d4766802f1d6e071c74681d31d2e074437f86fd06820d2437d8189046608c47648e450c1a11e483487e71d7a39dc16b86df254e13e476184db1d56108494985e50bee17ec76383cb1d95136e37f86fd03120ef42fe85e4879717a4260843d079500be0e38e8d03a6074437f83510aba0d4c2aa83490a9a06241df94db1d56136c766917f2446179c2fb85fb033a3b0c7638ecb098246041e5802f086e10f471f8ebd2352105412c8e45046232f226dc1c703a2074ca6d8eab076a0efc7468e970dfe1bf41a4834f03121aec30482e105fe0fb42f285e70bee17ec7638ecb00661a6473284db1d92186c41cc2310902391230dce8d05c2182403481b10f26207c36184d51d02455420b8e77026e3b0a26dc2330c3620e21f6ce8d05c20d441a4860f04b63b241198ca107da105c6528ec309b604f473b91551cc9536e1df8e8d1d2e1bfc1a8855d0dfa0d4c2aa83490a9a0d3c0c485fd082245fc2f28ecd05fe183c170825b1d9208cc65054d99d6e3aac1fd8e208b5f16bc27754d78ffa1dd494354d586424f9aa69cb190c5e2bea39dc2af0e7553461c08359051a0ea417587caa99f03ec15493eaa4630dd42bd9230a99b0e5c38f54cb869a0d1c17e520f804a483a8c9c60b232553268bb83e4a98f1c9c6df54c58e4e34da3ebc1130fad530e19c833b241a01d417e54c198e618bc6e354bf8aa216daa5ed4bd15de124457d54bd892e12546d454bb8e4a37a2a5cc36d29020eca8cac36f23293cbe79587031e5d52de0ac94b5902e16a299cc4b70b52209c4089338a9670dc438754b1a7a646240b354afa396462497954ad86e24deaa55c56b0aca29a2a3dc1b924751c761d0871c913718e444d54238a4a05e297bd2f7090d4eb618b93aca7af15d49eb535f86464d7a99fc39f267d4b3e1ae947aa5030ddca1144bd80624b3a05fc3632501022e05f808a85370a6c25e530d86ce4c32925c073249552a6290851d1af1529e1c48c9ea94b13dca4854558b2e5152a51c38306fe0df4656546d877e062ca3654a1859a2a94165549f86ce0572a3dc36728f552769518020a93717e41ed549987024bcaa4bc075090d4d6e058935aa92b3b5406780cb01a63b5a244c5550aba1222a49c5970a093b3e06d80d91d9d42162a89084a92301cc1f9548f801e001404f548d8c2e1792a45c52118c14bde97b83f2a913422c1fd908ea90f1adca434227844e0f52a43c1a50bfd4f362f281eb27995216a3a8f28a90717241f954818686) (ReplayFast.packedGroup 6 0x4e47ea48258ad61dda40bc31d24b9200e1b692aa9003281c24a88b48fd315ac2b288f089f316741df80150782006c27c47e5877e0ef493a47e3a7d603ec83147e1a8ae20a23edc37722551a260a786888fb314742d4881727d51e5e3ae93ea8f2b0e8c13040c7877e00541e0801b0b3a19b424691d52266031a3c6c5690ace28323bbc5a9102e02fa3a6c7770b511d2e1c594ae8e93044ca67474781f2051239ec56b0ace23aa39dd36b07651bbe0e6825c8d131bec9f8466186ee191c38743e18afa0f8230dd41d23d2133230cd49902224eda15ac7c30569185e7a38f451e860ab40fd87088c0f0e5c1304605821e3f3a05bc313016d0b3e1b682ce8bd315f463342cf85220c4c16745bf85220c4c2d6c39105f9155607d8a0289f344cc8c244db873a4eb226bc0fb296d126648391d311950f861e083bd24bd0f0e2bd86f907820f0c1f044678af63daa122c277222901ee1df83bd00f606d6252842080f701ec2c885b700aa23940068899003615e44f393dd13c2028407d80931ea101ee24c8055048a26e44728175124216cc26b81b500f61be44fe89f925660dac3bc875d08cd135e24c8055048a26e40ba833f068e01544728899002a006c19283b304f60a04063894b28160244715449980aa23940068899077e0f0400d80ab0b22121425089e10142024c71f8e3d0369091602a8245095227ca122c055077e0f042c8848511ca22641ae80ab039e197c1d28015001a02040bb816b25a2259c135824525ae4bb44f0424586fe1dac3ae87a10f9a091c12283a903ca06b4184831112964d644bf446780aa4fac4f343e1829e0f8220cc6b90de5104e1b686b8881b163c28243ed8e4a275a1f1c72511750f862ca856080ab00341fa801501020ef41df83cd00a90f7e4e8872914a50f762ee85d706a62ea434043cda8ea100420390b487970fe478b405580aa3ca21a9c5dd0bae173c2f08a3f04b7294c3928a4c80ab01541df83f91e39015602a80b5077a148478a40b583ea22ba02ac3bd077e02d412d805506a60fe42008e0903690d4e12d8055077a0efc05a83531c1a06d21a9c25b00aa0ef41df80b51d3e06d212dc3bd077e02d412d8353036b0f041e181b486a70efc1de83531e2a3c6c1fb8f2086a70efc1de835307fe10148594353877e0ef485b83fb2195096e1df83bd1d3e385a12cca290e4a4e8451d422b81f60f041de93eb02b20d9c046912512b108462bc927a839f164495141b58b6616b42b0405580aa0efc1de81b51e220ff478941b588060fe478c4055880e01520d9c29106e648ba0d8c12b27a9067600a800d010105561b694d48257024c83540f18ede2024265407b8df6164c8854055877e0ef420484012161014e01b933a80a317242e98656809f522478440498af62d42020cde70e4e364a017c6d10a0500a689385a8804f0bf437e86fb0c260fb2012c35106920d3c01780270386071401283f5009e185c03a84db1d56388420284071d7a3b0c89b94a509ea4b22012c0251d6e009c0e286050052062402486170346068402082591d2d010675e841300a500a63028027038a070c0c48041009e185c02484db0bce068c0d080551d223aac73b80db005210f402887da80ab46c40958e9680a746c441c8e96809f009475b40498dfe1bf41df948c8083009401386ff0dfa062475b8ec7077e185c2fb85e4804b00bc71083dd005e06c401381c31d22071474b805507ba010402787e50fd2200c3a68049004a38fc705883f1d7a214c06d84370931013e02084db0c02215a020c027038a3a5c02a83dd1d5600a4024874722ee01541f083df0c0e1354766804104b1012601381c31d22071474b8e1901b6033c09f81331d7a39147618e7702d64a32020c6fd0df6185417d86de806704b4732402780663a340178e21039e0d441a08323004e39dc02780531d5601248df80411d6e10041ff8ec31d7a20fc20c822480a7388402983c5080a101ca6c8ebd1d861b943738ecd1d960ba43048699036a1e4c40f86c10e2e186a027c323064a00bc7108053039e3a4437f86fd0312013c0788eab005201ec3a48747225243e43308ec902aa3adc1df860f0bca179c2fb83cd1d8e10f42398ebc82ab209409a8ecd0dca3b0a078c0531d22136c8df804103e63adc4128ecd0c1a1e34764404f81b63af409a8ec30b6a0602013c033063a0c8c746802f1c42073c74883510692009c755802901e206740d98211256a033c0278e4502aa096a108c3bf005e388402986ff0dfa06243a48747225243e43308ec90c1e17941e581a31cc106ce20284071d7a3b0c27b8413246a172400481aa833b00bc01981cf063a3884191802701e20efc74680531d221bfc1a886fd069206240f9819d0bca183c12d8ec90f1a013e067804e81e3388475580291d1a3a4475b94d90c1603c40d98e4523be033c3ca874b256906ce0148e9b02ab036c23c8ebc81e33a3474884d71d91009e74683510692136c8df80411d6e009c372860d1d86096c764840110aa013e4278e44804f3a340208eb70092014c748835106823b340138e3f044a009406a87e31d86106475e83ff241e05543a38e4522ee464c26a91ec804f010475b84db0c0201241de80531d220624013883f1d860f8c3f48797106206cc1158e44804f3a4475e80db07fe0554722806b010a00840748e65004e)))) (q (q (q (ReplayFast.packedGroup 6 0x123c02a80b5009e17742e780c7044211dc483895914b215ac93b85850eba20a42d48521050e27e434684ad0cb511de02a80b5018e0884a0585cf003e00342b48725121a257c93b809106d61dd44328287064a4f3c1b681ab0202265c07c861688c30d9c9f543e3862620da12dc83904b50ef61c792f286a70a1c19281e084af01e407142538b0a160c51d422b86e24a9a0e7c1cf009e0efc1de940b04ad08861f188c0842307f40fc9092839f17742e781cf0cae015402783bf042202d441c83528423511492641cf850e013c349407b86a2088202ac04f0932073a027c04f016a01542bc8253095e084432483bd078220fa02ac25300aa0a1c23080550456094c02780b500f617742e7800d003602842d885ab08ee196c34a44998b6a01ea23bc28508ed08ae02780b50952094a02ac055045623ac2bb8461141908ae02a85730aea11844834055809e02d403d800d003608ac4df88dd0142224c0498055092614a44dc4477a552442c1a08351004a087a230c04f016a01ec2d585b104a61be4885833f25521a148954259887e3e8a115c04f016a094c006801b014208ac12c80550cda0f0e509890d0126230212cc22b04b2094c1e18a1307c347540bb43c3809e02d403d852904a6124c33689fc84b3094c33688c08457013c05a807b0706096411588790e4e22ec1e18525246221fc45494af111108ae02783e108c2006c00680a1009e02d403d80150a5202044f093dd0aaa01e4393822b1da111861ae814b0dee02d403d850d09264b5c3b5876f101211dc29289ef08c2279a1fac4b701f60fd223bc0b50a5201ea230c0fb0b1212dc1fac5310f8d0f8602780b500f623ac249852911c9096600d800d0142013c05a82530e4e015411588a110f222ec04c91d3110508ae02780b504a608ac4758a0d0122474c4a7422b809e02d41298093012a126202ac07b0b6a01ec71b8e390b6216ac885404f8ffe168c0bc84610e4a09642c2804f0456094c02a8671072a053c1fa40558e7a031c2d1890700aa1ddc1f08991050a0dbc9f243f58b46094c2ee801f0bc2006c37c837107ea1a1432393cf03e250cc1aa40558a1a015499b851d13cd0966230822b04a6031c2d187290e4a096423b84d786e20676143819c88ef22ec24a8a0c84b3096424a89be88c3094c063822b1426003400d88c108ee024c050846088ef031c486446184a608ac02780c71426230424a8f9487eb013c1298695050e094a05bc36d016d0fb628e84d6809f013c3ff425991261ca4460404f84a61a1c2d1804f06e2067619293ce809f094c2538253018e0fb4192825904a61a1c2eb83bf002a0ef40ce88bb0ce2013c0ef8973228209a451e836f12b109661298687018e0c941f685d7077e00541de8725033a0964460804f03be25dc8a08269147a0dbc4af43e18f1a283452c890712b21614a5a92868457094c251822a84b3031c2e7800d0e020fd41928b9f06de0db40ce81ab03c108ae12980c707c208ac12c83ed033a1f921f6c9f90e4a27f212cc0c707ea0a1c19286950c56168c2eb85cf077e17841de84210a4e14349e781790fd20db435c86eb0dbe096452c890713220f7e2c2877684b3168c3928259144e49c44cb422b877a123c115846304a60f84006801b013e0f7c1f68725050a22ec8b7849713f10f7e24783bd001a006c231809f07c2031c52c88c10e56125c4ee89fd050a45ba115c22b04a6123c1f083de87eb0fb452c872b13b90fb639483ec87bf094c063890d0e4a241a115c2530d0a1924315822b07be123c1f08959001a006c51093dd01f622ec04f80911ea10f7e2d3848f018e0efc1de87250e560dac4ee839507ea27f499b8527084628ec513807724e21f8c4cb8309227d08ae129848f018e169c115872512820f7c4fe83f5892e23021efc3bf077a4cdc29384231476289c03b8111261603ec057422b818e123c1f0856b14b224ec1c783df13f24cdc2938a3514424bcc8c4822a87bf125c45d43dd8bba173c42a865684a70f7405a883904a50f7612983dd0b6a13e42d8868884a70f7c12983f508c10f7e2eb85dd0d020fd442b893514a6094c1de890107be02ac959884d0ef219448a5875d269629321efc3bf078212142c8884c84a70fd41ee8253002a00342948081116a27cc3f28493140d0886012822084a70d4c2ee85d704a6164405a85570a8e1a041ef86f90bba173c00f85e107260dc4926865703ce09dc1aa94330765094e2eb85dd0d020fd41e083bf090a1be412992a9221615ec42b817887eb0f742da8477016a22bc44c83f5033a12cc12d83bf077a15f48858eb51c3922664f980b50bba175c247868107ba143424f873d11320e4c1a9837112420c240bc8cc10216286c4a5876f0eba1d9441481450b5203ec2c2890c9297286c5038901119622d2490c5d70bba1a04478c3932245232e07d93d6915f02d437c825a91330f7c05a4857877e0f042cf80c509090f7603d80b51072294c03d80b50e2a1ca41ee89d088c317742e783c1077a502c230846310ab15f432a484d87820ef41a9857d0ca220fea0584609073031c00f801504e616841d186890ffe4e848b58261285e20e42be8cc1001a007c0818901135a28bc45a8a1b140e044c07d84951fa520e613983a30b421ffca6686bb04c24e840638901135a28bc526811314364bc49e2930a9063) (ReplayFast.packedGroup 6 0x25cc080834702f608e446c822d222e1bec37c890912061c9447b88fd02ea4f9c8a88875118623340588e42845b0a340c58013003a06241bd839507260e5c09088c3119a24240a6810f272a1bdc7e7903120521de415883ad0e6608b481c423982f608cc00e800b12e604041a3818d0026063c11c8355047624241d183a10242230c466810f1cda53441328cca84770df41ac828d0016062400c86f70e4e1ca447e890311ee4dec8e9857b014e231c476871101fa1a9c7288fdf1e8e0adc0fb87c284731bec37c89090e4e240a0bdc18d068e063c00e800b12e6040411980f91cae0d540c58fe706c6052c146801302f608ec11c81211f9e043c08982e9127a257c495423986f6062c7f38e55073e0e8c0b889751f4e08e411886058e664aba11dc23b072a0e8c4ec423b802600740908fcf021e24f41cb891882f703e400e800b12e60404119818d068e063c72b835506f6062c7f381891fbe39541b1814b051a05ec11d86051c0e4f4c3b590f50f7e4e54493818b12223f9a11dc233003a002c4b9810101f239540c48fdf03163f9c0c68347031e395c1aa817b06f60d8c0a5828d0f5a1a9c38885630af6472c3b590f510ce1edc3df9395047624461ca839f02e2259411c8fa684770dec0c58fe7002600740908919125e3f3c1c9858505d208ec48847ad86c603e414682b718f21eb44e190f5072a4e544934605802600744e983950242181449b417b86f60d8c07c828d031a0624393872902f61dac3d687cb2396055c9f483a90ac60234353826503f21c4410f895682f71c9c1d2837b06c603e40a5828d21ea1efc9ca897f0ede1d743d887cd27d20ea4353822d13121c442bd817b073e25aa4c4c937073e25ba4bfc36301f2472ca0e81570ac615d40fb8a1d225627fc4a88649142d257e3669008846700744b98347002608cc09082df072a445c37c86fb05be0c344c9898f122f05d4392898885bf0c34187897a84670074005897302020d1c0c5818d031e245c16f835506f60c34187897b07260e541cb89611226264c087858d272a3f2c3bf82e1075a21bc7e682330e310b7e72782df1c91245e186897312ee23421a3c00b002600740a7897302020d1c090891712be244c468810f1c8e25de07d898292bf0074009814f068e04840c5818912be3a2c73e8e6b1ca60ba41598e9d1d321b8474a495f831606244af82ab1cd20b7c73c495f9c9a0b7c7234917803a004c0a783470242002c4b98101122e23544bc80f91ca6391c09b81111cbe508c4d24347868e053c0c58013003a063c4af4973801600740c781892779259e2c9925692bf0bf49fc82fe92b3263c18889d2929f0c444dd494b851a44824a0c30b23d524ee319893b228e151c2a9912b067a18a249dc339068a44ac2a58628926b0c2c9fa49219daa52547678ee101aa3cfa486c09501262d12483d4d3153124064808efb208604e47e9490192023bbc0999000920304bc0968f0a901b20343de400f801e001405048eb8b2e0f9c96548e585524f4a46ec56b0a421dda44dc6f50ade1f1229ec57501f602d41e387710ede1fe440484470a7a132a26ccff51f9a13647f841ef83de226a3cfc56d0f3d230603c8148917720e438f48b58cbe113a457d3af00121e1a454c5910a12141c23985490b6d22862c3935a91330244881875e909b49bc42692f29127149c444c3e72925220e217908690ff164ca6648798af6215e252920090ab12942db48518b2615ec38f8839228d186e2b880ff0c351f2608887c8909b20243bd46798cf219cc1f1484183ea22aa39cd2bd0e71153e38885470a9e1c7c88b85dc907f0ddc9419281225618ec1f148398c1a44ac30f810890671b3c74148178c3e183c1f1480181ba43bc0ae47e98a521ba23f2c4b70b06139a3c6c34f0df20d0401282cb0d71003600693328e7b00349e6464b801a192a08bc00d022d1cee00693ca80af003402b4713801a46d233ac00d0ce91b660068dc48d1b00349874689801a4b6a343c00d1f751a0600686d88c6f00344204635801a4d1a30bc00d2209179600692d28bc3003488345dd801a21422ebc00d2611173e00692988b33003431b41bf801a06fa2c0c00d2629155600692168a63003493f44f9801a20ca24cc00d0c69120e006919c88ef00348c7445d801a1c4a084c00d02110f8e00685e48043003401043df86da1cea1e1c59925c10f0618b9158877f00fc8de42d5807a0f52157cd35186a18bc68d42ad804a0ab473f8e89055e392a156ce67055a0acc72b407b804a0d441a0821f08ba01ea12dc0372415094ea648782818f45e40ca40b581f6056202ac00905a9013e02780551f2610f47c640558882110c85b404fa1ba3e8421f90be801b01540068180803f1b5440b401b8b261c6a006c05502f2013c00680158b4245aa006c3df002a031c02a80b5009e0efc00f800d0782006c12d865101421cf448081031296286c3ae851d01f620a42d485810b0a094c24183c30966149c7a743df802a015405a804f077e123c90a880087bb0e441f1427786264562110c39304ee446200ac0c7050a0dbc02785d7002a003451e822122820c94349943d03bd08866b680c684130a1c51e41cf841216a2063c055018e135c02a80b5120215ac0e7848f1072088450d851d14a60f7c4c64221818e4bac1ee8c66818f015405a825b039e)) (q (ReplayFast.packedGroup 6 0x3fc0c048958dca4bba445c72513a52216395872914a921ee048815690eb15ec11d48558df60e8c88b47d7812222da3e1c39506e2445a3c2c5290de50d1e19286f2855b062c009801d031e048c98f8126845b08e4524420188e247c20bdc8b1016225b2080c16102ed03fe07f85d10016063400e85e3031e08040ba81010d721e141d883af075a0d1c1aa86fb055a264c4c1898f11a2244c1c7858d02f652c4085810f045a25e23c2c2010b5b0c9466542e58aee52ba119c4b10d2508b60c5818f0b590806116820101fe0b940bb879504662872172c20113850b7e35f894a8477164497142338e4e288a116c20101fe287411688d902ee08cc39389088467475447e422d845a05dc10089c30e4e288c9d092ef23aa28ac35d857723961dac3db87d7135108b64c1820181fe1744005801d0bc61ae4083817b02ee08b416f839b274208ec172823306221aa410042e58316063c4c78959120628c41b18513299e042c18e82fc85bf03fc0bd8177045a17442f186b905ca0b7c4c78959120626bc51883630757144c3a442df803a004c093800b020e15bc16f86a91fb20eac46a811311e50eae9f689350ede2694404926e85bf23444bc898705be144c08988e485cb03fc0bd8177045a0b941d5835f0d522214468897927da0b7c1be875d0f9a0ea4393826b1326262c97e8960875703fc0bd8177045a263c4ac8903116e26bc1b193ed06fa1dbc3ae87650f9a04841d489f504d6292424d896e85cb0b944c78903126a26ba172c2e50e4e1e544c942e585ca1c9c3ca89b085cb24d439382e4845b25ec46c89d3045a15c4354876f101249bc4e3823b13320b7c15bc28d1c0d08ee0c5818f0736047c36a830684731c9c52742338e4e264a100c31d200d05ee07d80fd11a103fe07f85b50a52002c009808102f6176429283f30ba20f6400e8107047225f41008232847314a40058013010203f477985290a4a174400583d9002617641f980810b6a03f411989eb096e225428688e10476186c3539211129208e40488f4c8473035c7a84233846608e480a8405201508e61fd83ff201908ce7768eeb07ee3bba0bdc0ff003a002c08385290026260c4f18081114601e4476823b01f208e4768412180f24e7207fc17b00160074080823302c20adc07f80f90df206340c7823b114608e4716817706e20d541c883ab0242268211cc0910126254432889fe81ff0d8c0b086f9031a063c07f93eb04721dac72f817721ea0dc41aa839107560e4c1cb812112c626c499a888a847308ec0b0857b0df2177c2e8818d0312147c289817706e2450c3c2858f0b6e4bb42548657043e08e41d68347222d1e1642b89ea856f08cc0b0801d001604040bd857b11da03f43c286f9031a063c72f817706e20d541c883ab02422352119c01d001604040bd82b7047621d447680fd0f863d3c47e91d30466231c04a88e68f8715ec3c2c51f10ae2382172c79512110ade00e800b020205ec2bd85d106c60adc172823b01f2228c976889d07b61e1428f885711291e160c581891fc23faca6787e31e9e403c02e8099078e1e123cbc4b509950b9643d81750622223a15bc01d001604040bd823b056e4bb417281750f2e024c4a742e5847606340c4817705ca0dc4140821e8f2f05ec00e800b020205d416f8309031e0c4407c899913863d3c9c48513138d0b9618485df0ba2062c0bb91430092195c14382a6856f08ec1b1857b05ca03e47a3809101261e5c328890f056e16543d6c4ab0b6d1e5e4a691d314090b96976823b06c61be40c6818f03120b940488093124625344ff814f06ee50741aa821f0eba05d41bd82650f9a0ea44dd42e58ba2002c97683db01f208ec2bd8f4f1e92215c07c800b002602047688079123a278c0ba831d098226d449a899c856f02444a4895100f20ac628f87e28477002c00c809f0ca24c92119c57b260a12bc3229224845b2364a0e89c282f705ec11683090316063c11d86d505fe4e24119891284770c244bc812106e20b7a119c17b045a0c2419c837b04761dac87a82b1031620cc8fd89930216504a116c987045a23444c1817b0612244c119823b0ed643d498e897910660ef44c9423b91a2260c0bd83090df206340c7823b06aa4fb44bd8391056304844bc423b82f60c241a3423386720d5c1b8897b070208cc3cb87788467162c0c5818f263a059c9b98978840303ec468417b8016007408389830402234407d817b046619441bb8239801606340c4801902ee02841d8821e8467234407d86f9001600644a1888502ee027c04883ab06e238b488b4201930605d44bd8885003a002c08088d1045a4fb407d875d02f61f3410092ef13260e0c981894323a6262a100c6e30daa48444bc8201128508b62bd85950b6e261c44288d10016004c00c92ed094a2604050897d0102024c28c80791db105ee801857b1306144c28f898712fa163c42a4121868e25cc0bd812112f608b488b86fb0df208e44c9422d845a05ec4b9812112f62344119801d001604041d189930dee0e7c4b0837d06ba052c0c5816d02e2260c07d93ed1fce3f3c7d3876b05ca47f211cc727131d08b60bb812192e605ec4688233003a002c0808347031a004c0c7822d06aa0e540908913021e25dc7e7422d845a1be44c786fb122e264a116c013003a0484489810f1cdd05ee119801d0016) (ReplayFast.packedGroup 6 0x19562f98621014d002e00589368177002c05d464b801622ea31bc00b11d918d600588168bcb002c33c45e3801620e22f0c00b107d177e00588508bbb002c39e45d98016192a2ebc00b193d045e00581168ba3002c39d40578016015a2d6c00b0e25166600586748b03002c36c455780161a322aac00b0d1114c60058686873b002c1ce44f9801618da24cc00b0c69117600585e487c7002c2f0432f80160cba1d7c00b0bb90bfe00585d683fb002c2cc41bf801606fa0cac00b0b01063e0058554831b002c298418b801613e20c4c00b093105ee005882e8213002c22e40ff80160422053c00b07c50086005802080bb01748f2409b826204ec77b400b801616b2041c35911cd00b61ae876d27d9007604c9355250d0066041802c8027163c29293048017002c13e80130f86006400e401380260066899800a802721043e180190329002e1d7800b031a0bfa005c1fd031a0ebc4d4855703fa063400587c30bbe17642e880130bc6063c0c4809b01fe0dcc16680a710aa1a9c07a913d232e25b41c2817b111e274c48c89c3016215bc0c5810f109a3eb47d789c705c21b347db417b8bc617442ef85d9232e24c40bd88b68aaf0ebc0c687c31082292439589cc875f0a0400541fd80160a040fe818085ff1f0c0ca41fd831a1f0c41980ff032a0db4190894e831b0a0c005401d83fa2922005c7c3003a292400e800b115606340fa81fd8e4a293a00ec2870039063600e801987620ebc4a7400b803a0ebc0c6855722d6002c336896c801700741d7818d0aae45ac2f185d10bbe176442a91970016006404f88ab0f8607f4143895483fb177c2e8818905fe230c0588e411c5607f433686551d890bfe0488e2b016219b4498401d8f860a2445889d305fe007499142ff93a6221417f48b1851222ac3e18265116222144e588bd0316002c009818901fe0c8c0ee801d128a079446c8081263214a43b889130f3a23dc4dd48bd92ca1c9c4ba48b185121f0c45e892f0316002c009818901fe0c8c0ee8081096219b4458492f925e1cac8ea8918925f475449748bd82c225340bf48b7861e043c7d748b181fe164c2ef85d103121a2c8a3871b0cb65204370930491571f0c45b88b1111e1cac00e88aa91631f0c45b83b1075a0ebc4a888bd031a155c8a3866d1161254639288ab129f25cc07f494d8bc617442ef85d9232e252432d866d09521a2a4a4c66d26f9250e278856091170e7c1164885910a222c4ec493d8e522c7249bc37100ad24ae349861f0d2902ee06080bb0042045c9ed492784fa248e0ef803b03b1247636482990601245e878884f0a09244e98289118b2a05da487c009000a049a484d003025a3c32108c2111eed1c4e18b87128f1b1bf43c647e58a1e1f9220ac41504b502d62b880b4879710041e5490386de4f7a13bc39104ed0cd60128e0285870b0c082420786ce081a101c36704050cbe37c937e86530cbc19a42d986520b620dfc399037d005e0a880168e270e643894227a8a6089a39ec68d0e790a561a6829491fb0d6491448f786d24c4a2f0c3170bc123ce1c3935c8d030ddc888439d873a1a02476c371072e22ee45d916a8faf165c93c418d831a063c37d839706a908b637c9248832b08b44e6409b8bbe17642e885e31492273439587d7147d00b6016809b0329239e1c09273263923963538934919b0c2c14693e88f8723340c088cd0f8605e20bdc17b12612386143818091ab0d8c96b48d181f23d1a466d23101fd1f0e0a786f90f851b761ae857502b50bfe00e8a44847303e447240a7831e06241b982ca803b007429287d7003a163c466800b0312006407f897306720dcc11c86dd12ae29249828a09014e517404c82ff135e0c3c7c4930d03f63db217fc18b031e1b5417f423981fe1f5c4b983730672007413082390e4e256a11cc0ff0fae25cc19c801d0b1e2334393826104711f5e19180fe8dbb0e041c1837d126e295436e89ae803b0e9400e8176855b0b4c37382ca84ab1b9437082d0803b0ab48ea82ad0746178c1d280ff0df617442ec818f029e00340548013003a50bc7ee82550b590b9e25b861a855b17440c5800b002600740c7801901fe0ab4184897306720dcc1738a31061e26bc17e81230b2a2924a30809f010214a425893050b6e2824a2e91a5143a144c02742e78e4e03fc156830912e60dcc19c88cd0316004c00e818f14aa256c18789b105fa048c2ca82398472002c0099461199609f44ba88bd01024d5c294862f260a283a156c0ff119a0d742ec818b002600742f1818f055a1aec36f831712e60ce41b982fd024616541738a5512b61f5c97487710eba22f43ce87cd04da4c0c0b5823906620dfc989897524f2283a3ebc09111790b9e00e8013024603fc4b983730e4e28c42c48957119a03fc393838312e60dcc19c818b0016063400c87d7013e22dc7b9930302d61f2c79e88670e32197c11f826312dd0ab607f8323003a004c07f82ad024e23344b9837305ce28c43938a3685cf0d740c5818911a229544d8895b0dea15dc1be8113209240a481882e703ee0ea413285ac83ef052c3e587cd0f7e1d740fb949e91a31c9c4d786bf02264122156c18b062e0ab418148cd91fa240c1d281770e4e475448448c784ce0ea242ac14f10a91b761cd818b031e047c36e48a38afa2eda44ec267261916b666585ad0646))) (q (q (ReplayFast.packedGroup 6 0x206a49bd2ed02ea24943f8810f133e042c2c7922c8fe34bb444f8175124a11344ef858f12ca1fc43038a108fe31bdc2c6838f281223643be85630fe216dc2478950922b07741d881da916f4f4c2bb80e4911f22dc4828575141521461dd83b712291d6649b8a151232256a313ca330a3227da095c12b12c614344ab89630a1a1d64245862710a2475444787271449223e48c888e8c4f113421784af0af2191431393b90e1a010c8e749638eb2122c2ca812b089a4c144ef896312cb147c50049638256255e500891911d125562c892d1018a4be4346867d294a4bb24a2d2f9122f3a043464759889a1d644f8481b90361fc44a8412b8256255a3acca190a3e2512095c12b24ca04ac3ac844d0fd9225e28989ec8fdf147c28c8a148fdb164c33691c309524bd42db94450c26498a095c12b089a0ed41dd83b912c6251448b856d0fde255424989510fda1fd44038445088e1324265862b012a1a9c07a80fd11924c6c469412b8eb20e9422689630a3e27ec44b88e30256123c282857b0e4e27da4b1c8a5089a27944aa88ee92c3147c48f495f8ce249a24acc49310ed1d664ac875912161d644ac844d13f6255445f495b926e23d24acc5250a1a256450a891911e925664ab850d126e213e8ea884e8f131e247b8484f909e23124abc44d13e223fc4598955892604aa4a8c3b5076e01e42054945928a23fa4a7c3d507a60014a41494d87a6514c2fc870c8f531ea426547598eb2143448bc91710ed251648c8a188eb31c9c286894502561d6442888ff23a623224a2c44d092627943f7c91911c51d6604a826d089a04ac4718079076a0edc071840b0fde1d623fbc7ef0fed24de2c5884d22ce526243cc16109151db61ae83110eda472a428c9051232287a427c9191251127608988fc889b12942268529093a21e4482449d8a521134428849d10f224e224ec5950a5224442ca849d0a5211342db8a1f109e144c519492f83aa10a2488c57b0b6d1276294844d0939141648885b6893b141448c8851143e24a42bd849c92330ed41dd88a6922f0ed41dd88a5114f15c407d80f127d91f563ea874309d748cc1d4444d8a52141439384eb114e24642bb850510a20ed41dc892f122e2494499809326f21dc43fc866d089a24c6315868a922f0e8c3ca8931122e4d3c50c4931a69e28b2497c5770a0a0ed41dd83b9144a284404993790ee21dbc07d87f910121344381844c923321442bc8f6b093a24fa476c291271113ae45384eb11da242a275c50506be21441da83bb076e0ee42c988330b6e158c2bc88e911de231446b879525de0df447a86bb0a260c3c08984eb102620643fa88070faa1da426483a9028e1c0c06a844c922f144c48948ed8e4e1412453c505114e1c9c45f48a790ee214443e83a30a0a22942bb83b5077603ec9f6876f1012132c2898261114d141647681750a0924563c4881309cd1416282885110f923b6448850590a2129428288ed12360e8c46d852908ce27544e289130a2609844e449138aee0ed41dd80fb01e24c2a476c44f10a205d43368932919f47a49f548bd8eba4f52282c851117a141446781751271233e467817510a224a44288577076a0eec98580fb0ede202426884cb0d4e1aa4286891506421bca282c9db117a275428289ce916314a497645058a0a27242c489c511b615bc428891b0b2a1bd41dd83b902961f1c3b58529260a22c2282c8511236129429183e70a09239e21a8421084e00f40c645058b2a16dc2a490f102d61412331c14b0cc5233e42888c382ea2312095c3b507724de42ba812a90a3214445ec57b115522ee2c6838f25e6144c467466387760ee42ba80930cc5214625288bd1176214444d8a39142a23d4985876b21ea44cc4b488330716269c08781630162229a44dc6f5029a0eec1dc858b0222226c51288ef0aee1f1c46c876b070e20cc473489b8b1605341dd83b90a26226c46148bb917a214437a814d07760ee42c688bb022228542b787c70ed64c2c47a48bb8b1a0e3c29488510dea22ec46c48bd8a52214437a858f0b6e15242b183e72926042c45e838f0b1a236245ec529117a163c2db83e721e202ac2a49493021647144288a2512164c2c36a876b136643d41c38162917b163c45e48e791ae4c2c4d148d9829a0eec1dc85450f02059a428c52910a228cc2c784a50b6e213e2a5854914960f9c9e191c50ce2524c87886d5109d214629488570b16158c50f8513109a214440948cf8ef61cfc42648c39026213233fc87726b6233c33f9258917b0f9c2528857226645cc2a489168f5b15e43d648bb8ac6215a0aec14d07760ee42a287810eea05a4066815c916f15dc2b988e891634f544de48ab8a52215a447c7271215221607d84ca90ab162c42688190f020ef2428c58b109a20643c0814d0f120ccc979484d87760edc08884e690831a9c02444cf899e14bc2694499893205ca41fc0ad162918161c186f703ca0d6c3024839a88e3752417c28303324eaa40bc36f10b91f0e8e593b312951e261dc83bb0f891cf625091568e7715ec37386e50e220ce48154713a9024f1a108d46b042102e601f80b902051b6613a902e848b192412246cd812a0794134936111ed192e1cb83710afa192a346c4a10cb91a262c884a124251a1e34380f901fa2e3a343cb5d01f6342a33cc61f281d19d61598789032d) (ReplayFast.packedGroup 6 0x18340fe43b5850a28f2199d3ff16190cb692b8b0c85df12047ee429986ee19441e994530bf21c3a0aec5f907a5039614c832d01ca0bbc0ae80e50ad6052c1dd83b906661bdc2c287c7100a14741da4333865a0a640ae8a570666203c3ba930a86670a641968a570dea057419980fb0c4d0cce072815d0b4a0ed2196c32d05320ccc3b7877510120f0c51280e509ca0eda1e1c15d01ca15ac0a583bb07721bdc2c2854486670cb40ae80e50ad60ccc50c94ad14024a1c4a9938f23962612199c29902ba5074199899525d6319c2be8a11250e25743238a50876f057407283b581f60ed2199c0e50a3a0574072858502961bdc199432d85320f0c07289db0dee16140ae80e502962714196833381f60cca196c50b01c90a6619682990786475493293ff2386272448d86bb0b850cb614c83c302ba03942b5814b07760edc1dc89cf0c0e28b42c185510d76044c27688130eba1f1450c832d27d5170e072858307760edc2e1455187863ee44e7429985720f0c4cd93ff135504a636792450aa20a64094915b0cd219940c58a43014d0a6614c929c8787039439483c28a231be463392eb06ea1ad42a485470c7e18cc2a783af06861a9438d866903150f0e33183c30cc603945128a190a221d6442743c3944a0f0c3368a188cff1b4436380a68cc703940ae851d123107b60f681168c631b541ee462782ba052c1dd83b9116d04ae310912a81cb0394095449f87ce10bc24f93c08ba305ac243415d81ca057447c45c58b3606340b945c3822a4c748b384ec8b771bc42e8916e82bb057428e88ee8a23147428b8a148a1714744e244e7874614c2272c51d0a2e28943038a148993217c268444d87d20622222c4b908420f442ab43b5876a0eec2b284ca881706f4053415d82ba23d422288db081621da222c0e511f21ca4485926511fd102e07288f902ba23d42268905081623a424a8567076a0eec1b886071216161447784e509921a9c38884450e1d139607291e111f11116226890501ca23e40ae88f50c0e242c47f85850dee102c47484950ace0ed41dd83b90c56191c22288c9014a1fcc04a87c71c6a38ec2938846889b039447c872b0e4a236c48593ff11fd102e20588db295a23fa205c0e511f21ca42ec890a86670ed41dd83b90aca1ea20aec15d11dd0bbe50f872514490b6616c82ee859f168432541b18b3a18da0aec0e502ba23e20b3c6e70e2105760ae83b502ce06c4753815d02ce06c426a80e5076e0ccc2958ead059e38543948725081601e443b440b936e27c44ef94ad13ed0cce0ae816703620ccc2078ebe86670edc75941b18aca162437b84d50b8a0ed41dd85bb0b860edc313840b10a2201426584c901fa04b439287170d56210c41d863103620ccc226840f08223ca2226cf1d083a4342199c0e5076e14ac19990d31e36105e01e921e86670b3c7968f2b1d02001490f42cf80d2520c28541b181ca0ed41db81b10a5643048598f1500d23a020d8c3b5217a0ed41db90b5082e3c5a0b3c15d02ce125443b41678e52236c2b285890b5215941da83bb076e209c4148811100e139426584c90d7e03d407e86a711ae0b3c469415d9216057446291d511fd057607283bb077205342c58111109a206439f878102ce0ccc40e856511f104ae0fa88ac81cb03940ae812b0362113427388c311ea22ec485444d82ba039422687ef112d139e0d8812b02ea1444273893e8a2305742b8814b0a220ed41dd83b90dee1f1c402888489cf14440d880e514720444273451183620394288858d0b1628e2288c1b1025605d4072892d0b1224fa0d8c12b02ea057422681090362230c4b089131271139e0ae8571029604ac1da83bb076e139c42888130dea201c52b8841099104ae0ae80e50256272422689b70a220ed41dd88db029615c407d84cb100a203c87a87750c4e276c985846102b627544a383270af61a04979891a8c4f0eec1dc86f70b121f1a0aec12b02ba2712205c3bb076e1e220d8c87f0d760424072844d077606c45198627022245a41c5913312e106c607281b127fe28b20d8c87f0d76162c37a814d07760edc1dc811109da204c40c87c50f0215dc33f415d82ba039450a8a250212287c0ba889b125105760ae80e5089a28544f287ef10aa05d4494415d82562712072c5250256113407289b725da26f40ae849311210576072812b1122039409592ed137a04ac22689b702ba147c4e2415d825611344db83b50772236c2ba809312a21fdc22340e58fe2163c22683bb0772181c0d8848f0b6e158c2bd81750816052c0ae887d117e229445c858d0dee0394985415d8926247c4fb89fb248616341c7836b02b9102e4ac88e28363181c3f883bb077206c40ba887710fa22fc0a585750b1a0e3c37b87c711b21dac0879287239622344408887016e0a1445941b18c0e1fc42c78175086e198c447840b121606c452b440b886e223c1da83bb07721bdc205814b0126111c3f987fd0f8e1dd42c692e91271102e37b844d076a0eec1db83b91186238c0a6858d00f21f1c3f5840b0a3e23ba331c57b228616dc315881b0dee227c33184a911fd227e2c684a91265206e1da83b9121629442ba91d3088a535c4ae41b1876a0ee40d847f18b1e11341dd83b902ea4bb44ef88e9124a227c0a587f1021e267c49b91730a9228442db8a010dee1634247851f0ae2)) (q (ReplayFast.packedGroup 6 0x43c0b187c30ef2345c3ae880305021e02426c59322da113c2f2803f27aa1dac3db887f0d76164c9228e330cb2213c4268c14909f0c8435b86f327060684294943e909b34ac4798d668e274cd43bc88bd1b991b3e07c80fb1a4103761e88bb101ba1c4a123c56f0d524d4206ec03f02ea12bc9ff92ed176a14a45c8807910862cf441d8b29071e00fc5a780b1266a1df43ad87a503ca09a412380dd0cbe023497c8f690d9e452a421c4af050a210632486948e272e7425481750e2620ee13f87ef8ce21a4a389c03f16524ffc5da8b4f266a1de43cd87130ffa2cf23cbc1e504d20812389cb4f27fe2ed401f8b29266a1dfc437877910b60e342c684a90ae60dbc1428a3d0d26197c38c86bb0e261fa434a86a70fe218ac9a88b628e272ca45ba810f024a2d3c01f80b1172201e42498efb27763eca16dc17507a101ee1e8803f170a0dac6cc87ef1b0e15e425785050a1a0f846ce85291b1e35ec98580fb00f21dac3b8876f0fc61e743b28809028605dc25785790a0a14a45c2803f00f6313c048859502160c241b5857702961bd49b78cb50cd20e340f2940103fe1efc10180ab03220b6c68092f90d1a35043f880750e2501ee25785790a0a14a46c7850d170a15dc3248595029e12bc2bc82f50f2e0a0c03d482fa1de037a3f7c03f170a05dc3f78cb50ce203149348d8f0a5214f46bd481b89621a523f7d3d50ee21e743f78c4f0ffb09a43fbc1e511ed1fbe25487ef0fe70a0c34a47f18d621adc2ab47ef9b1e14f46bd8529012618ac9d886a70d521bcc1918d008a7b024c249851f0a791e5e21782f50ac20f143cb47eb80f24e623e2c387021e1f0607d94b08f5315e425585291ed51dde1e284ce8d9f516c90f46278a5235ea1e8c3d10c4d15561bf8ce287a31b3c1e8855502f1198e1c2894a8aab198c8ea85548d9f05e41e88def1b361ca48ea8df286570cac12345558e5636621e8c62707a244cc367877707a215540bc4781a6324f54632455584fe44e419e8b9e87a31b3c0bc878127fe16848b693a10dea0e5401f8cdf1ace2ec41b587a910061f0424a84971b9a36d42aa83d10d6e1f1432794868f8b099466f803f18f607940d088990c564c5a3d4cbb102960e143d48d2b0ed60a343df81e51c6631ea3e0c5a122da0e542aa8e33072a200c13293a100da00fc63d94772706068448a80ab22aa3f7220fc41f26511e0636781790f021dda3d4cd2b017e2ec23c0c7810f130e5440b47818eee00fc3928ce3176a31fc134836b03ca2264315862f0f8237423bbc7251be11b3e39986ce8eb30a048ca4733a7fe37ba367cdef007e05e43678bb30eb209e43994759892a4dbc6e747339be60554696856b04fe16143bb850d064a0d1c88f8235054e18540dc86de8d9f37cc3678178846f038c11b80de8e370a1440146cf99c20e3437b8395102e2ecc2b5814b19c200fc63e81e504d21d7c1b380910ed61efc3638d2d01f2080c1468d6906360a1c7ba46c7872a1aae1b6885c8cd309b4a2446638e4a1cac6ce462783ea00fa2e1c64922dd169699a9395194914463928dee87732f241348bd2865b12a41dc417d8ef21dec39987bb275100fe196817d157600fc1418b0c82fb2c34288817d0b4a2b744198acd06160a341968a6b23a62c3c7038b00807f0cb42888b0d007e11743314457905e1bc201fc3730d6e069432182232372521c34a803f08ae4682196ca950b8616940be85110b260cb414486270cc716940bb4627a3aa14422e1ca6b02fa14442e18abb0c4e2a9c4b38b0c8c4f169456e817d0a2220cc566830b06ba0df413383a90f9a1d74a0e8b008b8729ac2d281770b4a2b74288817d0b260cb45538267161a20cc566837d074602a49a18669061e4c3457b84af03121a522d2cb0d27fe14465888511161e05f42d291d3161916965888a950b4a2b745358627154e1444587817d24622aec5868383152a1bdc2e18265074e198c566828d040e2c02331d23103720c740ec82a7124e061c31f81aa8c4f29ac2888b0f02fa2b749188abb0706099c2e1c76d0ae22c022d2cb11161a14445878b0102fa48c455d8a6b283a1dc43ce836100921abc8a185f30c560dc4a568af7013216945cf8aa68b4b05f40f2820504ca12a42a8c5570d2514460be872715ba2c342888a9506de0a1451e8acd14d615449e9876b21ea4e540ba8a828aa303ec5804511961a1c9c56e8a6b0aee1544541838f0b1a1444553827f02aa0e4c55d80f9239652c43b5810b021e43d44338acd25660c6c51e80ab06760cf4180938504bd15460ba817c8a2307941c68a6b02960da4586872715ba1bdc0be858d09522c0498580fb0ed652c487a88670f7e042c08792b305162b34055831b07220bf418086bb0e32197c93484870a5201d2199d4270e1105f61998b0f0aa22c44535817d0b4a2b745868511025219845808abb11ca2b322ced28109cb1674272417d94d615445888333161e2a541b385a515ba2c34288812916022aec566941d06fa0c2c3ae87cd0752099c0be8aa68b4b2c341998b0f06e21544588839710b915461998b0f16161ca456e84d71619151614393f686672c2c392872b16220ccc56e450ba6da45c2276c009097d139638f86c50aa90f0e1cf913485ef098c17b80ef00e2049a1ddc6cb0bc10ee68e1866d0d8a1b2c0fe868a876f1bc434a82350d26) (q (ReplayFast.packedGroup 6 0x12bc232859125b21604195d1ab05e906ee0bb8181013a0edc25491d3007e06ec13287ef09d906ee0c083b7013a0f8401f8627013a16442bd84a90b6e474c91885290376061c35986af0aae1a2a0ddc03f0e3a06ec052809d0c5618fca29832a8e3b345c6e18dd11b4e0e0c38e432b807e1ddc082809d0f021b8435785570d2609f419587330fa61eee7cc87171f391e063888339067a1e040628671292e098a3c0c7810f761f4e2498b91003a32fa3ddcf9b1f16131c7a64781974e0074669477798fe0e0c3bb46278b2215ec25485b723a606ec6c38c4f170a4a1c3b8875b0fd6189a1f0c3e1076d1dde6378c310e3a316a3a0c6390329176618880f927190ede0c08d990e82027401f85d91be20e0c32883b70af648c44558d2b1b6a1c746ee47418302027401f8dcd0af622ac6da8bb10a7a3772399cd2f1bc236e438ec359062203f41d487d302411a7600883f28b0310bc34e85808e27062c52146ad8cda4d3c8e186cb12760ce436283af03165082346d281075d19a61d7871c8c9b1b142cc462d81fa05122d6c64d0c76029a2aac39924790ede1db8c7a89db19a4610826b189d0ede1368d98865b014c8cf432b8706155216dc28323fd0b669f993d4837706ec04a8093167906ee63280911739027601f83d1013a0b640dd8def05b63384132862c85b737bc257826504d2210463e41bb87a2027416c81bb076e37ba0ddc2db074a05dc04e8ce105b60dfc16c83d1007e37bc5d9835d0b2a4c142bc842f0b5a14a46ef8db70ae201e43b682b1100234b4184830f01560a546b492f90d1a06ec74042db813a338416c83d1007e366c16d8c17065637cc99a87790eba0cb42bc8bb309da16b6046809125b2192463e432d813a37ba195c09d0e66366a16cc09d07a200fc1968d9b05b209941358def0fee338216cc5ad065a05da00dc2d902c61aec3be90f500361e943e5865f06550b661c0830f021e058c3be877b21ea1e943dd87cb05b116b604e803f065a366c6e783d10d5a2ecc1ae9379012615d43b8875d0eb61f343f58db7226637cc1c1876d075237bc6968309061e12c43c28d690b5a09f449546ad87a216540a7809d007e0cb46cd8dcf19c20dfc5d9835d26f2024c2ba87710eba1db43ad87cd1a5a1fac1d48db706120c3c2528d690a520e6c14885b70de61bc411a854d0d6e1b4c00680a71bde31f433389310039171e0cc83de865b02746e7803f05b6305c2e38ce107260cb46f98bb30aea35b463e92770ed643d49ca87411ad1171e3998df3266a1de43ae8bb3012613b605a8dde865b4d3c6f7409d80f60f4404e832d22661c4c1dbc27d0c590cb604e807b007e0e941e8872722661c4c0bb8dd1018a205c33892691bc214a429e8db881cb1ab442285c6813b01ec01f83d101ca027419683b706be1c9c6718b4f0f5220cc65f8ca519a601e418782b0876f0edc24584af0af200fc39392ed18fe205c286931926ae1dbc31587031bc2202417a80fb0eed0cb603d848b19be027403d83a50512039401f83d10e2610bc1358595029e15e437d856125da4bbc63d8bb10d8a1b849ab8ddd097e1c0c07d80ed1ff90276072807b07a20cb41d2817723aa21448ea86490af212bc90d809d05ea00fc1bf826b0e4e4bb440b85290aee1db48e791a31a5d0ee627683d8865b01ec1d2817700f603941e887271be2053c21784a10b2215e437d87a91ed60e8c419856125de1b9427286c50c9e3f9425f82f501e613cc10693aa81cb01ec01f83d107720cb442187810ee21e7407283b7874a0f82072c3b710a21ff43938c7e8007039400147df81ca1f7a2e3c0e50b8d210e03d83b9074a210c0bb432d874a05dc196803f23aa213242ac1e9022d21361db884d10a31c9c671484da6f21d743e687710eb6024c2bb835f06fe09ac3b687eb07521c9c6978db906120c3c29487850de208d46b586b70da61772196c727065a2ed2421c727102f47545da43b980f600fc1e883b917611c4e3938df087730d7c6e68cdf26f20dfc135875d0e4e1f346f883a910660c3c6b343b78e4e374206ec08d1ed101ee03d80dd07a20ee413f862d076d0cce34a862b05fe0cca316c4af0fdd0ee61db83d111620f441db83b901b9170e14285c2877312bc0ba8591085e210c40b884f0c5a4b5206ec3d101ba1c4c1dc4319863228f419d91ba8e2705d48998c151be237741c7858d01f652c4087884c87730f4406e83b702ea1c4c01f8591094210bc9768529102e213c04692d525d21dac87a8c1507720c6c31683b907220dbc14083b2909f3da490f914a902f1644002945b12891c4e3d4844f0b260e5c0ba8579094213947f28e330c5b18b4a478916876f1c4c1e880dd076e09fc3fbc4a90fdd16961c98816876f00fc1db8cc902ea300c05893ff1ba24acc3bc875d2616370a1dbc03f27aa1dac3b8877521ea1e74432817527fe0edc1dc831b076a213c91b86a70ffa1e1465f853d19a50ed61b783b4877316946b58ce3070e4b921dbd3d50eea21943b8879d06d615dc5e984a9181614f45fc8529076e2f241dc87f6876f0a1434a83b70c560c8438486a917b1213e610933518fd1c4e38980dd05b6373401f93d50ed643d48998c151be24e54426c7411acd1c4e01f80dd07a20b6c4268c151be21c4c66f484d807e15dc1cb859310fe491435d884d1992300c6ac838b0162) (ReplayFast.packedGroup 6 0x20e457f891918da09a43ff927701221dc43ad897501c601e46d6424192320544120868f125232245df81e511320b063178dfa84831ffc0a8883904820b04539809504d22f04317892d12ea2e62160c919168909063ff81510efa20e41608919121a1e943b8875b0f3a1b3412082690ffa1fac4ba8dc084830d9c0f2814b163a2a2456a862f072a0e14120815904ca200c56146cd8ffe1df448c8151179a0e5441c82c1188e322c48687a50eba20a43b787b10ee21fe436688d1128d1b3629c844b0e061aac1628c38858324644b68bc1168a29cc59682c10d9925b636a8919121a1e943b8875b0f3a25b44b882690ffa1fac9358dc092e30c6c2d18a8927120cec0ce496d86362a745e692fb271202ac19d80e104ca28f2468c975291520e63ff8975102d1e9697492871915161e315896c84834a1c04c910282b30da431786f5250e02643b5877127621efc3ce907882a31ffc37b87250b0a0e340a889190482375c57d8c690df20dc413481e51b8e0564602814f072a166c5d0836711321dcc3ec862b0516123ca5e924d06aa0f9c4b888fe82b3371c28e891918d22bec0ac85871ab652f436a926a84831ffc4b082408efb05841394241923205441c687250dee1ffc57e8c6b03ca09046ae877d180e0e543d286ab1a391e9648c8c6b15fa0d841468ba30ee7052c3b992768efb1c940a88afd0b0a1ffc2d1933521ea209c4ba8dab10721d3629085a8848307941c686f70daa0c6c1208c0727122e8c145814b24ee0d9c3b9424187220794134838d0dee053499a80b10efa37943d28361048234740d6827682b3371c9ca87790eba11845d041518e9a25ec13987ff072a08ac132832512fa246405285850b4625fc0a885270de61ad4082815917562d9c5bc8b4114de0c3407e80951e8d05660ac914d12163584692830d11a1056654c83ed1609054605285a3096605442d48829105a1d743ad895912c6038c0e78f83027205624bfc3250daa213408f926b020a47ec25981cb120125f624794bd07ce149c477497b9232161439287150d1e321c24a8979977a0fb446b41cf8a42073c3f5474d8ffe1d344b0c3710b4606723a6c2731232239c39289770b0a1c543a685a9105220b43ae875b12f22d0c5388961172d25e69438a9b18be14f463a497789221254578497587ce149c2538973864a23ba4b8c08921da4c9a4b7c16102f125b635394b292d7472c61648e7894e239a4b4c09528bd23561b588d492cb1abc05341518a4205424b1d14d12b1258603c809504d2038a4aecb79250e310a4adc51d1bd125665379287153124364868a7301322a72494c269191122e618794ce902f205ca38474f8e9e24a2162c36311710afe16282be8fef09f43fb407b8e0201ea16fc38905bd255e4568d9e8823104481346d983ce1b62100c597040107de1b381f692a70c2ca6842df82260b7a4a8c59125e922661b38898928f15ac2d44945a99e371a49fc495163524f633586d107de515249dc37f07063342473c52707ce4ff447388ef0842075448d85f519b924e607c94b0851f1d9414748e78b360f9c293848511ce3b7a443c8871b2d17769a282270bb90fb62b383ec926f0264547493386ce1f621f6c09907d924c607d8cfe8ff71bd4354830d051a03f43fd492d8a421fac2b387570eb61fd4416844b0a7216a2494ccb704d23142492d3450d6e029a3a7c74f04da308a3a9c1d90ea6077a48fc597122744c448994928f17168c79d464f8c9e1c943c5491b807a0f6a48cc7ff122f168c47c4913a262518a485c56b07d9033e8488f23019e3f12482c46523f123fe1f390f091f30dbc1928281279d23d628e8baa91df238c37948ed81262ef2474cdbd0e4a36fa448c891212d23962a48547005d238e21088d9084d236e3928dd691b300f4a4d48d7a976379a46ac36516cd234e81e8f03027e04f477347358b921cd20a8c51d1b5d03ae0a880ea919344c48d385089143003c8f9474d8a3a14846d987251b61161e2c3874d1141106611a8418918b33643928cda9187331c3928cc4917f4064790812d20a522f633f86f09177125466648b9851a03e494a48b79a0e1c9468248b39b161c946c647d98ad61f6222bc32308ad22c69bc875d0f9a1c8a456c8ad0e521cac6fd48ad9b461c946d048a5884200f4213489f8d6e1bca113c3d30bf2089a44dc26b16a50cbe24a8ba0825704ac197489789e6088a448cff5098e4222447ccff01f62d6a445c1e7111511162938444911b0d7c1ae8bc0888b128c2cb83e7088a127a443c7251b2922166d58b9711aa344223dc47b09dd22065328ae9283a2ad243ec0a9074633020acc159172921de0a893d0856f0c2c15b485fa54a29a407c8ab8890708941118045090521463958dd6909b0c5c476478b8a3a2c22327c51d160d18f62a4878a84eb193c31e80a6843f079c13a821e85a70b4c37182ca908b4da432942bf804a0afa421c383071a529a420c4f9097611fca494817892e12546d648018bc21fbe1f786d10a1112661cf84988fa717542e486b88f030a5c17e47778336088a399d085292517760fe94870bb919be337915c8e3b30743928c1a8d1f2c6c3928b188c4f189c395893c8c4f2b943928ae28b03120434744ed872a0eda232c011000a041a1f0c51d1bb90ede140822a837702740c0857b076e474c0dd86450e1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e43b7875d0c321d9440487cd1812073c0898d5f093631b412080bb19a1126e33086a72716372a1f0d4650936160c13980e109d21b1c4598d8d17024e3c47f8c4b1b0a34f423081130d7e0f843b544e9893609cc2d1818101c20e5424284e909da376c68f80bf0ede202415f8dca89db145c2c187251a3a0d8c05f88250ed61dc424787b70f3a0b7c6ae83b515fa31ac048828701761a54667862b0f2d135e56480911879126e07081510b4637446c3872509ae373a248c49b092113a65d2872517451256089910888db0c441ac83a887eb0e943ff424186b60dfc46341cf86221d1a0bfc30f0e9103863ff815102fe09cc0e780e107da4bbc35d8567274209045d88bab11ea29bc5bc8583092a4ce2120c5670482160c28b84e9160a2564568876b02260f86408910884830f842b3803f048237721f6c3950b3903860a8817f039e09cc1fa8839072a159c236858307da2efc5378bab168212548a685a9104e20b43d088110eb608ac13d826516a603843f581e5071a02ac350810b22121f9438b86bf0fce090a1f6c5830ace0fb4274c4950b521f844bf43ed8b06159c54c8b1b160a25641f686f705e111b641c856710a90fd60e784ed04e50bc63b583f50edd073e0e7827302fe159c0a88815013a160c28b846d092a25645378b190ed61dbc37a880905e22c12236d3a10a2e160c97786bb0152168437d814f0ace168c2d48827105220443ae895d022613a425a80a512c63e54236857f0ac1205671981cf82fe20540a881cf0a2e160c28889170ace16a4414875d250e25c2493c0fd16e52216403938a90ab37745d88241007d0aa607c82a89073145c1f04815892a1a3a288cbbf0e4a2ef20e7c5111be105fe0e791d50b4605fc9ff81ce8a8320542a084e8901b044c0888be08f4b044c35f91088f3703f46b143f590120bc20e7c91904e6073c3ff42f182960fd20e7c1cf072a12120e7c39502a202742c18517039e0bc4355890d0a2e160c05285670f36161c5be8b6b092a16a4089830d10561d9419294791f06129c5cc479b8a2e160c3d242f18496159c3d28bc10b0e2d1424a85a910521d743cd80bb0ffa0bc23d2c5670f4a1d7441485a9092a2c7454e8ac320ee2c220e7c5170b060e540e786ab0e4a145c2c18567050e215441c8b690b0e2dec24a85a9101a0b7a42ac5830ace1dac3ae8867105216a424784950d26505456941cf839e092e1b68208839f1c9405285670496161c5a18495012a16a4414875d050e02ec5aa8269039e3ddc253888484970c6c39283950ace052c41c876b0ede1d743b288290b52123c24a897715362b041b380f90496042c0a1807706a60a1c42a892b28e5092e3d086f70d424b440558aad071a07943df828b06520bf413281ad260e197c12548ff8d6a4bac18b863f0c6622960ca86ea8c5b4e8c316486f867a0eca15fc6a9271501f61b9814f07360c5c148922b281a0b349b49367057e065403e4239822608e242ac48f0d291dfe3bf886f19d108e61868238906f09ac58c474f8e9e3a8a367c3c5009d022604481f1265e3f72331c1130cc519be5349287152518bea608de68a9f1b3c5b180fd174d0e4e1b986fb0d6a4bac940863b0a9d07a6148839b029e08b40f4837326d20e4a178cc9d017e2d5a10fc199043d01f642a807c83db290418b862322924d2205dc31d04fa06e449380bb205e07b417845038d4e4e2a242c37110b90e4e18b86b526ce50340ca8117106d05463ff8981090a054413986071bb224641c9858518d2371c0528ba11266123ca5e80c501160f9c29388a50b8912ce57d927718d1126e8e584611a2912464b58b38890b05442598495090a12448f7896d15c1124624284b3092a124413981510cde25f4394849a890b12cc24a848f04e6166c0a78151130252f4062913307ce23fc9bb868f23ba121433e852706e204ac28144b38b4612cc0c045018f2a255a259c50104e605445d48919014a44cc2d186590d1e18bc4b884b3012a149c4bc88d70a3a0b047d049798b0a1c944bc43ed8b0a2c141f68a6e8c5f181c347891912e2025432c839f014a3e5c317827b27b20c944018d731f060c3469a45018b4626040c044f78a0213dc374498184e605442d1827f22720cf40ce4817902e31543958c8a902f1ca43928c528c5b0c34316449b8936205a4bfcb41229a242c639497d91ce2b5a4bdc33b271125d618f88f092e34514644496d8e522c6a4b0cac30e4a2b024adcad50e4a2b4a4a3cbcb0c5e306a49fca5b013229d2496ca61012a2cca468cb890e4a2e2a41cd1cb250e30da3d2d1cb250e30e23a6c10f070e24e22c3ca730e4a29c20a8c7ff0c0e05443ff85a30b0e33443928ccf09ae33322c3c1510ffe161c3a6856719ae1474555824116a51d362c389610ffd161e0a885870d9b33b43928cea8b0f05442c38cef16ae054448c8c270c5e2abc04a88390ace1ffc9ea87710eba1fe441489750896331c29c874c8b0f05443928aad092a2464612858516aa0fb44624151a8ca1ffc30381508483125404980fb121602d429c85370ee21dbc3fc88090896161c266415182a209043668dd884831ffc0a882410d9a24fc3d28919125223445df81e5250e0d9c44c895b1bd21dbc3ec862b01f6202429b92672965234648c8c888f4b054458d86cd8ffe2584120c15104822e940a882411bb2) (ReplayFast.packedGroup 6 0x30d42b58517086e0794352809106ce1d7c3b8876f0eb61e74404825703fe1cac692424fa3aa03ce07584910ffe1b241b8817f001615f48b286f9072a053c2cf842f0ac208ac2ea8395029e0c9435a824f02d60d54079829d097e1b5447d46b58d421ad427886f08d93124407585bb9a6e1c9469a42578b76095a35ac6a10b3e220c30690ff205919ce1348c348b77125c55f44918ffe1e243ff849109a752b40bf449181d61ffc0bf84a3050e1a54315896109220794134889909a5139e0ec89232861134e5b5872516d1124661b872518710e7629388bc8343149c2dd419da6a60e72075c7ff01d638cc0ce40eb833a1ffc044c36d0b420e8c37d8607248a01b405484e50ce602249c181a1122a03ac9d7803909cd0efe456857d0d6906760ce83bf02fe17a41ca849110060a1c5df449186da0e54392885d17790efe0bf83bf06ea15f49bd86b4877f0fd4468819d87ea05fc2f4819c859b09a4352419d833a1c941668ae30d8e1a3a166c19d09221c941c686f70ad6134c0f9836703ca1d7c04882690d4a1dcc3b587710eba18ac14588110f3a20a40ff8191059a16142b585a3077e0f442228d812952113624b85a8877f128c2c285170b52365424b85ef1b02351422683170d164c5c37586c90aad0b36251836d06420b3416587f1089a2a94a0883bf08c5134e2518729093f19243f9444d89461ac43f89215089a1a2a248c38d0b4622b4190839506da0ecc132849f12320f444b8875f09a61dac24b87a1092223a224fc8ad06da0e5419083b304ca1c941c686f70ad6127c1b381e50ebe02443b987710ede0a2c3ce880903fe064416682cb0d4e03d49378de6893f22b42d18f3b12e106762f485a3093e2b940ce868e893f168c385891907a2127c387875f012209a43b8875b088a1cbc6c1874580f2125c071472f8b460672387c5a3033a205a24fc92912e207943af88990ede202426985a7093d134e3af87710eb602442b5886901c602ac03c88eb11d1127e2b584971bf637a4474870301f623ac24f852709a60f14a12470b886e15ac2d185830a2e1c3c385872906ce07943af809104d222643b8876f0eba1e74404882903fe16a424b872b110e06761b6819c8e5703ec25b926f09961c0c4f4872f10421f72385c70f0e161ffa394c6c7102d1c3e2b588ad06420e541b683b304ca1c3c4b881e50ebe22643b788091bf61c0c9f08de88e1f1e2c456470b872a1c6a35acc67115912464758491093d1a960f288988d1b1ca43958d388cf70534087817d02c608c4117924088d30a341c2936508d10ad61468385056919d63ae941e8cd3198479444df8676137a330c1510806102478b464380e6048a31dc5f3262118de07491908c5b17bc8338ce881373fb404d8fcd026a3b9a30cc60d014d181648791b08b03160421145ef8b121e922efc2df0226144c31645ada8560512297c0f9028a14bc15441ed8a3e07b2297c52f0ec1124632f84908b3b48fc8e041ef874214d42ce8057067616b42cc81ef014d16b6357915e8b3b174c33d866889d3144ca6744b3886a171224ac7cb0a7650da1ddd28106ee1b2c2ce83bb068612548b189650e1d12562a4863b0b5a1c2c34686a4892302ac8e0447786ea177a1f6d14300921abc0c586330c7e48c41928287054e11dc30a86930b6a447a0acc1e502b10e661cc81b9063a06546fb43b78efe4c721c9c6430d290cbe29288a8851f14a4258850484bb514c34a421fa66a4e443fe41e984ce0c2c1468604831f11ac27f4151a172436c2038f22820711d412e40e1839a4f22014c373043d00560bf80e102a200540c78dcd0a2e2e8415c81e900520e8c97786bb02060d746ad8113061e2512081c56b0a2e34f4089810319fa0e4c6c28c4b25e24f1423041e990a236220c7c02923aa05fa081d1cb0ede1d942bf81cf1a7900a62dc801582fe03840a881e9076e09cc2d092ef0c6e1aec2b18015173a299c2c1851727420cbc0148494802b07a40bf82730b4218dc2b192ef0d7600541db8371072e1bec07081510b464e8414783ed22da124435a92eb0642063c2fa85f726921bcc168852b01d6040c48780391fba330494544918a2e160c248876b0eba204441485a9226613a46ad8113070a1f0c9788d14851f054407083b71b9907a60bf80e103d205fc89985a302a20f44070817f04e64e841db8d5b022617bc1cb8517288201b427288f909664e0c0d0876f01ea0a3c48a45ef84e6168c0a883d10a2e51040bf80e127420edc68d8d5b061a044c1548ba08aff0c34154c2a9239514be2978744892b2dc424a8b9a8acf17bc33a44ed822604445f244e991762a8a24dc3e116be03f45cd43e181f203ec68a43b7a7fe05fa0f4d3ff174105fe070817f03d237620f6c363061a533a0f4c17f01c207a43948d8883d30544070817f03d23734a3285170b0a356c5d08dc702261afc07d91091026206439f875d0ed220ac05a81430b52035c57d41e98936145c139839507c20dc437c817f01c228f41328dc717422bec25b81ed03d2346a0f6cdc706e20d8c05f861b0ee21a9c3ce94b30c562e7c1db8ccd18d20794048820483d307a435a81ed25d5126e0a8817f01c237321f0c0e111b605fe07083e102fe15ac3948ba482ff0f8407081510e521cac6e88ba51bb6145c1ae849b1a3e23fc6e5817f1abd126e28b8311017e)) (q (ReplayFast.packedGroup 6 0x3f424b420383f60dc437c81a1002a0a7c2d1825714de52ac42f817f0a3a02fc328800b0afa1dbc38888090d4e143c26784cd007e0f1425a8537104a0c9424793cf085e41841f78597291e1ce42b041fb834200542d185110ad60d8c05f877510ca1df438e88f912e2080c366827b173e0cf428183af09b602749ec851b051a0c3473d81fb11ae091c3ec85851bf5140e2b581a1002a169c96880c5021640bc2bf851a89b7068400a85110d1e02fc3b8875b0b4623e44b880910e8a23a410186cd04f60c941d780e3013a01dc29381e111a649f41a342038342005434785110b461df438e839511f225c40488325017e1dbc40487650ee21d6c3b587a101f20d8c2b5814b03ca09a43a288e911ae147426d8dfb0dee16141c687b31216080c3b9851b0552052408580d10651136e28e81a1002a1bd415f86a90f660274266851b0a4e0f9c08f84b5292512b60d08b2a892f06845d54469834231ca20fc1a119860e7466f42738342335a12bc1a11609090ea258c4a8343068400a817f04fa4dc211cc31b147a25ec0bc41ff861a0b7c08987bd0ece51e20d6c30b103106863ff801502fe52b400a81ff04ae005413994ad035a02740ff8919072a08e4143832510ba068419d93890fca0c34121872516862e5c13484972105090e1c28bc1168a2e642b481e50a421d1c5d741ff84e652b40d6809d12320e5411c8015017e1dbc3b281ff050e0c9442e81a10676230c9c484970486161446e4243995a03e403c8521061a05220ffd4ad017e1dc43ce82430dee1c942c2838d050e0c940ff81a118be125c46e4243817e1dbc3b28395002a0a1c192885d03420cec9c480f90a2a311ca458c61061a23020d6d4ad002a11a412b85a311f252b42348239053e107c392838d168609a40f284a3050e0c94349892b0d2a197c335864109ce06aca2c8bad032a06b437582430d4e22143d1441f802a52b45e08287083e2e648b7862b24e22eba20fc569083e20a440382bf175d11a6234856b295a08e400a80bf0ede1d743ba88091052219420f88c3095a136c39287e719560c6c143916f05fe231428186ea89b70d8c2b594ad002a33bc3f38287064a0ccc6564469a95a08e423483b50b861f9c29583af0e4a136a295c0151aaa125c1d744698ad652b400a80bf0ee21d743ce8829083e11a437b8725071a0a1c19281ff18be1f9c8b7881705fe1bac353850f18e907fe192828706c615ac13481e501220b340ff82030c560644832916f06a6145ea4791f288d352b400a828708d2145664b82cc84af095c5aa446998ee204c645441f8b06125c28a85a8847300540bf8239054b168ca56818084730054313823904e6193c2c394ab017e03e43b78765054a0274167895b051a0c3473d8149032201dc1a942cf86364e2419d8208854b0054313817f0b0e02fc3b788090eca1dac07c8363029652ac251864f0b3e0e5414f85a309aa1f9c4ad831b076a0b3c082881305ce12dc58e8a9b0d4e132c37b838d03ca0f143df828b054a0aa43978149021614ac03b8173123a0bf4211828728da1602167cb070e4a2c2211ccaaf0e4a2ab200ac7ff1c6644cc139801504e64bbc35d93a10c0e16e404e8583059e1bd428b841f04720e143f38113061a252c5a084690a821ef220fcb7910261fea167cbbd0fce35ca00ac2cf00290ebe28b8583104901b697e93a100da1174054866525de1834143832526621e640ef89230d2a107c1d745b9a7fe16e21d7c6f10de617ec1d744d789ae1d022dcd1d50b7120661ac8a46902f31143928c46902b0f3491343bf877e05fa3f3c56b0fcd08e66758b530a2e08e2409c6a90a1d1fee2b58d610fcf145c3ee450f8a1e0b9a180c30106060cec0de80568fcb2df43928b7a8d1b2f7c3928bdc83571e642739331035600148a0417d822a24c20a6c68d116d045607c80fd1705020e98e8115029a0d64041830b051a05f23f0c809057d1f76089857e877f0efc68147a5908632ec1c28d4687a315941e8455386c65062222c44511cd04ae2a9812a8f1715c49f046618a1a19821ccc5cd07310fb68e983ec857f15bc15f477f86e24f9a3a4c14f111505f61c2817c8e8f0d943fd4567829e2102095c54b025500c6018856684230844839439d86e214d48b2863907391d064968b708e5f427485584c72005110e86f90b908863e52395c26d14dd1ca604c8a8c8e1f15f437085350e821c32385cf4d05663e6a37dc0bb28dd02269b780888d93243457f46b586fe0e0c5ab44db892e354a128c25109b516664b48b2517890b1e358859884530b1c114466f8cde2bd226bc09309ad0f3613985a303020f3414f827b049d0f3614f824f073e200c3ff43cba90a0f341e58f1c8b331adc2cc80a88d4b0ffc86846738076513a325c19f274d05be0a7816e8bd30db44ba45a18b9a172436f451b9ae61c946ba449190623bf2226c397100510de13491c081d70db407543f5810a00821e8c51b0899095e3928b56849f022413940eb863e0a1ca01408981d602241278c988113093c075808902fe17a436640898ffe38cc044424fa3aa03ac12786c7193a05fca5687251935093e07583f5191e32ec0bf85e90e4a32e2079c093012230b2075c0eb01e638cc3ff40eb81e603ac12791d5157d093e07583f501e60e8c13085a10e2a168c00a824f0ce61ffc32583d116ce) (ReplayFast.packedGroup 6 0x2cd2242c5410e262cd424a8b45166248c42424731892a1c9c5a2471382c22c7c0ba8540892b058458f83a30929117697786c501521834389845c892b4d3c5a0416182c22d02125c10f035a12544a9416182c2092c0bb44858e4e2d0a125cb3b090a2cf41258731165d092e1258740890b15042c78525260a12a448884a9050e0c9434986950de61fc431d424b94ba4cd43bd873f0ef2201c2f78b330722092c59882bf090a2d0a3a0d3ff16891ce6249879e8e631fdc2a0432f81c643bc0ab41f584f60cbc0fa472fa1de1faa396c8070f150cae250857906563da2392cf531f1204f47d044dba91e3a0439e411b8b92046a197c27b050e0a0419784db19d6113c6768aab18460ec40ba8b5317aa4c643b590f5077a4e5466f8ca90e3b149465346ff8af20bd226dcaab1846113c676817517aa450c315857b16a6024466b93010ed61dc487a87f9256602ac97c8ccd11564dd4661432f84f60a1c140832f19da04246758b530b222aac61192450c0e05d4654809d263250e45ea432f850e09ec555828116a60c940ba8bd5065e33ac1b880490af6178c91886a709b6335c378850d0a4a0b9c66f432f98462d4c0ba8bd50b1a0e3c555865f26321dac87a886728121c6408586bb077a0cbc66f459d871602c42ce932089234154852812f203504fe37f8491027e04f477246ff9df2411409d8fce8dfb24340488ba4858332241608dd88ddf251c60246cd968246345d046ad8222044c5f4468d9ce2396231cc34f004a0b2a2bec30d051a1aa488d4535851a03e468c44ab8bea1a521ccc4810d2507be2be868d17b61b340dfc57d0d5a34d42bd8abf16ce06fc68d8d250a7a22ac68741bf8afa2d9c55f86ad1a6a15ec3288c35012212ac6958d2527da1dc43b7879d10121e2c353870d0c56498464c81bf03de34da0dfc57d16ce34949f687710f3a1ab469a8651186a2afc048857b095634ac3b788090f161a9c386862b24c2326431c871106761d743e6876b102214d41c185ef260633e41848399037d12ae3468bdb0afa2afc3568d350ca230d41368b67012216542928911091e12ac687807901c61d5c3ae93ed1a491ab63468bdb0afa34943568d3702ea1c9c68146ad8d1a2f6c9d08cf90d5a34ac08985130d1a2f6c2be81751a062d9c46a88b88d9b05d468146ad8d1a2f6c2be81751a061e54a62468f8b1604443e0468d82022afc5b3857d09b634dc084844f1a6a197c2bb9133193210dc3468c34886f02c41c59277269a10da346c4db1c6634da00ac015188119b600a94348cd300548964665802a2b3a330c0151551193e00a8ce68c9b00545894627802a37522fdc0151771178600a8ade8b83005457c45bb802a1cb22dcc0150e6116a600a8d4e8b4f00546b745a3802a2c0a2cfc0151819165e00a8d908b0f00546f64585802a35f22c1c0151579160600a8d228afb0054698456f802a34ca2b5c015152d15a600a8c828acb00546404541802a2cfa29bc015172514ae00a8b648a4f00545364521802a2c5228ec0151ba5146e00a8c188a2b00546fc4511802a2c5a287c0151b75140e00a8aec89b716345b38d2501f6136c3b590f5077a50249ca935b1a56042c67c801f1931136e9e993d71a6a346c3288c3503630d9c43d401b861e043c1c0826b0162006a0b4c01516ee05a45b6817516f20054590816916da2ddc3bd93ff16fa298499a87f7169105a60b48b7b0ef61c9c5bc8b7d24ca47545ba9499164105a65bc81690d5a2df20b4c0150ef605a45bb91d316661f3c5b684db14c105a600a8b770952474c2bd81b1295a05d45be8a61014a2c841c7858d266a05a45a480ab04fe1dfc33886ef1241136e00a838316ee4c0c188923116b1134e85e92c720e913461f08ba517021c9c5d144cd9b5a35dc3938daa899336f4a638d7e895b03140bb4497810a30ca234d161008e213a21dc3d51ede00f476b44398dfa1bfc05343d187a20e8220fc57b0bc10e861d0902a87a3193492c43cd802a1c9c8ea8b16877f0ce42e043af80d20fca1cec47d09dd0546334866102a2101485e4329906e2ab2166c5910ac10a9600a883e815b005405642738ade1aa437a8273103a1f1c404885909a210f412342738ade1aa421d84390992091a0fac01503ea2aa212bc01503e9093e1949364840709e46df41fb82ce0c0a0c4c0fd01f22eba0a6cb7915a2350c9bc8d5a81132c141368c72802b00540a681fb102a00540a6808903f60efa0bfc4a3031105360fd817f054a07ec0448015079a05320c4c66d23861b2c34586c5031107ee00a81fa81130f340448371173e00541274089811200542dd81fba266093a044d3ff09a60f349ff801502fe1df404480150d19068618887d4817f0c7445240158b4606040d085a311f2095c5a081fb0b4623e412b84690a3a0dc400a817f0afa1c443538203064a068405f850f0c361d7463d853710520e741e88c5c84af07ec1b8801502fe15f438886a722ca18ac00582570406168c19293cf04ca2e7c37c82730a3a1df416684ad029e15941b081a1002a2efc5a98585071a0794217859f0ac212d426688051016201c3d0879d105208141e885a9019a2e54247843707d24a7a166c1fb04060dc45cf801502fe459431582730afa1c4435385a3064a4f3c13280910ebe0b342878771083e1d6c3a24273892e0b34139425781f2))) (q (q (ReplayFast.packedGroup 6 0x23e42b5866d02960d9437a81e50f660b3c33245d9a74a17842b2c39506e2217433645538dee1bd428a4551815a06041ca84d50d5606722a0cd8501262e0a18ac3930aa106ce18a81b28a77163c2bd92de8a5f3ca427a852d07fa3c72296c4090d4913d679190db08024332207c4f5081e4ac228ed0a1214e10fc7c4450b89de5132283c4ed021e300a25acba5173a2e6c3168b70896349d4258840507ee3c72258cf1707fe42d223bc21710890f76220843d1f1d092e28e83a12462375c1258dcd08ee30141858dd9071e2e843478dc68497092c6c4851d225e0c2c6ec83dd1ab612c46eb858d17421f146e343dd8962375c1d0830b1bb2092c6c4851d02ea30141c7858d0daa2e841ee810b296203ec6e344b18a3a48c41d044778a3a092c0ba8d88874314741d0824b1b1205d460281111b9a043c1898d5a874307bc1858dd90496362428e8175180a2e84a0483630ef21d749f58dc68617092c6c4851d02ea07dc1d08c050a3a092c6c48ba10212375c2bb859322d6197c21b8e3318d1092e5d0812183ee1474185858f0496375c2929231122207bc07c83111b8e4fb43b78765024212946d4424b874a05dc185879504950c2e23b8dd907060c2c6e681f70a3a48c40f784b118d2024413683808963147491881ef2422371c353851305cd11de6e6835d0a3a20cc6ad830f022613a46e343a1a26633321c0c35d0bb10c2e3938dd684971c9c6ec420783de03f45d541f794de020e3268083150a092c58c819d02ea2b841ae8b050ae207dc58d8383096e15ec91881ef0bbe144c3b6831115a2533c30d810b0d4e4844388874f06764a6a0fbc64d01062a141258b19033a05d45708b050b2a0e8c38f84770d7607bc53793a115a20c3c2898113055106760418a85007e06743ca8b1a833b07dc326803f04962c642bd852510022c143268083150a29bc2b8817515c20e0c1258b19246207bc3b686f7007e2a643a7819d27b22b420fbc64d01062a140ba8ae1160a29bc9f6875d0f9a0d7401f824b1632047c568830f06fa48c43ca83a903de2c6c49a828d0dee1a9c10381f685cb44cc3a742a98a5e14b4154424b81062a14326824b15c20d7c3938b1b10661e54568803f14de0c3c08984e91609092e04184b5150907de9088a98833b0c2c14685530ae2081c0fb81ac8107067432684b116321bd4125803f05ca2b843938b1b10662b444a080830d760e8455542e5849600fc2c5819d0c9a0b9458d887f0d76142c4198ad085cb092c01f84b1163206741c782e514dd092e537838115a2043c1c3824b15c212c458c819d0c9a15dc07c87c329621aec2c6887f16350e061258ae10c9a0c4e2928312849712c458c824b15a21c9c283424b833a0c441c084b116320d9437a828d0e4e2c6c8f78aab0cf6092a283d173163512c6080819d096200fc32680490d4e2c1428982e714dd12c6537864d02122c6c2c6819d0a4a2c14a0e876b21ea45c456883138636329a0cec1ef02020c4c0ce8b1b071e16342588a6f0c9a48c458c94b101f62c12258c10f02222b44318803e8627042c0ce8b1b28121de43ae864d24622c642838a6e833b12d4542864d14de042458c836d22662aac1c584b115a245cc1488313007e162c08894b101ea0672258c4b5150a19345378109163212c43bc875d0a0f4c2c58244b582ea1932258d31d0c0e00fa24ac26b19ae33ac65482b716a512165778cc304d635fa175c3230de10b1e784908f08024252128d453112d035663d848504a22f2c06a8565058e314424a82c718a207bc18881ef02c203e463981050a260c7480142c782ea159206ac1610aca09445e580d502ea314206ac2511796121463d80d50ed61d743db87cd18860bac1be835d074a1594089830f12960ea40f7874f2462321c191872719120b1c37940d598860df41ae856504a22f2c63d84b1190e48c40f782eb02260c3c07c894b093a055c3de8a9901aa1d9c0a044b1a7a603ec63942eb8d761afc9778c8884a3121463d856502c2094462882eb03de12d462184b1153112d62b28495a462125464344b186ba159498e87790eba4b5c9768c6884a3159417581ef06da0c84258837b071e0e1c1c583b31912310c1288c228963159417581ef2462321c63d81610d1e31ca242cc7b18e612145e581610aca0bac0f79231190e1a3c1c7838b191244cc611448598f605842b28c730a52317428680fb090a07bc9188c8727a61dbc3b28a9900f2050c08981751886314424ac833251112162b28c7301f614a462e941d02ea1dbc54c8c510eca0c4409042eb82c20d8c175850d0a4a31ec639811105ce15c4a6786a9295e1d2c1888c8706f631440fa822a85d70584639941d0ed643d41758c7b28760ef4621883319110bae2c78363283a1dac175810b021e310c36a8507096a18f424286a70c36147c4558c5c890b0c7437642eba1ea5024644883323de310c611828d061a45c429d82ea83ff18ac2be4161890a12545a28161163e15040ba8a5d166a0e0c1888713167a12c42868529166e2cec0ff80fd166604843b287cf16821bec23644b182c22c7c2a08175166a12545a285950e4e12c45a147138e262d0c2a085250a82058458f8595096324445a084850a82058458f8b3b01fa0a7c0828a5d0b2a4c142588b39166e147c1e38079201e0b5477847138a82058458f81750e62) (ReplayFast.packedGroup 6 0x4762bc842f059902e60f986fd0d91017e0f98227254202445c6402f805e04ec0988ed2805f3d0409a8ed0800f07b4003802f090e05b42da8732805f05c4003c1ed000e00bc05e84f9031a12ec2929492805f001c2cd84b30919001e0178341067a0cec0f68689029e05d405c84a5095216d40d4805f023a05ec1b983770daa001c2e584330c5211dc10e811e800f07b4017817b023a0d0405c81a9000a001c19d8689029e1b4436a867f2282069c0cd8c33041a076a0cdc02f017205ec0f68373020a017c25481750d1213541038f51033a092c0498b86823f09440f58105023e2b5c34392e71e8905ee08e805f005e0d0405c81a903da16d42d984a9094a05d419e8689014a1d3c144817b06f2196499e81c882f707b40ba868906ea04140bd816b01fe026c01e811f25ce2b5a0bdc1ed0d12166c24684330cfe1acc38694531afe047e082820b1ef6425442f851f0a8104760178341017206a40f685b3094a0cf4344859b018a098c12f933f091a18540e181cb014a10cc08e8375020a012ca29817b0e1904762cd80c5091a10cc05c81ed0d1200bc1a081a9267e12a40ba833d033e0de202fc11f267e068c0f6802f023e0dcc08e8341017206a425484a5091e05d434486d50336075c02f81eb857a121202fc11f023a07b405c80a90b6a12a42528175005e0cf40f5933d00bd07ae10b82c683af1b540f686bb0d12166c26a810b02d612342158433040e19fc0ce824b03de093424a88fd16f106a60f685b50b66053c124850883470474017811f06e607b405c85b50b3612e435c85f9020a02a425484a502ea1324103820a823f04740f680b90b6a16cc2548175005e0d0419e8689029e0de432c933d0346047c0b582010352067c3a782890646234c01d93aa835300bc1a081ed017216d40a781a30b6605ac1009085023e0cf434484a90cb24cf40ba8379094a00142cd91f9008a0b0c0cf82891226075a0d1c02f067a07b434480b90952196499e817506f216d41a0814f0a12068c11482c30de5068e9c1867e823b07b405c85b5095212940ba8005005e0cf419d8689029e0dd41168105014a0474968850923ee1d3c14491a7013603fc01e820703461b8c15341a39fea3ff47f88fef07f21304960411d805e0d0405c83750676053c19e822d03da1a240528105015216d42d984a9094a05d41ab859b0216047c0b5848d040210cc33f86b303461bcc386830928a64954025874f0512528c03b83a90f9e1d940a081470d0e217c7bd851f0a024a3a07fcf791e8a04c47ad40b983da121c0b580b8818f14041218091170101860be811516b500be054829d06a207b4292814f00c203fc78280c70402166c25c9085005e123421980a7086a1714095842b02ea12a4252848f023a047c1a5868909aa07ac0d481a303e21b8c103819d04960934169cb87177e1c9c5de42cb8e4e2bfa129cb0716121c9c56d424d8aea024c9eb87710ff2111c22583c50c5617fa107c7271731081e0f780f9040d07c625c802f09aa1bcc0bd865503e247cc10781f32276244c264820b09a2093409e90ad1f0d093686890810c16094a105c20b202d083e10784c8844f1404950420f841e089c28f824d09a24072126c501078e241c85f4227899a29a457a80991525083e3928f51055e134407c918d02c1082e80e83f9202107c60ee81e1049a07020d4c1a905a507ae1a58105124a0c8ca0640ff82d6018206fc31f0595031e2e8806183da018405cc525257501860f680a90d42030c05e92d102ea0a741a886890b66129425485b50a12159c0f881eb00c21b4407f4061853a07b4344817525a21a8405e80c3015216cc25284a90b6a0d44237856703e207ac1a580b9041e082c02fc1f30046142435080c325a2135406f91f70cfe23242f390d121d241d430180c707ca018402f903481bf037c28487ef0dc624940828227027a1762113d005026e3f5a06fc50903da02a40ba868909aa120c11384c90a3e1bcc184819d074207bc5d580df1bcd120e2ff867e817314242cd8877015202e4a2986530be6120c163c4c9058e00e484a903f02623fda241c485079619cc36a82bd83ee0af424a81ee857b2e1c1d0853d1b2502e615e80b9013612143bb8f6f079502e605c8482857b47cc3a841f186960a240f88623225647dc15e88c91245133628085411b921c9c6e542bd8e9e0a2428486e30ab60af404d832302090af605286730072133434382bd0abb14047a2455b814a0b1c7bd867300720af4280824a857b241c42f8ff8853b07b42cd829d0ab61574a3e848d0b6a05aca49429d83da14940a783550b3617840b592bb0a121cdc35182bd0daa0a7215ec5e102d6053c1aa92ff04520af42ef45e1829e0d542cd848d0d4210cc8c3941b03931b4449292fe833f098c12f933f0c2a072432c819f0cfe2494a3385fe89a72d2c659853d1961094e7e390d109a6016c12945df8bbe178409b813d1fad178680e812f20b1177e85490050bb304c4823458190be140424d424982d6080206fc093283e1dc43ad849300f2037c99682488aa34b5c049872e8a8b03ec2c041ed84ae07b2280c093012a05821e6c54503010b3e3c4818083db07b42f085d90a420f340f685d90a0107b62a8866d088a140c2938583059e198496893d9021619940f685a2859f176429085270aa2160c07c93d30ed6)) (q (ReplayFast.packedGroup 6 0x7461683e11276324c0488e2f033900761ae855119220074615420d841a33f467f853d19f5083617383631af215446c2420582c2006c10284d317022e0c5ad8b8b03ca0e3428084930ada0d8437b853e840b058418886b506b62d1c5b08b6b16be07942b686f70a02124c29f41f583ea298c1888a5e83eb081418881f5156d081656d82e7156507d61888a9f003a2a2a0c0c01b15ae2a44573801d1541055e0ab8181225615ec470418180e21a2c1b884a90301055e9fb818100e212a4348407180e2055c0fa88e10d29055e380807103461a149fb8180802b00542a2852a80e315ec11d867100e1025e80b83f7202101c610281870c7e18cc05f857b0e220ce429488a328a61a149188105009207d429d91d3012e055c258868703d20834308914100220014038853102ed08360ed9431121e3f5a0f4c0dd022606ea0abc0751d02076c0029430812f08140c3863f0c6602fc2bd871106ae14a445194530d0a18ac9188105009214340fa853b23a6197c03b809709ce0c24372873b0aae0a6c9d781e902ae06b41068d3f0fc62db2106c20d02c22d245b88b7304ce0f1c07e8fee841b0ac46ab8c3f003a328a0d6cc8d16b230a467a801d19e1055e0ab81ad041a2dac5b0862d16c508361588d15185e007464a41ad9a022d6c1d58cfe82af0a340d682b102ae365c4368d8e835b0a3425a81ad078e03f48098fe905d23f420d6cbaf10da2e9a0abc2b101f205243b187650eba1ebc3e781570dba14d40d681f918c507a600d80dd02961f8c6bc8cbd1b66342c0f48c58841712a40d141f583ea081635786b30aad017e02f8c5683eb1a0c0f8d4b3030e06020b2c01b08ce05941dd84a103e220cc06e838524620c3c0fa8c2b113a34220fac57b106603740fa81870e220ce4390902b04c21a0c35d8db501aa099c24e41f58d4e063449a85751b4907c608481f1077631220f8c83301ba04249188cfb051a0e142bd81e50a660b1435381870e221c843418d7e82cb04240b29133195d059691881090af620cc00d817722661a046488aa10336307a00dc01b172e14dc0b28b7f07da2e520d7c10f062603720b2c48b172a14dc00d8b9702ca2e44254853a82cb006c5cb853724622d740ba8b7f14ca474c0b0826d0af611745cc838308da1f3c3b287cb0f6e1e843e686f70622165416f80dd07362e3c34381050a260514085831d017605cc7288b4d0156093a00dc165173207c45ae81af1722006c5bf853702ea2c8c1de8779100e0afc5c741f180362dfc0fa81f1089a2e620f8c01b16fe07d405b80dd035e2e4429b86bf071205d40f88b2283eb06bc5c8801b16fe14dc132816517322e540ba827f050a2c8c5a691cd02c229942ce871703e31f245c74165835e2e4400d8b7f0a6e21fc35d8175164629942c5811103e205943bd873f22122e3a0f8c0b122662d320f6c4f3294107ae96e934e835f14dc2928b9503d62e6429b858f00362dfc98281af164607b414283b501ba4e543bc87af09520c545c7934516ba1a1c1b2828d061a493a0f6cb8d14ca2c8c0b080a5044e087c5a6801b16fe05545ae827f0a6e1c0425486710d222e3c34381050bb60a8c3548f5683d7006c3038b7e835f14dc00d817516fd006e1078a650a6e2e544b38b4d1066037400d91d5164503760d78d3b158e16a406e8d53021235545b7817517c607ac61d8d51295a3524943876b21ea12a499a883b194107ae2d480dd03d6354a06ecb6f035e34ec56385a90aee07c465080dd18764c643b590f502ea2f8c99a8437116a355206ec1f1194216a40d78d3b158e07d40f68be3266a0b643bc8d491aa21d7432480dd25d107d60d78d3b1c6635520f8cd51035e34ec2d4896702aa3554679941f0ed643d40f88c3b03ea35240ba8be32566502405587d715d507d683b8d4a83e306bc2d28d3a83db05d42d441af83da354c6a881af03e247545f141f18b5206bc4b3910124ca470c6a686bb0f92352a0f6c5a9246233cc5638b6f033630ec0f5d1d31aa1066e07c835904da02440ab83810ee20cc4880819b0f3a08141e8862b03af1acc0c341c3898a00c20d4c68727a634420cdc37d070635520bdc25700d905e612b8502815b02b4036c66d00da0b3c0bc406d8cda06040bc852702f61aec036831b0d8e160c14382390dd61bc401f86a70a1a0b9c2d1406d82f605e403685110cca1afc0cd417b82f201b428881a90a4e075c33081550b0602ec0bd866507120a3418683250cea070a0ebc179072a15ac03685110dee149c1b3814b03ca0e3414383250456200c290858302b215dca0f85c10ed61dd43d988650cca128c199406d82f201b40c041c9a83a218c12341c390d61ee417641a98b12066a0d3c39f0b89068e0bd8180833f02441c0417b92de19b40bd85a70a364754290866d054a15bc14685fb06c603e40a585150aa60e240cf864f03460cdc879815727ae02340488627048a15a20d1c66d054a15bc290819f0c9e07d4a14419f8a2a0e242a9830d051a17ec1b180f90cda06742b4828506de067c0f181a302ae1dac3db82df03da161a0d1c569011a024c11286690c4d067e1b1828d0aa614541c4819d0ad2052c19b82b521e606440ab93d7011a4e04313419d829602440f287a6833707b401f418d9d260b120bdc56502f1045e08b8781004105c627a852d0a5d047e28384ed1ab1) (q (ReplayFast.packedGroup 6 0xc02090c16501ba05e4090852502fe05d45fd417f8ede1ec400d82c50d4e1dac3db88f30d761ba20b2c31302f104860c3816502f220cc0ce817f0e0202740bf876f10121dac87a8179057e0ef4090418782f20c4c0b2417f82ca05e400e817f062636da0bfc165003a1dac87a8179106637041de818682cb1dac3db90f502f203740b2801d02ea05fc5fe93951b81061e0ba8bfc82cb006c06e828d061a381c0b2417f82ea21fc4b386070d7602744798663179d05969ff81790ed643d46d99395024305d45fb40b38106004c2c24083824205e41d2808310660374880801b06ba0594187817f0a4a06ec0d18ae9197a02cc6d2417f82f2020c0bf92650fd905fe0b2801b06ba04840bc80831066440406e83a5090a2bbc458830a82cb006c1ae8179010620cc06e83a502fe4bb42928daf034606ea041c08302f236fc2548083003a37041af8179033a163c29293051b5a2bcc0908cc704d60dfc1d2815700364de43ae87cd075205dc9428164824321e400d91330106066c6e08179033a2ffc0908af30a4a061c18793d901b9061e98c875d0f9a1dc43ce826d02f2020c0ce858f03e6061c1988dbf11ee073a0cdc121010644cc0bc8bff15e6006c0ce92311a264f640cd412189160484041934104050486041913318c1020e393848b01062bc40908c5f070607ec981816501062bc46de812118be05e40fd801b03ea1dc43ce876b0f42219c048814b07064c0c184826d221a1bdc1d2839b01763314236879703ca344431587bf109a06ec25485890d16197c64241fb81062bc40908c5f0f9a1d7400d81f5a60236c2090c0830e2a0e94090872709923444141819906464d7c0f08067272e0202090c3590242020c1c181f50e4e2ff418881fb198a09ac87b41fb81060e9438a84c90fee05e20fac12101060e0c38a83a50e4e132400d81f51b56024c1c0826b04f233120fac17903af12bc24f412181061c9c578408382f2048400d81790e020e0c00e86512462075c0418d0e837f1284195921b09b64be20b2c30f01b904861d2805f02ed007e02f801b24621a1c0908d791a162fdc6d2804902120d8c2ba86a71b66056c0c6838f0ed60374a5790f5003e0592090c01b0242067c0bb941d0ede20243b590f50ae2007402481090d4e06349c580dd1b7e05960b2831b037e1c745fc41bfa66a50240d78cbe82cb04245798a7d007e06bca044121a46204845d48cfa8243006ca0e876b21ea007e5d48bef2266360c1de9409272a35ec085801f01b9017e00e81751afe48c40828687003a36bc00e801b024215b491881bf062205d402f8dbf07061db488984852422501c3a4405f8af620cc0b28681112a037402f80a5061e3d1a0f4cd09283a36920cfd231003a07ba041c0832226067a0ebcc5d003a317a0e7d3051b59067600d8db90a1e06746e0857b2462344c1b18db30a2615c49f582e70fba1dbc3ae86a701ba1d943e6804924221c446c18c6106760c440e7824102164a6c663419d9b72075c6c181e9033a344a057c51301f602bc9f5419d8a1e05d45ff819d15e5075e6dc8af303ae344c0f4d41f0ede202415f8db283af36fc1b58db327d61dac3b790f5101252643c58bff0d4e1c0c0d180dd00fa31849ab80bb198d068e089830f09d10676088858b0a1e17a466393210ef21d740ce8dc100921a9c3968db2833b17a4663838b063e4c64a588c6101ea0a042e34187a6061c9c63041578a9252fa094ca5f0a022d7a079c0f3257d025e1e9945303ad01c62cc893f14fd0076380801d034615ec04b807102520122038c0710e0200740d1857b051d01c6380801d0346025c2bd80710dca08ea038c701003a068c91881571146061c24d885f0d0e124c03c91d30a02029437480710b6a3b5a038c701003a068c04b807103aa16d434941878e0200740d19231020a01c42bd81570e221c841ab81870c7e228c04b830903f614a429286e507a606742da869303aa06b67799011080a406a0cec1bb0e02068c8e980a50036017c0f484e91eaa3d6438b8db282af007438081a302ae025a0c0c501173602446314115805e3d3a04bc0970e02007410540978e0200740d1857b07da1414380801d03460fb40bb820d040a1c0400e81a30a5201c434586330c7e18ac29d83ed03761a4c13e91d3246215ec2ca845d020a025c10788af200a04540899046822b06b407c8926812f045404b80dd061a0c3c67d411583020c4408a4181835a0c3c44740978376060403c80a5020a1434132809700ea07d435386e1033a085c457890f2239085e10b81d1043e06b426b82a11e85087e08982dd1fb5085e77a8ed11dca0b8c26b41f5829e085a0c0c105029e14340c081f510be1a9c04b82178e221bac2eb920d067211f40b9420f820a401442f868700f23c3a106c0710c8a1a2a102c701003a068c294807107a6514c9fd818683f71c0400e88750345025e04b901a8317137c0fd41578af604a6373823a803b0f3400e83ed02ed007618e83cd02ae191432388ff020a0e6c0ba863f0c66065431581290de21bac28685290a4a1a9c35781bb031602ec0de923b0606139c145810b04ca067400e885f2009007600e8161003651e43b187650fea201c3e7820517021ce45c142058d6a4c0a00ec20d06ba533c00e80f9039e50ac9f4401d803a34520cec0a503ea0814106835d0622) (ReplayFast.packedGroup 6 0x2da200ac0150b6a00542d9823b040d0b762a4928502ed0b6608582cf8a8e1524292922c84ef16fc9068276859b12049068fdc858f14a498242c5867247d215ac07905690b0e6ca8b830a820dac41792d6857b16d415ac1b1056906660cc8efa856b015c78a42b19f8e3f041058fbe854b3e7c7c8820b1f1d021e2c8865d010e462a145d22305150a86875820b21910a76049824a85373da40bd428f82f616cc238428d82ae1032145c0750605017602e82e910690a16294817a84ff16d40bd427d9e6a438c10b90d684eb2eec90d426982ea01b2133c13f24a20542130c58d0f89091625791d70d0a3da20aac52307ce06b2090c6f30de2091434940ad86420a14401834326ce02b40aa85b50d2a1a4c09086b10b9e4d7a12fc3f30105094632482f482ab05541da8456846708cc29487851036187c12286f08157167c1288c1301562f444b38c0e8157122c5f9859f04a2304c593810918222a047198bc726321dc43ce8593248a2f9c227865f04d20e1436d87fd015630044a48c0e84af14a43d64251981e167c254848b17e62a0400e8c110b3e2c9c1288c0127aa1dac4338093050e0c9434a86930c56197c9d886a70de61bac3fb85250d762f44605838d20d9094600e8c110b3e122c5f98b2706d615dc1438325150212bc00981d70d26302c5e3865f26321dac3ba886710ca33a41998be6849f183ca48424d86d60da40b042498d0a46ca122c69b0c31090e83a9071041641ba120d08b211e082c84a401b880e006a11cc493003508b6202801a84570f2400d42298812006a113c5190035087e200801a842f0ffc00d420f87fa006a106c3fb0035082e1fc801a84130fdc00d41a186b206820acc14b02b102e648680b8822f0e6c08b40df86da037a102cf6f04a104ae2af812a8407528c3d241fb868218e20fad2310159003621c800c83d310e430b41e58376042404e41cf8806006a0d8c51f003506be0dd924d013906b625290f110ad06a644d8b86833b163c29287ad07ce22ac25290f10a9206a203cc079003504fe09f819c8333034c76e413f833204fa0d4c54b27861204444816b12e605da05cc0b918d9067e1cc808282530e741f940f381e604a20cec13f121204c409a8ee8833722fc0cd813102763bea0cdd0191fa604d4777415182a210a400d418d8aea06320c4c18919390666097813702663bc20c3d0fb00b905fe220909a82f306245b54171835a006a0b2c5f52305058e998922082034cbc487809e81d7472c07c906281bb109c0b8801a816712ac1ec40b18a3a3e0421e8f828107108c258801a80bf0f2c00d4057878e006a00fd2dd04c1006e04180571afe015c041801b03d6360a00dc01b00ae020c02f8d8106d6007c0598d7b0b1216140588bef0b2a35e42b88ad70dee144c9f5876b0ede204440485ef0f160afc06e86a719f601f46bf8c49260a02446bb80a505e212a47c9405f80ae020c6bc80b31af6144c00d80fb0b0a15ec00f80b117de165456b923100be24440cf81050ca20b9c62486a701221c3422c8f4e803f015c04180b31af602c45f7801b1af215c456b85850a1a16c4075801f033e19441b187dd05ce507462480dd0d4e1dc4048839b0e1e1c34903879d0c560cec3cb947b195d03ae00d8057010635e42c280fb016616c42da850d1af612dc2c485710dee052c6c0930b0ed61dbc40887c7101217bc215878b057e132c06e86a719f60f1418b8d7f01d635dc22f82ff0dd503ae02b808301622fbc0598d7b1af2006c985876b102217bc06e876f10121e2c35382bf19f601f46248d7f0ee21e7456b87fd017632ba059c0b300ae020c0588bef0b0a1494976805e8167015c04180b117de2b5c2c2801b1b0203ac62485251afe02cc6bb93190ee21e743fe8caf018a257a075c08300ae16146c0852501622fbc00d8d790ae235fc059823b0952152449e928501ba177467d86a9031902c6080805782f205d402b80b1110203ac058805700361a1c9eb81b103d2194462c941d185503ae0588057003606a402b801b283e50746d840b1816248c40bc40b18162015c00d80eb25d202349858ae927aa4c646d28c591b5e1c6c1428649077d03ae02b817900362bc46d893eb01f6118405a832727ae317c0468dab02c6370443f844f0d7618343e48db70dae03aa0b1c0570036118462f80fb27ae36ac0b180dd02f24e543bd873f0bde36dc0098dbc82c70a0405b40b180ae006c0588bfd26162fda075c2751ed102c602b801b17ee03ec2308bc30ca22fd49eb8a7c80af05e402b80eb02ea2f5c0bc9231016103ae0bc80b10af6319c0bc80b10212015c3b590f51a2650241de81af1a1902c60bc80570ed643d405884d502fe058c0bc876b21ea02c426a817f10220db40ba8bf717f603ac104819d0bde0372090c32105020664a5c40b181620274090817900ae058e0ba8bd6824305e43b8879d02ea4d145fe8bfb002605545fa8bcf14fa1ff45e1828509520c52058c0570ed643d404e860702ca03749ca8387021e2bcc68981630162331c0aa8dbe80af1dac87a81790242015c0c3809d02ff4c741de817e830f05e40ba876f1012015c5fe812117f20afc5fb417f81ba20cc0ce405782421dbc404876b21ea05e400d804902ea1a9c02b8bf90f162fda02bc179021206740ba8371010650240858aeb003e0e4418d80570da6))))) (q (q (q (ReplayFast.packedGroup 6 0x42f486d820921a105ee163817a879b1bfc0bd42cf859e05ea124c24902f50af615e817a84af095c0bd428d851a05ea122c24502f508ce119817a810f021c0bd415582aa05ea086c10d02f506760ce817a8027004c0bd43cb8f6a05ea1e4c7ad02f506b60d6817a83cb07940bd415782ae05ea08ec11d02f5025e04b817a878f24440bd43bf883e05ea1dac46902f50e863c2817a873b1ea40bd4399909e05ea1cbc95502f50e567b5817a871f1cf40bd423b847605ea1c6c7e902f50e2e42b817a871325440bd438788ce05ea024c04902f50e162d7817a86f74be40bd4377a4d205ea1bad30502f50da6976817a86cf450c0bd4363a42205ea084c10902f50d862c7817a86bf14940bd435b8a4605ea1acc59102f50d5e2ca817a82eb05d40bd4353895205ea1a8c4a102f50d2e2db817a868f16cc0bd433d8b6205ea199c57b02f50ca62bc817a85cf16ac0bd42d9a1923cdc11690e484eb05ec90c80370822452a0dfc17b085e12842bc859104ea06fca478bbb0236510a165c7f702f506d60bd83e703690b0e252817a857f04444068beb0e4e2fb215dc07903ed040e239810284f3413486484e3216909a6808904d026242f2130c261046e144c82980d31f6909867d880d32095017e212805e84bf05ec2da852904bd08de01a83ce845f22ac0bd422ba29605ea0ebc1db226203720e4c6d5259906ae15186e883330c9434986950ce219ac0d5415b894e1a5206dc0770336036c04d414b83323bda072c5f5123502fe6c982791966165c8ea8d97071a474c6ca86f509522b6c03c89c11706052c2bb836b02b636142a0823905864f543b587710eea219c3ad87f910ca038c11b8265045e1a4c1c983150fe6199c34b862b0e12112422586a7045614e421680bf0e3234fc35e8e8f01c9056e0eb859682b3165c2ca810b022605cc1cd8d3e828712dc28988a6815b0ca41358cea80e30ccc0fb406d83ee01c4036818b003a0a1c0a18175064202b41638803016e29ec05281a128d20dec5658ad30d1e06c402b803f0a4a3e320a1c01d00e2062c42f81c902862b2c5588ad30362015c35484cf101e1dd4a0f414380da0a1c0a184a90d29050e036828710be062c2ba8a3d06ae056c3b78765076a0c6c0ba883303920074a29863b068e143429285b5007e1bac49594c30cb6020c2fb807703b2050c0dc811114ee2a1c53c8a8914ea0e340ac41c9850e0074038806d0a52206c31581c906360ed431d86f283932b2c55881c915a501c615d807104d207dc00e80ab16122c1c1c3810f272a1634a58877910be1d74056866e80e301b40ba8070831b11e423a800680e303ec0c681f506420db415d82d700da062c2f481f7015a21740528343058e07b402b82bf1e922434038826103210afe10a82be858f0a1c1908529113e08ca15fc28723f21d4c1a9914124fa4fba0c6c2bb00da062c2ba833d057e063435386a9064a1e1454381b1021e15fa0c6c18d03150afe53c8ac104c22b0a15dc18b00da042415d82bf058e09a45438a7920ee38cc53a42c7857e01b40ba80aa857f007c01f83870576062c2ba94af25e61de43ae92871c662a2a15dc39710060a1c0fb418b80da094453f82bb15b2299c0c58aff02122bf4419801f159200fc1c3868f15e9062e1288a7f0b1a062c55b82bb15b2299c1b681f515fa07dc1438a3d15921f1457a42bb83162adc15d8aff03d607da15dc1f5057d062e15d825114fe01b40c58aff1066007c564803f0b161d34533418b84a229fc1c7858d03160b1c01f418b84a229fc0fb818b0b1a0e3c036858f0a4a16dc533874d12720b6456442c7822224e453342bf8e4e2bf2128c06d02ea2b6412882bb867a2bf2128c2cb23aa07da0f0c21523f104864958120835304b47b241a18e5229820c8cafd14e2026454d418b895225ba0b4c6930d2a19042e784e6801b4d9c0064149a74a16540c5851301fa0d6c1738311074a05a40d48bbd0322203c93784cf0ac615b41e28ba3095e0b1c538807902920d7c05d825128dd06461ac83110ed21d0c0d081490576099403b8191063a07820d4d3a50a260b9c07e835b031605a4419831124e21c9c15f862b101e2efc3b481a10292099440d807914e505a60b487e116f5062e0bd851301fa0d6c19e801d05ce0c4414f83a50af61654082835106962de4132872b03520c740b081b90db2079c2aa900306ee05ac2f1818a86a3144c07e82e706a10d7e1ac87630eca1ebc3e784ea86b70c4408985ad11990d4600e8bbf27424bbc5bc86bb06fa044c466925312950d2e07e81a1101e49bc2b683110a260e0c236824b0f9e095c3b2807902910cf600e81f684ef01d413b433b9ece3e8409b8f8884b3430c12c90de866f430c86a820921bd0cce11c824a866311c4a48432b80aa1e1a162c2c511e10176304805c864f2e8c0168dc8862739d4731430da14a427c1168f0e86174154116904c84933da412492f884eb15e413a8f69109e046c00283f30d110c0686f822d1e610bfe03a81dc841b42f417f820b041a3ca217fd0b521a2006c78e42f19e62439c10f90d485db3cc4861801b21cd05fe2f585f12175057e07d85ef278a057a058c51d02fe02c2171c35d06b6058216fcbad01f20a6669380fb16d1005600a83d30bf20b54a2985fd0936217c03c82391e4e3c9421d90730e06024c28082b30532) (ReplayFast.packedGroup 6 0xa141af816b01e61e1c45081e1004600ec01580a705e206bc24d885f055608e47ca82390306023c049809516c2064c07b80570f063ef4858805b0005029e142835f01e622bc15c878700760784450816d029e0cf4173827f01ce07d4325825503f64e0c1e081b3035e05bc35881cb037a156432a80a7066e1a5431286cd058201c448387bb01f60602079c27f0106039e14280e704fe03cc16a946922c200542294169870a4142079c0e7050a03cc01e840081e705a407980e704fe0a14082845881e7039c07982de82d3039c13f8285067a0b9c0b484f306be05fc12a82d108b248e421d91cf0d6201540b6890f0862102c8ac417f850a05a4023919128fe0a4c18081ec81e705ac1c740e782d2039c14280f301ce0d7c142894f06520fcc74085d50b920dec1dc8e8708fe1e34375416980924ab2079d0fd0dd5039e1af8285129e01d4024920d081e001490f8027255a087a013c34f0692009a024c28506be01240b4807501ce13cc0ee40e78092117c13f82850616012413f828501ce07d4186812f0266041477940e781e60a1c0ba835f013a1ab4142835f02d201d407982870092117c13f839104ee0c0c17e94cb020a0d3c14b890101ce10920b4c04904fe020c14284f30092117c13f8459154a04148c8836d272503ce024845f04fe0a1407984590106041455284f3297103ce024828506be01d40ef4049850a0d7c02481e100b203cc1af8285009201640f0845f04fe05fc03381d909e611a40d782f10d2a217c097845b02d105fe8f98081007a06bc178885f025e05a6204905501b240fa02cc06900ea1d4a024c28502ea09fc1af8287050209ec9dd80490a2e01642349223075e1bac1ac822b0baa172414c86b880b30a141cc820e80930d7c0fa809d053e117c0ba828504f64eec13f81d100560a040e582870092145c0f08255270603cc7dc9183075e45ec0df860100a201c40bf81970d5a1e0c821905720663ecc87c8059233503ce22f827f050a4e0c8c181af05e204bc2309055016f0824828404988be0e4402493c7039602da024c28518e2145c1c8845f123a0d7c145817504fe041402490250632071c03393bb0056020401e81af05e211a409782ab02d203cc204404988be0a14638851706be0a2c0ba827f050e072c13d830327761b8402484690492083a234c10508cf081c0d7445f86be0a1422f81750655117e13f828506be05d4092839105be10fc04142df86be0a1422f4299850a0d7c02483670d66014432b83af0cf103f614c829f01fa0b7a230c1af025e4132202c2890e9e101200dce1d1d82006c75442bd80f20af21adc36106b60d2a22cc45908a5117e27981dd00aa049417d91cf0dd5116622c8901025a04e410b904088bb138c77f445988a63c3c0978efe88a73bcc80b8217203510ee375878d10e5054e7b7843b06b20e3c035804308a60f640a985cd1285115e8728f37042e4362228c7271ac510ae2158bae889f1144a29444da922093c4a785c906f60f640049204835f06bc80d444b82d60dea223ce21045a3aaa21fc643024a0a5c9254425823a01c2185c30b1dfd1076148807524964f1a20bc67128b50f361438692870b085c82a430186820472178c2f121490bd62718f1885e3427c10490a285db3a04349422980d211ec740403f845200fc79890df042e4352147c06d14b508a601f827f05e100fe01f83c505da09fc180803e831f0ca41a882f4807f3b14763803f06d204d61a883cd085e0ca4277821e807f3b1c762822908d600fc0ae894f070a063c374403f84523cc4762807904fe42fc09a8227209e0a3c01f4229a1863cc47628417129e437c11490e7067a13ba20bc94f0a963cc41f78425294a4584810812d20b50a861a981f6843f0a6c08e804307b217342e4869d097d083e20e82d480331044034808123e600ec7fb8fe320363eac8088f51019a00620d7d0170412404209dc13b21d643640d78f37042e083a0d7c1af21b204ec875841721920824107c27f21c906be86c813b21d606bc8728209219200f48e892191f92083c0ea86ea841f439484c869501a607da0d7c13b04fe43aa09dc50d044e04ec10f90d9041e0a84872803d083602040328509013a0ccc0d7421f9e6e087c86c413b844e10fc03c813b003604d401f905f2046432455284f6887f3cdc21f850d00d247e4811813120be13f409e90af03aa0d8422392a908961be4199856108d60d2a225c06923f2408c09e90af02ee4bbc0d8832305be01840be8727175d05f60be80f90e4e34a2223c50d223d10fe2868227223e06ea213c42716e90e6601e839888770ca47b740198be207e400c4437886e425221cc3470ac110de784821f211d10b618e890e88572e9c35f8b72884f044c0878b28884b0d641a542ff86be0a1437391f905fe020a211c35f01a9107e02894a528a6020a206d0e3218e082486b44099ebe3d8c1048f60880f14040fb412980de04a21fec3fd21451016845909500363c2200cc43f0031100e948865b0c424bda1f2c057036242da11dd44504750b1e1f282c6880348641c743ff87ee40721fed0a90416427a1fdd08121d208fc7e3418f868e063a1fcc4c3046d0f961f2820f039e42d21f2c3e521710fde808820b202d0fb6194836106950f9610590cc87c302e439380c687a32e043938ba4879f364c02b824a858f)) (q (ReplayFast.packedGroup 6 0x3ec1918a5e80670a14001827f001e00dc37386e506be1134031894f01560b9c0198313010d00ce0198e76815701d40558359129e387404340ab9c4e38047028dfd066a38a40c384bc810f0ca410f82f3243e113c00480050a15018e142835f1d0e172410a83f2804f0a14001827f001e00dc00e835f004e011c90f868b007e18dc03182151d01018e13f8285011a09fc00182850dca04ec1af809d0dce138c0898f19219e01e4024c70300730c74569403783aa059434a402784fe0a141af802708a6396c72c833d129e00dc10f4027801e007413f80030dca0a141af8027013a00e4022831d0fe60f540808329243500e60438039129e01240318134804f09fc142921f008a021c013868d1c21021e709812d1ce5009e142921f008a00140049453108e113c13f80030dca0d7c013854f0072142c08e404580060d7c21640398276023409682f4804f0c8c001400f84fe000c3738285001e1be4199816703ea07c402d833f004e025c1038037a43e001400485f52306113c22982e70a160bca013c0030dce003c02d81f106c607d413f828506be00dc01c8467075e009c02840398072081c7794039845a081c80840378006003c373805b03e20d8c13f828506be00dc03b80b701060c2c12780ed0896107a01bc00f00061b9c02d836303ea09fc01b8003050a075413f86e70a2e074c83981ef040e108c38581f91fe500de1038eee801f00dc04380e701e609fc1af828501e20aec0fb8e13029e0cf417380390e6a1964a5283f302520854007817312423bbc1a1833904260ab4103403986be0a14055921f01e209fc00188950576384c0a7833d05ce41842178039008a087410d80e91ddd03ce14282bb050a0d7c01b80870156487c078827f0006039c0388447112a053c19e82e720c210bc01c8045043a086c77980e981d2081a078c3af004e1cd2073c0e702ed03b6001835f1d09039e192800281570a141af807504fe0024002944d07e63a041ac85c90ba6046c39a837b258a0ca4830842f076a13cc8c180ab02ee0884a2d40ab86520a140a7847f068207dc0748079040e37f2043c037010e09fc14280030106487c0238453011f0c8c103408d82d23bfa043c03704fe000c1428165004a0c8c23340378156023401b8003050a075413f86e706be0274010802506460c740e98223010e00f42068337011e06bc2318703055e044c3cd408780060a140ea81d304460c8c012827f0dce0d7c90c802b05360b5419b8087055d00de04680ab006d021e20682b3035d00de01b828504fe4864043408d8156039c14d828501560d7c13f8003013a07dc03c86e502761b9c04640e986be0a54156408d811a020c1e2850d01d2379c05a8bbc81d300fc0418e230e06054c22e8f1e816b12dc07d80b50ae203c2073c27f050a020c8b0845300e209fc1428003010613cc83986e703ee01e479382b3064607ba055c27f00060a141af80ab03aa01a401391f303a6088c2118071042102ae142835f00061b9c372803f0156039c4a780e9089a03b471187031c4a087a076cdef129e01d407681110226306c6b9814f07360c1c1a7821e81db253c7008dff043d03a614282ba81cf0a140c7807081570a1401f827f00061b9c055818f05763cd478987030496015c6f340b7825a406a055c28506be09fc15d804880c7482494b868c8093253c7098e11043d01161cb81be804b000c142832312090086001828506be0c74457400384fe000c0738049050a0d7c0108083061a01d4012830b025e01140998ef3255a00e608e821501da5132012d297239213c40ee80250239009e0348e8104ea0dea010c003004201a4031838e80430a148f980e700060ca48304003867a09fc0558003050a008407380b7061a04cc0978ef301d21baa001c28500060084013803880b31ab46b3810f182900e6034807123f21242013c027050a0d7c001801d0072053c05586eb01e60ebc11480590b92174c34582830cb503ce01080b701ce0a141868133025e3bcc074c215020a0b2417f40ab804202dc00180e7050a0d7c182861304be02ac1864039803a008405b828506be000c073804900720c14309830d07e602ae099812f042a3bca053c0ab003a0a141af8057014e2fc201cc0750606470c0dd8113057e06ea013c021016e0a141af800301ce09fc0138e8100d20112013c28504fe000c010835f00ea009c05b80e70dd60114244806f07e617243c680392431011618684470266384a010c003050a0d7c13f824f067a00841a4848902d610fa010c28500060d648e484f1294a172413f835f049e4a5c039847f0ac210d401080e901e60074022869281e70a14001827f06be039c0248787115e487402a839b083a07bc103900d20020c441e740e98042000c14294a50b924724906835f0f0e22bc03880550736007420e8de280430a14001827f294a17241af824f00e601d4073830d03be0774010817102723c8c038801d008b1a2c1418402804303a40228020816f039c14280b7050a000c1af80691d020a2c91180f300ea411c9958285206e417c82e82e10e2e359402b8d5e81e7039c82640b784fe0c2a053c11f180e0ae43938c0880070a1413f80e705e2000c047812f035e0784041408fa0aa02dc826405b83ea0412011c90f22e9000e073827f01060d7c0018055050a1e1a001c27f01ce) (ReplayFast.packedGroup 6 0x45a016cbad02922da2006c0250026129c0008157003a05dc5c58b891706053c1ab839b250a0dd41a5809d1702162425b8513001a01840828b5b1cba09cc80c400d970200745c48001094e0c5c14883a10de208d444f86a70da604840068265004e05842a18b4a804b298c539801d0e4e29c2009c4a7004a00b4009835b0ac600dc222817680730df43914037803a0a1c0bd806d02b6217c52f8a7114c229a431583650af900b60168025003a0004253809d006e0d641ba834b0ac600e45628ae515c6298c56d836b02bd00e60ba83cd00da197c01c8a72806f0e9400e809d006e009400084a702ee0d5c1ba8045061237ac30988ee806f009400e80010de20c2401b8175013a011c022c04515aa29cc44683ab1611011e5628a6315c62b6c1b583aa808b1c9c5388ad3160e0d741d54037871a1a9c0168025006e007404e8177003a129c14383cd02b6197c315803927622b4c1db8a868073296c1db8a60806f00b4012801d013a2c7456a8a89263a1de49df8a72805b009400e8037007205d40168a7115c62b4c583835d0346011a016c037007200042538357069605d4012801d008a2b945398ad5161222341be830f03460adc016809d158609949a2815b260e0e4c0fe863511c901163938044808f111404e404582ea2b145318adb06d64fac3b588110bde111403d4039804a00740bb82870b8601b40bd828f02b629cc5388a6114be4e54315877910b6091c5344037804a00740018037003a062c0c88177034215cc126828700da05ec0ad8a5f14d2217c0ff403784a205d40c880b90e4e00c649b8a62805f00bc018402b9db6035c79c40258002129c1178369004e0094378823511de184c1f386de804f19c41e684ad1be90096192800106d200742538177088a0c8c01293070d1608ec141863b07d2176c36f838c804b0c8c2538177088a007400080250b9a16840d5838d02b617e449740258cbe0c8c082801d094e05dc222809d04060c240008369004a009c42983db1236075c029890f04ca0a0c01585130062031c280802d096900c608a81a91db100ae0c08039005e3d92013c001094e05dc22280250aae1a5c1918105003a02741b48151125e01fc0e9815b005646b40f98027008a00c40238513046e00e4130932f014200dc7a44047a1b6034c7e34045813a01142899094808b08dc7f7908d01fa05f42154027894e00044978177088a05440e9802b035a0fac1918105003a02741b486e3004e35c40938045008e08dc01c903a808f144c448404584c200e401b8513203900e6089815908a23592013c001004e00c401b8f571e923d3c2608236806f018407e872704d60622018c0cb01b23ef47e183f91f51009e0138033006203f2019cff3019a3e92018c06109361c9c0498178804f00047a28f7f03863de2012c00106d25094240891b27f900467ca8f9f039e3e3a007c54b0695001600083c680070da4000c285004e000c372827f06be003c012803105b201d437380011e2e42e483e90c70c121a640028481049e3efc18580d10022422c46f811100b90046142835f004a01d40018027000241f4372827f001e00c416c8005049e0c2c1748f17217212047df80d10dce431c00e8685009200fa002c0030dce009c00090c706be0a1413f800f004a00c478b86e505b2470c00e90c50e2e01e458e8b0906461aa45614001850a009c00186e504fe0d7c007802500620b6403a801d0dce0c240008265013a001474083f30c0200cc18580371d723aec83f90e30022438201bc22d1e6a3c0470f8e1b1e6600462f6801080670d7c142802507e61724007827f1d021a2c00e80ed02d60a0ca08840280231c5c0c2869909c2137417486c11092212c3ef883d10e218742de85b90b7608f4383870524b60ea2002c00f003a0d7c000809d004e000c13f8285004a00c4039830b006608b408886e505b201d478082e900de3b8c0028011256e0a1c17391c3006e1a141bd8f33014e1c5c11f826f093232b201bc00306be0a1413f800f004a00c43738027045a3cd4223830b003a00fc09a8703087a029c1378d5c8067009c001827f06be0a140078025006201cc185800500223c8c13f8003016e0c8c0834001850a009c00186e504fe0d7c007802500620b6403a86e70d26067c740824f009a0c2c000909120fe438c7e280cf05d208c434c805d022209c2000c22d1e6a3c047848ee30d321824174823101a606dc3c887930eaa207c00081110d8500c60ea806905d900960138285004309fc0018083004a06bc373840d0dca00cc0108209098e436434c8031006d0086001802704fe020c010800f003a1b941af8279013900de13f80270006020c007801d0dca0a141af809d004209e40e9820920e100ce0018027050a09fc0418025035e1b9c20686e52172439434c84c70062074c8394027801e007413f80030dca0a141af8037004e00cc22b82e70072011c1ea8045011a02742718f1c808f003c013803304fe000c01c80371e3a09fc00186e5050a00dc22b801d06be0c7466a80470166027422e80ed265e05ac04f8244808f000c192827f0dca0a1422b835f008a11740dd403984fe000c142803709e61b9c10b907104fa09fc0018285006e00741af807900c6114c0238637243e023401f809d0e06044c01c4063850a01e413f80030dca115c34c82b30062))) (q (q (ReplayFast.packedGroup 6 0x17c04b800906a6001c11381bb003e06c40204009801e000402f8321054201e48b080151de5001e0048007001e0c24010832506a205dc1cf86a1021600041a3805f06a644cc4a6806d03ee01e40a387630eba0b4c04292d68043001c19284ac8013001c0008325064605dc1a9839f00121a8490e804e801303048fc804e800f003c000800700124eec90c818d007a0082004c351001e000402f916108aa0004007805f02ba07c4013800907a9009e0078007004e000402f83530186010c0c6920500da07dc15d802f1e5e23b2013c00100be516c1a883d4800f0d441a980270002003c02f8309008a0ec4191831d02ee025c0ae83d308aa1ba400386bb06a6000400f81e510fa042c0fb81ef00f20aa47978bbc800f46dc00385a0808b0c941a98001001e009c21b804500bd009e0138353001e00040ea8325039a0d4416a81f704820ac41358231079e41ea027c20720390116102874e804f0c24191835306a2013a007c3090002003c03a802706a611d41928323037601141a88473044e0fec0dd8227009f07dc03c805d16a501160078027008a0d444a74045804e003c03a8325020607541a8913306a600040228333009501160008027001e01d4192810303aa006c239846b06b211d40bb92d1073e4834131939b0dd100fe04e86ad044e4162013c359004e0ca401bc0010695009e000802702a2003c4a74027801e00042088069075e47cc740832503aa0d6411586930376001439a8227009e092a007c361003e0c941918037001e00fc208806923e60f2c000801123f2001401380450472024c1f28baf175a1c9c2a0404590be094c02b81b1201d00fe000803702a20d840028325008a05747b7916128a600fc04584f7014e009a045c00109ee066a022c001006e0fb2007c361006e00040074037864a4ab401b920d08ea11ac192834709fe05dc1a4917c806f02ac00086e908e611d423583ef06a20c8c1928105006e05741a88353003e000400d817700961be41df8289073e0ccc022404b83ee009c15a8040806f02ac00086e906a20fbc1a98325003e00dc1df815d03ee009c15e8040806f02ac00086e908ea0d441a9831d064a029401b8103011607140ae81770096069a01bc405226200da055c0010dd20d44239847507e20fbc1a98323064a007c0ea81d3082a07348fc810325520d1c055926d0df20efc100874f01fe02e42c08ffb0e2e3ffa055c2230e9e092c0fb82070ab9010e02183f4814f11040174041808237a204fc3af0049026e25b8513099502161ae80848123110c1ee8258811f37a46d193ed177d02366d08b87276a364a043c8cf0f15019e9dd89230f0e1cca01ac1c701c2447c36a8798804b021c13f80218042099402f8091004a06ec04e8371147a22bc01a83f7026241441058268806b017c01281bb0042099404e8371147a22bc0ba8091203a4164097842707fa03e418f8bd9021e33da012c091044e40740438021044e017c1a98025115e4164097808f07f90096132805f063a0ff4378812f20b2009417d875280430234010805f013606ec04f81d1044e017c90e81d507fa017c8fc80670486434485e9059210217c401a88230f1e453c0cb829f08c9027e04d81bb0042017c046822703aa07440e583fd00be434483a90bd07fe42043d5812f0f06416487c878723c60b5c487409b8042017c04681d507fa026c0ba832b013e416409783fe813f04f41fb409b804202460f0805e811b021c13f8240810f0004163405d849601740f7408586d6368203dc0850006125c050804300f5006600c824a80ff026c0cd80d9005d0066006802700da01fc00c9219079a05d420b401980fe01b4013828704ba228400c831f0092443c0f0828706da0ecc1a19353235e0f3200cc10509360a1c00c81ae81073d347d480cb1fe501fe0368027050e097403dc00102a101ce17780a8804f009c006824a804f01b4000818b00f2092c03981bb06c2007c1a582dd004e080c03d82d528a6057412e8f310de63cd4132870306120c9c6c5407b800201b40c5824b00e606ec1b0815706960b740138913003e0b1c0a88069114247e4008802b05064d7c349849b090200cc06c901a80570f840154073800213540378151129e0372037c00105aa0b1c18283af05d61f4c374406d86a6092a031c07301b901762ba80ea80a700340008353058d01360ba812480930d14437404784d633b2022c359091a0cc40b94037a2a6076a016c727003a00ae0c8802b0a0202445d1402b832214046354025844e019482c401380563ea2006c1eb0026003418e83a0801b00042538013004a05dc1ab834b06ea238c006802d062e1bc40ca86671bea05ac01b402d801a0004009801d063a1062006c001094e004c012800d02ee0d5c1ba88e30d4e0d2c2b1854d003a055c942809d073617cc35b93fb0bf2056c2408151004e099435080770396042c18e800106ae0dd400e86f105b64b3c1bc80af205a094c0f1802d1b2a36144308c4c805b00b46e58cdb1a52024c1bf8380805b1c9c1c1876d1a4d0096143831b02b60e842f98232801b004c00e8001094e0094006831d07421bc411a81c90d4e02740bb835701760dd4477803702d607041bb85570fe20b6c016816128de1c9c1e8854316ad00de1f5800106ae0dd41cd831d0742129c133817300fe120405e93070396) (ReplayFast.packedGroup 6 0x7c0248013012e17e4371802d059a0092016c2c3284a238c7ee92351ae202c400bc31100b1004e0008091020a0da415c801f002e00b401e932f02d6243c0508f510026075404180750065004e009805f00da3bba024c02900020dcc02e806307460ae402492ef09ca001c37181a50586003c011804b28a250ba031c003005201740dd800106d207d400c807f005e01ec1ae875d0f9a00e4023807d0d4e021c020405d80020da40fa80190006007c426807f00f60d743ae87cd005e00e4023c05d0e4e01aa017c0470e4e022a014c001029e0da400180c525a20e7c899810b005e01940fa83e300fe01bc03d87710ede1d6c3b2802902aa001c038807900d209941d383c3028219dc33e80f500c500a60008369121e4cbc050802880cb079c1cf92d1018a019403b83bf0e9219f417b407780ca00bc9689133018a000c03f806f0db2000c0dd800106d21814487932f0142010404885131e9d019601792d1021644cc062800327b2055408c807900ca01fc03d876f00b21d9418880f9028101961b1869f0e9100be0008369005d018e9b181e8802301dc008404b80ca018a01fc8cb007d002e005804a8027004c01f404180160102046c00b0119020e041803e805700ac01f4033806600fa04bc00b24d901c600580708063002c018803e812b002c317407980f200fa049c501007d02460058206811f0cbc01f408b801602b2044c00b0111021600582c08103002c3a7407f80160b4a03dd379007d01de136803e80eb036401f4073812a00fa037c093007d01b6066803e80d7002c6ba406981c600fa033c00b0cb1017e064803e80bb002c6b9405b80162eaa02cc00b03dd01560058c8680a7002c5c3405180160a22026c00b0495011e01f800b008d012627286b70059005e16180168087000c0bb403f801607da01dc1b10622400a01bc16b112500c614e82d28043144c05a401d800210a200bc0010041004600580d4801b0ccc3ed400b802e0d64000837503d60074006802102ba0d4c029815104b6004400180690102001c022920d060a0b3c1658549123e248c1418019001600ac018402d80021bca00dc00111dd005e1ac8353006d002e1a9850100360264000800d0016005c549401b86a61404000800d001629a400bc01507c9002e03881eb005a02e2002c0c70062062a001c325002e000c00583590002000c1e486f3003604fc46c800d002e06d4161800511c600641f48deb1c66029432c809080370d6400082350de21bcc00183c9002e041410a925102ea1adc16485e9234e0774961942d036a0b0c1c58df50bca4e1a005c19d0099000e1ac801700021bcc37882350076000c1b3800508aa00d41df800b003500d636886130049006e1ac801700021bcc11a803b00060dc4478800506ce115402d86b303ea04240ba83330df21bc402880a50cae37ac095862310ee505c01a83ad06aa006c8e3803f0b020154718403f9c8e397c09b8e52806b000437886f31d5e0a9c27f803500bd00ee1a98287079a0c543f881988007000437880170006005401f804302ea00ea021c305004900ee00080170de2000c01f88a1002a00ec152804306de240c1408035009208940b1806680770d6400086f10da2005c001803f03c2228400a86f3241a01a427d80810076016449281fb01be0f7c219834d0502158402183470021016600082350de60a8c3ac8043040e013a01fc359002a00040a8801b00be483423581f702ea00fc03c84fb1c4210e2022c0010de1005e0008ca700020da41ac8175002e0e440008059008a0d4c1e38287001a0274037902504ba089c03a820c80b331c4052404598e2011202ac131025e3e12022c175002e0ae4000804501ea016c04e865900860cec0fb82c10d9a1bbc1de87790eba4f5c00c404586b205d400b8001027e01141b3800508360144161809e809f3d1c7a081371e9d011604e865900861c9437781111eca3d0409e8f5c8087101c00c401780aa0e44000836900860d6400082c30716013c002810d07121534321800d07220ae40008c71008a1bcc11a8017236e104a027c00100d6048ca16890304f617a40dc82a70de5010e21f832b00860f5c02f404584f606e416240438722000437986f10bf20be402f81510586492a01ec001001e1bca017c2cb0495009e1ac80048043001c3794015800e00040ae86f2801f001c000800f002a0c8418d83b119ca00040ba800d020a07dc02c80db00fe01ec0a54015802a003c0bb800102a20f14003800d06ae00141a5825705a607dc0208563003203ec9eb876f1012026c67281ba802b000400780dd002a01cc0bb4015800e0ae400f800d00020c840ba83b1248e041424081f700b2036c0a5400f864a003c00f8001070e0274003839d001a05dc7ee80a9065a1204210885301ca07541118323020a081c17284d8801f0c74003800f066608ba007c001001e0274004832506d2001c00680770612010428981470ec21d8c408875d011e17bc0a6400f8002055c4448006801301dc003800d06120274356835702ea095c0fb82d300820064049851301f64f8a003c001001e001c06e82c700120c7401e800105aa0f648e783290b9a172437483950dbd00260078001000e0374163803d010201941464007801e001c0048323002a00241a882d4802b0d4c0f0820707ed00261a88001001e)) (q (ReplayFast.packedGroup 4 0x6ec1138079014a001476c8007013e00943098044801b010c00083690006053c0528005001a0b0c0ab801c801b00041b4801f00060054006801b00810036003800300020ccc37c81f5004e04140308f4f1e92013c10584711e9500260008369000600340218009000e004c00a80bf003600a4022401b83620064018800b00ae22847c6401380020da400f80a925de0b3400a802480130004021800d06d2000c161838b004e055c2b1801d0376002405483a305724bbc36285e5001e012c011942f01de006c00986a70119006e35b81a52405003e161800106d21a840078481003500b60dd85130046243c99780a11e9e03ec0294009804e006400180310012010200ec03702a90026001802700fe00fc3b788090eca03ec0dd80210a2649bc1e286a707420074184831d00120512014c035077d0036021800106d2000c0148049005a041400682c30716009c00c807f005e0104048806f00f60d743ae87cd0072011c16e81bb0a26050c80c8ff51e9e10f410c901e801b001c0018001009a01e40388033001a18ac0488105007a01bc02c803b00b500f603c810500e200f41d38ee911423d1a01ec07900d21d5c3ad875d0fea1f4403d84490d6a015c2368b60806701fc017809100de0d74047402da5de0e8c27282b900020da41dd80190152) (q (ReplayFast.packedGroup 3 0x89c0d881bb011201a417180430eae1d6c0c6875d0fa24bec03d803916e5002e006800500020da400180670032010400780150016015c0d880a3217e3e3404280730e4e0152007c00106d20064033800d00060b0c0ab8177014a0074015801b03750036002800106d2000c00f913303760044028800f0586009c0068018801f000c00f81bb0d9600041b48015044e01e404f8f06801b0da403380a501263de47be8513012900160008369000600340dd80130586009c0528067003200140bb801b01520e8c15c913300a202040078f7d005a025200dc001004e000c020807f0a261b3c010401380020da400a8003001a) (ReplayFast.packedGroup 1 0x240008369009a00041b480a50002001400581f5066608bc04980070006005c7c24003800a002c1998027045e000c0498079091e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31408 : (runProg 6 (evenMask 217) (s31408,get4 s31408 0) p31408).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [12] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [12] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [12] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [12] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [12] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 51] [12] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  intro h12 h52 h56 h64 h72 h76 h78 h80 h84 h103 h106 h116 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31408 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3690,Z7240,(R u1 Z8 1)⟩,⟨Z1117,(R Z4595 u106 106),Z1117,Z1117⟩,⟨Z1827,(R Z5278 u106 106),Z1827,Z1827⟩,⟨Z2575,Z5968,Z2575,Z2575⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z3991 u72 72),(R (R Z7612 u52 52) u116 116),(R (R Z189 u72 72) u76 76)⟩,⟨(R u84 Z1238 84),(R (R Z4777 u72 72) u106 106),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u103 Z2022 103),(R Z5499 u56 56),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2835,(R (R Z6377 u52 52) u116 116),Z2835,Z2835⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4176 u56 56) u78 78),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1409,(R (R Z4883 u72 72) u106 106),Z1409,Z1409⟩,⟨Z2235,Z5602,Z2235,Z2235⟩,⟨Z3158,(R (R Z6812 u52 52) u116 116),Z3158,Z3158⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),Z4434,(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1556 29),(R Z5139 u78 78),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2382,Z5715,Z2382,Z2382⟩,⟨Z3467,Z6982,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3738,(R (R Z7278 u52 52) u116 116),(R u65 Z34 65)⟩,⟨Z1143,(R Z4668 u106 106),Z1143,Z1143⟩,⟨(R Z1865 u116 116),Z5425,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u113 Z2713 113),(R (R Z6008 u52 52) u116 116),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4016 u72 72),Z7692,(R (R Z295 u72 72) u78 78)⟩,⟨Z1309,(R Z4816 u72 72),Z1309,Z1309⟩,⟨(R u103 Z2058 103),Z5522,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u113 Z2933 113),Z6536,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z559 u76 76),Z4216,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u124 Z1452 124),(R Z5061 u78 78),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u12 Z2260 12),(R Z5632 u106 106),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z3261 u128 128),Z6856,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u84 Z924 84),(R Z4486 u106 106),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1594 93),(R (R Z5161 u56 56) u78 78),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2424 109),(R Z5748 u56 56),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3536,Z7017,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,Z7344,(R u65 Z67 65)⟩,⟨Z1169,(R Z4695 u56 56),Z1169,Z1169⟩,⟨Z1940,Z5449,Z1940,Z1940⟩,⟨Z2772,Z6114,Z2772,Z2772⟩⟩,⟨⟨Z343,(R Z4048 u72 72),Z7750,Z343⟩,⟨Z1343,(R Z4836 u72 72),Z1343,Z1343⟩,⟨Z2150,Z5546,Z2150,Z2150⟩,⟨(R Z3021 u60 60),(R (R Z6630 u52 52) u116 116),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4252,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1488 93),(R (R Z5098 u56 56) u78 78),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2308 45),Z5657,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3337,Z6901,Z3337,Z3337⟩⟩,⟨⟨Z988,(R Z4525 u106 106),Z988,Z988⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5192 u78 78),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2498 49),Z5788,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3591,(R (R Z7139 u52 52) u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3877,Z7491,(R u1 Z104 1)⟩,⟨Z1199,(R (R Z4756 u72 72) u78 78),Z1199,Z1199⟩,⟨Z1972,Z5472,Z1972,Z1972⟩,⟨(R (R Z2811 u39 39) u56 56),Z6208,(R (R Z2811 u39 39) u56 56),(R (R Z2811 u39 39) u56 56)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4150 u78 78),(R (R Z7804 u52 52) u116 116),(R Z377 u16 16)⟩,⟨Z1369,(R (R Z4855 u56 56) u72 72),Z1369,Z1369⟩,⟨Z2208,Z5575,Z2208,Z2208⟩,⟨(R u124 Z3081 124),Z6740,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z724,Z4370,Z724,Z724⟩,⟨(R u29 Z1505 29),(R (R Z5120 u78 78) u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2328 109),(R (R Z5689 u56 56) u106 106),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3432,Z6923,Z3432,Z3432⟩⟩,⟨⟨(R (R u84 Z1041 84) u116 116),Z4556,(R (R u84 Z1041 84) u116 116),(R (R u84 Z1041 84) u116 116)⟩,⟨(R Z1788 u39 39),Z5247,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2518 113),(R Z5842 u106 106),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3641,Z7208,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3710,Z7246,(R u65 Z21 65)⟩,⟨Z1121,Z4614,Z1121,Z1121⟩,⟨Z1836,Z5284,Z1836,Z1836⟩,⟨(R u49 Z2590 49),Z5990,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4000 u72 72),Z7645,(R u65 Z232 65)⟩,⟨(R Z1251 u72 72),(R Z4783 u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u103 Z2027 103),(R Z5505 u56 56),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2882,Z6392,Z2882,Z2882⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R Z4186 u78 78),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨Z1413,(R (R Z4888 u72 72) u106 106),Z1413,Z1413⟩,⟨Z2239,Z5608,Z2239,Z2239⟩,⟨Z3183,(R (R Z6823 u52 52) u116 116),Z3183,Z3183⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4450,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1566 29),(R Z5146 u78 78),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2394 45),(R Z5721 u56 56),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3493,Z6987,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,Z7309,(R u1 Z39 1)⟩,⟨Z1147,Z4676,Z1147,Z1147⟩,⟨(R Z1870 u116 116),Z5431,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2731,Z6024,Z2731,Z2731⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R Z4028 u72 72),(R (R Z7712 u52 52) u116 116),(R (R Z299 u72 72) u78 78)⟩,⟨Z1316,(R Z4821 u72 72),Z1316,Z1316⟩,⟨(R u103 Z2064 103),(R Z5528 u56 56),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2965,(R (R Z6546 u52 52) u116 116),Z2965,Z2965⟩⟩,⟨⟨(R Z563 u76 76),(R Z4227 u106 106),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1469 29),(R Z5067 u78 78),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u124 Z2285 124),(R Z5637 u106 106),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u64 Z3274 64),(R (R Z6863 u52 52) u116 116),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z929,(R Z4498 u56 56),Z929,Z929⟩,⟨(R Z1627 u16 16),(R (R Z5173 u78 78) u106 106),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R Z2457 u16 16),(R Z5757 u56 56),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3545,Z7045,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3852,Z7351,(R u65 Z71 65)⟩,⟨Z1173,(R Z4714 u56 56),Z1173,Z1173⟩,⟨Z1947,Z5454,Z1947,Z1947⟩,⟨Z2776,Z6172,Z2776,Z2776⟩⟩,⟨⟨Z354,(R Z4131 u78 78),(R (R Z7757 u52 52) u116 116),Z354⟩,⟨Z1353,(R Z4840 u72 72),Z1353,Z1353⟩,⟨Z2157,Z5553,Z2157,Z2157⟩,⟨(R u124 Z3029 124),(R (R Z6660 u52 52) u116 116),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4330,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1492 93),(R Z5103 u78 78),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2314 109),Z5663,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3352,Z6907,Z3352,Z3352⟩⟩,⟨⟨(R u84 Z1020 84),Z4531,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1724,Z5216,Z1724,Z1724⟩,⟨(R u113 Z2506 113),(R Z5800 u106 106),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3613,(R (R Z7161 u52 52) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3881,Z7512,(R u65 Z118 65)⟩,⟨Z1204,(R (R (R Z4761 u72 72) u78 78) u106 106),Z1204,Z1204⟩,⟨Z1976,(R Z5477 u56 56),Z1976,Z1976⟩,⟨Z2818,Z6238,Z2818,Z2818⟩⟩,⟨⟨(R u65 Z434 65),(R Z4155 u78 78),(R (R Z7819 u52 52) u116 116),(R u65 Z434 65)⟩,⟨Z1380,(R (R Z4861 u72 72) u106 106),Z1380,Z1380⟩,⟨Z2212,Z5580,Z2212,Z2212⟩,⟨(R (R u124 (R Z3099 u116 116) 124) u128 128),Z6753,(R (R u124 (R Z3099 u116 116) 124) u128 128),(R (R u124 (R Z3099 u116 116) 124) u128 128)⟩⟩,⟨⟨(R Z748 u16 16),Z4399,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1509 29),(R Z5125 u78 78),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2332 45),Z5696,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3439,Z6946,Z3439,Z3439⟩⟩,⟨⟨(R u93 Z1076 93),Z4565,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z1797 103),(R Z5254 u56 56),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2527 49),(R (R Z5849 u56 56) u106 106),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3651,Z7217,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R (R Z7251 u52 52) u116 116),(R u65 Z25 65)⟩,⟨Z1133,Z4619,Z1133,Z1133⟩,⟨Z1848,(R Z5296 u106 106),Z1848,Z1848⟩,⟨(R u113 Z2614 113),Z5998,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z261,(R Z4007 u72 72),(R (R Z7661 u52 52) u116 116),Z261⟩,⟨(R u93 Z1281 93),(R Z4803 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2041,Z5511,Z2041,Z2041⟩,⟨(R Z2890 u128 128),(R (R Z6472 u52 52) u116 116),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u12 Z519 12),Z4198,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u12 Z1425 12),(R Z4893 u72 72),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2244,Z5615,Z2244,Z2244⟩,⟨(R Z3207 u128 128),Z6839,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z883,Z4464,Z883,Z883⟩,⟨(R u93 Z1580 93),(R Z5151 u78 78),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5733 u106 106),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3501,(R (R Z7003 u52 52) u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,Z7321,(R u1 Z43 1)⟩,⟨Z1154,Z4686,Z1154,Z1154⟩,⟨(R u109 Z1905 109),Z5437,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2755 u56 56),Z6038,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z308,(R (R Z4034 u56 56) u72 72),Z7733,Z308⟩,⟨Z1324,(R Z4826 u72 72),Z1324,Z1324⟩,⟨Z2073,Z5533,Z2073,Z2073⟩,⟨(R u124 Z2976 124),Z6576,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4238 u56 56),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1474 29),(R Z5089 u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2299 45),(R Z5643 u56 56),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 (R (R Z3289 u56 56) u60 60) 64),(R (R Z6869 u52 52) u116 116),(R u64 (R (R Z3289 u56 56) u60 60) 64),(R u64 (R (R Z3289 u56 56) u60 60) 64)⟩⟩,⟨⟨(R Z958 u20 20),Z4510,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u80 Z1649 80),(R (R Z5179 u56 56) u78 78),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u80 Z2474 80),(R Z5772 u106 106),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3566,Z7058,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3857,(R (R Z7364 u52 52) u116 116),(R u1 Z90 1)⟩,⟨Z1181,(R Z4719 u56 56),Z1181,Z1181⟩,⟨Z1956,(R Z5460 u56 56),Z1956,Z1956⟩,⟨Z2780,Z6189,Z2780,Z2780⟩⟩,⟨⟨Z360,(R Z4138 u78 78),(R (R Z7776 u52 52) u116 116),Z360⟩,⟨Z1357,(R (R Z4845 u56 56) u72 72),Z1357,Z1357⟩,⟨Z2161,Z5558,Z2161,Z2161⟩,⟨(R u124 Z3033 124),Z6714,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4342 u106 106),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1497 93),(R Z5110 u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2318 109),(R Z5668 u56 56),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3382,(R (R Z6911 u52 52) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u84 Z1027 84),(R Z4540 u56 56),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1750,(R Z5228 u106 106),Z1750,Z1750⟩,⟨(R u113 Z2510 113),Z5806,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3617,Z7178,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3889,(R (R Z7533 u52 52) u116 116),(R u65 Z128 65)⟩,⟨(R (R Z1226 u20 20) u56 56),(R (R Z4766 u72 72) u78 78),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨(R u103 Z2008 103),(R Z5489 u106 106),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u103 Z2823 103),Z6262,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4164 u78 78) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1384,(R Z4866 u72 72),Z1384,Z1384⟩,⟨Z2219,Z5587,Z2219,Z2219⟩,⟨(R (R u124 (R Z3103 u116 116) 124) u128 128),Z6757,(R (R u124 (R Z3103 u116 116) 124) u128 128),(R (R u124 (R Z3103 u116 116) 124) u128 128)⟩⟩,⟨⟨(R u80 Z758 80),Z4415,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1530 93),(R Z5129 u78 78),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2336 45),Z5701,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3455,(R (R Z6953 u52 52) u116 116),Z3455,Z3455⟩⟩,⟨⟨Z1091,(R Z4575 u56 56),Z1091,Z1091⟩,⟨(R u103 Z1809 103),Z5259,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2532 49),(R Z5859 u56 56),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3656,Z7229,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3724,Z7265,(R u65 Z29 65)⟩,⟨Z1137,(R (R Z4659 u56 56) u106 106),Z1137,Z1137⟩,⟨Z1855,Z5305,Z1855,Z1855⟩,⟨(R Z2626 u116 116),Z6004,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z267,(R Z4012 u72 72),(R (R Z7676 u52 52) u116 116),Z267⟩,⟨(R u93 Z1293 93),(R (R Z4809 u56 56) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2053 u39 39) u56 56),(R Z5517 u56 56),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u49 Z2895 49),Z6522,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z551,Z4210,Z551,Z551⟩,⟨(R u84 Z1444 84),(R (R Z4899 u56 56) u72 72),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u12 Z2251 12),Z5620,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3237,Z6848,Z3237,Z3237⟩⟩,⟨⟨(R u84 Z920 84),Z4470,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1590 93),(R Z5156 u78 78),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2420 109),(R Z5739 u56 56),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3527,Z7012,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3774,Z7332,(R u65 Z63 65)⟩,⟨Z1160,Z4691,Z1160,Z1160⟩,⟨Z1925,Z5442,Z1925,Z1925⟩,⟨Z2768,Z6072,Z2768,Z2768⟩⟩,⟨⟨(R Z325 u39 39),(R Z4043 u72 72),(R (R Z7742 u52 52) u116 116),(R Z325 u39 39)⟩,⟨Z1332,(R (R Z4831 u72 72) u106 106),Z1332,Z1332⟩,⟨(R u109 Z2121 109),Z5540,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2997 u106 106),(R (R Z6605 u52 52) u116 116),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u12 Z579 12),Z4247,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1484 93),(R Z5093 u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2303 45),Z5652,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3325,Z6884,Z3325,Z3325⟩⟩,⟨⟨(R u84 Z967 84),Z4516,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5185 u78 78),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2490 49),Z5778,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3574,(R (R Z7089 u52 52) u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3873,(R (R Z7377 u52 52) u116 116),(R u1 Z100 1)⟩,⟨Z1195,Z4732,Z1195,Z1195⟩,⟨Z1966,(R Z5466 u106 106),Z1966,Z1966⟩,⟨Z2784,Z6202,Z2784,Z2784⟩⟩,⟨⟨Z369,(R Z4146 u78 78),(R (R Z7785 u52 52) u116 116),Z369⟩,⟨Z1362,(R Z4850 u72 72),Z1362,Z1362⟩,⟨Z2198,(R Z5570 u106 106),Z2198,Z2198⟩,⟨Z3038,Z6724,Z3038,Z3038⟩⟩,⟨⟨(R Z693 u16 16),Z4364,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1501 29),(R Z5115 u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2322 109),Z5674,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3394,Z6915,Z3394,Z3394⟩⟩,⟨⟨(R (R u84 Z1037 84) u116 116),Z4550,(R (R u84 Z1037 84) u116 116),(R (R u84 Z1037 84) u116 116)⟩,⟨(R Z1762 u106 106),Z5241,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2514 113),(R Z5813 u56 56),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3632,Z7185,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z3980 u72 72) u78 78),(R (R Z7555 u52 52) u116 116),(R u12 Z159 12)⟩,⟨Z1231,(R Z4771 u72 72),Z1231,Z1231⟩,⟨(R u103 Z2013 103),Z5494,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u103 Z2830 103),Z6350,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u12 Z471 12),(R Z4171 u78 78),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1402,(R Z4871 u72 72),Z1402,Z1402⟩,⟨Z2225,(R Z5594 u56 56),Z2225,Z2225⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6768,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),Z4422,(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R Z1552 u78 78),(R (R Z5134 u56 56) u78 78),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2357 109),(R Z5710 u106 106),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3462,Z6975,Z3462,Z3462⟩⟩,⟨⟨Z1107,Z4584,Z1107,Z1107⟩,⟨Z1820,Z5271,Z1820,Z1820⟩,⟨(R u113 Z2556 113),Z5868,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3675,Z7233,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3691,Z7241,(R u1 Z18 1)⟩,⟨Z1118,(R Z4596 u106 106),Z1118,Z1118⟩,⟨Z1829,Z5279,Z1829,Z1829⟩,⟨(R u49 Z2587 49),Z5976,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z3992 u72 72),Z7635,(R u1 Z195 1)⟩,⟨(R u84 Z1240 84),(R Z4778 u72 72),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u103 Z2024 103),Z5501,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2869,(R (R Z6378 u52 52) u116 116),Z2869,Z2869⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R Z4182 u78 78),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨Z1410,(R (R Z4884 u72 72) u106 106),Z1410,Z1410⟩,⟨Z2236,(R Z5604 u56 56),Z2236,Z2236⟩,⟨(R u64 Z3169 64),Z6818,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4442 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1557 29),(R (R Z5141 u78 78) u106 106),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2383 45),Z5716,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3488,Z6984,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z35,Z3741,(R (R Z7281 u52 52) u116 116),Z35⟩,⟨Z1144,(R Z4670 u106 106),Z1144,Z1144⟩,⟨(R Z1867 u116 116),(R Z5427 u56 56),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u113 Z2714 113),Z6012,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4022 u72 72) u106 106),(R (R Z7699 u52 52) u116 116),(R Z296 u72 72)⟩,⟨Z1310,(R Z4817 u72 72),Z1310,Z1310⟩,⟨(R u103 Z2059 103),(R Z5525 u106 106),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u113 Z2934 113),Z6542,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z560 u76 76),Z4218,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u124 (R u84 Z1454 84) 124),(R Z5063 u78 78),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨Z2273,(R Z5633 u106 106),Z2273,Z2273⟩,⟨Z3263,(R (R Z6857 u52 52) u116 116),Z3263,Z3263⟩⟩,⟨⟨(R u84 Z925 84),(R Z4487 u106 106),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1595 93),(R Z5163 u78 78),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2435,(R Z5749 u56 56),Z2435,Z2435⟩,⟨Z3538,(R (R Z7022 u52 52) u116 116),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3845,Z7345,(R u65 Z68 65)⟩,⟨Z1170,(R Z4696 u56 56),Z1170,Z1170⟩,⟨Z1943,(R Z5450 u56 56),Z1943,Z1943⟩,⟨Z2773,Z6128,Z2773,Z2773⟩⟩,⟨⟨(R u103 Z344 103),(R Z4122 u78 78),(R (R Z7754 u52 52) u116 116),(R u103 Z344 103)⟩,⟨Z1345,(R Z4837 u72 72),Z1345,Z1345⟩,⟨Z2151,(R Z5547 u56 56),Z2151,Z2151⟩,⟨(R Z3023 u60 60),(R (R Z6632 u52 52) u116 116),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4318,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1489 93),(R Z5100 u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2310 45),(R Z5659 u56 56),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3339,Z6903,Z3339,Z3339⟩⟩,⟨⟨(R u84 Z1016 84),(R Z4526 u106 106),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5212,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2500 49),(R Z5796 u106 106),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3593,Z7145,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3878,(R (R Z7495 u52 52) u116 116),(R u65 Z115 65)⟩,⟨Z1200,(R (R Z4757 u72 72) u78 78),Z1200,Z1200⟩,⟨Z1973,(R Z5474 u106 106),Z1973,Z1973⟩,⟨(R (R Z2812 u39 39) u56 56),(R (R Z6210 u52 52) u116 116),(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4151 u78 78),(R (R Z7805 u52 52) u116 116),(R Z379 u16 16)⟩,⟨Z1370,(R Z4857 u72 72),Z1370,Z1370⟩,⟨Z2209,Z5576,Z2209,Z2209⟩,⟨(R u124 Z3082 124),(R (R Z6742 u52 52) u116 116),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z745 u16 16),Z4374,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1506 29),(R Z5121 u78 78),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2329,(R Z5691 u106 106),Z2329,Z2329⟩,⟨Z3433,Z6924,Z3433,Z3433⟩⟩,⟨⟨Z1042,(R Z4562 u106 106),Z1042,Z1042⟩,⟨Z1789,Z5248,Z1789,Z1789⟩,⟨(R u113 Z2519 113),(R (R Z5843 u56 56) u106 106),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3642,(R (R Z7209 u52 52) u116 116),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3712,Z7248,(R u65 Z22 65)⟩,⟨Z1122,Z4615,Z1122,Z1122⟩,⟨Z1840,(R Z5292 u106 106),Z1840,Z1840⟩,⟨(R u49 Z2591 49),Z5992,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z244,(R Z4002 u72 72),(R (R Z7646 u52 52) u116 116),Z244⟩,⟨Z1254,(R Z4800 u72 72),Z1254,Z1254⟩,⟨(R u103 Z2028 103),Z5508,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R (R Z2887 u116 116) u128 128),Z6406,(R (R Z2887 u116 116) u128 128),(R (R Z2887 u116 116) u128 128)⟩⟩,⟨⟨Z512,(R Z4187 u78 78),Z512,Z512⟩,⟨Z1414,(R Z4889 u72 72),Z1414,Z1414⟩,⟨Z2240,(R Z5610 u106 106),Z2240,Z2240⟩,⟨Z3201,Z6831,Z3201,Z3201⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4454 u56 56),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1567 29),(R Z5147 u78 78),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2395 45),Z5723,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3495,Z6993,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,Z7311,(R u1 Z40 1)⟩,⟨Z1148,(R Z4678 u56 56),Z1148,Z1148⟩,⟨Z1871,Z5433,Z1871,Z1871⟩,⟨Z2734,Z6030,Z2734,Z2734⟩⟩,⟨⟨Z300,(R Z4030 u72 72),Z7715,Z300⟩,⟨Z1321,(R (R Z4822 u56 56) u72 72),Z1321,Z1321⟩,⟨Z2067,Z5530,Z2067,Z2067⟩,⟨(R Z2968 u60 60),(R (R Z6548 u52 52) u116 116),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z564,Z4230,Z564,Z564⟩,⟨(R u29 Z1470 29),(R (R Z5069 u56 56) u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5639 u56 56),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u64 Z3280 64),Z6864,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z934,(R Z4499 u56 56),Z934,Z934⟩,⟨(R u80 Z1638 80),(R (R (R Z5174 u56 56) u78 78) u106 106),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u80 Z2468 80),Z5759,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3547,(R (R Z7047 u52 52) u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z87,Z3853,Z7354,Z87⟩,⟨Z1174,(R Z4715 u56 56),Z1174,Z1174⟩,⟨Z1948,Z5455,Z1948,Z1948⟩,⟨Z2777,Z6180,Z2777,Z2777⟩⟩,⟨⟨Z356,(R Z4132 u78 78),Z7769,Z356⟩,⟨Z1354,(R (R Z4842 u72 72) u106 106),Z1354,Z1354⟩,⟨Z2158,Z5554,Z2158,Z2158⟩,⟨(R u124 Z3030 124),(R (R Z6664 u52 52) u116 116),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4332,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1493 93),(R Z5104 u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2315 109),(R Z5665 u106 106),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3357,Z6908,Z3357,Z3357⟩⟩,⟨⟨(R u84 Z1021 84),Z4534,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1733,(R Z5218 u56 56),Z1733,Z1733⟩,⟨(R u113 Z2507 113),(R Z5801 u106 106),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3614,Z7175,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3882,(R (R Z7516 u52 52) u116 116),(R u65 Z125 65)⟩,⟨Z1209,(R (R Z4762 u72 72) u78 78),Z1209,Z1209⟩,⟨(R u103 Z2004 103),Z5479,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u103 Z2819 103),Z6250,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4156 u78 78),(R (R Z7821 u52 52) u116 116),(R u65 Z440 65)⟩,⟨Z1381,(R Z4862 u72 72),Z1381,Z1381⟩,⟨Z2213,(R Z5582 u56 56),Z2213,Z2213⟩,⟨(R (R u124 (R Z3100 u116 116) 124) u128 128),Z6754,(R (R u124 (R Z3100 u116 116) 124) u128 128),(R (R u124 (R Z3100 u116 116) 124) u128 128)⟩⟩,⟨⟨(R u80 Z755 80),Z4402,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1510 29),(R Z5126 u78 78),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2333 45),Z5697,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3451,Z6947,Z3451,Z3451⟩⟩,⟨⟨(R u93 Z1077 93),Z4566,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z1798 103),Z5256,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2529 49),(R Z5853 u56 56),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3652,Z7220,Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3718,Z7255,(R u65 Z26 65)⟩,⟨Z1134,Z4620,Z1134,Z1134⟩,⟨Z1849,(R Z5297 u106 106),Z1849,Z1849⟩,⟨(R u113 Z2615 113),Z6000,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z262,(R Z4008 u72 72),Z7662,Z262⟩,⟨(R u93 Z1286 93),(R (R Z4806 u72 72) u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2043,Z5512,Z2043,Z2043⟩,⟨(R (R Z2891 u116 116) u128 128),Z6481,(R (R Z2891 u116 116) u128 128),(R (R Z2891 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z522 12),Z4202,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1440,(R (R Z4894 u56 56) u72 72),Z1440,Z1440⟩,⟨(R u12 Z2246 12),Z5616,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z3208 u128 128),Z6840,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z904 u20 20),Z4466,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1581 93),(R Z5152 u78 78),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2411 109),(R (R Z5734 u56 56) u106 106),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3503,Z7009,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3764,Z7324,(R u1 Z44 1)⟩,⟨Z1155,Z4687,Z1155,Z1155⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5438,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2762,Z6059,Z2762,Z2762⟩⟩,⟨⟨(R Z322 u39 39),(R (R Z4035 u56 56) u72 72),Z7734,(R Z322 u39 39)⟩,⟨Z1327,(R Z4827 u72 72),Z1327,Z1327⟩,⟨(R Z2082 u72 72),(R Z5535 u106 106),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u124 Z2983 124),(R (R Z6577 u52 52) u116 116),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4239 u56 56),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1476 29),(R Z5090 u78 78),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2300 45),Z5645,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3317,(R (R Z6870 u52 52) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R Z959 u20 20),Z4511,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1654 u128 128),(R Z5181 u78 78),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u80 Z2476 80),(R Z5773 u106 106),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3569,Z7060,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3861,Z7370,(R u1 Z91 1)⟩,⟨Z1184,(R Z4720 u56 56),Z1184,Z1184⟩,⟨Z1957,Z5462,Z1957,Z1957⟩,⟨Z2781,Z6190,Z2781,Z2781⟩⟩,⟨⟨Z363,(R Z4139 u78 78),Z7777,Z363⟩,⟨Z1358,(R Z4847 u72 72),Z1358,Z1358⟩,⟨Z2162,(R Z5566 u106 106),Z2162,Z2162⟩,⟨(R u124 Z3034 124),Z6715,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4343 u106 106),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1498 93),(R (R Z5111 u56 56) u78 78),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2319 109),Z5670,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3384,Z6912,Z3384,Z3384⟩⟩,⟨⟨(R u84 Z1029 84),Z4546,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1759 u106 106),Z5229,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2511 113),(R Z5807 u56 56),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3618,Z7180,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3890,(R (R Z7540 u52 52) u116 116),(R u65 Z129 65)⟩,⟨(R (R Z1227 u20 20) u56 56),(R (R Z4767 u72 72) u78 78),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨(R u103 Z2009 103),(R (R Z5490 u56 56) u106 106),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u103 Z2827 103),Z6264,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4166 u78 78),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1385,(R Z4867 u72 72),Z1385,Z1385⟩,⟨Z2220,Z5588,Z2220,Z2220⟩,⟨(R (R u124 (R Z3104 u116 116) 124) u128 128),(R (R Z6758 u52 52) u116 116),(R (R u124 (R Z3104 u116 116) 124) u128 128),(R (R u124 (R Z3104 u116 116) 124) u128 128)⟩⟩,⟨⟨Z776,Z4416,Z776,Z776⟩,⟨(R u93 Z1531 93),(R (R Z5131 u78 78) u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2337 45),(R Z5703 u56 56),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3456,Z6960,Z3456,Z3456⟩⟩,⟨⟨Z1095,(R Z4576 u56 56),Z1095,Z1095⟩,⟨Z1815,(R Z5261 u106 106),Z1815,Z1815⟩,⟨(R u113 Z2553 113),Z5862,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3671,Z7230,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3733,(R (R Z7266 u52 52) u116 116),(R u65 Z30 65)⟩,⟨Z1140,(R (R Z4660 u56 56) u106 106),Z1140,Z1140⟩,⟨Z1857,(R Z5308 u56 56),Z1857,Z1857⟩,⟨(R u49 Z2682 49),(R (R Z6005 u52 52) u116 116),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z270,(R Z4013 u72 72),Z7689,Z270⟩,⟨(R u93 Z1299 93),(R Z4811 u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2054 u39 39) u56 56),Z5519,(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨(R u113 Z2921 113),Z6524,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z555,Z4211,Z555,Z555⟩,⟨(R u124 Z1446 124),(R (R Z4900 u56 56) u72 72),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2253,(R Z5621 u56 56),Z2253,Z2253⟩,⟨(R Z3258 u128 128),Z6849,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u84 Z921 84),Z4471,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1591 93),(R (R Z5158 u78 78) u106 106),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2421 109),Z5741,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3528,Z7013,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3813,Z7333,(R u65 Z64 65)⟩,⟨Z1161,Z4692,Z1161,Z1161⟩,⟨Z1927,Z5444,Z1927,Z1927⟩,⟨Z2769,Z6073,Z2769,Z2769⟩⟩,⟨⟨Z340,(R Z4044 u72 72),Z7743,Z340⟩,⟨Z1333,(R Z4832 u72 72),Z1333,Z1333⟩,⟨(R u109 Z2122 109),Z5541,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2999,(R (R Z6607 u52 52) u116 116),Z2999,Z2999⟩⟩,⟨⟨(R u12 Z580 12),Z4248,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1485 93),(R (R Z5095 u78 78) u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2304 45),Z5653,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3326,Z6889,Z3326,Z3326⟩⟩,⟨⟨(R u84 Z970 84),Z4518,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5186 u78 78),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2493 49),Z5782,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3575,Z7110,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3874,(R (R Z7383 u52 52) u116 116),(R u1 Z101 1)⟩,⟨Z1196,(R (R Z4751 u72 72) u78 78),Z1196,Z1196⟩,⟨Z1967,Z5467,Z1967,Z1967⟩,⟨Z2785,Z6204,Z2785,Z2785⟩⟩,⟨⟨Z372,(R Z4147 u78 78),(R (R Z7797 u52 52) u116 116),Z372⟩,⟨Z1363,(R (R Z4852 u72 72) u106 106),Z1363,Z1363⟩,⟨Z2199,(R Z5571 u106 106),Z2199,Z2199⟩,⟨Z3043,Z6731,Z3043,Z3043⟩⟩,⟨⟨(R Z694 u16 16),Z4366,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1502 29),(R Z5116 u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2323 109),(R Z5676 u56 56),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3395,Z6920,Z3395,Z3395⟩⟩,⟨⟨(R (R u84 Z1038 84) u116 116),Z4551,(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨(R Z1763 u106 106),(R Z5243 u56 56),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2515 113),Z5816,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3633,Z7186,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z3982 u72 72),Z7590,(R Z164 u20 20)⟩,⟨(R u84 Z1232 84),(R Z4772 u72 72),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u103 Z2015 103),(R Z5495 u56 56),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2831,Z6353,Z2831,Z2831⟩⟩,⟨⟨(R u12 Z472 12),(R Z4172 u78 78),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1406,(R (R Z4872 u56 56) u72 72),Z1406,Z1406⟩,⟨Z2229,Z5598,Z2229,Z2229⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6771,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4426,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨Z1553,(R Z5136 u78 78),Z1553,Z1553⟩,⟨(R u109 Z2358 109),Z5711,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3463,(R (R Z6976 u52 52) u116 116),Z3463,Z3463⟩⟩,⟨⟨Z1108,Z4587,Z1108,Z1108⟩,⟨Z1822,(R Z5273 u56 56),Z1822,Z1822⟩,⟨(R u113 Z2557 113),(R Z5871 u56 56),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3677,Z7234,Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3707,(R (R Z7242 u52 52) u116 116),(R u65 Z19 65)⟩,⟨Z1119,(R Z4606 u56 56),Z1119,Z1119⟩,⟨Z1831,(R Z5281 u56 56),Z1831,Z1831⟩,⟨(R u49 Z2588 49),Z5980,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z3998 u72 72),Z7636,(R u65 Z221 65)⟩,⟨Z1242,(R (R Z4780 u56 56) u72 72),Z1242,Z1242⟩,⟨(R u103 Z2025 103),Z5502,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2870,(R (R Z6379 u52 52) u116 116),Z2870,Z2870⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R Z4183 u78 78),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨Z1411,(R (R (R Z4885 u56 56) u72 72) u106 106),Z1411,Z1411⟩,⟨Z2237,Z5606,Z2237,Z2237⟩,⟨(R u64 Z3170 64),Z6821,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4443 u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1564 29),(R Z5142 u78 78),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2385 45),(R Z5718 u106 106),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3489,Z6985,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,Z7307,(R u1 Z36 1)⟩,⟨Z1145,(R Z4671 u106 106),Z1145,Z1145⟩,⟨(R Z1868 u116 116),Z5429,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u113 Z2719 113),Z6018,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R Z4023 u72 72) u106 106),(R (R Z7706 u52 52) u116 116),(R (R Z297 u72 72) u78 78)⟩,⟨Z1311,(R (R Z4819 u72 72) u106 106),Z1311,Z1311⟩,⟨(R u103 Z2061 103),Z5526,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2942,Z6544,Z2942,Z2942⟩⟩,⟨⟨(R Z561 u76 76),Z4219,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u124 (R u84 Z1457 84) 124),(R Z5064 u78 78),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u124 Z2274 124),(R (R Z5634 u56 56) u106 106),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u64 Z3267 64),Z6858,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z927,Z4490,Z927,Z927⟩,⟨Z1606,(R Z5164 u78 78),Z1606,Z1606⟩,⟨(R u64 Z2441 64),(R Z5754 u106 106),(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨Z3540,Z7041,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3847,Z7346,(R u65 Z69 65)⟩,⟨Z1171,Z4702,Z1171,Z1171⟩,⟨Z1945,Z5452,Z1945,Z1945⟩,⟨Z2774,(R (R Z6148 u52 52) u116 116),Z2774,Z2774⟩⟩,⟨⟨(R u103 Z346 103),(R Z4123 u78 78),(R (R Z7755 u52 52) u116 116),(R u103 Z346 103)⟩,⟨Z1350,(R Z4838 u72 72),Z1350,Z1350⟩,⟨Z2152,Z5549,Z2152,Z2152⟩,⟨(R u124 Z3026 124),(R (R Z6654 u52 52) u116 116),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4326,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1490 93),(R Z5101 u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2312 45),Z5661,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3341,Z6905,Z3341,Z3341⟩⟩,⟨⟨(R u84 Z1017 84),(R Z4527 u106 106),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1712,Z5213,Z1712,Z1712⟩,⟨(R u49 Z2502 49),(R Z5797 u106 106),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3594,(R (R Z7146 u52 52) u116 116),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3879,Z7501,(R u65 Z116 65)⟩,⟨Z1201,(R (R Z4758 u72 72) u78 78),Z1201,Z1201⟩,⟨Z1974,Z5475,Z1974,Z1974⟩,⟨Z2815,(R (R Z6212 u52 52) u116 116),Z2815,Z2815⟩⟩,⟨⟨Z406,(R Z4152 u78 78),(R (R Z7806 u52 52) u116 116),Z406⟩,⟨Z1374,(R Z4858 u72 72),Z1374,Z1374⟩,⟨Z2210,(R Z5577 u56 56),Z2210,Z2210⟩,⟨(R u124 Z3088 124),Z6748,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R Z746 u16 16),Z4378,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1507 29),(R Z5122 u78 78),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2330 45),(R Z5692 u106 106),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3434,Z6925,Z3434,Z3434⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4563 u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1791 u39 39),Z5249,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2521 113),(R Z5845 u106 106),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3645,Z7211,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3713,Z7249,(R u65 Z23 65)⟩,⟨Z1124,Z4616,Z1124,Z1124⟩,⟨Z1845,(R Z5293 u106 106),Z1845,Z1845⟩,⟨(R u113 Z2612 113),Z5994,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z247,(R Z4003 u72 72),Z7650,Z247⟩,⟨(R u29 Z1255 29),(R Z4801 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2029 103),Z5509,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R (R Z2888 u116 116) u128 128),(R (R Z6428 u52 52) u116 116),(R (R Z2888 u116 116) u128 128),(R (R Z2888 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z516 12),(R Z4188 u78 78),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u12 Z1416 12),(R (R Z4890 u56 56) u72 72),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2242,Z5611,Z2242,Z2242⟩,⟨(R Z3205 u128 128),Z6832,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4456 u56 56),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1568 29),(R Z5148 u78 78),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2398 45),Z5724,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3498,Z6994,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3761,(R (R Z7314 u52 52) u116 116),(R u1 Z41 1)⟩,⟨Z1149,(R Z4679 u56 56),Z1149,Z1149⟩,⟨(R u45 Z1879 45),Z5434,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2752,Z6034,Z2752,Z2752⟩⟩,⟨⟨Z303,(R Z4031 u72 72),(R (R Z7718 u52 52) u116 116),Z303⟩,⟨Z1322,(R Z4824 u72 72),Z1322,Z1322⟩,⟨Z2068,Z5531,Z2068,Z2068⟩,⟨(R Z2970 u60 60),Z6573,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u12 Z567 12),Z4231,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1472 29),(R Z5072 u78 78),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2297 45),Z5641,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u64 (R (R Z3285 u56 56) u60 60) 64),Z6865,(R u64 (R (R Z3285 u56 56) u60 60) 64),(R u64 (R (R Z3285 u56 56) u60 60) 64)⟩⟩,⟨⟨Z936,(R Z4500 u56 56),Z936,Z936⟩,⟨(R u80 Z1640 80),(R (R Z5176 u78 78) u106 106),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u80 Z2470 80),Z5760,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3563,Z7055,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z88,Z3854,(R (R Z7356 u52 52) u116 116),Z88⟩,⟨Z1175,(R Z4716 u56 56),Z1175,Z1175⟩,⟨Z1949,(R Z5457 u106 106),Z1949,Z1949⟩,⟨Z2778,Z6182,Z2778,Z2778⟩⟩,⟨⟨Z357,(R Z4134 u78 78),(R (R Z7770 u52 52) u116 116),Z357⟩,⟨Z1355,(R Z4843 u72 72),Z1355,Z1355⟩,⟨Z2159,(R Z5555 u56 56),Z2159,Z2159⟩,⟨(R u124 Z3031 124),(R (R Z6668 u52 52) u116 116),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4334,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1494 93),(R Z5105 u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2316 109),Z5666,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3359,Z6909,Z3359,Z3359⟩⟩,⟨⟨(R u84 Z1023 84),(R Z4538 u56 56),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1735,Z5221,Z1735,Z1735⟩,⟨(R u113 Z2508 113),(R Z5803 u56 56),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3615,Z7176,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3883,Z7520,(R u65 Z126 65)⟩,⟨Z1215,(R (R Z4763 u72 72) u78 78),Z1215,Z1215⟩,⟨(R u103 Z2006 103),Z5480,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u103 Z2821 103),Z6251,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4162 u78 78) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1382,(R Z4863 u72 72),Z1382,Z1382⟩,⟨Z2215,(R Z5583 u56 56),Z2215,Z2215⟩,⟨(R (R u124 Z3101 124) u128 128),Z6755,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R u80 Z756 80),(R Z4406 u56 56),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1527 93),(R Z5127 u78 78),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2334 45),(R Z5698 u56 56),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3452,Z6948,Z3452,Z3452⟩⟩,⟨⟨(R u93 Z1082 93),Z4567,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1799,Z5257,Z1799,Z1799⟩,⟨(R u49 Z2530 49),Z5855,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3653,Z7227,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3719,Z7257,(R u65 Z27 65)⟩,⟨Z1135,(R Z4651 u106 106),Z1135,Z1135⟩,⟨Z1851,(R Z5299 u56 56),Z1851,Z1851⟩,⟨(R u113 Z2616 113),Z6001,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z263,(R Z4010 u72 72),(R (R Z7667 u52 52) u116 116),Z263⟩,⟨(R u93 Z1287 93),(R Z4807 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2045,(R Z5514 u106 106),Z2045,Z2045⟩,⟨(R (R Z2892 u116 116) u128 128),Z6506,(R (R Z2892 u116 116) u128 128),(R (R Z2892 u116 116) u128 128)⟩⟩,⟨⟨Z531,Z4203,Z531,Z531⟩,⟨(R u84 Z1441 84),(R Z4896 u72 72),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2247,(R Z5618 u106 106),Z2247,Z2247⟩,⟨Z3211,Z6841,Z3211,Z3211⟩⟩,⟨⟨(R Z906 u20 20),Z4467,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1582 93),(R (R Z5153 u56 56) u78 78),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2412 109),(R Z5736 u106 106),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3505,(R (R Z7010 u52 52) u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3767,Z7325,(R u1 Z45 1)⟩,⟨Z1156,Z4688,Z1156,Z1156⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5439 u56 56),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2763,Z6061,Z2763,Z2763⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4036 u56 56) u72 72),(R (R Z7735 u52 52) u116 116),(R Z323 u39 39)⟩,⟨Z1328,(R Z4828 u72 72),Z1328,Z1328⟩,⟨Z2083,Z5536,Z2083,Z2083⟩,⟨(R u124 Z2985 124),(R (R Z6578 u52 52) u116 116),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u12 Z574 12),(R Z4240 u56 56),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1477 29),(R Z5091 u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2301 45),(R Z5648 u56 56),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3319,(R (R Z6871 u52 52) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R Z960 u20 20),Z4514,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5182 u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u80 Z2479 80),(R Z5775 u56 56),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3570,Z7061,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3866,(R (R Z7371 u52 52) u116 116),(R u1 Z92 1)⟩,⟨Z1190,Z4730,Z1190,Z1190⟩,⟨Z1962,Z5463,Z1962,Z1962⟩,⟨Z2782,Z6191,Z2782,Z2782⟩⟩,⟨⟨Z365,(R Z4142 u78 78),(R (R Z7782 u52 52) u116 116),Z365⟩,⟨Z1359,(R Z4848 u72 72),Z1359,Z1359⟩,⟨Z2189,(R Z5567 u106 106),Z2189,Z2189⟩,⟨(R u124 Z3035 124),Z6719,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z688,(R Z4354 u56 56),Z688,Z688⟩,⟨(R u93 Z1499 93),(R Z5113 u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2320 109),Z5671,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3385,Z6913,Z3385,Z3385⟩⟩,⟨⟨(R u84 Z1032 84),Z4547,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z1760 u106 106),(R Z5231 u56 56),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2512 113),Z5809,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3619,Z7181,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3978 u72 72) u78 78),(R (R Z7546 u52 52) u116 116),(R u65 Z130 65)⟩,⟨(R u84 Z1228 84),(R Z4769 u72 72),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u103 Z2010 103),(R Z5492 u106 106),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2828,(R (R Z6270 u52 52) u116 116),Z2828,Z2828⟩⟩,⟨⟨Z459,(R Z4167 u78 78),Z459,Z459⟩,⟨Z1396,(R (R Z4869 u72 72) u106 106),Z1396,Z1396⟩,⟨Z2223,Z5589,Z2223,Z2223⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6762,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 Z813 80),Z4418,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1533 93),(R Z5132 u78 78),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2338 45),(R Z5704 u56 56),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3458,Z6971,Z3458,Z3458⟩⟩,⟨⟨Z1096,Z4582,Z1096,Z1096⟩,⟨Z1818,Z5268,Z1818,Z1818⟩,⟨(R u113 Z2554 113),(R Z5864 u56 56),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3672,Z7231,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3735,(R (R Z7272 u52 52) u116 116),(R u65 Z31 65)⟩,⟨Z1141,(R Z4666 u106 106),Z1141,Z1141⟩,⟨Z1859,(R Z5309 u56 56),Z1859,Z1859⟩,⟨(R u49 Z2693 49),(R (R Z6006 u52 52) u116 116),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z292,(R Z4014 u72 72),Z7690,Z292⟩,⟨Z1304,(R Z4812 u72 72),Z1304,Z1304⟩,⟨(R (R Z2055 u39 39) u56 56),Z5520,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u113 Z2927 113),Z6526,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z556,Z4214,Z556,Z556⟩,⟨(R u124 (R u84 Z1448 84) 124),(R Z4903 u72 72),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u12 Z2255 12),Z5623,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z3259 u128 128),(R (R Z6850 u52 52) u116 116),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u84 Z922 84),Z4474,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1592 93),(R Z5159 u78 78),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5742,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3531,Z7014,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3821,Z7336,(R u65 Z65 65)⟩,⟨Z1166,(R Z4693 u56 56),Z1166,Z1166⟩,⟨Z1936,Z5445,Z1936,Z1936⟩,⟨Z2770,(R (R Z6078 u52 52) u116 116),Z2770,Z2770⟩⟩,⟨⟨(R u103 Z341 103),(R Z4046 u72 72),(R (R Z7748 u52 52) u116 116),(R u103 Z341 103)⟩,⟨Z1337,(R Z4833 u72 72),Z1337,Z1337⟩,⟨(R u109 Z2128 109),(R Z5544 u106 106),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3017,(R (R Z6608 u52 52) u116 116),Z3017,Z3017⟩⟩,⟨⟨(R u12 Z581 12),Z4250,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1486 93),(R Z5096 u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2306 45),Z5654,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3327,Z6890,Z3327,Z3327⟩⟩,⟨⟨(R u84 Z971 84),Z4519,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5188 u56 56) u78 78),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2495 49),(R Z5784 u56 56),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3578,Z7129,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3875,(R (R Z7384 u52 52) u116 116),(R u1 Z102 1)⟩,⟨Z1197,(R (R Z4753 u72 72) u78 78),Z1197,Z1197⟩,⟨Z1969,(R Z5469 u56 56),Z1969,Z1969⟩,⟨Z2786,Z6205,Z2786,Z2786⟩⟩,⟨⟨(R Z374 u16 16),(R Z4148 u78 78),Z7798,(R Z374 u16 16)⟩,⟨Z1364,(R Z4853 u72 72),Z1364,Z1364⟩,⟨Z2205,Z5572,Z2205,Z2205⟩,⟨Z3044,Z6732,Z3044,Z3044⟩⟩,⟨⟨(R Z695 u16 16),Z4367,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1503 29),(R Z5117 u78 78),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2325 109),Z5678,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3397,Z6921,Z3397,Z3397⟩⟩,⟨⟨(R (R u84 Z1039 84) u116 116),Z4552,(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨Z1765,Z5245,Z1765,Z1765⟩,⟨(R u113 Z2516 113),(R (R Z5839 u56 56) u106 106),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3637,Z7202,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z3983 u72 72),(R (R Z7591 u52 52) u116 116),(R u84 Z177 84)⟩,⟨(R u84 Z1234 84),(R Z4774 u72 72),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u103 Z2016 103),Z5497,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2832 103),Z6358,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4174 u56 56) u78 78),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1407,(R Z4874 u72 72),Z1407,Z1407⟩,⟨Z2230,Z5599,Z2230,Z2230⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6772,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z4430,(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u29 Z1554 29),(R Z5137 u78 78),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2363 109),Z5712,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3464,Z6977,Z3464,Z3464⟩⟩,⟨⟨Z1114,Z4588,Z1114,Z1114⟩,⟨Z1823,Z5275,Z1823,Z1823⟩,⟨(R u113 Z2558 113),Z5964,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3679,Z7235,Z3679,Z3679⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3708,Z7245,(R u65 Z20 65)⟩,⟨Z1120,(R Z4608 u56 56),Z1120,Z1120⟩,⟨Z1833,Z5283,Z1833,Z1833⟩,⟨(R u49 Z2589 49),Z5981,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z3999 u72 72),Z7638,(R u65 Z227 65)⟩,⟨(R u84 Z1245 84),(R Z4782 u72 72),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u103 Z2026 103),(R Z5504 u56 56),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2876,(R (R Z6380 u52 52) u116 116),Z2876,Z2876⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4184 u78 78),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1412,(R (R Z4887 u72 72) u106 106),Z1412,Z1412⟩,⟨Z2238,Z5607,Z2238,Z2238⟩,⟨(R u64 Z3171 64),Z6822,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4446,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1565 29),(R (R Z5144 u56 56) u78 78),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2386 45),Z5719,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3491,(R (R Z6986 u52 52) u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3758,Z7308,(R u1 Z37 1)⟩,⟨Z1146,(R Z4672 u106 106),Z1146,Z1146⟩,⟨(R Z1869 u116 116),Z5430,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2720 113),Z6020,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4027 u72 72),Z7707,(R Z298 u78 78)⟩,⟨Z1315,(R Z4820 u72 72),Z1315,Z1315⟩,⟨(R u103 Z2062 103),Z5527,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2946,(R (R Z6545 u52 52) u116 116),Z2946,Z2946⟩⟩,⟨⟨(R Z562 u76 76),(R Z4226 u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1468 29),(R (R Z5066 u78 78) u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u124 Z2276 124),(R Z5636 u106 106),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u64 Z3268 64),Z6860,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z928,Z4491,Z928,Z928⟩,⟨(R u64 Z1624 64),(R (R Z5172 u78 78) u106 106),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u64 Z2452 64),Z5755,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3542,Z7042,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3848,(R (R Z7347 u52 52) u116 116),(R u65 Z70 65)⟩,⟨Z1172,Z4706,Z1172,Z1172⟩,⟨Z1946,Z5453,Z1946,Z1946⟩,⟨Z2775,Z6170,Z2775,Z2775⟩⟩,⟨⟨(R Z347 u72 72),(R Z4130 u78 78),(R (R Z7756 u52 52) u116 116),(R Z347 u72 72)⟩,⟨Z1352,(R Z4839 u72 72),Z1352,Z1352⟩,⟨Z2156,Z5550,Z2156,Z2156⟩,⟨(R u124 Z3028 124),(R (R Z6656 u52 52) u116 116),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4327,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1491 93),(R Z5102 u78 78),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2313 109),Z5662,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3351,Z6906,Z3351,Z3351⟩⟩,⟨⟨(R u84 Z1018 84),Z4530,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1723,(R Z5215 u106 106),Z1723,Z1723⟩,⟨(R u49 Z2505 49),(R (R Z5798 u56 56) u106 106),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3595,(R (R Z7152 u52 52) u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3880,(R (R Z7506 u52 52) u116 116),(R u65 Z117 65)⟩,⟨Z1203,(R (R Z4759 u72 72) u78 78),Z1203,Z1203⟩,⟨Z1975,Z5476,Z1975,Z1975⟩,⟨(R u103 Z2816 103),Z6224,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4154 u78 78),(R (R Z7818 u52 52) u116 116),(R u1 Z408 1)⟩,⟨Z1375,(R Z4859 u72 72),Z1375,Z1375⟩,⟨Z2211,Z5579,Z2211,Z2211⟩,⟨(R u124 Z3094 124),Z6752,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z747 u16 16),Z4384,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1508 29),(R (R Z5123 u56 56) u78 78),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2331 45),(R Z5694 u56 56),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3437,Z6927,Z3437,Z3437⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4564 u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z1796 103),(R Z5251 u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2522,(R (R Z5848 u56 56) u106 106),Z2522,Z2522⟩,⟨Z3649,Z7216,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3715,Z7250,(R u65 Z24 65)⟩,⟨Z1125,Z4618,Z1125,Z1125⟩,⟨Z1846,(R (R Z5294 u56 56) u106 106),Z1846,Z1846⟩,⟨(R u113 Z2613 113),Z5996,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z251,(R Z4006 u72 72),(R (R Z7654 u52 52) u116 116),Z251⟩,⟨(R u29 Z1266 29),(R Z4802 u72 72),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2030,Z5510,Z2030,Z2030⟩,⟨(R Z2889 u116 116),Z6449,(R Z2889 u116 116),(R Z2889 u116 116)⟩⟩,⟨⟨(R u12 Z518 12),Z4194,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u12 Z1419 12),(R Z4892 u72 72),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2243,(R Z5613 u56 56),Z2243,Z2243⟩,⟨(R Z3206 u128 128),(R (R Z6833 u52 52) u116 116),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4462,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1569 29),(R (R Z5150 u78 78) u106 106),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2409 109),(R Z5732 u106 106),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3500,(R (R Z6995 u52 52) u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,Z7318,(R u1 Z42 1)⟩,⟨Z1151,(R Z4680 u56 56),Z1151,Z1151⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5436 u106 106),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2754,Z6035,Z2754,Z2754⟩⟩,⟨⟨Z306,(R Z4032 u72 72),(R (R Z7721 u52 52) u116 116),Z306⟩,⟨Z1323,(R Z4825 u72 72),Z1323,Z1323⟩,⟨Z2070,Z5532,Z2070,Z2070⟩,⟨(R u124 Z2973 124),Z6574,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u12 Z568 12),Z4234,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1473 29),(R Z5088 u78 78),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2298 45),Z5642,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u64 (R (R Z3286 u56 56) u60 60) 64),Z6866,(R u64 (R (R Z3286 u56 56) u60 60) 64),(R u64 (R (R Z3286 u56 56) u60 60) 64)⟩⟩,⟨⟨(R Z957 u20 20),Z4506,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u80 Z1646 80),(R (R Z5177 u78 78) u106 106),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2472,(R (R Z5770 u56 56) u106 106),Z2472,Z2472⟩,⟨Z3564,Z7057,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3855,Z7357,(R u1 Z89 1)⟩,⟨Z1177,(R Z4718 u56 56),Z1177,Z1177⟩,⟨Z1950,Z5458,Z1950,Z1950⟩,⟨Z2779,Z6184,Z2779,Z2779⟩⟩,⟨⟨Z359,(R Z4135 u78 78),Z7773,Z359⟩,⟨Z1356,(R Z4844 u72 72),Z1356,Z1356⟩,⟨Z2160,Z5557,Z2160,Z2160⟩,⟨(R u124 Z3032 124),Z6713,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4336,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1495 93),(R Z5109 u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2317 109),Z5667,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3375,Z6910,Z3375,Z3375⟩⟩,⟨⟨(R u84 Z1026 84),(R Z4539 u56 56),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1736,Z5225,Z1736,Z1736⟩,⟨(R u113 Z2509 113),Z5805,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3616,Z7177,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3885,(R (R Z7525 u52 52) u116 116),(R u65 Z127 65)⟩,⟨(R (R Z1224 u20 20) u56 56),(R (R (R Z4764 u56 56) u72 72) u78 78),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u103 Z2007 103),(R Z5488 u106 106),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2822,Z6252,Z2822,Z2822⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4163 u78 78) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1383,(R (R Z4864 u56 56) u72 72),Z1383,Z1383⟩,⟨Z2217,Z5586,Z2217,Z2217⟩,⟨(R u124 (R Z3102 u116 116) 124),Z6756,(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨(R u80 Z757 80),Z4414,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1528 93),(R Z5128 u78 78),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2335 45),Z5700,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3454,Z6950,Z3454,Z3454⟩⟩,⟨⟨(R u93 Z1083 93),Z4568,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z1808 103),Z5258,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2531 49),(R Z5858 u56 56),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3654,Z7228,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3722,(R (R Z7259 u52 52) u116 116),(R u65 Z28 65)⟩,⟨Z1136,(R (R Z4658 u56 56) u106 106),Z1136,Z1136⟩,⟨Z1853,Z5301,Z1853,Z1853⟩,⟨(R u113 Z2617 113),Z6002,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z266,(R Z4011 u72 72),Z7670,Z266⟩,⟨(R u93 Z1292 93),(R Z4808 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2048,Z5516,Z2048,Z2048⟩,⟨Z2893,(R (R Z6512 u52 52) u116 116),Z2893,Z2893⟩⟩,⟨⟨Z550,Z4206,Z550,Z550⟩,⟨(R u124 Z1443 124),(R Z4897 u72 72),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u12 Z2249 12),Z5619,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u64 Z3216 64),(R (R Z6842 u52 52) u116 116),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R Z907 u20 20),Z4468,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1583 93),(R Z5155 u78 78),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5737 u106 106),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3506,Z7011,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3771,(R (R Z7326 u52 52) u116 116),(R u65 Z62 65)⟩,⟨Z1158,Z4690,Z1158,Z1158⟩,⟨Z1924,Z5441,Z1924,Z1924⟩,⟨Z2764,Z6070,Z2764,Z2764⟩⟩,⟨⟨(R Z324 u39 39),(R Z4042 u72 72),Z7741,(R Z324 u39 39)⟩,⟨Z1330,(R Z4829 u72 72),Z1330,Z1330⟩,⟨(R u45 Z2084 45),(R Z5538 u56 56),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2987 124),(R (R Z6580 u52 52) u116 116),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u12 Z575 12),Z4246,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1483 29),(R Z5092 u78 78),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2302 45),(R Z5649 u56 56),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3320,(R (R Z6872 u52 52) u116 116),Z3320,Z3320⟩⟩,⟨⟨Z962,Z4515,Z962,Z962⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5183 u56 56) u78 78),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2482 u128 128),Z5777,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3572,Z7066,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3868,Z7375,(R u1 Z99 1)⟩,⟨Z1193,Z4731,Z1193,Z1193⟩,⟨Z1963,Z5464,Z1963,Z1963⟩,⟨Z2783,Z6192,Z2783,Z2783⟩⟩,⟨⟨Z366,(R Z4143 u78 78),(R (R Z7784 u52 52) u116 116),Z366⟩,⟨Z1360,(R Z4849 u72 72),Z1360,Z1360⟩,⟨Z2197,(R (R Z5568 u56 56) u106 106),Z2197,Z2197⟩,⟨Z3037,Z6723,Z3037,Z3037⟩⟩,⟨⟨(R Z692 u16 16),Z4362,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1500,(R Z5114 u78 78),Z1500,Z1500⟩,⟨(R u109 Z2321 109),(R Z5673 u106 106),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3393,Z6914,Z3393,Z3393⟩⟩,⟨⟨(R u84 Z1036 84),Z4548,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1761,Z5237,Z1761,Z1761⟩,⟨(R u113 Z2513 113),(R Z5812 u56 56),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3620,(R (R Z7182 u52 52) u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3979 u72 72) u78 78),(R (R Z7553 u52 52) u116 116),Z141⟩,⟨Z1229,(R Z4770 u72 72),Z1229,Z1229⟩,⟨(R u103 Z2011 103),(R Z5493 u106 106),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u103 Z2829 103),(R (R Z6272 u52 52) u116 116),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u12 Z463 12),(R Z4170 u78 78),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1400,(R Z4870 u72 72),Z1400,Z1400⟩,⟨Z2224,Z5592,Z2224,Z2224⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6767,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),Z4420,(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1535 93),(R Z5133 u78 78),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2339 45),Z5708,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3460,Z6974,Z3460,Z3460⟩⟩,⟨⟨Z1101,Z4583,Z1101,Z1101⟩,⟨Z1819,(R Z5270 u106 106),Z1819,Z1819⟩,⟨(R u113 Z2555 113),(R Z5865 u56 56),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3674,(R (R Z7232 u52 52) u116 116),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3737,Z7273,(R u65 Z32 65)⟩,⟨Z1142,(R Z4667 u106 106),Z1142,Z1142⟩,⟨Z1862,Z5421,Z1862,Z1862⟩,⟨(R u113 Z2708 113),(R (R Z6007 u52 52) u116 116),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4015 u72 72),(R (R Z7691 u52 52) u116 116),(R (R Z294 u72 72) u78 78)⟩,⟨Z1307,(R Z4813 u72 72),Z1307,Z1307⟩,⟨(R u103 Z2057 103),Z5521,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u113 Z2928 113),Z6534,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z557,Z4215,Z557,Z557⟩,⟨(R u84 Z1450 84),(R Z5058 u78 78),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u12 Z2257 12),Z5624,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z3260 u128 128),Z6853,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u84 Z923 84),Z4479,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1593 93),(R Z5160 u78 78),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5743 u56 56),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3533,(R (R Z7016 u52 52) u116 116),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R (R Z7337 u52 52) u116 116),(R u65 Z66 65)⟩,⟨Z1167,(R Z4694 u56 56),Z1167,Z1167⟩,⟨Z1937,(R Z5447 u106 106),Z1937,Z1937⟩,⟨Z2771,(R (R Z6080 u52 52) u116 116),Z2771,Z2771⟩⟩,⟨⟨(R u103 Z342 103),(R Z4047 u72 72),Z7749,(R u103 Z342 103)⟩,⟨Z1341,(R (R Z4834 u56 56) u72 72),Z1341,Z1341⟩,⟨(R Z2133 u106 106),Z5545,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3018,(R (R Z6629 u52 52) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u12 Z585 12),Z4251,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1487 93),(R Z5097 u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2307 45),(R Z5656 u106 106),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3333,Z6893,Z3333,Z3333⟩⟩,⟨⟨Z980,Z4520,Z980,Z980⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5189 u56 56) u78 78),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2496 49),(R Z5785 u56 56),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3589,(R (R Z7131 u52 52) u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3876,(R (R Z7386 u52 52) u116 116),(R u1 Z103 1)⟩,⟨Z1198,(R (R Z4755 u72 72) u78 78),Z1198,Z1198⟩,⟨Z1971,Z5471,Z1971,Z1971⟩,⟨Z2787,Z6206,Z2787,Z2787⟩⟩,⟨⟨(R Z375 u16 16),(R Z4149 u78 78),(R (R Z7803 u52 52) u116 116),(R Z375 u16 16)⟩,⟨Z1368,(R Z4854 u72 72),Z1368,Z1368⟩,⟨Z2206,(R Z5573 u56 56),Z2206,Z2206⟩,⟨Z3051,Z6736,Z3051,Z3051⟩⟩,⟨⟨Z696,Z4368,Z696,Z696⟩,⟨(R u29 Z1504 29),(R Z5118 u78 78),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2326 109),Z5679,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3399,Z6922,Z3399,Z3399⟩⟩,⟨⟨(R (R u84 Z1040 84) u116 116),Z4555,(R (R u84 Z1040 84) u116 116),(R (R u84 Z1040 84) u116 116)⟩,⟨(R Z1787 u39 39),Z5246,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2517 113),(R Z5841 u106 106),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3639,Z7204,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z3984 u72 72),(R (R Z7606 u52 52) u116 116),(R u84 Z183 84)⟩,⟨Z1236,(R Z4775 u72 72),Z1236,Z1236⟩,⟨(R u103 Z2021 103),Z5498,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2833 103),Z6360,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z478,(R (R Z4175 u56 56) u78 78),Z478,Z478⟩,⟨Z1408,(R Z4875 u72 72),Z1408,Z1408⟩,⟨Z2232,(R Z5601 u106 106),Z2232,Z2232⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6773 u52 52) u116 116),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4432,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1555 29),(R Z5138 u78 78),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2381 u78 78) u106 106),(R Z5713 u56 56),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3465,Z6979,Z3465,Z3465⟩⟩,⟨⟨Z1116,(R Z4594 u106 106),Z1116,Z1116⟩,⟨Z1825,Z5276,Z1825,Z1825⟩,⟨(R Z2574 u116 116),Z5966,(R Z2574 u116 116),(R Z2574 u116 116)⟩,⟨Z3689,Z7236,Z3689,Z3689⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31408 ok31408)
