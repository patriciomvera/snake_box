import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s19751 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 83570400591896) (lf 57349) (lf 57349)) (node (lf 26941189349415) (lf 139646433361992) (lf 26941189349415) (lf 26941189349415)) (node (lf 9076770979996205891734) (lf 8560118009296671146032) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3482023)) (node (node (lf 1188963496369373188) (lf 9298122869240100470812) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 9002857885867424759972) (lf 1098963530625744908) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 17114587351) (lf 3211591)) (node (node (lf 99516339658901) (lf 16912449632) (lf 99516339658901) (lf 99516339658901)) (node (lf 2056371) (lf 140754334040102) (lf 2056371) (lf 2056371)) (lf 15638249700) (lf 107212585041944)) (node (node (lf 532509) (lf 819754093328646196) (lf 532509) (lf 532509)) (node (lf 97926681115941660810297348) (lf 140754334613612) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 140204310421687) (lf 6715317487938654404632))) (node (node (node (lf 1597587) (lf 10469572636) (lf 1597587) (lf 1597587)) (node (lf 8781442908838841073806) (lf 139646433362004) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5973385241) (lf 1153051258790969392) (lf 5973385241) (lf 5973385241)) (lf 3162391)) (node (node (lf 9887797121270128132100) (lf 11677564974) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 105015777091751) (lf 1130534357884059662) (lf 105015777091751) (lf 105015777091751)) (lf 1925315) (lf 3318163)) (node (node (lf 100615582834823) (lf 9297969755648862617644) (lf 100615582834823) (lf 100615582834823)) (node (lf 12953559213) (lf 882806692436803640) (lf 12953559213) (lf 12953559213)) (lf 110016382146554406048989228) (lf 12886237248)) (node (node (lf 99517413499013) (lf 1144013269854945332) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333745223) (lf 9076861008551869251592) (lf 57730333745223) (lf 57730333745223)) (lf 7852597305) (lf 10201464856))) (node (node (node (lf 13221568645) (lf 7084333436405832597532) (lf 13221568645) (lf 13221568645)) (node (lf 12953460909) (lf 882790748243132424) (lf 12953460909) (lf 12953460909)) (node (lf 1810643) (lf 8707836088069808390212) (lf 1810643) (lf 1810643)) (lf 3326247)) (node (node (lf 11745222795) (lf 12214435894) (lf 11745222795) (lf 11745222795)) (node (lf 3825655861) (lf 140754333892628) (lf 3825655861) (lf 3825655861)) (lf 16443580645) (lf 3285391)) (node (node (lf 31337759285257) (lf 1144008871808434220) (lf 31337759285257) (lf 31337759285257)) (node (lf 516143) (lf 1130534361507938372) (lf 516143) (lf 516143)) (lf 62129856946281) (lf 878297596391964716)) (node (node (lf 1035923583015338118) (lf 1135007169977581622) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663175) (lf 8560262109091584475156) (lf 1663175) (lf 1663175)) (lf 14020088513050675216444) (lf 7895990173451506008088))) (node (node (node (lf 2617434119) (lf 864776896805077020) (lf 2617434119) (lf 2617434119)) (node (lf 64325255864357) (lf 698139315498287116) (lf 64325255864357) (lf 64325255864357)) (node (lf 8389402717) (lf 1153055659521900632) (lf 8389402717) (lf 8389402717)) (lf 3424567)) (node (node (lf 12013707411) (lf 16912449608) (lf 12013707411) (lf 12013707411)) (node (lf 499763) (lf 1130512369127571492) (lf 499763) (lf 499763)) (lf 7986798663) (lf 3416479)) (node (node (lf 972861642219094152) (lf 9297969756748374245422) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 141300197695665) (lf 140754334449752) (lf 141300197695665) (lf 141300197695665)) (lf 8389566517) (lf 107215269232704)) (node (node (lf 90673421238059478307651620) (lf 1144019866924777536) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 102762089264516544363790356) (lf 9076861016248450646038) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 141304358887647) (lf 864774696171208728)))) (node (node (node (node (lf 1106053) (lf 963853890657894424) (lf 1106053) (lf 1106053)) (node (lf 25841409253391) (lf 138546787287116) (lf 25841409253391) (lf 25841409253391)) (node (lf 53332287348821) (lf 9076626843361478115376) (lf 53332287348821) (lf 53332287348821)) (lf 3178761)) (node (node (lf 1188989885655097350) (lf 1144000075715706908) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 9002857885867424645268) (lf 747682759824424974) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 876645) (lf 3391821)) (node (node (lf 702645114753925252) (lf 139654889193596) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9224227824150015983770) (lf 891809493645049904) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1908966) (lf 878301993364799516)) (node (node (lf 794689) (lf 864790090944610356) (lf 794689) (lf 794689)) (node (lf 125357547602052) (lf 7305793433487435923464) (lf 125357547602052) (lf 125357547602052)) (lf 1144050111280365750) (lf 702645111196188696))) (node (node (node (lf 1409359877) (lf 10469769244) (lf 1409359877) (lf 1409359877)) (node (lf 1450033) (lf 130852286586990) (lf 1450033) (lf 1450033)) (node (lf 5973286937) (lf 7969876246530466807864) (lf 5973286937) (lf 5973286937)) (lf 3490077)) (node (node (lf 10537246853) (lf 11677859886) (lf 10537246853) (lf 10537246853)) (node (lf 135801968418983) (lf 738675560972320788) (lf 135801968418983) (lf 135801968418983)) (lf 8929278100447367282850) (lf 3473761)) (node (node (lf 819738705199775878) (lf 864785691555921964) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12685058205) (lf 1044936279022436408) (lf 12685058205) (lf 12685058205)) (lf 130307833233580) (lf 1335372)) (node (node (lf 1026919682631049378) (lf 963869283820683316) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 48933166948361) (lf 8560262104693537964044) (lf 48933166948361) (lf 48933166948361)) (lf 1693418338862694456) (lf 6715389545532692463640))) (node (node (node (lf 11074183301) (lf 783712104586002460) (lf 11074183301) (lf 11074183301)) (node (lf 12282405043) (lf 1130522262853320712) (lf 12282405043) (lf 12282405043)) (node (lf 1827027) (lf 1153049061109858372) (lf 1827027) (lf 1827027)) (lf 3457325)) (node (node (lf 1171597) (lf 138550679928886) (lf 1171597) (lf 1171597)) (node (lf 4362543157) (lf 1130511268676403222) (lf 4362543157) (lf 4362543157)) (lf 15906676933) (lf 3457393)) (node (node (lf 48932092846089) (lf 94565516967980) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953575599) (lf 140754334285892) (lf 12953575599) (lf 12953575599)) (lf 1657386792662171752) (lf 94568939520044)) (node (node (lf 3154485291) (lf 100063075008566) (lf 3154485291) (lf 3154485291)) (node (lf 1630351) (lf 9076545764274534137878) (lf 1630351) (lf 1630351)) (lf 141304224719037) (lf 810731500911099928))) (node (node (node (lf 10134560903) (lf 85767544700956) (lf 10134560903) (lf 10134560903)) (node (lf 101716973740197) (lf 792718755963994124) (lf 101716973740197) (lf 101716973740197)) (node (lf 6241820701) (lf 1153051262549065832) (lf 6241820701) (lf 6241820701)) (lf 3391803)) (node (node (lf 15944596496403) (lf 786508) (lf 15944596496403) (lf 15944596496403)) (node (lf 11585104751533025017898) (lf 1071946881670430756) (lf 11585104751533025017898) (lf 11585104751533025017898)) (lf 16577798375) (lf 3539325)) (node (node (lf 1269899) (lf 819750797209681966) (lf 1269899) (lf 1269899)) (node (lf 1153027620231151792) (lf 1130534363923857512) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 1135041812513980596) (lf 1144021520621748288)) (node (node (lf 103915728511141) (lf 9371909865326282195008) (lf 103915728511141) (lf 103915728511141)) (node (lf 48934106488855) (lf 8560262117887677497380) (lf 48934106488855) (lf 48934106488855)) (lf 141304359002305) (lf 864774697781821464)))) (node (node (node (node (lf 1597573) (lf 1134990677303492632) (lf 1597573) (lf 1597573)) (node (lf 91277957943850287122169870) (lf 7516979276) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53332287348761) (lf 7969885249331675054128) (lf 53332287348761) (lf 53332287348761)) (lf 3293449)) (node (node (lf 83572078723204) (lf 11543347244) (lf 83572078723204) (lf 83572078723204)) (node (lf 65424767508519) (lf 1130511268139532302) (lf 65424767508519) (lf 65424767508519)) (lf 1990885) (lf 3375445)) (node (node (lf 810733705035423876) (lf 783720899605282860) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 8389140541) (lf 1044931880975925296) (lf 8389140541) (lf 8389140541)) (lf 15906726059) (lf 89620667564060)) (node (node (lf 1368227) (lf 98963563282484) (lf 1368227) (lf 1368227)) (node (lf 98531217821732469624815622) (lf 7969885227341442498568) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 9372058511608756486326) (lf 94568200896536))) (node (node (node (lf 2483134469) (lf 6420241642551826022428) (lf 2483134469) (lf 2483134469)) (node (lf 62126769446957) (lf 1130481580922486792) (lf 62126769446957) (lf 62126769446957)) (node (lf 778333) (lf 9076861034940148318264) (lf 778333) (lf 778333)) (lf 3195173)) (node (node (lf 774704907278172292) (lf 105565196386356) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9076653869361651925158) (lf 1130511268542185492) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7047258181) (lf 3342691)) (node (node (lf 1253401) (lf 9371810775139363586092) (lf 1253401) (lf 1253401)) (node (lf 16980091037) (lf 891820488761327684) (lf 16980091037) (lf 16980091037)) (lf 1957999) (lf 1597536)) (node (node (lf 10847144912193109418018) (lf 1135006070466281524) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1663115) (lf 7969876223440722624526) (lf 1663115) (lf 1663115)) (lf 1040507) (lf 774702705234247704))) (node (node (node (lf 1105927) (lf 7084369465202851627036) (lf 1105927) (lf 1105927)) (node (lf 16308953267) (lf 1130533257969762312) (lf 16308953267) (lf 16308953267)) (node (lf 2056403) (lf 8781695123058330501190) (lf 2056403) (lf 2056403)) (lf 3178801)) (node (node (lf 11879424137) (lf 117660629778496) (lf 11879424137) (lf 11879424137)) (node (lf 106115288719541) (lf 1130531059885998102) (lf 106115288719541) (lf 106115288719541)) (lf 15369543845) (lf 3375481)) (node (node (lf 101715094462601) (lf 6715425586424339398702) (lf 101715094462601) (lf 101715094462601)) (node (lf 17114325167) (lf 1062958374113345606) (lf 17114325167) (lf 17114325167)) (lf 16577896691) (lf 819754099167117364)) (node (node (lf 11745452171) (lf 1144014369366736950) (lf 11745452171) (lf 11745452171)) (node (lf 1071978770662473870) (lf 7969885235038023893014) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 9335178535360133824700) (lf 7084369463003828371480))) (node (node (node (lf 11208351879) (lf 1134992876326420508) (lf 11208351879) (lf 11208351879)) (node (lf 103916265447589) (lf 891797947766325260) (lf 103916265447589) (lf 103916265447589)) (node (lf 16913244316) (lf 1153055660864077932) (lf 16913244316) (lf 16913244316)) (lf 3473729)) (node (node (lf 46732801155093) (lf 14362001492) (lf 46732801155093) (lf 46732801155093)) (node (lf 1548443) (lf 1130511269750145062) (lf 1548443) (lf 1548443)) (lf 16040911047) (lf 3441023)) (node (node (lf 846763051944411276) (lf 864786792409727022) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 581699) (lf 1130538761970434152) (lf 581699) (lf 581699)) (lf 2023543) (lf 13087014996)) (node (node (lf 130303739076749) (lf 1135012667536048192) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311441748167) (lf 8707691956389057855526) (lf 119311441748167) (lf 119311441748167)) (lf 17249059008) (lf 83569326751768)))) (node (node (node (node (lf 1597575) (lf 95667980976156) (lf 1597575) (lf 1597575)) (node (lf 131403384971431) (lf 117655261069396) (lf 131403384971431) (lf 131403384971431)) (node (lf 6510288981) (lf 8707908134668730171440) (lf 6510288981) (lf 6510288981)) (lf 3293453)) (node (node (lf 1155085) (lf 138550008840236) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407855654) (lf 1044920335231418382) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1990887) (lf 3424599)) (node (node (lf 5838921751) (lf 810742496027377708) (lf 5838921751) (lf 5838921751)) (node (lf 4094009373) (lf 1098975076504469552) (lf 4094009373) (lf 4094009373)) (lf 68727060930637) (lf 11678277678)) (node (node (lf 10773348927599370608674) (lf 963869282075770932) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1035945575395639430) (lf 8707908112678497615880) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7986815065) (lf 10201169944))) (node (node (node (lf 4630814725) (lf 774704903452196892) (lf 4630814725) (lf 4630814725)) (node (lf 1369155863667154988) (lf 738675560167014408) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 778315) (lf 7969885260326791331908) (lf 778315) (lf 778315)) (lf 3211559)) (node (node (lf 1171595) (lf 12080382004) (lf 1171595) (lf 1171595)) (node (lf 9076653868811560468630) (lf 1044920335634071572) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7852564549) (lf 3342697)) (node (node (lf 31337759301641) (lf 1144008871808401452) (lf 31337759301641) (lf 31337759301641)) (node (lf 8523358271) (lf 1044942876092203076) (lf 8523358271) (lf 8523358271)) (lf 17114718439) (lf 16913031292)) (node (node (lf 100617059360903) (lf 864791190456238134) (lf 100617059360903) (lf 100617059360903)) (node (lf 12249052438445024641036) (lf 9076861011850404134926) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 2056427) (lf 6641611576436974796824))) (node (node (node (lf 4764803079) (lf 9371765730346996776988) (lf 4764803079) (lf 4764803079)) (node (lf 31339638579237) (lf 1107970729612066824) (lf 31339638579237) (lf 31339638579237)) (node (lf 9224371956932425629850) (lf 1153055658313941062) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3391797)) (node (node (lf 96766553849992) (lf 688200) (lf 96766553849992) (lf 96766553849992)) (node (lf 864792845495992472) (lf 792723704772952100) (lf 864792845495992472) (lf 864792845495992472)) (lf 7047274567) (lf 3187075)) (node (node (lf 119307280490633) (lf 810743596075876398) (lf 119307280490633) (lf 119307280490633)) (node (lf 141300197744825) (lf 1044953871208480856) (lf 141300197744825) (lf 141300197744825)) (lf 16309182643) (lf 1135006073083625524)) (node (node (lf 26941055082509) (lf 1144019866924712000) (lf 26941055082509) (lf 26941055082509)) (node (lf 64327403610181) (lf 9002983967960930648086) (lf 64327403610181) (lf 64327403610181)) (lf 14093884496544365527102) (lf 819738701508034584))) (node (node (node (lf 13356032135) (lf 1134992876326453276) (lf 13356032135) (lf 13356032135)) (node (lf 103915996881045) (lf 1044920335097200652) (lf 103915996881045) (lf 103915996881045)) (lf 8523604055) (lf 3227973)) (node (node (lf 86321931657363) (lf 17046683732) (lf 86321931657363) (lf 86321931657363)) (node (lf 1564827) (lf 1044926383417786406) (lf 1564827) (lf 1564827)) (lf 15503777959) (lf 878287699444989976)) (node (node (lf 8117414155484147122316) (lf 95663954755630) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1728707) (lf 1099008061853302892) (lf 1728707) (lf 1728707)) (lf 8523800631) (lf 85772107743256)) (node (node (lf 8707709976289488486540) (lf 138546787287112) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 135804250415255) (lf 8781623047872106397734) (lf 135804250415255) (lf 135804250415255)) (lf 3260675) (lf 83570400526360))))) (node (node (node (node (node (lf 90117) (lf 1134990677303263256) (lf 90117) (lf 90117)) (node (lf 26941189316623) (lf 1144052852273938504) (lf 26941189316623) (lf 26941189316623)) (node (lf 9076798002144061472918) (lf 8707691961886615994416) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3514795)) (node (node (lf 9740205143286557491204) (lf 85769423945756) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 9002857885867424759956) (lf 1107970729880502284) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 2089183) (lf 3227975)) (node (node (lf 99516071190661) (lf 17046683744) (lf 99516071190661) (lf 99516071190661)) (node (lf 1400987) (lf 828759098861748272) (lf 1400987) (lf 1400987)) (lf 15638249700) (lf 10940022812)) (node (node (lf 794653) (lf 819754094670823476) (lf 794653) (lf 794653)) (node (lf 15302435010) (lf 140754334629998) (lf 15302435010) (lf 15302435010)) (lf 140204310323415) (lf 7084252369413516525592))) (node (node (node (lf 7158066364012550996100) (lf 10469605404) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8781505959783715651726) (lf 117655261151318) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6510288969) (lf 1153052358302613552) (lf 6510288969) (lf 6510288969)) (lf 3277079)) (node (node (lf 10537246859) (lf 11677630510) (lf 10537246859) (lf 10537246859)) (node (lf 101717107859607) (lf 1130538755930636302) (lf 101717107859607) (lf 101717107859607)) (lf 1925283) (lf 3375457)) (node (node (lf 118207768879239) (lf 7084369473998944649260) (lf 118207768879239) (lf 118207768879239)) (node (lf 12953559197) (lf 1130511270958104632) (lf 12953559197) (lf 12953559197)) (lf 139104127590573) (lf 13087801408)) (node (node (lf 125906229502117) (lf 98962489638964) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166964745) (lf 7305793435686459179020) (lf 48933166964745) (lf 48933166964745)) (lf 7047159865) (lf 138548666662936))) (node (node (node (lf 10000375941) (lf 783712101901647900) (lf 10000375941) (lf 10000375941)) (node (lf 105564995961004) (lf 1130511267736879112) (lf 105564995961004) (lf 105564995961004)) (node (lf 1810635) (lf 9076770969544670511172) (lf 1810635) (lf 1810635)) (lf 3375405)) (node (node (lf 11745222791) (lf 117659958689846) (lf 11745222791) (lf 11745222791)) (node (lf 4362543159) (lf 738675561106538518) (lf 4362543159) (lf 4362543159)) (lf 15638241477) (lf 3342703)) (node (node (lf 48929945329673) (lf 963864884029325356) (lf 48929945329673) (lf 48929945329673)) (node (lf 8523341871) (lf 1098986071620747332) (lf 8523341871) (lf 8523341871)) (lf 62129856946225) (lf 878307491996762156)) (node (node (lf 1035927981061849222) (lf 1144014369366540342) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1958091) (lf 9076861015148939018260) (lf 1958091) (lf 1958091)) (lf 14020088513050138345532) (lf 783709905562746904))) (node (node (node (lf 4764917767) (lf 864776897878818844) (lf 4764917767) (lf 4764917767)) (node (lf 64324987297813) (lf 698140415009931276) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510321693) (lf 1153056759033544792) (lf 6510321693) (lf 6510321693)) (lf 3522871)) (node (node (lf 14161191059) (lf 17046683720) (lf 14161191059) (lf 14161191059)) (node (lf 516147) (lf 972867689868099620) (lf 516147) (lf 516147)) (lf 7986798631) (lf 3441021)) (node (node (lf 972878684850667656) (lf 9371756733043346669614) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 869299194305118384) (lf 1062977065811017832) (lf 869299194305118384) (lf 869299194305118384)) (lf 7852433461) (lf 107215269298240)) (node (node (lf 90673421238059478307651596) (lf 963875879816708160) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 102762974726248130400632852) (lf 1153051257046138902) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9445881521099733975230) (lf 864774696439644184)))) (node (node (node (node (lf 1138821) (lf 9298122867041077215256) (lf 1138821) (lf 1138821)) (node (lf 34637770711055) (lf 139646433132620) (lf 34637770711055) (lf 34637770711055)) (node (lf 5973401685) (lf 1153022671488221232) (lf 5973401685) (lf 5973401685)) (lf 3211529)) (node (node (lf 1188989885655097348) (lf 9372080982320913285148) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 1499191) (lf 792718756098211854) (lf 1499191) (lf 1499191)) (lf 106994141370981130044981282) (lf 3440973)) (node (node (lf 810733705035423890) (lf 7084333445201925619756) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1548349) (lf 1130512369932877872) (lf 1548349) (lf 1548349)) (lf 1908964) (lf 878307490923020316)) (node (node (lf 303139) (lf 9298023803242437673012) (lf 303139) (lf 303139)) (node (lf 125357547602052) (lf 7969876220142187741192) (lf 125357547602052) (lf 125357547602052)) (lf 1144050111280234678) (lf 702645112269930520))) (node (node (node (lf 2483101701) (lf 10469900316) (lf 2483101701) (lf 2483101701)) (node (lf 35737416622125) (lf 698134917183275016) (lf 35737416622125) (lf 35737416622125)) (node (lf 1777878) (lf 8560172056890246201400) (lf 1777878) (lf 1777878)) (lf 3522845)) (node (node (lf 11610988677) (lf 138550143057966) (lf 11610988677) (lf 11610988677)) (node (lf 105015642742935) (lf 792718756500865044) (lf 105015642742935) (lf 105015642742935)) (lf 1876069) (lf 3490145)) (node (node (lf 963853893275631750) (lf 864785692092792876) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16980091061) (lf 1130531062167699512) (lf 16980091061) (lf 16980091061)) (lf 138554371817644) (lf 1597516)) (node (node (lf 1026915284114751620) (lf 98963563479092) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259970569) (lf 9076861010750892507148) (lf 57729259970569) (lf 57729259970569)) (lf 1693418338057388088) (lf 7084324427007554584600))) (node (node (node (lf 13221666949) (lf 810733699665920028) (lf 13221666949) (lf 13221666949)) (node (lf 12148170899) (lf 1044920334828765192) (lf 12148170899) (lf 12148170899)) (node (lf 2056415) (lf 9076861041537218084932) (lf 2056415) (lf 2056415)) (lf 3506477)) (node (node (lf 11879440521) (lf 12885491776) (lf 11879440521) (lf 11879440521)) (node (lf 3825639449) (lf 891797948437413910) (lf 3825639449) (lf 3825639449)) (lf 15906676901) (lf 3482023)) (node (node (lf 84122774184073) (lf 1135001672419639340) (lf 84122774184073) (lf 84122774184073)) (node (lf 17114341567) (lf 1130522267014070342) (lf 17114341567) (lf 17114341567)) (lf 1657386792662171696) (lf 94568939651116)) (node (node (lf 11745468587) (lf 963870382258569270) (lf 11745468587) (lf 11745468587)) (node (lf 1958111) (lf 8560081966206000955414) (lf 1958111) (lf 1958111)) (lf 141304224653533) (lf 810731501447970840))) (node (node (node (lf 11208302727) (lf 963856087936204828) (lf 11208302727) (lf 11208302727)) (node (lf 101716973740181) (lf 828747552983023628) (lf 101716973740181) (lf 101716973740181)) (node (lf 8389369933) (lf 1153055660595642472) (lf 8389369933) (lf 8389369933)) (lf 3522875)) (node (node (lf 29138736029715) (lf 917580) (lf 29138736029715) (lf 29138736029715)) (node (lf 1564861) (lf 140754334023716) (lf 1564861) (lf 1564861)) (lf 15638257863) (lf 3359103)) (node (node (lf 1286173) (lf 864786790799114286) (lf 1286173) (lf 1286173)) (node (lf 1153027620231119024) (lf 1099005862830047336) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 138554908754100) (lf 5637767203)) (node (node (lf 97318390243469) (lf 105560633245760) (lf 97318390243469) (lf 97318390243469)) (node (lf 65426915254295) (lf 9003074047650059616292) (lf 65426915254295) (lf 65426915254295)) (lf 17249059068) (lf 864774698855563288)))) (node (node (node (node (lf 1138823) (lf 1143997876692451352) (lf 1138823) (lf 1138823)) (node (lf 97318524510375) (lf 138546787385420) (lf 97318524510375) (lf 97318524510375)) (node (lf 5973401673) (lf 8560262124484747264048) (lf 5973401673) (lf 5973401673)) (lf 3326217)) (node (node (lf 1006739467) (lf 11543412780) (lf 1006739467) (lf 1006739467)) (node (lf 65424767508503) (lf 891797947900542990) (lf 65424767508503) (lf 65424767508503)) (lf 1876163) (lf 3391829)) (node (node (lf 1237015) (lf 783720900679024684) (lf 1237015) (lf 1237015)) (node (lf 4094074925) (lf 1130531061630828592) (lf 4094074925) (lf 4094074925)) (lf 16040943787) (lf 1144021518205829148)) (node (node (lf 1400995) (lf 1135006070465953844) (lf 1400995) (lf 1400995)) (node (lf 15503909063) (lf 8560181037701221892104) (lf 15503909063) (lf 15503909063)) (lf 7986913385) (lf 95667712540696))) (node (node (node (lf 4630618117) (lf 6715389547731715719196) (lf 4630618117) (lf 4630618117)) (node (lf 1369129474381430828) (lf 1130484879457419272) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 761939) (lf 1153051259327840312) (lf 761939) (lf 761939)) (lf 3227941)) (node (node (lf 1171471) (lf 12080185396) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925142) (lf 891797948303196180) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7047258149) (lf 3178857)) (node (node (lf 1677910037) (lf 94563637723180) (lf 1677910037) (lf 1677910037)) (node (lf 1564735) (lf 1130512371275055172) (lf 1564735) (lf 1564735)) (lf 69826572574767) (lf 1335408)) (node (node (lf 10847144907794593103878) (lf 1144013269855240244) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 59928551710789) (lf 7969885230639977381902) (lf 59928551710789) (lf 59928551710789)) (lf 2072827) (lf 774702706307989528))) (node (node (node (lf 1006706695) (lf 819740898920677404) (lf 1006706695) (lf 1006706695)) (node (lf 16308920467) (lf 1071941932593037320) (lf 16308920467) (lf 16308920467)) (node (lf 1728667) (lf 9003056051943247773766) (lf 1728667) (lf 1728667)) (lf 3211569)) (node (node (lf 1155209) (lf 12885688384) (lf 1155209) (lf 1155209)) (node (lf 101717107974297) (lf 1062934734277804054) (lf 101717107974297) (lf 101717107974297)) (lf 1892455) (lf 3424633)) (node (node (lf 119307280507017) (lf 7084360467899201519662) (lf 119307280507017) (lf 119307280507017)) (node (lf 1581121) (lf 1071965573368102982) (lf 1581121) (lf 1581121)) (lf 16443662515) (lf 878307492533633076)) (node (node (lf 8633859947400709554314) (lf 105558754033728) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5839167571) (lf 8560262110191096102934) (lf 5839167571) (lf 5839167571)) (lf 2089087) (lf 819738700165857304))) (node (node (node (lf 13355835527) (lf 1144000075715379228) (lf 13355835527) (lf 13355835527)) (node (lf 101716973625493) (lf 1130512367516958732) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510338135) (lf 1153056760375722092) (lf 6510338135) (lf 6510338135)) (lf 3522881)) (node (node (lf 29139004465157) (lf 786516) (lf 29139004465157) (lf 29139004465157)) (node (lf 2056381) (lf 891803996086911014) (lf 2056381) (lf 2056381)) (lf 16040911015) (lf 3473791)) (node (node (lf 990878240020267148) (lf 95663149350958) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1614019) (lf 140753058881640) (lf 1614019) (lf 1614019)) (lf 7986896983) (lf 10939662432)) (node (node (lf 6936768500368374268044) (lf 9372081002112122585152) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 122610110881991) (lf 7969876236634862157862) (lf 122610110881991) (lf 122610110881991)) (lf 17249042624) (lf 1143997876692123672)))) (node (node (node (node (lf 1204363) (lf 98966515908636) (lf 1204363) (lf 1204363)) (node (lf 131404458746023) (lf 7516979284) (lf 131404458746023) (lf 131404458746023)) (node (lf 53332287332377) (lf 9076843016143592292400) (lf 53332287332377) (lf 53332287332377)) (lf 3162383)) (node (node (lf 42334217805837) (lf 139649520484396) (lf 42334217805837) (lf 42334217805837)) (node (lf 93696104730989123407855638) (lf 1130531059349127182) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1892547) (lf 3490135)) (node (node (lf 84023517546404981246148614) (lf 810742496564248620) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8389107757) (lf 1107982275759226928) (lf 8389107757) (lf 8389107757)) (lf 68727060930605) (lf 13087653934)) (node (node (lf 10773348923200854310916) (lf 98962489573428) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933166964805) (lf 8781695088973470040072) (lf 48933166964805) (lf 48933166964805)) (lf 7986815033) (lf 10201235480))) (node (node (node (lf 9463472261) (lf 774704904257503260) (lf 9463472261) (lf 9463472261)) (node (lf 106114751783085) (lf 747682759421771784) (lf 106114751783085) (lf 106114751783085)) (node (lf 680011) (lf 8560181070686570725444) (lf 680011) (lf 680011)) (lf 3227943)) (node (node (lf 11745222791) (lf 138550545711156) (lf 11745222791) (lf 11745222791)) (node (lf 1515577) (lf 1130531059751780372) (lf 1515577) (lf 1515577)) (lf 7852564517) (lf 3195245)) (node (node (lf 48929945346057) (lf 963864884029259820) (lf 48929945346057) (lf 48929945346057)) (node (lf 4228309039) (lf 1130531062973005892) (lf 4228309039) (lf 4228309039)) (lf 16040911023) (lf 17046986878)) (node (node (lf 127005875298439) (lf 9298023804341949300790) (lf 127005875298439) (lf 127005875298439)) (node (lf 12249124496039062568972) (lf 1153051256509267982) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 2072701) (lf 7084333434206809341976))) (node (node (node (lf 1543626759) (lf 864776895462899740) (lf 1543626759) (lf 1543626759)) (node (lf 64325255864371) (lf 1130538755527983112) (lf 64325255864371) (lf 64325255864371)) (node (lf 1810525) (lf 8707908156658962727000) (lf 1810525) (lf 1810525)) (lf 3424565)) (node (node (lf 1204243) (lf 14362001480) (lf 1204243) (lf 1204243)) (node (lf 101717040857240) (lf 828752501791981604) (lf 101717040857240) (lf 101717040857240)) (lf 7047274535) (lf 3219847)) (node (node (lf 119309428007061) (lf 7896017207143898185774) (lf 119309428007061) (lf 119309428007061)) (node (lf 141300197744817) (lf 1130531064315183192) (lf 141300197744817) (lf 141300197744817)) (lf 9224480056519836713138) (lf 100066497658934)) (node (node (lf 59926672416805) (lf 963875879145603136) (lf 59926672416805) (lf 59926672416805)) (node (lf 48933972254741) (lf 9076770944255903072278) (lf 48933972254741) (lf 48933972254741)) (lf 115457101795695841518534718) (lf 819738702581776408))) (node (node (node (lf 7305658333200028598407) (lf 85769423847452) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134702859460773) (lf 1130531059214909452) (lf 134702859460773) (lf 134702859460773)) (lf 778327) (lf 3293509)) (node (node (lf 99516071190675) (lf 14362083414) (lf 99516071190675) (lf 99516071190675)) (node (lf 2056383) (lf 1130531060959739942) (lf 2056383) (lf 2056383)) (lf 1908841) (lf 10939990040)) (node (node (lf 188431) (lf 95665028595758) (lf 188431) (lf 188431)) (node (lf 1613893) (lf 1099008059705819244) (lf 1613893) (lf 1613893)) (lf 7986667575) (lf 6346382606463792283672)) (node (node (lf 8707709974640019669132) (lf 139646433132616) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 135804116066455) (lf 9003074048749571244070) (lf 135804116066455) (lf 135804116066455)) (lf 3293443) (lf 1134990677303197720))))) (node (node (node (node (node (lf 90119) (lf 1143997876692221976) (lf 90119) (lf 90119)) (node (lf 61026184060967) (lf 117653516222540) (lf 61026184060967) (lf 61026184060967)) (node (lf 9076798001593970114710) (lf 8781478938181588418608) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3547567)) (node (node (lf 1188989884648439812) (lf 1144000075715575836) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 9002839869819446395028) (lf 140754333827084) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 6510321753) (lf 3293511)) (node (node (lf 99516339626117) (lf 16912449648) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056363) (lf 882802294390292528) (lf 2056363) (lf 2056363)) (lf 15638249700) (lf 13087506460)) (node (node (lf 532505) (lf 819754095744565300) (lf 532505) (lf 532505)) (node (lf 13222035588) (lf 140754334679156) (lf 13222035588) (lf 13222035588)) (lf 140204310192311) (lf 702645110390882328))) (node (node (node (lf 1089541) (lf 10469670940) (lf 1089541) (lf 1089541)) (node (lf 8781505959783715618958) (lf 1144031961552912470) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53332287234073) (lf 1153055656837546032) (lf 53332287234073) (lf 53332287234073)) (lf 3391773)) (node (node (lf 11610988683) (lf 117659421818926) (lf 11610988683) (lf 11610988683)) (node (lf 135802102669479) (lf 140754333843470) (lf 135802102669479) (lf 135802102669479)) (lf 1990851) (lf 3408225)) (node (node (lf 118209782161559) (lf 7896026213243641315372) (lf 118209782161559) (lf 118209782161559)) (node (lf 16980123837) (lf 891813891691561016) (lf 16980123837) (lf 16980123837)) (lf 138554371817700) (lf 1335368)) (node (node (lf 125906229436549) (lf 98963563380788) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259986953) (lf 7969876222341210996748) (lf 57729259986953) (lf 57729259986953)) (lf 1693418338862825560) (lf 139648178307096))) (node (node (node (lf 11074117765) (lf 783712102706954268) (lf 11074117765) (lf 11074117765)) (node (lf 1466419) (lf 891797947497889800) (lf 1466419) (lf 1466419)) (node (lf 2056413) (lf 8781695121958818873412) (lf 2056413) (lf 2056413)) (lf 3391789)) (node (node (lf 9597722761) (lf 12214599734) (lf 9597722761) (lf 9597722761)) (node (lf 3825655833) (lf 792718756635082774) (lf 3825655833) (lf 3825655833)) (lf 15638241445) (lf 3375473)) (node (node (lf 3825410057) (lf 94564443127852) (lf 3825410057) (lf 3825410057)) (node (lf 1040447) (lf 1130537660042870852) (lf 1040447) (lf 1040447)) (lf 62129856913457) (lf 94568939356204)) (node (node (lf 8486322024707295297670) (lf 963870381587398710) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663119) (lf 1153055654958497812) (lf 1663119) (lf 1663119)) (lf 114852565098911132447113276) (lf 9297942723055982067736))) (node (node (node (lf 4765048839) (lf 9298023790048298139676) (lf 4765048839) (lf 4765048839)) (node (lf 93091568025198314593337364) (lf 738675560435449868) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6241820749) (lf 9003074085033454960744) (lf 6241820749) (lf 6241820749)) (lf 3277113)) (node (node (lf 7748434236364146507923) (lf 688204) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516139) (lf 1044925283906158628) (lf 516139) (lf 516139)) (lf 6912794663) (lf 3473789)) (node (node (lf 1286299) (lf 7896026214343152943150) (lf 1286299) (lf 1286299)) (node (lf 9445602264933595545776) (lf 1130533264412213352) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 68727329169461) (lf 107215269396544)) (node (node (lf 97318390292645) (lf 963875880890449984) (lf 97318390292645) (lf 97318390292645)) (node (lf 102762974726248130400518164) (lf 7969876235535350530084) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 9445881521099197104318) (lf 864774696976515096)))) (node (node (node (node (lf 1204357) (lf 9371909843336049639448) (lf 1204357) (lf 1204357)) (node (lf 61026049777679) (lf 117654187327564) (lf 61026049777679) (lf 61026049777679)) (node (lf 48934106603545) (lf 7969876242132420296752) (lf 48934106603545) (lf 48934106603545)) (lf 3227913)) (node (node (lf 10268778631) (lf 95669054717996) (lf 10268778631) (lf 10268778631)) (node (lf 31339772796967) (lf 1130500273023090702) (lf 31339772796967) (lf 31339772796967)) (lf 1892581) (lf 3457357)) (node (node (lf 810731505810817156) (lf 783720898263105580) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4362575925) (lf 972874286937866288) (lf 4362575925) (lf 4362575925)) (lf 7449976939) (lf 107212853313564)) (node (node (lf 319523) (lf 98961684234292) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 8560172030501967134728) (lf 1630279) (lf 1630279)) (lf 1112522164304265398) (lf 9297861658262689251352))) (node (node (node (lf 4630585349) (lf 138548935098396) (lf 4630585349) (lf 4630585349)) (node (lf 62125695688749) (lf 1130480481410842632) (lf 62125695688749) (lf 62125695688749)) (node (lf 14564376728) (lf 1153049060304551992) (lf 14564376728) (lf 14564376728)) (lf 3490079)) (node (node (lf 11611119757) (lf 139649654702126) (lf 11611119757) (lf 11611119757)) (node (lf 135801968320663) (lf 828747553519894548) (lf 135801968320663) (lf 135801968320663)) (lf 7315726437) (lf 3514795)) (node (node (lf 963870386017198226) (lf 864785692898099244) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12684992669) (lf 1062950677531951160) (lf 12684992669) (lf 12684992669)) (lf 1135037413930598572) (lf 1335380)) (node (node (lf 1026919682161262724) (lf 1135006070466150452) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57730333745161) (lf 7969669057857863204878) (lf 57730333745161) (lf 57730333745161)) (lf 1693417238545760312) (lf 774702704428941336))) (node (node (node (lf 13221798021) (lf 810733702350274588) (lf 13221798021) (lf 13221798021)) (node (lf 16308936883) (lf 1130531058946473992) (lf 16308936883) (lf 16308936883)) (node (lf 1826971) (lf 1153055658179723332) (lf 1826971) (lf 1826971)) (lf 3359023)) (node (node (lf 1171593) (lf 12885524544) (lf 1171593) (lf 1171593)) (node (lf 4362543129) (lf 1130512368188047382) (lf 4362543129) (lf 4362543129)) (lf 16443547845) (lf 3506545)) (node (node (lf 101715094462613) (lf 1144008871808598060) (lf 101715094462613) (lf 101715094462613)) (node (lf 12819292335) (lf 1044943975603830854) (lf 12819292335) (lf 12819292335)) (lf 1657386792527921200) (lf 107213927350316)) (node (node (lf 11611234443) (lf 963870383332311094) (lf 11611234443) (lf 11611234443)) (node (lf 1958031) (lf 9076590800270807924758) (lf 1958031) (lf 1958031)) (lf 9445872513900345000124) (lf 810731503327019032))) (node (node (node (lf 13355786375) (lf 85768350007324) (lf 13355786375) (lf 13355786375)) (node (lf 134702322573477) (lf 882790748511567884) (lf 134702322573477) (lf 134702322573477)) (node (lf 8389369885) (lf 9076870070726705397868) (lf 8389369885) (lf 8389369885)) (lf 3350935)) (node (node (lf 29139004465171) (lf 16912449612) (lf 29139004465171) (lf 29139004465171)) (node (lf 1548467) (lf 792724804284579878) (lf 1548467) (lf 1548467)) (lf 15638257831) (lf 3383707)) (node (node (lf 1946329101) (lf 864786791067549742) (lf 1946329101) (lf 1946329101)) (node (lf 1153027620096901296) (lf 1130537662458789992) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 134706416615604) (lf 13087146060)) (node (node (lf 103915460010125) (lf 1135012667535917120) (lf 103915460010125) (lf 103915460010125)) (node (lf 65426780905495) (lf 9076861023945032040484) (lf 65426780905495) (lf 65426780905495)) (lf 141304291885248) (lf 9298023787849274884120)))) (node (node (node (node (lf 1204359) (lf 9372080980121890029592) (lf 1204359) (lf 1204359)) (node (lf 105015240155303) (lf 139646433230924) (lf 105015240155303) (lf 105015240155303)) (node (lf 48934106505241) (lf 9076770958549554233392) (lf 48934106505241) (lf 48934106505241)) (lf 3178765)) (node (node (lf 11476770955) (lf 11543511084) (lf 11476770955) (lf 11476770955)) (node (lf 65424633258023) (lf 1130512367651176462) (lf 65424633258023) (lf 65424633258023)) (lf 1876131) (lf 3424597)) (node (node (lf 3691192343) (lf 7084360466799689891884) (lf 3691192343) (lf 3691192343)) (node (lf 4094074909) (lf 1062946279485440048) (lf 4094074909) (lf 4094074909)) (lf 1941613) (lf 11544059948)) (node (node (lf 1466531) (lf 1144013269854912564) (lf 1466531) (lf 1466531)) (node (lf 14430036103) (lf 1153030365385375752) (lf 14430036103) (lf 14430036103)) (lf 7986913369) (lf 105563317338136))) (node (node (node (lf 2483200005) (lf 7084324429206577840156) (lf 2483200005) (lf 2483200005)) (node (lf 1369155862660497452) (lf 698140414741495816) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 761931) (lf 1153052358839484472) (lf 761931) (lf 761931)) (lf 3309861)) (node (node (lf 1215997189164187654) (lf 12080283700) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 9076626847213796245654) (lf 1130512368053829652) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 7315693637) (lf 3211625)) (node (node (lf 13745439023113) (lf 94564443029548) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362592303) (lf 972885282054144068) (lf 4362592303) (lf 4362592303)) (lf 13503521126143666995246) (lf 1597552)) (node (node (lf 10847144912192639614982) (lf 864791189114060854) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 42336231399437) (lf 8560262105793049591822) (lf 42336231399437) (lf 42336231399437)) (lf 2089211) (lf 9297933715856727310360))) (node (node (node (lf 1543577607) (lf 819740900531290140) (lf 1543577607) (lf 1543577607)) (node (lf 8929043885775664726162) (lf 1130534357481406472) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2056395) (lf 1153049061244076102) (lf 2056395) (lf 2056395)) (lf 3244337)) (node (node (lf 1450125) (lf 138551351017536) (lf 1450125) (lf 1450125)) (node (lf 106115288719513) (lf 140754333909014) (lf 106115288719513) (lf 106115288719513)) (lf 7449944167) (lf 3449251)) (node (node (lf 119309428007063) (lf 810743595270570030) (lf 119309428007063) (lf 119309428007063)) (node (lf 4362543153) (lf 1098987171132375110) (lf 4362543153) (lf 4362543153)) (lf 16577880275) (lf 107214463991860)) (node (node (lf 1417261) (lf 963875879145537600) (lf 1417261) (lf 1417261)) (node (lf 16309215443) (lf 8707836062781040951318) (lf 16309215443) (lf 16309215443)) (lf 14093884496544902529086) (lf 819738700702728216))) (node (node (node (lf 11208417415) (lf 85767544733724) (lf 11208417415) (lf 11208417415)) (node (lf 134702591025317) (lf 972862741059141644) (lf 134702591025317) (lf 134702591025317)) (node (lf 8523620447) (lf 1153056760509939822) (lf 8523620447) (lf 8523620447)) (lf 3547567)) (node (node (lf 46732801187861) (lf 917588) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564851) (lf 1130512369261789222) (lf 1564851) (lf 1564851)) (lf 16577781959) (lf 3506559)) (node (node (lf 990895282651873428) (lf 95663954657326) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1630403) (lf 140754334580840) (lf 1630403) (lf 1630403)) (lf 7986896951) (lf 13087146080)) (node (node (lf 8707709976289488486564) (lf 117653516222536) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 135804250415303) (lf 8560262118987189125158) (lf 135804250415303) (lf 135804250415303)) (lf 3162371) (lf 83568521478168)))) (node (node (node (node (lf 1597579) (lf 100066027552796) (lf 1597579) (lf 1597579)) (node (lf 7010555477762724118670) (lf 138546787385428) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5973385289) (lf 9003074054247129382960) (lf 5973385289) (lf 5973385289)) (lf 3244303)) (node (node (lf 9887652997285959254020) (lf 100067235512366) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 101717107957927) (lf 1062934733740933134) (lf 101717107957927) (lf 101717107957927)) (lf 1892515) (lf 3359067)) (node (node (lf 100615582834835) (lf 810742497369554988) (lf 100615582834835) (lf 100615582834835)) (node (lf 8389107741) (lf 140749300785200) (lf 8389107741) (lf 8389107741)) (lf 62129722466349) (lf 12080930868)) (node (node (lf 10773348927598900822020) (lf 98963563315252) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729259987013) (lf 9003056017858387312648) (lf 57729259987013) (lf 57729259987013)) (lf 7986683961) (lf 117657945423896))) (node (node (node (lf 10000343173) (lf 9371720694350722990108) (lf 10000343173) (lf 10000343173)) (node (lf 11879702701) (lf 1130494775062216712) (lf 11879702701) (lf 11879702701)) (node (lf 12765696389844770111562) (lf 1153030369411907652) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 3260711)) (node (node (lf 1171591) (lf 139650057355316) (lf 1171591) (lf 1171591)) (node (lf 35737953558581) (lf 1062934734143586324) (lf 35737953558581) (lf 35737953558581)) (lf 6778560549) (lf 3162479)) (node (node (lf 1677893641) (lf 94564443062316) (lf 1677893641) (lf 1677893641)) (node (lf 516151) (lf 1062957274601717828) (lf 516151) (lf 516151)) (lf 17114718383) (lf 17047249022)) (node (node (lf 819750800901554310) (lf 963870381587365942) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12249124504285601153036) (lf 7969876226739257507860) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 14020088513050675347548) (lf 783709903146827800))) (node (node (node (lf 2617368583) (lf 864776895999770652) (lf 2617368583) (lf 2617368583)) (node (lf 64324987412517) (lf 140754333794312) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510321749) (lf 1153049062452035672) (lf 6510321749) (lf 6510321749)) (lf 3522869)) (node (node (lf 1543675923) (lf 786504) (lf 1543675923) (lf 1543675923)) (node (lf 105565532897432) (lf 882795697320525860) (lf 105565532897432) (lf 105565532897432)) (lf 7449927751) (lf 3375485)) (node (node (lf 119309428007049) (lf 810743596881182766) (lf 119309428007049) (lf 119309428007049)) (node (lf 141300197728441) (lf 1062968269717995608) (lf 141300197728441) (lf 141300197728441)) (lf 2007157) (lf 100066497790006)) (node (node (lf 59926672416781) (lf 105560633147456) (lf 59926672416781) (lf 59926672416781)) (node (lf 64327135043605) (lf 1153040261929697302) (lf 64327135043605) (lf 64327135043605)) (lf 141304358953199) (lf 9297978751853001097240))) (node (node (node (lf 1122313) (lf 1134992876326518812) (lf 1122313) (lf 1122313)) (node (lf 134702322458773) (lf 1062934733606715404) (lf 134702322458773) (lf 134702322458773)) (lf 1040479) (lf 3342661)) (node (node (lf 99516339626131) (lf 138552827412566) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466539) (lf 1062940781927301158) (lf 1466539) (lf 1466539)) (lf 7584161865) (lf 13087473688)) (node (node (lf 1288081174635397134) (lf 1144009971320225838) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 46734412161093) (lf 1108015261108060268) (lf 46734412161093) (lf 46734412161093)) (lf 69826975031351) (lf 6420169582758764707864)) (node (node (lf 8707709976289488437388) (lf 138546787385416) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8191327264458147414166) (lf 9076861025044543668262) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3326211) (lf 963853888913047576))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 963853889584152600) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 61026184060943) (lf 6443139148) (lf 61026184060943) (lf 61026184060943)) (node (lf 1777753) (lf 9002839867066505691184) (lf 1777753) (lf 1777753)) (lf 3383707)) (node (node (lf 9740205143286557491204) (lf 1134992876326748188) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 9002857884217955877012) (lf 738675560569667598) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1585320401457348696) (lf 3342663)) (node (node (lf 6641530511650192507012) (lf 17046683760) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 2056347) (lf 1130511270421233712) (lf 2056347) (lf 2056347)) (lf 15638249700) (lf 810737553593761820)) (node (node (lf 794649) (lf 864790090139303988) (lf 794649) (lf 794649)) (node (lf 125357547602052) (lf 140754334695542) (lf 125357547602052) (lf 125357547602052)) (lf 1144050111280365782) (lf 7895909108658213191704))) (node (node (node (lf 872488965) (lf 117658213859356) (lf 872488965) (lf 872488965)) (node (lf 8781505959233624260750) (lf 138546787516512) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510288921) (lf 1153056756349190192) (lf 6510288921) (lf 6510288921)) (lf 3440925)) (node (node (lf 95118293049483) (lf 11677728814) (lf 95118293049483) (lf 95118293049483)) (node (lf 100617327796375) (lf 698140415546802196) (lf 100617327796375) (lf 100617327796375)) (lf 1990819) (lf 3440993)) (node (node (lf 118209782145159) (lf 819749696624312364) (lf 118209782145159) (lf 118209782145159)) (node (lf 12685058221) (lf 1130512370469748792) (lf 12685058221) (lf 12685058221)) (lf 1135037413930598572) (lf 1597512)) (node (node (lf 810742502000967812) (lf 1144013269855010868) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57730333745221) (lf 7969885229540465754124) (lf 57730333745221) (lf 57730333745221)) (lf 1693418338862825528) (lf 6420241640352802766872))) (node (node (node (lf 13221601413) (lf 783712103512260636) (lf 13221601413) (lf 13221601413)) (node (lf 3691421747) (lf 972862740790706184) (lf 3691421747) (lf 3691421747)) (node (lf 1810587) (lf 9003056050843736145988) (lf 1810587) (lf 1810587)) (lf 3440941)) (node (node (lf 11879440525) (lf 12214730806) (lf 11879440525) (lf 11879440525)) (node (lf 35737953542169) (lf 882790749182656534) (lf 35737953542169) (lf 35737953542169)) (lf 16443613413) (lf 3408241)) (node (node (lf 5972893705) (lf 1135001672419541036) (lf 5972893705) (lf 5972893705)) (node (lf 12953575607) (lf 1130538759554515012) (lf 12953575607) (lf 12953575607)) (lf 62129722695729) (lf 107213927055404)) (node (node (lf 1400875) (lf 100062001201206) (lf 1400875) (lf 1400875)) (node (lf 1958087) (lf 7969741119849947774998) (lf 1958087) (lf 1958087)) (lf 141304224719085) (lf 9371729699350954491928))) (node (node (node (lf 9597689991) (lf 9371810766343270563868) (lf 9597689991) (lf 9597689991)) (node (lf 93091568025198314593222676) (lf 747682759690207244) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8389369941) (lf 9076861061328427384936) (lf 8389369941) (lf 8389369941)) (lf 3359035)) (node (node (lf 1220629) (lf 14362001484) (lf 1220629) (lf 1220629)) (node (lf 417835) (lf 1062939682415673380) (lf 417835) (lf 417835)) (lf 16040927463) (lf 3506557)) (node (node (lf 1269907) (lf 819750796135940142) (lf 1269907) (lf 1269907)) (node (lf 1153027620231151800) (lf 1071984265065775208) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 138554908754148) (lf 1135014321366990912)) (node (node (lf 130303739125901) (lf 9298122889031309770816) (lf 130303739125901) (lf 130303739125901)) (node (lf 1761367) (lf 7969885242734605287460) (lf 1761367) (lf 1761367)) (lf 9408965512754617893054) (lf 7896071238244798824472)))) (node (node (node (node (lf 1335429) (lf 1134990677303361560) (lf 1335429) (lf 1335429)) (node (lf 91277957943850287122169894) (lf 1144031961552699468) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6510288983) (lf 1153029268558086192) (lf 6510288983) (lf 6510288983)) (lf 3260681)) (node (node (lf 10268778629) (lf 11543314476) (lf 10268778629) (lf 10268778629)) (node (lf 31339772698647) (lf 882790748645785614) (lf 31339772698647) (lf 31339772698647)) (lf 1925349) (lf 3490125)) (node (node (lf 810733704834072708) (lf 783720898799976492) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362575917) (lf 1130522265537675312) (lf 4362575917) (lf 4362575917)) (lf 16040960235) (lf 107212853477404)) (node (node (lf 1351843) (lf 98962489540660) (lf 1351843) (lf 1351843)) (node (lf 12027736542807803314182) (lf 1153029265873731592) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1144050110474928310) (lf 9371648634557661675544))) (node (node (node (lf 1409392645) (lf 139648446742556) (lf 1409392645) (lf 1409392645)) (node (lf 62126769446959) (lf 698136016694919176) (lf 62126769446959) (lf 62126769446959)) (node (lf 1777816) (lf 9003074058645175894072) (lf 1777816) (lf 1777816)) (lf 3178789)) (node (node (lf 95118293049477) (lf 100067638165556) (lf 95118293049477) (lf 95118293049477)) (node (lf 7010591510958326464662) (lf 882790749048438804) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7852597349) (lf 3195235)) (node (node (lf 963870386017198214) (lf 9298023798844391161900) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 16980091053) (lf 140754334187576) (lf 16980091053) (lf 16980091053)) (lf 138554371768492) (lf 1335392)) (node (node (lf 1368103) (lf 1144013269855109172) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 8560081961807954444302) (lf 1663051) (lf 1663051)) (lf 1024123) (lf 7895981166252251250712))) (node (node (node (lf 7231862348606289805445) (lf 9297969746852769595420) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12282388627) (lf 1062934733338279944) (lf 12282388627) (lf 12282388627)) (node (lf 1728715) (lf 8560262136579375169606) (lf 1728715) (lf 1728715)) (lf 3457327)) (node (node (lf 1450127) (lf 12885590080) (lf 1450127) (lf 1450127)) (node (lf 11511056563710617616408) (lf 1044920335768289302) (lf 11511056563710617616408) (lf 11511056563710617616408)) (lf 16443547813) (lf 3252619)) (node (node (lf 119307280507029) (lf 1135001672419770412) (lf 119307280507029) (lf 119307280507029)) (node (lf 17114325175) (lf 1130531063107223622) (lf 17114325175) (lf 17114325175)) (lf 7986913395) (lf 1135014320024813612)) (node (node (lf 15772000427) (lf 100063075106870) (lf 15772000427) (lf 15772000427)) (node (lf 16040648847) (lf 7969876227838769135638) (lf 16040648847) (lf 16040648847)) (lf 9445872513899808129212) (lf 9297969744653746339864))) (node (node (node (lf 10134610055) (lf 85769423749148) (lf 10134610055) (lf 10134610055)) (node (lf 134702322573461) (lf 1130511268005314572) (lf 134702322573461) (lf 134702322573461)) (node (lf 16980353181) (lf 9076897092324469669996) (lf 16980353181) (lf 16980353181)) (lf 3408193)) (node (node (lf 29139004497941) (lf 17046683724) (lf 29139004497941) (lf 29139004497941)) (node (lf 1548459) (lf 882796796832153638) (lf 1548459) (lf 1548459)) (lf 16577847527) (lf 3408255)) (node (node (lf 10478164998020038557708) (lf 864786791604420654) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 565315) (lf 1108013062084804712) (lf 565315) (lf 565315)) (lf 138554908639412) (lf 138551552344140)) (node (node (lf 130304812884133) (lf 1144019866924875840) (lf 130304812884133) (lf 130304812884133)) (node (lf 103367511432038939215151126) (lf 9076590809066900946982) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 141304291885248) (lf 9371810764144247308312)))) (node (node (node (node (lf 1335431) (lf 94568469331996) (lf 1335431) (lf 1335431)) (node (lf 131403519221927) (lf 117654187327572) (lf 131403519221927) (lf 131403519221927)) (node (lf 53332287332425) (lf 1153040263674527792) (lf 53332287332425) (lf 53332287332425)) (lf 3244301)) (node (node (lf 7453250302387237781643) (lf 11543642156) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 65424633159703) (lf 1130522263255973902) (lf 65424633159703) (lf 65424633159703)) (lf 1925351) (lf 3359063)) (node (node (lf 5838675991) (lf 810742495758942252) (lf 5838675991) (lf 5838675991)) (node (lf 8389107765) (lf 1071953478740197424) (lf 8389107765) (lf 8389107765)) (lf 68726792478765) (lf 13087637548)) (node (node (lf 1351717) (lf 98961684267060) (lf 1351717) (lf 1351717)) (node (lf 15503777927) (lf 8560262102494514708488) (lf 15503777927) (lf 15503777927)) (lf 7986913337) (lf 10201137176))) (node (node (node (lf 4630683653) (lf 774704902915325980) (lf 4630683653) (lf 4630683653)) (node (lf 1369155863667154990) (lf 1130485978969063432) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 778323) (lf 1153055657374416952) (lf 778323) (lf 778323)) (lf 3162407)) (node (node (lf 11745222795) (lf 117659824472116) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651826838) (lf 972862741596012564) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7315693605) (lf 3309929)) (node (node (lf 1677910025) (lf 94565516771372) (lf 1677910025) (lf 1677910025)) (node (lf 532543) (lf 1130522266879852612) (lf 532543) (lf 532543)) (lf 17114718443) (lf 16912769148)) (node (node (lf 88859811120685952352403462) (lf 7896071254737473241142) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59928551661581) (lf 9076770939857856561166) (lf 59928551661581) (lf 59928551661581)) (lf 2056435) (lf 9371720692151699734552))) (node (node (node (lf 2617319431) (lf 9297978754052024352796) (lf 2617319431) (lf 2617319431)) (node (lf 1482805) (lf 1130537656016338952) (lf 1482805) (lf 1482805)) (node (lf 1663131) (lf 9076861042636729712710) (lf 1663131) (lf 1663131)) (lf 3309873)) (node (node (lf 1450121) (lf 622664) (lf 1450121) (lf 1450121)) (node (lf 106115288703129) (lf 747687708499165220) (lf 106115288703129) (lf 106115288703129)) (lf 7986815079) (lf 3539321)) (node (node (lf 101715094446217) (lf 810743595539005486) (lf 101715094446217) (lf 101715094446217)) (node (lf 11806208975238779568176) (lf 140754334302278) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 16577880243) (lf 98966986031156)) (node (node (lf 24741897609229) (lf 105559559340096) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134419) (lf 8781623039076013375510) (lf 14430134419) (lf 14430134419)) (lf 14093884496544902398014) (lf 7896026202248525037592))) (node (node (node (lf 13355901063) (lf 85769423781916) (lf 13355901063) (lf 13355901063)) (node (lf 134702591025301) (lf 1130522263121756172) (lf 134702591025301) (lf 134702591025301)) (lf 794719) (lf 3195205)) (node (node (lf 83418980840614172431630340) (lf 16912449620) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1564843) (lf 1130522264866586662) (lf 1564843) (lf 1564843)) (lf 16577781927) (lf 3539327)) (node (node (lf 990895282651873420) (lf 95663149383726) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1663171) (lf 1071986464089030764) (lf 1663171) (lf 1663171)) (lf 8523800663) (lf 138551552344176)) (node (node (lf 8707655931444491223180) (lf 6443139144) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119311441649815) (lf 8707836071577133973542) (lf 119311441649815) (lf 119311441649815)) (lf 3187075) (lf 963853888912982040)))) (node (node (node (node (lf 1335443) (lf 105563585773596) (lf 1335443) (lf 1335443)) (node (lf 8781505959783715651750) (lf 139646433230932) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972287513) (lf 9076861030542101807152) (lf 48933972287513) (lf 48933972287513)) (lf 3277077)) (node (node (lf 9887797112474035109892) (lf 11677532206) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 135802102669491) (lf 1071941932995690510) (lf 135802102669491) (lf 135802102669491)) (lf 1990891) (lf 3391835)) (node (node (lf 118207768879251) (lf 810742498443296812) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953559221) (lf 140754334122032) (lf 12953559221) (lf 12953559221)) (lf 68726792233005) (lf 12215148598)) (node (node (lf 88255274414894044026257412) (lf 1135006070465986612) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 40136939708425) (lf 1153049057083326472) (lf 40136939708425) (lf 40136939708425)) (lf 7852597337) (lf 10201333784))) (node (node (node (lf 11074084997) (lf 6641611578635998052380) (lf 11074084997) (lf 11074084997)) (node (lf 12953460911) (lf 792718755695558664) (lf 12953460911) (lf 12953460911)) (node (lf 1827037) (lf 8560262135479863541828) (lf 1827037) (lf 1827037)) (lf 3309863)) (node (node (lf 1433743) (lf 12214403126) (lf 1433743) (lf 1433743)) (node (lf 31339772813337) (lf 1071941933398343700) (lf 31339772813337) (lf 31339772813337)) (lf 15906709733) (lf 3244399)) (node (node (lf 5972893717) (lf 94565516804140) (lf 5972893717) (lf 5972893717)) (node (lf 8523341879) (lf 1071964473856475204) (lf 8523341879) (lf 8523341879)) (lf 1144045712696983726) (lf 783720904101576748)) (node (node (lf 1035927981531652258) (lf 100062001168438) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12249124504285601103884) (lf 7969885233938512265236) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 14020088513050675347516) (lf 783709903683698712))) (node (node (node (lf 4764852231) (lf 7896071240443822080028) (lf 4764852231) (lf 4764852231)) (node (lf 31339638464533) (lf 698136016963354636) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510321741) (lf 9076861052532334362712) (lf 6510321741) (lf 6510321741)) (lf 3359031)) (node (node (lf 10134659219) (lf 917576) (lf 10134659219) (lf 10134659219)) (node (lf 105565532881048) (lf 891802896575283236) (lf 105565532881048) (lf 105565532881048)) (lf 7449927719) (lf 3391869)) (node (node (lf 828746454143238280) (lf 810743597954924590) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 141300197728433) (lf 1130534362850115672) (lf 141300197728433) (lf 141300197728433)) (lf 8389566549) (lf 107215269199936)) (node (node (lf 59926403915789) (lf 1135012667535818816) (lf 59926403915789) (lf 59926403915789)) (node (lf 102762974726248130400632900) (lf 9003056025554968707094) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 141304358953183) (lf 9371765728147973521432))) (node (node (node (lf 40133852209159) (lf 1144000075715477532) (lf 40133852209159) (lf 40133852209159)) (node (lf 6936804533563976614036) (lf 1071941932861472780) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1827031) (lf 3162439)) (node (node (lf 86321931657349) (lf 917600) (lf 86321931657349) (lf 86321931657349)) (node (lf 1466523) (lf 1071947981182058534) (lf 1466523) (lf 1466523)) (lf 13282160193960349040712) (lf 878307490654584856)) (node (node (lf 237593) (lf 819754093060210740) (lf 237593) (lf 237593)) (node (lf 97926681079912863791333380) (lf 1130538762238869612) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 140204310421719) (lf 6641530511643681980440)) (node (node (lf 1433647) (lf 139646433230920) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061571222) (lf 7969822198936891752496) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3449251) (lf 83569326850072))))))
set_option maxRecDepth 524288 in
private def p19751 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x101214ec191054a13dc0df41c38322070c0e0829d042935060c88d408d271b843494d2986de12c46944d5f86e2357a2e4c5c90a5d0e061b78380836b06340da4d6786560c2269ac18d1a8e083469a4d03898e340a6b2c4d9071d32d60c88cb49ac700a40a180869ac303040114d5f87d20e42695c18d1a5532d61518cb49abb136c69b4d5b896213542a284fe9a2b15442668d149a8313dc6a046b98c261ae427f4ce98a7a33a26acc54709fd055e0ab8d589a97341c04046db80ee352a09bc13701010fee1ba807707f60e6235dc6db0d751b3e05a861b8db2186a35fc6cf0d7d14860ee84b5076e148269ec13d01010a2602c813501ba0a2231bc63704690a2614b83ed051234f211bc18d046d05660ac8d59807a0242361c5350c8219b436146678dda199c1744d37831a34da6abc5510b0d35561478d3c8d0f01943438d3c9aa7064465a4d518c7a02d2343c6870c81353e19081f28d07019469e4651816a18743414237836608dc31bc6510c6d188636c8620870f0dcc1c34089831a0222290c50d0a41353606e811a9a9713ac6694d49893612740114d2f86e20a5c2708d3d0d0b34bc3424387808e0e1a671c37509d2338a6a3c4dd071d35161a982ce8d5f1b6c357848a9a8713ac2b74d1584ee15b2045c4bf0a0502262718d1480030224000808a9a830a940e1444988921492681c5510b8e159a33bcd030ced34fe01684029a7b063427281b49a7713b46724d398322070a684c18d02720a3c68480889a6f080c0d94d358d0a34bc0d946878cda1a1c6884d3380860422670c21719c132160048019190934c613b810c9a5f1a8431f4d2d893e14fa695c2050365112624f856688070dbc25c83d907010e261ba83888803100422484029a530f6c1c04d27899a33f2692c3731909348e09b808689c313841f683908c231a843084d2182a601a404842b789ea01b41cc42b5856a0bd415b46c18982141a01ac18b006918f631d861d8d9e1872311c00d001204a2144c11b0c7a1b04311428585120bb41424cb580f232d2660c351198115be2618500825f111421f834f0bc504b60978015025915ae0c78045034d041e06f81068a5f15bc248856a8a5714bc247852a9a3f1b94324c6cb0c9134762b0856313bd31fe06f812a842308442d88c7e8d7319b435c419b831600c40ef819a8b1f037c086458b8b1612642c741c5832213dc0e246f78dee19ae17486750cd5198636a86609a3715ec68cc5770fbd300627785dd0b1105de0b2817697ff2ffc6004d17832607340114d0180b2340268ac291036919fe1a483628bef18242fb867f071d344e00b84a89a2313941c7c371071d0e0e1b983829a1f0dc403283909a1b09241844d0b832213cc2544d09836a341e64086089a0b0214318c6311a071b6c30546558d9e1952359c4ff0366320435946518db21942680c371071e021433f86d90c111bae37586ed0d2133fe2af88b48d2b1b5434a4cfd86e60e2602083888ab3156422c4555895216dc2aa845899f70cd41ab46d38dc616a42ffc5ff0da533e623085bc86ff0dbc1bf4cf78c5e33d636c867e99e7062c0cd45bf8b5e16fa2dec5af0b7933c6273850099df131c2b3403584be12cc01a819c8213037c08444358b6a12042c285e2877f0c6c28f85c287770eec21a83be8b9f0d2c2f241118b6617342e78551098e12a2085c10b001a04421b6c18f007e133c13a81ac86d70db4175836a99db012c1c24ceb87ae0f241fe4c1b98f61a8a60ac23b194530066098c010b3a306a5ffcceb17fe166c60a4ceb8b4616646044ce986a2179a673c4b3033533960c88ce499a70dd46694ce58546070a671c3f5073133860c884ed03810946128830899bf09241584cdd809604322f3c5b50bcd1996360866487170dcc1c54cdb86e6063c02680228d7b1b6435e4cd995422a7c22c4cd789a201341c3467b8d4219ea66ac6db0c61334e1fb839899a303841844ccf809209f4086409782d2025a10ac21504260c22666c3c9078e088a665c4f7038533260c881c4998f037c0944cc587922c22661c49f0ad133062da84830a7a179265fc19109f2071265ec32306d132ee33c86178d9e185a657c32506d119760b28cae8c3f1b0430f46058c0a197265cc5b30b9d32de36d8676996b13e40e14cb38d461a5e37686968c8b1b843224cb18dbe1a9234dc6ad0d351a662ff8698995b05946564caf864605da313c65b0daa189a656c46f066205da655c561062e1702654c50f0a4d1b16362854a8a1712342c445098a12123428546c989de1622362c6eb0dda1b12300c6010d91324e18c8c92994f31ec36e4ca58dde1b7c64d4ca386420d8a64dc3151935328616b8c78993f064c0ca8308993b072c0fc4c878b5e321a0b1c16104d6058a303c6070cbe0a6a64dc5af08da15842e046258dc2189232cc6e10cb10dde1bb837908b1326620583d307c5325e1e983ee992b146c0f14c9388da146c2e14c918492072c1938308991f16bc164856106ae16fc646c6df0cdd322e194810102e93226123829a990f11b42e04c85899a0e22641c62f19031b6431b46738c0a19ca63fc5d90de6193e365864e8c9b1bb43264c7d81be008a36fc6e10dbd18b637a86ad0c5931ee37686ea98f30c7c1b14629864e07d2301c6030c5131de24f848f066211bc0ba85d1020215b20bac16502e9) (ReplayFast.packedGroup 6 0x13fc2a280d5183d04262848c6709122fb42598dc118da135409881090a6a182c3088cd50d6e067427f82570a8a0b2c60f8c731ad630c2084cdbd18ae00ec5d0805500ae2f845fe8145021114d66e0803b010a2e82244cdc100762e846ca8bb900a602146ca8bb918da142463384d50c1218446cb86bd0d6e307c2a284ff091214d26cacdbd1b29365e01d8ba100a601142848c6718da18246408d9717fa370e1068d2e9b8300ec5d0802b005a2fb46258dbf89a20e1a6decc6d0a12319c26a803b174234040128dbc9b2f14246338b7f16fa07ac0d58013099e365c6184dbd80762e84015802d17da312c268838a9b77130c1c34d2580963492695c4df1a5536e63608c6f0977098425d46cf89be009c36744bb897606726dbc249056515ae2b58c569b6b051c62f4db380762e84012802b03562fb26d6c4c318951b3e10680851a0e06ca2b5c3c917710a86367860883cb13b428341c389f207020a9c1e50611004e0a981eb035615ac246848f04d2070c10a8013037e074c150830882a709c46d6403b819a00ec5dc817b17c2054c2174d9f80ba367a6d8c03103b233ca01bc03704be06726d4c061051e06d26cfc0930c7935e626781ac818b09241a682b28077035c60f80c50076319c6cf8d7911bd00ee062803b1b362fb26bcc0c500762fb46bc8c671b3713146c9c4eb0a0935e601d8bed18be0e9c1f4486b823e0392062cd7918ae00ec5f68c5f018a0e6c1f4ccd71895031601d8bed1b2600fc26281ad064e035c60f8d9b1772019c062809103f20bdc65083e918620d5446543e99756364c1938c5700762fb462f827302a22f0c0b88be1080205b41f4886a9b372df45bf803b17da366c5fe8d93007e13140d6832701ae307c10180d3193a227a64ac0691929366e01f806b1b51364e01d8bed007e317c0d584c5099e364c6334d7998ce00ec5f68c5f0b3e31bc2d1836d186100ee066803a8473335435a84fe807700ec06b8c1f177236745f080d3175600c40ec8d9b18ae35e46338d9f0d3a18bc3198c810caa34c411c8bfd06aa04226cdc0d31756035c60f81d9032e07dc01d8c5f1b3635e46334d9b8742223a084ccb5186100ee01d8be1019a367201dcc4b0076034c5d5403b81ae307c01d8039097a317c0ec8cf30c6618d430b86550cf6366c6d78bc3029604240b580cd013a024c5dc4d9b98be035c60f839b1b36315c5dc8093078e02746368207027f0604119403b832e317c06b8c1f007a00ec0478bc3175607dc0ec813f0f2136be1ed8380846f017410184db046d367e2a28d9e9b5b07b40d34dab9b3a2f826d4c4ed098a369e69c81c1035a32440d54da589a206b26d1c32106c60bdc0fc4da18dee17526cfc3c718d936760bd8bb89b370e6c6ca4d9985760ad414788c29b2f16846374d958792315a6b6c0391ada06726c9c59f18dd357e2f985eb06b2179a031c0631abd364616a83629b1f0c240f3c1e70a220252328c05f1a8e081c3284d8d849209fa6c5c4f70381362610c83088a6b081c29a4d87892e14926c2c513012b02540e94cbb896a024c01981dd014232ec1bf4d8389ce022a6c0c4c119e135fe1a783089afb13241c54d7b89720e0235fc6b30c76122435f4d798082356231ec2030c7935de27485069abb13a46ab46e180da1b826acc4c307152b8656f8ae108b135562fd863e9a6b339c25880370d6a32dc1c04d3180ba3572697c4db0365339e25884fe995713c41cc4c9582a20242649c6850d0531de05180228fd3024c106863d816a18f40d9461f89e60702003c61f000d1e263f481810f111afe35f85348ddb13e41cc46e189d60e62359c4db0d651b662568d5889bb137469a46d58b7231da365c31b19291ac60ad8d308d5b014c6ae45218a861482355c0571a6d1a860328d2e89c30dc4270469f80ca355234ec18b19cd0efe2d783be8b8b16bc2e24199831606620cfc18b033d06760c5819c836f06340db439186e20e420d9c18d036506c60c681b08bab16c42ea45db8b62176a2ebc5b10bad1a3e2d78c928ceb16bc65545c18b5e17022e1c5af0b8517662d885d88cc719d4331462b8cea18aa346c6ad0d5519b6356868e8bfb19b42fe46138cda184a2fdc6a10bf5186635086188d131b2c346465b8daa196a2fcc6e10bf10ba637082e88cd31b84344443d8dda10f232fc6ed0cbd17d636c85f489171ac4245443d8d3a10f22fcc69f08790ba633482e8800f17e400345f58bea001a2fdc5fb000d17f62fe80069a8f017c6a342b786ea0ada0cdc4b7033534460328d1099db0dcc6764c15869230522e7c5b50b9d339603a8ce499a701dc66940e582ce03922adc5b70ab5074e0c981d28bc716d42f145e58b6a17920e0c191038106fe0c881be82e305940b8417382ca05ca0bcc16502f106b60c781ac8353063c0d441ab831e06aa0dec19103790e161b983848b9b16cc2e6439986ea0e6212ac19504a9069e0c781a68ba316cc2e84c87863a321a665c075199533a62418ce887f713d41fd4d3b80ea34ea21ac34f086932fe03c8cbe99af0dcc66b4d7585fa0bdc15841fd8046126c0e041f783ee0bbc0fe4d29874e34a26b9c093016935c61ba83f5056d35be264838699230d346484d6d84ae04326a0c06b1a81190633686409ad70d8416f409f82da027a359c18d040a15143594ccb83220ab46654d69889e)) (q (ReplayFast.packedGroup 6 0x175a5dec33f177315e42eb4bab848e199a5d0c31308ca026c5bfc0f502dd1b3e2ff86e28d371a6c37a46ad976a05ec5e94677815a05da332c1f3039e1492307c16d177917de1a382d118f1172626281a88ad70d1c16a83668aa712f46d8451380a6020201bc141006e123e3188000891301bc63e43e989ca06ca1c3c56d0ace09246b342cf9a0a36c20f5c0e104a904de0ea8232818f04dc1844013818e0f3400941458052358c33b8d28820f0f746bd403b893e15b2009c03b174207ac5dc8053028a312c01680850c1233d40098bfd018e0f1c08341eb818e00ec5d0814518960e7c0f5420b896600ac26d80530c16182466a8c810d3a06743568d2f036a091c1898209041609e6333864303c5051667681448217056c085421b80520ea46d741ed89a201340d5414597861424633801317fa136c01d8ba10a2612241f441079a22315a009c01318ce041c6188d3b1b55041e01d8ba1028a004c633810717da2ee406384f303d9041e0098c67020e031a10cc55304a907b601d8ba10056014c040860b19aa36e2083c4c519e1004e01d8ba11772004c60f80c709e62dfc5be8513020e04c4000860b0c1e32dc3328279038234e410d8219051607b41c38c4b09620e040bd8be119ca0a9c618830906aa0b3c12b856318e61724637438783da031c279851300762e8409880010c1633545bf8b7d091e2fb4259819d071e2eac1c384cd18de1684131859f18622f0c0ad8c5e891f13440268da683db031c279803b17422dfc5be8025005600b45f68c4b09a236cc0f681ac84f3144c01d8ba11772041c09880010c1233d402980791aca315a0f6c1c1192234e2083c03b1742004c06384f316fe2df40838bc304f22fb46d5807519ca070469c8c31043608641538141061200ec60f80d906aa01140f68795063e069a13cc51300762e845dc8053020e2f0c01480850c16335406384f3006a30c46728daa820f144c01d8ba10026307c5dc80c709e6014c5bf8b7d1b5601d406f81c11a72086c10c82a70612041c5f6802b0966123c042860b19aa35b40ce8c4b04ae3372083c04904f2069c19681068a2700ec5d083a507d30fa462b448f80762e84021804b1756312c1c783ab0c6a18440f4448980523402201c21b1b110fa61e380c6871f12cc6d842ab868e328213ec255092206b213dc4d9074a00ac10bc4b307e504de28981d28027031c10b84f3177204dc6338ce100f206fc62b827b0026182c66a8cf1018e00ec5d084ab091e1314260853f17da31bc241834f005633cc0ce82610bc607546188361048509ee01d8ba1073e36b42824137818e2ee401d8ba1026e004c1d281eb878e315a009c03b1742014c0f48bab00262fb401580848027031c10b84f300762e845bf8b7d03d601140e081ab002601d42688c3117c2312c09c802d010d04de01d8ba11772014c09b4153893e123c2b6413780762e843048cf5018e085c27981c100f2315c1d28d64818f00ec5d08c6d0a12319c0638bab026e0fa45f0815317da0aac60f827d17fa0e3c5dc81e904f618246188cf5196a339a1c7c489071e100a244c03b1742014c02c856a855712cc26a8545047236c213ec03b174231b402b8137018e2eac36780cf177109ee2848c6707d22f8409b80c7175631b401d8ba103d2182467a8d4718ae168c27c8cd318bd07a601380530109054e1f48be1026e00ec5d080c71756009c636850918ce2dfc5be85f70c16183c65b86650912151460f8cd7189612c41c08d2317fa01d40a9804917860f7463784cf04f606a42b681e90932154c10a81c084f701245e1803b17422dfc5be8257034209d413d826d186208540a081bd04860a2c6a2415384fa31bc267827d18de14246338c6d0912151460f8d2317fa0fa45f0807516fe2df40d6827b04da08540de81ab0556054a691cc6d0bee04dc0638bab00762e8402b86cf071e2ee213ec50918ce335c62584b1026e00ec5d080c71756009c2fb860b196e0e0413e8c5f07d22f841ee85a1178630c40ad80df04e60432244c5f70c221adc244427d84fa17da673cd4718ad17de1f48be1026e00ec5d0840300ae01645fe80010bee315a35ec3f70dd917de27c803b1742334c6da4403826e00ec5d080c71756009c042427d84fa17dc625427d8c1632dc09b803b1742031c5d580270a12319c2588daf08062f0c637804904fa35e22fbc50918ce134402685a30b3e30c4637853584ea06b2244c13718da142463384d509fe339c255848918950e3e3048cf5026e31b42848c6709aa0f241c78c5687d300ec5d08055026e31b42848c6709aa0fa462b85f7026e00ec5d080c7175601540138d2287e71ae404243e98792367209bc50918ce0fcc5f083e917da12cc09b43e980762e842848c6707560fa2244c04d07150fce0638bab0a12319c01d8ba1074a315c1d68c5f18da334c27c83c917fa2ee402b820d012635446e14137818e2eac01d8ba1004e015409b803b1742142463383ab1896031c5d580270c1633541f9819c87e30f041f843f3870633b42668bc304c631ba1f8c3f307e21162063c50918ce00ec5d080c70756312c084c0470709031e01d8ba102121424633848917da12cc63684d5018e307c2a284ff0d6e184400040c780762e8429a8053018e2ee229ac1090a12319c2448bed0966370463684d500762e8404386110d6e) (ReplayFast.packedGroup 6 0xbc418181f91b9d08e6178830303f2373c17c82f1060607e411c83cd043a36ac0b381691baa07746e9873f00460dcc3a283b715de080c5474dd594ce297c532820303b61cfa6e9cdab03ba0bc418181f90e29373e0b381691b9d37461b987150045373e0d5818f0926008a3a2c16702d21d143a380229b570bc418181f902ce05a453e8dab0046063c57381d90e2936ae178830303f208e457e8a7d06e60dd459e8b51006613940328dab15ce076425e8cf30c5e320469b83cd153908e60b381690322008c249823914fa1d040d58ae69b9b1364680474183b21c5a11cc37306ea1d040ed84b70e8e37345368a710072373c53c854709b20e7411c869c9b9f124c6784dcd89260dcc1db8dcd19e22ce26e6c1db0a8e1d323a0c49306e61d040ee8747076e06ac56e47418356299239fc16702d21d0439f80229b93076c5324db982d2059c26a81911a6a008c6d5c493035534d60b4816719b629b4012803f009228ac53083ab1a6a13fc1ee86b7150218442678db9028236ac5354db9810e144c02c8a5f1b5b0f245384dab84ea06a26d3c193032208726cbccad0086237a6b5c1d1044535a623f8d6907a1173619885cc91970f4c20683e284cf099c4654d2988de36aa46fc46f11bd348e16482e498cf0c3c1158c669987131c661852693f311bc4fc4ce588fe0e541e842258a7a088611282f7044132461948dc8877f117c66e83be98cf07240f14bb982f60fba4ffc47b068a0f4c23285631ad5212e2c2884a93fb0b2469449fb8aee369a4fcc10111bf0cc40ba426784ce237a0dfc4f7037d27d6230867493271594132498f87ae0392421c3251971099e64882671085263618f82d706cd25fe03881bc92e708b40e4851d0136078a46cc3fb0dda0ac246bcd970dc521ce29985d89097049415945d9868a11f42ec484390860c8c4254843911e210c28e88d69087210c46b484b9042060c46e484391b2348c421884b104211945d086250d4a3742421c2d71a5a210c11681c910e621b418c809b03c6190c3248c7b0dca0d0463389fd12aa374c4ff4955869617a41b348738682119423b81831b72176c35288730dbe0d2c1df83670bd221c2425c84b0306263a46cc8d912e611bc65681750132039c080898d131e11946dc86a30d4a31ec3348693077a10ec6d9855d0b9a17a44ca8dad068a2ee44aa897f05aa372a4b9c9930132238418d846b077e1b9437386490d1a36c44fa8db9131a34b44b949f592ea34b44c7499382e205dc080845b132626344c7831b18da11dc20c8cdc91b327d4656817708b623624fac09913ea039c0ba845b08de236646c8dd1196233924fac3131b9e37341a0822d1b62192c32286490d1a1b1c3728dd513ee11dc22f8487077e176c2a5840f13f227ec29889f50bd212042e74dd588ca37426e9c47d1ac9373e11f8dcb1b220aec46e88d908be158c6e88dcf0d49374646e8db988ee36e26e7c3130cb2099412388be9b9b25d44b9847708be10642b184870d4a19a434983bd087636ca1d8c3b1012d372e1a4823f06c5210e4ba81831085372608081709b6b132c0d5487390e6060c4ff4dad8682263c4ca84770bb534b61a48db48c570c645d085650c561ba46d6403b898e00ec2944499893234b2672c8e111ae223c18d86f788d6170a13cc1c904f118b62d88579048e1bdc2eb45db845a33920bec5db0c5a05f26e1c0991b85371e333864303c137161de8439090d370e07381709b8314cc2ea4dbd88ba36e620c8486977311d45dc4db5847e32826d9c41907c536c60e4822d03c536b628f846b0b8936ae1988cb88c8f11ac1df42e58ac60c3c6ce866f06ae0b9417181e304ca196c3234d9d8c8a19646ce4da787a6102c1f74d9d83c60b9c13246058c0a1b5a6cbc69507c502e61d880b89a8f11e46a34d91868e36426cac0bf0439362621783fe977b11d45de4d7b865a02b40b880f901fe19dc221808d0046345c67080cb012d35b61e98d6b881615dc1f186eb0bad358e0558d629acf072c11e80bf0a7a0d441114d658a6617626b1c0a5004502e605c80968d9f11f45de45c188ce16a436785c09aa30d5c64685c290a70c5c4294c1f89e606fa2d3c5790bae307c2d3426784ce232a6a3c5770bad232e46e81891195099e1908c910482099c1a5836306d2328416a85e9117e23740c18d4719c22082434c41910d133860568ce09a8f071c459833d048e23842d78461062e199c36e867499c305c40fc81f301fe26fa133c26711c526fe26581ac90a7099432d86e30b81099e19082670482174c1b588530bd5099e64889bf1a8e090416b82d506420da417b826697db0c8411d8bec937f0c84429c8dd03062084237867684cf238415d8ce1137e25fc4298461015a0c5c2b0867502e207cc37180e7032e196c1334ce1857611f42bc8bbd0dde1bc436f8ce10bfe16a446e84610cea10644c64d478ba617aa6a2c0ad195934a62b185a890a726fc0c188529a4727dc0c1886899cf02b40b84ce58a661b12670c55f0ac22632648cc910f2d3376373868d090d32460c388dc990f119c33a4c7d84ee14ba362c6c50bb131e633483bc98eb347c0f04c73864a2ff2637c6ef0dbe19d2636c4670abe1702633c55f190d317e2bc8c7498af147c4434c4b994e1702618c5a9183f17fc3784bfd847e2fb61a4836897c30d241114bc38afa))) (q (q (ReplayFast.packedGroup 6 0x20e3068ac480ff012c5558041147e013456c8025161a050c03f83a316120f245458053033618c4040407f808228fc0258aab161a050c0268ad9091e066a002c05f14d22c540fe82f1060607e425a83b700fe077c56c8049155600fc51f802502ca020c04f837f0cf219f430b86130352133c58c83dd132e21d40778004813f0eac2e48b10810700fc51f81a501060eac1cf8b111b262c22041c049155600fc51f802506fe19e433e86170c260284002c083000a027a050c049155600fc09e8a3e80ff017c5348b1505e20c0c0fc874a80bf07f4178830303f203a453e82cf167a01fc527803f1b92028402f80cd1539017e5a8803f15ce12f40c5803d157a0dbc01281650126017c0b6809d011e185430c877b0bea18d4075819e81430f1c07481fd00fe293c01f8ae705e20c0c0fc82cf167a29f42a986330c2e00946e48b7704ce0be41e48ccd153a081c050837d121d01fe07481fd059e2cf453e802500fe2b9c02480b516c605141f983ab1b99051607481fd059e2cf40128a7d00fe2b9c02480b516c60eac55e8a9d00a607a40a286090c222d7464086b71a622bf46ad8b7703ca0f1c6808b5083cb135c26c8b7d16a20fd437640b5957a2cf405a839f07522d445ae84eb078e0f246698b77153a2b4c049820700a60a8430640b5967a01fc57384c5157a02d43048cf51b362d4468881e515f902d6290860d010a2d7456980590db62d4203fc5530c6a184403f8b5100b20e7c042407f896e154c31a86110c5e186c03f81e907922a7203fc07f078e0f245bb8a9d0126081c05a44b78aa618d430880010a260e7c25b42cf804a0134020804b1b922b9c5278abd059e14845ae860d15a6194c5b1869d0c5e320435c800101020e9402b8b510d7a2bf235cc16702620504311812b165a0a2c1fb82a316a21a0c57e4653804a183456986db16a2016469e460d80aa04d404045218286000428983a3096f2a741f9c3c916a10b3e3058cd519e612ac1c140a181260282074c2f1060607e40fe82cf01d20fcc1e680d887e70fcc0ee8165008200f456d8aaf095b05b440b43f3804a28ac020803f007a29b46e48a6507e629e46c08a6114ca29b417882ff0a410fce25a85470d3a335435a83c714e20e7426c84fe81d30b3c07483f3078e29c21f9c0e9059e07f401283f314f2139c256839f0ade29b2256c02507e629e402c80850c1632dc66a860d14ca12dc256460d804a059c0b48cdb009229b453081070d822a02256cdc919e62992074c2cf03fa0094178830303f21aec32980e907e60f3454c43f380b2151c25683a509b20fca074c05906e2077401280930d72183459c804d00962b9455c818b033618bc31986350bea185c308809d01d20202306c39f0c191ae62a384ad074a136435c81e88ca700941e381dd169a151c361860b0c72194c11a81ff106e012c55983cd152634c42898af3026a05042798cc915960a8c592483796620edc49f46c3895a115c0b3844d088e114c0b48cb719aa066c5708cdb16620edc1d5837e8d77077416782f1060607e46c082f1088e174444c88970a322242306c3b719751486540828707ba098c48d42cf8d8607f416782f1060607e40ff80250c1a150c2908a2b008200fc5368dc914ca12d411a8cf30caf335432945218a86077411a86530d763354290819b0cae01340208a388caf290401f8adc8c1b29fc52981dd106d0b3e18182f90d86087c11181ff03fa00943068dc9155212dc67986330caa08d42a3854316ce29fc27683c916a60164167839f0ade2cfa306c30305f21b0c10f822303fa0bc40fc804902d2059c66d81ff004a2afc69a85430c1a36ac0ee82350ca6195c35d86110a4202045578131026a05045638b211b5b0a8c3114dab94da0e7c6d6460d8a8605a40b38cdb010a182c3068cb70caa08d40ee8a6d14c212d40838a811b7229e427686c09a6b29fc59f8adb83ba1d2a55fc16902ce336c02c8dad157e0f245a94abf8a86077411a86530d7614841e48b309553009422b844d088e114c6e48a6515d2150c11a86530cae1aec308852115ba012c5548745010201641e48ae08e8b059c0988141026a2b6c56182a302511b0e178830303f207f436187450a863724178830303f2225a446c20704691d166e48744906f010441b474594fe059440b8745157e012c41bc74b167d1d160b68a7e8d8707f4178830303f2059c0b2816919b601243618b3f14fe2afc1db81dd02da20da361c16902ce336c0fe803f05e20c0c0fc850d0a861d145368a2b096a1b0c53381c109a613b469a8a788e8b07743a2874b876e22423a2c1dd14821d0457781c109f213b45988b39074a223a3a0c20511191cfe1fa82b28d87081426f805704731b0c0d941fd85e20c0c0fc8dcf04720bc418181f902ce0be40b48dab1b921d140fe821f0322008c39f874114fe150c3a64741876e375a39fca7d0e822b9a0fecdc902ce05a439f8dd30e962ddc1028afd032207f23a5c745076e059c0b48dd7004612543a5838b1ba9375e1b9874d1bab150c59f4dd38e7e059c0b48a7d14fe150c1028a6703221d340114dc99ba6372453e4dd383b207745734dd19ba2081c1018afe9ba3115c226844708a62a241028cd89b570bc418181f9162a3744534423985e20c0c0fc8239162a29a46d58dd195b2077c0b381690e8a0edc6e88b049b57) (ReplayFast.packedGroup 6 0x35f459c44ad895a2c245888b1709aa340230dc5850809186658883ab160918561068a8a8beb2be457f8d5b15dd01ce00780730a6b01f406c4521808a132c0f881aa83fb07f40c081890e1d07f638581830ec904f625f8d92819f133c29a4005800a00240678b3d04ce04f454e807300ce2d4452783a51ab22d8a09ec267000a05ec569806900ee293c5a883a50279033e13380cf149e0eac09ec50916c5033e002806700d22a740bd8ad2800b1484002850916c6059c0b480d7019e293c54e81fd04ce014c1d283ab16a22cf466d8ae7096617d40258abd027a02043058cd5033a098c5bc8613899a0e0a2fac37502ce05a40118495071514862848b630606059c178816502d2034c06a8a4f04ce0eac59e8cdb008e14822e4c16502d202c22cfc16702d2064403c80228a4307d40584513897a00e46828cf289bf234c26bc181105112d6236831d0b8512b658883a516110bfe02f806d151e0e74549423587560eb459a41c380f2070a0d9c6490ce104ce1c78657046903ae0078a3f01d628bc03882f1060604cc0fc8a4f145607741e68a3b147e0c0c17c8a53043e1d02099c133001e03ac517807300e201bc25f8a3b147e0c0c17c8d8314a6087c1028d77036508ce10286371a5504ce00780eb145e01c451d8a3f145604cc10283cd14a504ce5178a3f0266292a0d9ca351476291422682f905fe114c52c82b9080a0fb414b8964826701c451d805100e6291427281b30c7619542478a4f001204cc11980bb02ca060440c40f7851e2272003c00701ed03ae00780eb148a01dc1c8448f83ba151c11a43b5876a10f2075c00f01d601d41c8c17b146904ce0ea813281d703ac51d413383b236d451c40eb801e28fc2728a2b0126014431e400f800a03ac007805f899233f2007c0eb00be0c0c178800f031e07cc38a813303b203340c88a6705f2369c52f82030e3104ce0b28703031e299404d8728801f003c075805f08ae0c0c178844d088e114c1c8803f03e612d42478133019a023c543826702f60e741d38ac315c202d4571413381d60e441788303007e07cc25a803d00be04cc0ec8a6082670bc418180eb072200fc0f9805f02ca12b4536800f01d6017c18182f9019a023c52f8267073a0e9c5388a75078e02d453f822314c6081c0998792896b059440b817f011e1e42256c1d909590e460b381690046124c075816505f21c141c881ad012232840c0872287230dd4007805f06060bc40f98391091e135c020c39d0e4d003e075800f0082144a007c4df14f2017c18182f1031e003c0f984b515c9144e26f8b390a26137c53c80eb02ce05940b483c7169a099c1cd8b5902b22ae40b687051052008c0c3808f0ef1144e26f8a7901d6017c28980cd06060be411180eb08ae113406681c307a1144e5b3830305f22be410f820502ce05940b488190e36008c01e816d1571137e075800508ae113425f850509ce13ac06683d0891f123c53644d788ae1134223845314e2076457044b79532080c57c404182ce05a41b98041004512d60ec839089571bec0bf8702891f076456e43f38e0205fc387439182ce05a438a8717004507f60b3816903fa336c1444149956e0524556437f810a341c69542a180ae352c69540eb81d60f2406c40eb81d614245a680eb0a12292c1508b39059f0e7c13342a183520012144c027005a29b213dc92d030620d20fec02b004e29920cfc39f078e2d32075c0050606059c178816904ce067c0748cdb03e603aa074c3c703ca0eac1d280e883cb29141ce8a40833f099c02f8005033e07941d583a503fa06a453641fd83d207f40d48b3e83fb0f240d4854515ba2a3c0ec838f0cae22320f4c1a9166107960cf826700be00145158a53147215140ec838f0c6619544468a2f079229141ce8a41035313241c1419f84ce017c181816705f205a466d81a914a629042a2839d148a0f245178223033d06a60b4816719b6017c1d583a5167e2cc42a283c9167e0c0c17c8223151e067e10388a8828b02d4563414396622b74095c05904f5042e03286b281df0d540b6881e81d7143c264852881d30f1c59840a180b20e4204fc50f1a15017e02f8509162200142cc8b1b0b3e028202fc5091622017c04f8b0d04ce03a451f83ab07062c12074c041160a0e745848cc51516023c05a817b158902d60b383f70255028658c8d031639027e02f8025161a142400284ab091a132426584c7160a2c6404f804f162228fc1d58ad902ca028431a819d0976095c0858b0281431844042805900aa2c246698ac4813f2c6456c8b0505e20bfc01e8aab050e0f7403fc2631169017e5868509162200146be8b0502d2059c02f802306ea2c241ce826680bf00146be8b0500fe14245888a6903222bb4392839d1612334c1e383c9158a2c5c545806100bd020e02c8149010d01fe0b381691a91017e26f87e8800b0bc418181f903fa017c58a8a69000a2c1403f804d00962aac0208025013e2c4456c819b0c6a184451f80a101062c2402c83a50109020e669808281432c4456c819b0c5e32040ef8a3f089a0be426980a1074a2c241e384f909ea2bb458d85e700ae06d42bc889a81432b640ef888e813f013456c8b1514d2066c31a86110c5e32040258aab008228fc012809f0ade2c2427684e900b22bb458d8683051202241458ac516060554311409f8db6)) (q (ReplayFast.packedGroup 6 0x17021c0c07503810dfe07e810500450bfe16188c485f3133c2b342cd859a1e7a150c119100d0a2607d802284df1f6408b89ca849b09342ad426385020a0c02481aa846f1dcc3ba84a8846b146c49e421b892212342c641e583ca0a1a105c3270415086603581bc842f06840fb420b83ea07ee134830883d3146437b41e585fa07ea0bac32902e9067e1a185da82d30cfc2d34149816235ea01ac4e50069020e1d18082828b11746d9414386863592029c47300a505061a7884a827b017469b40b588fa02d2059c33f016504d603283e882570c944aa411b875234fa083c32d0ced03ae1888c8e806f09bc01b40e988de1732070c0790dd902d61a285d6816711e45e140b1815a3242042c5f3198101ce53b8a7508b1001e049802f000d018e1178cfa80b309041b440538812325a01bc0e1043100d603186851b51001626384488007171c2f54001800200d407580050006291c1338d6f14820e6c1d38a45027a292a001c003006b00d403680d3001d000e01a8001006e000c5254037800203ac0648a2f147e00d4181816505f20f1c52982230a8a081c4248181046e28ec27c8cd3072100d60008005006a00dc0758d6f03ca099a01bc035000a017c069800f00a601a401b817b1595014e03382ff04cd00de0348267073a05ec56340358a12000452580d3001e019c0348a9902f62b3a016c06509b900a601c84bd19e500062848000804f0064689402583061e0a001c4eb01160012000c07d000a0c0c0b282f9004e00046b7861900060e941d58235166200a40048025008601140748aaf15ba2cfc1e48223096615145478053040e212401680810542182c3048aef19aa188427c86ed197e067466983e7051603b408d8ac6805b04c409a814480530dd4002816502d2167c0588aef019207540f884db151e2b74355802b19061a72001c001004e00146b786190606059417c8b39005a0e7c5a683750006167c57c80c9043a12dc1e3881916ce05fc150400387522d641cf8b4d005a0c0c17c80090086067c55c8b6707922a64111805300060204150860915f2188427c86ed197e334c1f3828b1a9a2b3a001c131026a02d456740018006000457c8029169a00d427281e8806b000c0008af900ae009c00280350a422b92014c0270002000c57c8b1100ae00a459c802d010a18246408d2b078e2d9a000c003004e00a459c805906ea167c021804515722b9425e803700e62ca402a8acf1b5a04c40aa800116b2182c65b821a80e7000c0138029167201641ba859f008a2b9425e8043157200b400280850a26182c0ea8cb719aa041c0ce8b6b04ae00ea038c49f0a510166002816502d22d3402c8ae503e20114058405980b200a459c803500862ae425e8059005a001404280370c1618245948cb719aa33d40838daf033a2dac5ac8257098e15b42a88b6f09c22b3c0aa8dac806b00a459c816502d201c428940299ade0012001c027000a000c016802b1ade00a2001c003078e009c001807306ea02cc2cf8047008601145828b3f0a8a00d2059c02700e600146b78aef0192015c0428b051ba204aa039c003078e01cc258837b0006009c18182f9043e02cc5768b170792185444f40b3819237440598053010a04ae304861119021adc69785f481672a2409580570d6501ce00183750b3e009c0218045096201cc1e3830305f202cc11181c281670e34059812b1ab63312095c457089a111c22983c919b101ce00486b50d6e32dc66a8611070202140008055026201cc5538dad016a0522039c0730e8900d656e8aaf09662cfc26a84ff0d6a1adc66a8611006a00043068b21026236b4563407381e20672014c52115b9000e013800300520094016802b000a05940b480b103e235f456e402980523734002816502d203240588a9303aa07c40298adf010a18c434e4029800a143c05580450086011c014860b010a000402c805700aa04c45988ab315be2bcc56584b1006e36b45924029800a33540148aaf15ba12cc0ce852904c6131c5a14029996e00146e68ab3020e2d5426385288007009c0b381650052064403980031b9a2d4c26a85450256356c35b8611010a0004028805502622b2c09482a3164a05046998ab2825700140b3816916620dcc023802306fe014410b407183aa02c2001c191000a059c0b28169004a000c016802b051215141bf8651041601c401183730256050a1bfc45702ca1134223845302d204ac570428982ca05a40958ae8841705940b4812b150d01ce013800502ca05a42568025041500a6013800502ca05a401484db00e62c240f48d01041700ac56c812b83e202c2039c02909b6009c0398b53025607a60128d00825701cc5148057013200140b28169016203240f88a9f15d200ac105808480e7136c02b82050a8a1afc6954029804e00145768af315fe1514095852115ad009e002800f00120144039853500e2194c0f4802915da299c01380850c221adc6be85f48053003c29a80710ca6001403981e906fe01bc02884db0cae0a24013802914d229c4531863d14fe29840858d09095e29ac68a8a808caf136c0078051010a18246408d2f0cae08146808b088caf136c6808b5286ff003c0288b1114f22be45b3802706fd194e1e685348c7b29e45318a6715060e94350463789b20e9468041e9801e002431b8b4d075607a231bc3a5073e) (q (ReplayFast.packedGroup 6 0x92e07d824a912f01d463f488d88fe0ff2435c4f9095121a622f845d11c907960f283848f2f1bdc5c58797172d216e23785d08cff0c7c33f426d864e0684142826d04fd1bde37b8c3f073e313a40fc6f717161e5e1ce8b908def0e941d58c388db7117c22e89d28ca7117c22e897684970f5c1254535824a14d22e6c4c1098a0a022d3c5cd07090cae19585a68c4f189c3f2841113b5189e20d84090fcd17d62bd8bda83cb01340f2426d864e09b22e6c329020a011c0b8424b849621aa144c189051116fe230846308ba21f22c0c42310d114de0c4818310b500960c480248513060c40f4025830e0092138c03d05120242087c427081e043a0fdc27103f512b62da82491afd113621384230f2d0796193804700960792224c20704062fe2165c40f11a10a7e21182668403109c100425d88c2117c22e8a08840310643f2410f88321ff207ac0150012043a02cc4a5092615b200dc89b1b61002e45c82010906173c29b85390696178c2da88ff001605941918cbd193e0904226852b0a5e1bda005c201069601640058829118a225418a8247058223cc47480f50ac6189c5d0400b8402330424185cf0a6e0d2c2f185b504ba05941918cbd0ad60d9c120829f00360c246c281d302e2002c086425d84020d2c02c82011982120c2e785370a720d2c2f1858111fe1cc43978829112a229c1a084a9062a08b40e4889705aa04ac2fa890080b30c8402c42019172240c1008323095a097447f820106462ff42e6425d84020d1c12e8241197909761a388ff04020c8c2b58cbd17fa08a416585b1112a23a4453834508fa0c4c28e81c902861bbc36f825d0892223448044ad815a09040b88cbd05ee07cc174c1f9009226fa100c8b91206080441441698db605a2100c31511fe194c2df88c505d211f412388b506d62fb415d88a7095a14cc2bc8200916b11f42df82e9118a0c5444a86b30c5a24040e4832517fa229a329c9030b7e090411f88ff0b9b17342d88895114e231412382bf0dde115a2dfc8b90b7e0aec45a856b06d60c941908229047e23fc48188951202229c1a2847d0ca61bbc0a148b5859616fe2df889f11530b541b547b182fe1ec22dfc903048208fc44f82d50ad60c942df88fe913f225c414489b8dda190a44bc17f0f3d16fe44a88a71202146c2df45f58b5e1584236868f0a36225c37285f50c92075c1f448978ac2146c61b84c718651d960a18ca703d1080631686f10cc20a641008764856b329c2e142a9824206e415a42158552085237bc24f120231c428c88e8889b059422642cb91720b2c3cf426f8a5e093c61240c7818e09ba226c46f0899156e27e82668543133c2b4424f849e1bdc4d6424f8ac2156a063c1150541006e00d824f018d223e057885381fe05c23b9c34b0ee5155e2ab825488d30c542348b7e843306f410c807502bd1fa60b8856501ce214a35ecc8d19f516fe35e87e91865075e18981d704c209642df4265861a0992446ccad11be02640738d9c9097321c4a24849872a01ea41bc3110b85155627a85548fff0f4c1be83de85d30cf41a289d0857f072418982e88537091c15f829a8fe3237c6cb810c84bb1914174825d03c11fa6654850f0ee9194e0e4831b0b5e1914174825907d108d611a8a131296147451342358ca6146411a46538ca625223ecc32f06111e4e2bd840b0b510cee19d8baa8def158c50e455b8abe268a18bc3170dee262218bc2c9058226e2173c5790ab5091618b81e881e70b9c12280f28f0703d43134775891a14fa0dac4db03691dce19083688ecb308c24c8c268cd70dc4335474b8b0a33a23a2c6ef1a8d12be1a784ae8e8303d42b182648e4f13ac254470f87a60f82380c40b13f91bde16189828ddb31ec0a146db8ac625e22e6c5cd12ce0cfc4be466b80ca355409a45fd980e330c60140f3856206bc10740ed81da03cc2fe45bf8cd61ba42df46d783e61afe26586be8d87093c1844213842635d235fc03f03591af62998c348d77329c6a346b981ea264a35bc1bf183e179a359c46d18de1b3a355c04d1b491a8626085688c4f189c132468583f207d433ec0451af119e6195827706cd19de259819c83c70c3c0f146638656098c2e846578c6200fc13f44298cae10a421089f68caf1ffc20e87f08ca7147c508458d893e125c2c643b18cc61b5a0e8c1d1076118660c98191043d030e06186188ca3347c2df463d8902179a318c27f0c1a06aa310c5c1044118661108d6b0372008a29dc53b044509de13b80e88aa3108450b450b8aa2142c2b3461587ae1162306c27f099e0a0a2fac31b03c6347c2e242638502132c131454d89fa15322edc4f50b11173619d834313a10fbe2bd83d3081604641f745c189ee1622146c4e7051909de13b88de8b4f11bc46f82770ba114ee29d8d39043909b617e826d03e90b3616688d2841716cc193820b03ea111c13a85d088af0cec22b459f8bd60daa2adc577139514d612482ae8a2710fc22183d089ff33c4281828d89d2179a104c28d0411138617e81f289bb13a42c444bd8686351a104c33b052208246d0449989de12642c4429b822a0a6a25bc0751ad112be2c285e6895b1b3c46244578af237020d9c1b318cd11361bb8110889323fc0f488e8839f16e40e7830887d3146c0e481e08723091433340c381863582142c1a102060a121c6c55f0842) (ReplayFast.packedGroup 6 0x30fc5f48ba9176a00e404981d90aa600a43198bf50c2e19540e0809d03fe04fa103c75302021c2a0d3c37306ea069c0ee81ed8936124c28041dd8dee0e8c1d683a9187506de1cd83a11719069e249849b034e0dcc1ba881f0a022e5a0d3c49309360dd40db839b034d06de1b983750936124c5c48b8b074214045c641b1874e2e4a0d3c3a70a022e4a0d2c2d30a69063611f85f682bb0c7c1b4413788e20dda077c291040a06c2076c05501d900fe01f80d301ae03345d28c0d176203bc5f9815d026e30a20aecbb1192a056209bcbb1026e05660bd8bce826f332c2cd8c4281df00fc1018d310c7605ec32a8bcf091e32546208c291b6a0d5409b40ed805604e404340db8636146c23085c280fb2f440bd8bb280e70a2426f405d8a1e1dd4292405791fe13f446e404d965e168c5ba4049935a2dd2022c5b70b6a13dc152858880670fb414988c2805f26fc5c0400796ea164c5c2400384ce000c66b8007137e2592003c045137e2d5a001c00300ce01a4022830505e6034c06b802f000e0e74019804903da017c0fc404982f62a42019cac9009a07b2003c0450006019c035806901ae00642dc84550b6e112c0c78033000e2b42019c44b0b7211542db818f0066001c57d4033805e0bec182821d0b7216dc225830108a2063c0bd8a9b151a131425484e909ce0ae42028aa309a22a82017ca9502f62b32003c4c50952139c1e84003807e011418282f30122001c1b98493093606ac0d680b101a6035c0fc8003134614145ad8b4f07362cea001c09105f6126c06b8ca1019a034c17985b5060234840ac815d0092000c3608b75005e0e745938b0b14e603bc55a402f86e62a440bd8ac8800f0c1422a800701a6033404b4007807e024409880450b720c1422a85b705e6112c17d8445060211440c7802301b6069406b80d3019a069c12b827101ca054408e86570c1a14ec0fc84a90432017c4d1800716962d6c5878073166e2a5c57b84e7089200cc049818d0cd5001e0178af514e62a545998ab5031a01741b783db000d00be1cd8a6f15222bc45838ab1005e024c0c682030cd50116076805701ae0114076805700fa00fc036809106ea0c1422a82fb060211440c780d3078e033411180970386008c0d382710496039415b815119ae25a20d3c30505e6069c0d684cb03f10696690815901c901f603e8389167503b6076807d008a335c59d40ed808a0eb466b85b70b6a2cdc0768587168d03b62cd8593164609d45a24057808a335c521404586ea16e42db818f008a12a41cb818f0b6e16e41ba8045095213c4225844508aa0c1c2aa886b00ae0e9c1d5830505f616d40768a3d14b629541c983c9044e28c410688a50aee22b2076c18f0b6e16e41ba84a909e221ac182830108a200fc0d581d501da34840ac80e50046358c05c40ed96be033406b8a97161e2bdc2a2805d046501260ac815d0505011602b83a70756133c26584b106de0f24022805100ee01e40368a37147a29245288a571462136c1e38a550a1a083402489d114b501260c6854f052e122c32081b6808b12341e484cf099612c41b782f3088a0e641e381dd007e012402281a51492294452b8a3114aa28cc0bc8a2d19a60fd426a850d07ba0edc0498a3714b621d44cb876b00b6153c076848a83bb12341cc83c9099e132c0ee8a4914ae0fd42c98a5a83bb0dd4182845505e6063c069809101ae025c0fc80230496069a02bc07d060a0bcc17d8057149a0be42658b65078e033406980d716d22a6c53d8b13199a07e40ee8543040e244a17cc07d00ae2934036803f06ea063c43581ad15f6063412b809102620dbc18284550602114406680d3153629ec04b805d004609c406d80e51576001c69083db16b501f60c784c50e4d015e1d4837b16b601f402b83c9153605ec568405793a22dc413a8b6d0a9e12e41b7807719a60fdc65a8cab09a60f2457d8b691536063402b820d05f20a2c0db86390c761abc30e850d16ca14846b98a7a85f30554096407d80fa0c1417d830116560be44c9807719a60fdc5b88cab09f223441e48b6915f6089c54d8291041a227217ccb2b0b6e0bec2d983010e7e0abc17c85b70b6a13d44dc473f9aa61cfc070486b8b7216dc1ba886a93a316dc2da85868bb716dc2da85da8b0f13d41fa8586809b013418282f313a109d62db85b304ea0a824e8cdbf1afa07e24c9c3fb1325272e2db85b50b0e16241f3828b12ef324c4bb47278b7216dc1ba8726937f16cc2da85ea93730fd42c844d1852e0fb4268496596920e7c52e44dd8b6e16d426e44d1840a25921c4c4d107111e260128789030a05fc43049ad965e166c5c34969860a0bec10f830105622d1c5788b23160e2d041488545040a25a24d1c9a3073a0e8459b49a396960e9c59942f996e2165c17c8b6c93272d3c59d839f149900a6272813d190600a24c1c983073a0e845d2498397460e9c5d3497d864605c233ec2750cf925de2728d0e92ab0b5c650836b0b7b0d2c2f5443d8832157c23585af07a611cc6de86a30d4a1a4c36f83df0b7a0ecc21e48d78c021aa22b2c23106ad11ee1a28d4687df321c2b288d683a311ec1f740838056020a060c0c103a124f618180010a2a0bc40fc447988f235b2316c33f0c5923661968ce08227044c6cc48d180ee236237cc183030e1be245ac183030e1de244dc6471069))))) (q (q (q (ReplayFast.packedGroup 6 0x16cc2da850a80a32c040288b2f00062bac01a8a5d00560a44044863919aa12ec5c2806b00ee2d5c033868680d72cbc0018aeb006a29740158b0100a2022431f861115aa04e40404067990a259201acb2f060a0bec18080d7163e00d4033806b00d22a9410e8b0115aa0abc10180f6806b2cbc01a811300060bcc2d9830100ca2e141408cff117501962db85b300c9044e0018aeb0b6e16cc12b82610d422e12032c4c10acd00d659780350093000c57585b304ae09842978b84806b2dd401a80491ae22d5c26c800315d612cc06b8b1f0b6601946938b4900720e740ce8cd50d6a1b640028b8080cb2dd459785a1170900d65978b6104f600d4580806501ae0c1417d8ccd1b1501965b08b5704ce003c0c885b90b6e0e841cd8b75169213b426184a8806b2d84597806515aa044c5ab869f006a18e466a819a82270bec18081af055e176c56a81af16c22cbc2258451170e0ffc1f5811280cb2d84597806507f609ea032cb2f01ae2c7c5b080650c7233540d782f305f60d941828b5705f204f45c1821f040a066c1aa896a8337000c57583a107362dd45a48dbb00be2a140cd8b8085f32d84597827b8b3a2e1a09ec4ef139613bc1d0839b16ea03be2b78b4880cb03bc5ab84e500ca04f46958aa5079a2e0a077c3fb170e138c077813d17060f3c55241d9869618f2099c1d902650106020827b030220ea15ac00f015231da0fec1fd040f081c479841111e1081e20d840d11f507f63cd879f08121e720b6c00f0996027a062c83b0a3a220a020c183031220d201fc183030e1dea014c2d30189003e00781890e61003e00781fd0e62003c02087630ec2119401f816b02da1da43af8029080e11d46de86a50d260c1c3b388df01ce081c2b183e482db003c3af8029080e0ad424081fd00821cc4007816d0ec20c1c3b342b5801e1d7c215802884171a5434541ad839608f411140118296050a007c7310082082c00784a1092602b46a28525001e090424980111b4607dc16b81ac80b30d1c02c425585a2337a10cc4750285067e05681f282b3052c5de409d85a204aa03ec5e90b9d01661688db6801f003c020c731030e1bf2017cc1b1b79007633a840f19b9003e3988041047e003c00e85e900b10076020800f06b60d7c00e84a1047e074c01787310e6a1c5c38d8739041607241a085af0636036c0b286dd07220c22007c04101aa1cc4007807d0696179421f865d041501f6020823f0e62016639a87170e7a1c6c23a819f0a3a1caa020c07d06d60b5c24d84930a06129402c87390ad2056402040598e620164105407d8e62027402c82b504aa11d45de86f50d1a086403e4255813a01642f482550e610bc605f8220856b02741928d9100b21cc40c18708813b0ad404e42b799ba036a15ac731080e11dc17840cd86463642017c4a10b66124c29680cd005d0066182801884eb329c323407d890e01f4133403f807e1d7a12ac1830e2501061ba837318d631340208c58826f2e3c12a8b9480630ad42ec40218bd232ba007c09d080e0084018800f0e6207f46948136801f0084007838903f900c601884a1092614a212ac39d173d0086010820b0e61033606687770e9e14743b74021801e0c8c0b2834b006216d404e84a1003a14f40e9830906460d2c01084a5085e10ac15b827501aa324412a42f18e2e1cac1df8738856f00842528d9119420952018c031001e0adc1a5832d013a02b41208171085e056c1bd42b78e6206243914031806209040fe4031801e02741ba837903fa00c4190834b0ee60d8c2ee85e1072d082e0c187048033000c0fa400f879602742038731001e00640fe813785f20adc1838366803305b40fe400f8942126c29f801900220d2411f8137088e0bc41818001001e372c1c985150b92082c34285d0826f126c250853f047e02741e58375094a0de409b8325085e2ff46e58d9118020e5e0aa8405085504de1c982f3064604da1c9c5eb17f904fe1ec813e871f000c18282f3047607d21c4c5e102da17ca1bdc32306c50dde18881e886cf061c0c486fe860f117c23b8189090e0efc3b186a50e861b7c0588c870ea50be60c48760856f06243b3427589020dd41bc81250c3509c616883668433118c22f870c80b30c8c23789f900b208642e841c19a8a0702119c563193104360868170843312842498d450a5107b62f4800a82df07640b741c18a5234a20bcc33102f106ae2bb8ca50169069e18f82d7131a0dac17a82410c6105b62d9816508de0dda0acc55f0ac21d520a5cc1b090d04fe1ed8bc4819b03343b6851f0e99033628c851b0e8d0276014826681230b5c33f4029805201f6211841d0ee100fe3b0837d0ec500c637c83f28053126c24985070052069c1b98031007e30fa018c1a70022006401880cd01a600a42498091035606b4058839d17521c140b686ad02962f02018c011005200642498375034e02440d581ad01621c1406980cd174e05b45df814b00f900a624d849306ea00a40188507189d00c61ba802917ce0dcc61c8039002200640d3809101a6035c0668ba718222ecc0ec838f012618cc30b809d02da2efc0a5817b17a100a60d38373005207b406b8c13073a3032014c49b0926141c0088019034e02441ba837301a60334014839d13062f945d88031012607641c786330c2e0274307814b02b100a624d801906e6) (ReplayFast.packedGroup 6 0x24c23e87190df615e408a8bc9040608140be40938df615e408a8bcc80b7129c03f834b068e12742c4808901060bac0ca818f04fe024c24e8495032215e4604805b058a2f3437d814f0a062ffa049c07f06921c6438a822d0e65022603f83470e3d020e03f83470e3e01fc1a5873b011201fc1a487190e2a1c7423e831b0105022603f834b0e7601fc1a48719011201fc1758495094e027c3ac87570306024c383409f80fe0d1c199871f0b62091c15f8714811301fc1a386ef01121d445de8756811301fc1a386ef08fa02245de81430eb9024e237856d01261742044c74901121d6a049c4a3092a14a2044c1c9010f0c4c3164083839218b203fc07f0b6a16cc17985eb06d101fe03f807980f2020203fc08300fd0206040870281071cdc38a851b0e6502060c1872e80ff000464f831f06460c2c03f835d01020aec25588a90e061cdc38f846d048e15842e286e30cb61ae43964081863e1c7203fc07f09461254253871d0e6e15a42b08527185d01fe25184950e061cdc38a84b50dce180c293873708da1c7424a84a7031e15842b48c1d17d6097c0b7407982ca16cc1988c9e80eb0cd4075404d8446013410e406f836e2e22036c119058215ec19e8c8880d70ee421d83e080cf321c6588dbc807300e42f140658ac60f8a030c5830afe00d202fc1cb035a08f410e8c9d02da07ca02dc293051e2fba01cc4ef1972143c01c4047808e35bc1c584cd0ba1003e007848880ab003c1bf4051801e030a026c00f013d01260078d62808b003c0a4403f801e345a01cc00f022100d600784a88047003c011403387a6119c1f7402d9b160acc0de402b805600b448c8519123d00b628f851b133900ae4cf89210a3a26c2013c03f0f6220ea003c9bf000e14245ba4007804e2d5c0018aeb096600cc18285b705e616cc2da8007008a2c040158a5d005a0e745a48d2701ae017c5c28b1f170207d42a381db006a1b2414586830c7233540cc85610ac6251a01ac00315d62c7c5c081db060a0bcc0fa8b0105f62e0c10f8205122500b60158a5d0066001c0228b0100062bac259802716ae272c2778b83021600b458f80cb154900ae0138b57074a099a003c02716ae112c2288b87006a29741d2800715aa10141f688da800f009c5ab803514ba0e940018aeb00562e1c26c84b309f60dc40c585b30b6a00e45808007009a0a2c024868312ee2e0431c86410aee15cc66a848b1406145c34e404d804e2d5c1d2800315d600ac26c84b30b6a013402a857b00a2028467b8cf280ab25dc2bb89c280a3075427d8007074a000c575802b09b212cc1b8818b0b6615ec2ba80a10d023354357819d0a2e095c6618b80809b16cc2da8a030af22702024c5b70b6633ba01cc02716ae00cc2da82a3074a238c2bc88be806b2e1c133802716ae13ec1ce80391691009e01a80271a862dd201ccd27000d009e01a8027170e13ec3098006806b099c5a4800315d614245ba83ab14ba0f1c5c180d3150a00d427c8b0101ae2c7c2a28205026500d6036803516c2034c542800315d600e41b7818b19a60f2456a8aa500b6012456080dd012617ec31a855301ae2c7a024c157006500d60138b8708960bec1808451080e00d45a4804915aa0ffc1f580e116020ae414b89bd074e0ea45ba86e114b9012601a8b49004e2e1c019859916ea34ec58084e300920ea452e83c901ae034c5528b1f1b3e2a12024c00f004e2e1c2cc8b7509d616e42db80490e4a12a2024c4c10b2a2e1201ac027170e350c2cc8b74804f099c01a8b7513a22d8427a80490b7216dc036802714ba130c1d48b48809300d45ba89d116c213d40248a5d075203ba024c033006a2dd44e88b6109ea000c57582f30602350c360815716922e145608287027e01fa01ac3fb15aa00cc4e88b61006a29746a08b0109b6018413383a716920f1c02f83c917062e04552850d0a82083411c403587f62b5401989d116c2000c575802b00aa04ec1d680870c12320402285db16020a2c0da403380662cbc01a84dd170e165c0328b84806b2cbc2d985b516ea16844d6850b170900ce028804916ae03840198b75009a26b41fa8b60806701440c8804916ae21ac27c8033165e000c575803514ba00ac17d83010982130c5c28b49097618d433d811b16c2338c66982b28093003c02881910b7216dc0248b7509da019c2544049965e000c575803514ba00ac1d284b300d62b54076860b19aa01240ce406b80a20ab44d6405185162cbc0018aeb006a297401582fb0b6a0c0458082b1055e0fec5ab86830c7218fc66a86110976020c5c28b6100920fe40ce8d5d09662dd2019cb2f00062bac01a8a5d00560bec2da830100660a2c028806b16020abc093807716ae1a0c31c8cd509762e146ae80490cee2dd2035c03300062bac01a8a5d005616e42db807903762d5c01380670c6e2dd2033cb2f00062bac01a82f30602130426185cd170a259413088b280a30bec18082b100ea0aca019cb2f08961144028807900ea2d5c56a8067170e101401940678b6e16d42e0405180a22e1c03385db16ad019e0288b8716022cbc2dc85b509ca019c31f81351b5207fc56a806f154a08345c184ef0a7d019e58084e500a22e1c597800315d600d452e802b0b6e16d4308808316c2019c5c284bb0c5e320409a8da915aa01bc1fc8aa50b2208342778b8280cf)) (q (ReplayFast.packedGroup 6 0x1a94174c66907760b8e1be8266857f061c15e8097195a02646cb846f047e16cc3d0851d053e11fc23b845f090e0a6c35286f50cd217641de8531075e077c02842bd9a8a1e42149c7db0526200211bc187057a00940c482370fd90af604b8349047e0ab445a42b59ace025a156c5eb1979094623b8486816f02dc05d8022802f0d340b280bf0e96005c12842a3847e072c14580a1815a028204bc187012e1e6213fc7ad028a1ed2108c8d7090d025e04b821104fe024c23788b4843f147410f427f8422061c13f88b485231b1c151427f8f461e8419181450f35087e14d864b1b61086618d817c812f061c3cc8219012e061c3e340978432087c0c381830efa09fc2d9846f1b2e32b46a287a70a3a025c23f81830efa028c04c847508be121c14d86a50dea19a42ec83bd019214c41d78ce503be008a13fc18704321f1410881830efa0c8c10f81450f7d087e0c387c28433061c10c88130522087c6568d4501321edc28e827f0d9a075414d427f845a1474151421f830e086440a881304220a4419181451009086623a829108be0ab46a282b5043214cc37986f50c021a3410f827f090d0ad60c387a0855b117c23a82ad04321bd4346844d090d0ab60c3881108ea0ab4159c7b305630a7c1df42ad830e0844148845f048220042f58cbd083205641a387da85471534133429b88be1a343368dc483d7237c2d9832302ca0d1c09d81eb0fe10a460c3829103061e2c43986f50d1a0a4423a8dbd0f090a5e20b8126852710640ac429183061e3a147c423090d0a3628e8c5685170c8c056807f05d225f2143c46f012509fe21384190f5909f6213809684f713cc1c0426d80f60122132c5190a3a1ed211dc7f306fa201204bc4190f7d00fe01f809682f300340bc413b868e04ea050cc1503960d2411d893d06420282076c5af01d903ae2d880ea84c3157c42e425f8a3220da12ac9bb0c8e248a128c5b30be234a407484c70a52127c2888386849b226c432421f8a3a087a108c189042108e615e82470fd1012e188804a842308440c387e30fda009411bc47704021f941df87ab065a05143f54211830e1f8c3dd845f004a351423b87ab0fd6147411682110d5218042a687e0820b0ca40828170843f08b42a5421d843a1f420acc47502b1087623a8bbd0dea1a34108c201090d05b6146816c84170d2411d81cb06420e3c0fa827d061108261a3827082db05b42804205898e0a1a050c0a103e5039617e80e5007d080e24084ae83f712346c341eb82ce33420dfc66503ed06f6230845f0ff5029e65f897f183e06f40df84b6812f008c053809683d310644f040cb8706133406541e588c6117442e41df82ce18520a9c1530221076620c896e83af157c4cb41b79a3a262c2af89868273157c1f14137827204da014c125005102be09181b6814f029c05741d58832109c40241c188ba117c50541bb893230120dcc5310ae207620a2c419028906de08f8022828b117c2af851919f21b8c37286e70d2a1a243468487087210dc1de8dc3028906d62b18071977a15e41608c30805f00bc10c4037806e07ac088849100e1067e0878551100d067620e85630b5902be0578022833710644a140f1884203c20ccc42d182d06564f48579136d064e196888e812308ec04841918a32146c49d418f81fe02bc4be418b88ce20da077c4fd0b55016602c889701dd00861a5802082fb31b46538bbc81e303c403241798112214a090c34f0b0a04820b7c3d504990486241812082db130425f8110829f0e5444641498202092c6488089024602340b0403988de00e2090c5f30bc5012e323822b0d7900e62418038808f04740908088803f0cc42378047003e012c692838b099204420a1c3b904160f820a0c51d1b6104fe12482d3028104f62fc8744802f08f400b413b863e343209cc13918920e7c62a413987560e9461e413581f20222099c30f0ac9017e2308c6f1779005e00b805e8217005c0854039802e00e2049c0170125018600b80608113005c15a400f802e003a02ac01700a9012600b8048808b005c0224035802e00d2011c017004502061a1821080f317cc610401780f202240408017015a01e40c9818f1a9e005a03cc07901131c840c4872e80f308a411f824100f21ccc38a87370e320c6c0e4872903d21b743728c7b0c9221cc365873b0136022438141298636191c28f8c74824f118466e8c868237312c23d408982ca0c8c044411388c21584369867482230cc442d410b82ce012449e405f869a072c10e81b90b660cbc02f804902ce1b0a02fc32f0b660d340e5893d04a2017a028c34d00a103de05888d881e70e8c0db40c3845a030a077c34704a90066179801881db077c0eb40eb841a0822070c2e301e5014630c805081bb040c13640cb83520792061c31b07d1028600181fa813f0cf414d4093890200e6192834b0bd200e403e4089832606542da834b0611020e2d987d880ff0cb40cf407980fe01e41ad80171a8a020203fc3250b66128c24a8193032a01fc1848369088e0904294884280ff020c63984a3093a0d2c29f8347094e1cec38c871f0a6601fa041c0830e22128c24e8495094e060c11b4083894612540e0407f8b12317a02dc2bd048e099200fc46f02f1005e03f834b0e76129c03f834b068e12742c4808901060d241998191002e007c02d82d70252) (ReplayFast.packedGroup 6 0xd2469688c5120615e405a86f10cc22314481833f0af200dc14c81af010e071c6ca401b912a229c042802700360b5c09580df05560c941b1833313f208b4481853303922314414857908ae0c6423e805081bf225445380df010a009c00d82d7025627e446289031052115c377864501e1037e45380270036021416b812b04520d1c1a08895120623cc0e4853308fa21cc04086f10de605ec34c864f13f6083c47d81af0349006e44a801b114d026e4b3809b12b9006e04280e10042009c00d82d501bd0386042811d0037009c04283250256006c6c88895114e037e0e48903010f22e4462847d010d006e44a801b114d026e23e816880370214005835b01c203ac095801a806f22e412388c4803707240138085064a00dc414831901be147404d847d0035037e06f899a806f16cc0b288df006e32b2070c895114e02140b9834701d608a40e48533068620a418c80e10c8603c610988e881d70214095890281c7257416089668097012c4bc4027913e0214071823f004e17dc01083251b9632b419580990a2a240c46288e911e60d1423e85790bae0ba437740e3913e009c04283250b66059446f8cad01c609dc195835904d6363a071c173010a009c46f80fd08de0c941b5836305ea198c0b68ccf00ae1424217842918b62fa460981db1129014604086f30c9e083c07581bb1811009e44a8085004e0c946e5805105b5037e50a89c708fa18b2028c79f00a2027e0bf882880a30214013823f00421e7c04f8531120622e40428325047e372c46f80e71b2e02fc028822101be038c15280f111d223cc4ff88fa81e311fc6c4409f810a32b404c823f0042240c47488b90a3a1764377869311e61194078843b02a5009e0f6879f010a08540138cad014604cc04f42158f3e05fc0f68829042a229c2998902842b07b465680991206176437788a7117219141898db10a3a23a204fc91d1222253449384570af21bc4330809e83db07b40424213863225ca0f5c22d04f1021604288d283a7195c0af4037806e028c18481d303ce1b520b9c0d5195903862d88c7b0c9a199c07085d482a731e43774133995a054c0f5411d86c2002a07bc2e10c0d03be20980ee805315c401440c186a601ca042c18506a6007a018c23d039603da00fc8e911a6007c042879f042a23fc01881cb047a03dc03940318ba617bc295823509ae04cc610833912020c44235825f0062354436e853118f602d42b880c101aa3242060c2bb062e0aa4109834d017e2eec113817b17c6011c092811d054e030446880230a2603fc0b94215803e021447f847d12020c443b288a683c702f401141b3808e057a0c0c23d039632740f986bf01b1021600f879f010a3514039416d8b8e098a099c231112902162e985f1007601ca031c04901b1007e00f88d280b70c543a0404b862a11a42b18782803f1e7c00f804b00b623fc28c890080b7240c0428a2708d620dc37185ff144e11ac03189cf00b60cb405880ad143608e44d540638be6016c21a8a23020e02c40978a1b00c626aa042cd67066e0734480831108d635441648181105202c445c40638ae21c02025c903003e0214031894912f6007c51382350f3e0724115833508d616bc187804b106e04a40c086dd0dca220c333864904b2319c09989aa80c7007c0428062828302340114063803e08d429580628267026464840638be6090c0e68c20803f018c00f40e9817a2122031c18100c503161a78cdf1b6e09ec2f340639a8a20a200fc01f11fd016e0c08882803f016c3cf8181003e22144a6846f195a237c645851d0132039c4d78a1f0462348a00fc3510906018c41d846f11be322c00f891d128a0b2449a816d09fa0df420e8c2b02b630fa031c8290a3a08c4674853d017e0d4403186450521018e2d9816508de32b446f8c8b0662026407c81e3038e088c1848227042a155a02dc181066e1e7c0d9805b10aa211c02080c504620c3c16180630ce218042a6886c80b711bc65688df19160264073831701d2016c48e851d0265016e117830d19f619bc32286590282016a0d9c2b3105104ce0d98132820703ec0818022856732b446f8135008e02f412181cd00ae14245e5817b175d03a6488895d12f208c428e82e480b72514493856300b500ee2378c8b1a5200ec074416f80c205ba0e6c22f114d02e60e680b8856324b404d8860855b04643c0413987a604e213ac2751a8d09fe6a386eb04fd0a8e27e8548852714bc61741778a6600c20bac32902ea03f40448176827b16c41e9813c84ff102c387427187fa10041ea8c010c4101be3cb81dd00dd08160df82fd0409044e2bd811281c315c407042658bd608da11dc31f04e108de1918bfc843b0b446c6415383a6079c0a941d5868e351412082ac8213061c00b8798812f14744f840178312061c04b801702121e5419285e917f9042604b8017010a005c04b835108ee061c11f81d505460c8c1bd852b043a099405f8ce9044a350413f8267089a10bc06c83bf0212200c1be8c40843b025c15182b3102107560c38017030611dc3c682b50562009a00bc189030e117c11b81d5004a1fbc04b80170439075611b8477030e117c45a8d45195a026414987b7102614740ea866904760eea0eac6a503aa121a149ccad0132061c22f82bd057e0a4c28e844d05360bac37a8bbd0fa90bae23b845f090e))) (q (q (ReplayFast.packedGroup 6 0x162c087842d01761e7468d8bdb02f62eda04ec9f90306209407989f9029202720b2c183105d05260c1840f04ae34b406e84770292037c44441498392060c23b822d105e12f429986f101021a640bd89fa81e7095c6968016813b061c0c18257029200943bd818d01c604b42c587a90f5e03cc216809c8293060c4fc88168277215c06d88c682230524165404785a6011a079c40f0335028e20c80a2812b1064495406f868a0cf43ef40598f2e01bc0ee80f30361009600b80b307ce043c2168187004a016404a85eb02a604b42c58bdd18c6046468c4059830e009402c81830f0a060c3c7847b0dea1a342398dbc80b30f9c087842d0682061c01280951a8a0164096858b013a1f7c3e987a901361f6a04ec1190be902561f3810f08e606243f786db01bd00960128183030e025404e8779063e17dc12083e7021e11cc075c7a301d61ecc1df87f881d71e640a283bf0f5902760c38183004a02541f3812d0ef20d2c18f83e7021e10b40b483e7023215ec5ee8bdb043616342ee85df0a4a2f5c27f8bd517a615043d0409586960f9c2f4809d0cf210b4087812d055a2f72012c189030e009436d87e30fca0ca40b284730fd605146de87ed0d461a9465688df0d2e1a4c07381d119321f442ae84ad03ce044202cc5b305a209240b281d508de04ec65688df0cc60254075805882d31f6c3ea87dd028a1f4a0a9c31f041103ae24b8d568113061c0c187868097061c02587af10161f5c10c87fc802f005c08e80b3030e060c04480eb0162209a075c31f10121e1c6a287fd0fee05144054089830e060c0448153104e040464880a9034e16f464882d701d5054e0c38183011227e44134089868211dc3d787870fee0224405819f077d02263fb88090f5e00e404d880c809b05143fe404b830e203200bc11d0166005c0bb402f830620b200bc01705ae060c026804b02a600ba025c01705ae0c7c025802f8306013400b82d7011220ac0c1847702d220f4017883882d3060c1a0809b105d013600b82d701120d2c0958ca1048220b440b84770b020efa025c037048205a41b182f505ee012c028804d03f105de08e8177021106060c1882282ef060c16b8089104505b62f581a68147108c49940898496040464880a301520224057808d02bd05a6120836a82a709042cf4141811e05020a5c1870fcd051e0c387f68267146c18d8176823b062408e89e5030e060c3f5886313f217cc099411d823a061c0c187e710be0ca44fc89db13aa05144f3411d823a17cc0398133821204a61258c91015202241c2808d04ce14241ca8136823b038c14440fb88c6117443d40e393f20422059c0dd0312254c0c1883f12ae02cc4ad895908ee10f46de89610d4600e463d80e2816703740c48953030620fc4ab895f016625641918477028a36f44b086a3050e31ec4b18bbd12a205cc6c840e388f6258a070c41701d9011e12483290202324402381d281bb02cc06e80e10306038c058881881db118415b40e3830603b4487883101c6244a076c18308ee118418d80ed108a1064078ccdd18d903b616b85bb020225f405481a70bd60d2c075c0d506f5038e18f81451219038606e80b3031211dc0c18841016207644b683bf1215037605988ab030627e440c40b38166061c3dc40b38166061c3e1847703061df406e827d0212194c3e387c101bf052c23d40dd863e00e43df87c5028a1ef2059c189030e1eea055c5770329026e116809a813f09544da409b88ea14cc28e86c480a708442a540438afa02cc34d8052807b010c01e80d8804f0c4c1a08026810f01b41d8879280eb17ac00540278392146c2d7802704b203b40f540278b5e371c12d865103c1007e000801f048208fc0138229046a14ac4808895117223a445388ff0b5e091418d81c90682158436e81290cce09641494027823a007e00f813100ea000401385f305be30cc04d80870a3206144eb409b830a27aa048c41f082a285a013c02711a5021e0c289ec810b2e640a38c5a810705c4238407584520004041823d0a2a01d2041c0010a5501d648088d3117201d4453405b849e30da028c0ab042d006e46981cd11fd000600d8d45013e006c00f82410f3e00041b582d70015000600f879f010a000416b801b0482328417a8091065e00dc0258da301ba013417388c5016a1a6c028404d84960134046804880a323cc0e888fa809b029412580af014e03a4024404b865e171c1428281050607c407d80b90046023405e80d88003006c02880ab065e007c3cf80370482012c0e58349017e06b429d801507860f2c00080870416111c2e84001839616cc28a85230b96013400085590105012e028809911fe007c00d832f0f3e00dc6a28085009621cc3778625105222e423488f28097211c4b3895d01c6091c025405180360cbc02d801f0f3e0214028801b0482368c0fb86ab05760cbc0fc803700ae142407080df11fe14cc04d40e1865e023c046836d02a2055c2e8844101c9037e06c83cd079231145cd82cf18a1014628a88ff0f3e007c042801b1a8a0cbc01b80df108e259c071895d12ea091c27e805112f1037e29988730de6180415188dc810b021400f40878482072c342408580360904010890280b702fc0c0405180b618140ce403784823642013c2c71171006e47f8895010a006c1928dcb057608fc01080271b22) (ReplayFast.packedGroup 6 0xc8c0088017123e24640a2892111be32b40738099013900ce0c18011102d00ae0158dca805f11dc20780de80230a7c008402d816e11fc1ca827080570bbc0364011805a118400880330636118400b802b005e170a029c4fd0b4a06e42a4403393ea00be373868d04a100b600b8033002200b4032802f04ba11dc47b809500fa23240668203045223b42988053120901f62b18dbd05821a9c2ff85ad120a13f4470402f802200ba032c47700f900b60088095005a0c8c132825d0bd615ac23b8081010e0194463805f120d021e46481591211020600b807d063603b44d989a502fa261203ec09f133d019606d83bf0dba23bc37688a0805b00440198095002e14bc2f5802d0a5601f4032847718e2060c146887701da21e203ec52b08ee17ac00b852f012e00ac1df81d718e100b616a8125068e15ac45482ed047e0abc016808d01ea057a032c1830ac2222c43e81b510ad004604a803308ee004401c84810042024c03e822908b614c40c081831056014e28e8052802311dc04a83250066005c04388df195a039c09a80990022026c0548065010223d2032c45f062611dc28e821f0536121c37a86a50bb219a43498531077a0ebc21d8065114602fc67240a991d623944348563008601c445080bb1181026e0e088ef013628840358a008137121c35286690a3a0eec47c837d11c5004623b80a9068a00444d2899d00d62642008c01108be026c0ac80b3047e36444574011932e11740088159016602ec4c040a9934e26840358994810f021c0c1882a810f02ac0b28183104a060c04a832508ba021c16a8dcb00862062043c56300e2060c40e406d817e2f82021c475002100ce021803308ee01b41df890480db010c00b806d0a5e11dc0548033077e02d404388f6816b0efc47e408788ee117c24386a50d261a8c1df851d062614ac04a83d3010e08fc2b188ab16f60f7c1da821e810f0c8c6c88087119102a60218033002e11dc04fc3bf117501b6021803308be005c03684770306027c1df848711021a9434980a910e1027e1df887c80db11dc0c183bf109d010e04a8033002e010c01c88df195a11dc0738099013e03440368a19144a158c03880b5139901b604a88df01ce00e422f80d5144211ec378866100da02d44e440d584661a4463d847b120d034622f851d090e0a6c35286f50cd21a4c1de843b01a2019447840d1846611ec47c409f88be027c4d489a501c626ca04fc51d05361bd445b847b1179010e04a8033002e060c04f8827030611dc22f84870d4631ec32f847b00da059409582d5103900ce0c0804311ce005c06a88e5012a021c46080cd05aa23b401980e712fa03440d940d588ee2674076899e808702540c088df01ce00e402180d5140a283c2b18071016a271206ac8e508ba08cc3488c7b08f623ba05dc23f0199010e00b80950072010c05ac1730199010e4c089971332010c4d040ab802e027e0c1881a812f060c4274095812e06244958477002e245404a8127125e062404b89290512237c65680e70132020204bc189013e02ac00b8096813f02ac0c4828911be32b40738099013e099a055c1891199021e2b182c1010d025e29585f3012e14bc0db8c708153158c3ff409f80d6233a04bc51f012d027600b891b00d6245a040c26700d7117c1be841700d61a942438439086e050a035c6690d2601aa025c06d0762012a037c34f0571012e160857b01dd010620782c1022500ce2048032802f004c22e845f002e061c3fa40178026116c6458017031216fc05d81e4802f010412b801701ba004c22d8c8b090a11742318433086220e443f81c9097a03ec2bb86f1045a14cc34c8bb9010101060098d2d08b6322c0c481e4805302fc06c401388ee061c0c4809d002600a43d587ed02121f8c31383be805301040148013031211dc054806f0312004c0148477008202a4025809e8153101c088409f8312004c0208929087a0472037c92b077e274a025c31b01e101060148013013a062402389bb0312277c23b813d0239004e04e818708ee0c7c00988b50212043c075401380260d2c6508029020203544be4029827600a40c18817030620ac23b80e104cd00a604e802e8027012c04e8189030e004c3d587ed0fde1f94084831b0296157c08d4013813a012c0148041008e17b40c4852b025202ac2c5806f00262774495851b13bd01be295834508ee02ac2c585d700261bbc36f809f0086279c0c889e480830274025818908ee27cc49889d903d20efa014c04b0312060c4338041013a219418d82570052005c130811a805306240c1809d0f1200a437786df049a14da014c6cf08f602d4428802910bd012e04e80f3030e095c0548025029201bc084810f085a012c096858b1a362f6c08c87dd0f521f7c13a87d282930d242f5823a815304044be80a902d903ce18f809d04ae03cc1c9802481e7027412b8d2d002e037418f81830bd615ac079813b83062092079c0f30682052409d86bb10b10526021882e81e720f40218832813b06240c3809d017603cc4fc879481e703cc04e413d83a232cc6de40f3851202ee12b812b0bd20b5c639802480870464021409d813a06240c384770176237c4fc8cad01ce1f8c3f781090fca080404c814b01c70d1409e847b04fe1bd41d9829a81770a2404ec18704ae027401288b508de06340718175025a)) (q (ReplayFast.packedGroup 6 0xc840c6834d06f6008402f807d009a026c315802c8093061405d4047800201e2022c32703ee08140f9401b9946005e00b8003085d005e06b80030146006c12080450a12005c0038057185901160228033003e015405e8107088610fc2208d45000608f41208049029e011c02581c3053a0f4460f8007025d012e03d83c700960d3c063826700b22f5c5d68bc7041a00ba025c5f30bc9011e2f78509008e015c62e4049808a00cc00f80550b4e01dc0324045803e0c9c673801a80830614051403f8bd60572018c5ef006100de116805e806300446114029871a03dc3684023847e00ba00cc4c70501005e09880dc802b045c0514007800217ca002c01d00be08c404b4003800a001c0018072801b17cc06f805a8007000c005c24106420d8c1a580010b3d001e0c98045015a0cb402081708007000c0028007001a00046b380310bd6002c060809f019a235405a81ab012500360018015006e003200ac0010be60044035400d84ce028404b804d009600ea003c0b105ae01ca002c241003e02c403940038066000c0a88155023e0014031800719ae0192003c151023e048c0a68014800b00cc00180af0326006a001c03300020204001801f047a090416980a70be600140b080e902050016058800108e2032c2848057000e2dcc13383f1026d000e040847f000200140b08003072a0f041e48063007e11c400381de800702040028161000611fc00083fd07ae33b4006801703ee0324136401783f6022c00b400d88fe0ff41eb8401054a003402480290389003620082a508fe0ff4220810708a611442278161017a03d4672832702c6100c60f400580060204019815b001a018c00a80bd00f600241c28001000a03e416986290396029a002c009070a07ec045800500a10056024802303ee06a4027400d8002059c006801504960f5c4c7808d070a14bc072830103f6022c03f80f28007020423f80010006023c00a801903e207bc06c83c519d6077c0ad8082811f02040478063872a0f24031408f8a12335c04080330002034c00c8023000a068404740d3800202f406c867d00a3023c16b80d28033335c040803300020064024802301b201441e480f98a1214bc04740198216006423f800107ae03ec0ad80f908e222341e0845881f70f5c125800d0216335c00c80810002263c072816105da094c0fc8509015a0a84079c47107e2023a069c5f3026e099a047c0e300ae311c62982cf173902361eb898f01ca0bb40fa4081806602340a081570496007c06983d7011e02344c780e505da02040fc40f185da1382077c33706223542076c55f0059006e12080728023004400d401f8022007a000c011000103ae00882b080af004402b40c78022031a071c011049d0386008823481bf004418b40dd80220b3206dc01105fd03560088a0681a3004450640cd8022278a05dc01113d902e600889d6816f004448e40b580222622059c011101d02ae0088926815300444a540a5802224b2051c0110f3d028600888fa813f0044430409d8022221204dc01111d1025e00888fe812b00444b84093802227ba048c01114290226008894c810f002400a810c8103034c36b407d802220a203ac011123a212c4a5405b802214bc02d4071802201d201fc0ff01f200fa035c01104dd0196284801680bf004444a404d802222e201dc011118900e6205806a805f0044453402d802223ca005c01100150096008890280430044480401d8022234a009cc9b06761b72008c039002204240c3801310160194404802d009a0222009c039005a061c008802500260c8c00e802f00421f22017c011030e00e401d805f005900863e780710f99004e0128183005e00440c38039007611dc010877f1ace004a012c183005a00e40088187004a00743e487cf0f9a1dfc1918071828a1f2a026c323009900760088039030e00ec23b801d0f45017e0508012807300b40178039002222d2017c0110212061c3ce8011030e1e9400881870f32117c017402d802206240c38794804300743c64011830600440388241064201f40088071006e00b446380210482221c230805f0696328442689f50dce1a3423b828f10dd017e44385eb11120dac02f82d7109900b6038801106420904016807d808a02b40b8818f0083036407c803303c500b60088071006e2074411807d00e202042b089f50082146402f86e30dca17fc300882f104e00b44104081804220b203ec021002201c4120807d0bd60dac16b881a80fb0d2c650881a804300440388d4500fa117c0108011006e207414f8158804300440388d4504820084417407d8022351441140718512062423b80111a8a02c4458826711aa0a5c467406d916a227a035c4670271019e120828a80cb04240a34059884a0242029c49102dd011e2268428808702c40234037864200da01dc1bd0f3d009612b80248067029405c402d8846014a00bc05904cd0046008889308ee004400b802d0066019c4a74033806600b40088095064622640a28890805b00cc00888df195a039c04c802d127e01ac49b402d8022028c032834500660254656809911be039c00b845d0022158c0388479005a1174021826700d62432016c8df195a04d407c803b0072365c191823f1b9603340a6815b005a2492032c033012a32b404c88df01ce00e4008894100d624e200bc033012a) (q (ReplayFast.packedGroup 5 0x40708509000200142f5852b00ae31a2009c3490002005c01f4005800a02fc00b83510a7a3304674822504460bbc000852b000a000c0988509012e001c6e58d410ab6008a004c07d02fe000a002c05f0a12025c00b800101c214ac002855b1831001604b822d005d000e0518003000214ac0708009002e011c00280098026028c1918009002e00040128ca102020d2c0b640258002028c001852b01c2142429780e300ae3192009c0a3002e0004039895500fa01cc0018001002600ac01280a9015602dc2d7831d00d60cf435982470dba02240138666804b01340398013005600ec0098073009e091c03e80970d1e1b742d78319067a1acc3338025004f071c021401380fa009c001805f000200bc0e4803b009a004c0104027800201cc0178003012e005c16a803700be013401080270ac2146c2fe4043802e02fc29e8be08083005c00380dd05ba302a01cc007002e00440fe8198804f005c1b580010042025c00585eb00be0d2c1b1831f009a0b04013803b005600ba00fc0ad003d004e18e85af0025007600e805b014500760008003002e17bc002801c805b04942c74029805a0b8c04d4023885e021200fc17f00f9007629580e11841005e00f8029003a010c0608016803b010400bc01700be000401080170002038404b801f005200b4233831b0b861b8c37286950c92008c021801d018636c40cb805500b204cc0738051027e018c01c80d080c7084c03e40518122084c04e402380a20076011801c80a301b400f8329002e0004070802d08ce0c6c2e186e50c92025c061819703fe028c37186950052092403182d100b20a04073855d119601c405040298052007401480170002008400080db00a100a60168001002e008c04b802900be008403a84670266024203ac02108ca04cc0124029802e017c0118341005a005c000823f012e0384295802108ce16bc1a5801f063e08a418d81c90b861b7437286670c921b2c04c803b0136084c241807d0d6e05c4648810501fa028c16281150abe00a4210829517ee2fc43588bfa80e3018c00f82d10002054c2f584810b0a0312035c5bb000601d2032c32d010d014e24f8052801300240bc4027845a009a028c051066e01943748673000a0d5a032c09706ee03840c580d4809301240594063802e090a014c421058a157c01485a880b7061400e4059863e087202ac0eb01710146188831b014900ae015818d00970004038402b80560d2411f8cbd115201b2015c04b047e177401582a505e100ae025823f0bba00aa027c0010041012e00080210096013c16a816b00d9013e027823700f9013e2dd8ce90bd5012e11f8dcb064a) (ReplayFast.packedGroup 4 0x4001800b0095000e00e8001801200341a7800b000a000c0988017000202b4003802b06f625f4033806518fa0bf400785850406187c037802d079a00f2007c0010016038c001813118fe10b41038bd9002a0282003c00d0016000c0988001000e048429780e3085a081c630400d8016000c0988001001e0b64006400f800a0d2c00d800b000604c416d400b800604c4009800b00220104007800b0026000c0988001024200e2007c005001e007c056801919ae002c0098011002e00042f78029181d007e00f82bb0016004c0018131012e005c00080490022008404d80390a3211ac0908c2101de017404980950a6600c2010c00b0026004400181310081007e0058006801f01cc005c00f000a0c9c0018131002e000401f82f7003e07cc005827312fa01b2005c00b0009007e00280ad0011003e0028003003e00840018131002e17dc3118023000a00040128045001e331c03480d8804b005c002893d069600842fb800b000604c409684810c46057419380010346033c1348053039e00d403085391abd00860028003003e005c0028327000600042fb800b001205c463e8021022a00ea010c00100421424076805717bd00660028327002e00040fb80f1003206fa011c0330009004e0028d67003a00146b38012800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19751 : (runProg 6 (evenMask 217) (s19751,get4 s19751 0) p19751).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6679 := (m.poolC false [53, 57] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h60 h64 h72 h79 h80 h84 h103 h104 h106 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u104 (R u103 (R u72 Z2060 72) 103) 104)
  have u100 := (R u104 (R u103 (R u72 Z2063 72) 103) 104)
  have u112 := (R u104 (R u103 (R u72 Z2065 72) 103) 104)
  have u120 := (R u104 (R u103 (R u72 Z2066 72) 103) 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s19751 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5038 u106 106) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1149,(R (R Z5785 u100 100) u120 120),Z1149,Z1149⟩,⟨Z2239,Z7637,Z2239,Z2239⟩,Z3335⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z5181,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1355,Z6090,Z1355,Z1355⟩,(R u109 Z2420 109),Z3644⟩,⟨⟨Z497,(R (R (R Z5410 u20 20) u84 84) u112 112),Z497,Z497⟩,⟨(R u93 Z1495 93),(R Z6448 u64 64),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R (R (R Z2675 u100 100) u120 120) u124 124),(R Z4104 u112 112)⟩,⟨⟨(R u16 (R u15 Z780 15) 16),(R Z5589 u102 102),(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨Z1736,(R Z6688 u64 64),Z1736,Z1736⟩,Z3038,Z4909⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5078 u20 20) u84 84) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1197,(R (R Z5849 u106 106) u120 120),Z1197,Z1197⟩,⟨(R u60 Z2258 60),(R Z7681 u64 64),(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3422⟩,⟨⟨(R Z270 u8 8),(R (R (R Z5331 u20 20) u84 84) u102 102),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1391,Z6156,Z1391,Z1391⟩,(R u113 Z2516 113),Z3756⟩,⟨⟨Z546,Z5441,Z546,Z546⟩,⟨(R u93 Z1528 93),Z6494,(R u93 Z1528 93),(R u93 Z1528 93)⟩,Z2757,(R (R Z4270 u20 20) u84 84)⟩,⟨⟨Z926,(R Z5624 u102 102),Z926,Z926⟩,⟨Z1826,Z6876,Z1826,Z1826⟩,(R u60 Z3067 60),(R (R (R Z4948 u20 20) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5104,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u72 Z1241 72),Z5990,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u109 Z2314 109),Z7749,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3506⟩,⟨⟨(R u103 Z342 103),(R (R (R Z5354 u20 20) u84 84) u102 102),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u60 Z1417 60),(R Z6232 u64 64),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u113 Z2550 113),Z3823⟩,⟨⟨Z579,(R Z5480 u102 102),Z579,Z579⟩,⟨(R u29 (R u15 Z1567 15) 29),Z6556,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,Z2841,Z4316⟩,⟨⟨(R Z985 u84 84),(R Z5670 u100 100),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u104 (R u103 Z2004 103) 104),Z7272,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,(R Z3181 u64 64),Z4973⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5143 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1322,Z6034,Z1322,Z1322⟩,⟨(R u45 Z2332 45),(R Z7831 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3575⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5380 u20 20) u84 84) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1469 29),Z6368,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u49 Z2589 49),Z3875⟩,⟨⟨(R Z613 u80 80),Z5519,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1650,(R Z6652 u64 64),Z1650,Z1650⟩,(R u60 Z2959 60),(R Z4520 u102 102)⟩,⟨⟨Z1117,(R Z5737 u106 106),Z1117,Z1117⟩,⟨Z2158,Z7390,Z2158,Z2158⟩,Z3245,(R Z5002 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5043 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1160,(R (R Z5800 u102 102) u106 106),Z1160,Z1160⟩,⟨Z2243,Z7641,Z2243,Z2243⟩,Z3351⟩,⟨⟨(R (R Z166 u8 8) u20 20),(R Z5189 u120 120),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1359,Z6118,Z1359,Z1359⟩,(R u49 Z2491 49),Z3672⟩,⟨⟨(R Z507 u106 106),(R (R Z5417 u20 20) u84 84),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u93 Z1499 93),Z6458,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124),Z4144⟩,⟨⟨(R u16 (R u15 Z787 15) 16),(R Z5603 u112 112),(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R (R Z1762 u100 100) u106 106),Z6839,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,(R Z3047 u124 124),(R Z4916 u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5083 u20 20) u84 84) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1201,Z5939,Z1201,Z1201⟩,⟨(R u60 Z2262 60),Z7690,(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3456⟩,⟨⟨(R u72 Z284 72),(R (R (R Z5336 u20 20) u84 84) u120 120),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1401,Z6178,Z1401,Z1401⟩,(R u113 Z2521 113),Z3761⟩,⟨⟨(R Z559 u79 79),(R Z5455 u102 102),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u93 Z1532 93),Z6510,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R (R Z2783 u102 102) u120 120),(R (R (R Z4278 u20 20) u84 84) u102 102)⟩,⟨⟨(R Z931 u84 84),(R Z5639 u120 120),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1833,Z7016,Z1833,Z1833⟩,(R (R u60 Z3075 60) u64 64),Z4954⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5111 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1281 93),Z6004,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2318 109),(R Z7758 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3531⟩,⟨⟨(R u104 (R u72 Z383 72) 104),(R (R Z5361 u20 20) u84 84),(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨(R u60 Z1426 60),Z6256,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u113 Z2554 113),Z3829⟩,⟨⟨Z585,(R (R Z5499 u112 112) u120 120),Z585,Z585⟩,⟨(R u93 Z1581 93),(R Z6568 u64 64),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R (R Z2861 u40 40) u64 64),(R Z4350 u112 112)⟩,⟨⟨(R u29 Z1044 29),(R (R Z5689 u106 106) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u104 (R u103 Z2010 103) 104),Z7330,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,Z3197,(R Z4982 u102 102)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5150 u100 100) u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1335,Z6054,Z1335,Z1335⟩,⟨(R u45 Z2336 45),(R Z7836 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3591⟩,⟨⟨Z460,(R (R (R (R Z5385 u20 20) u84 84) u102 102) u112 112),Z460,Z460⟩,⟨(R u29 (R Z1483 u13 13) 29),Z6386,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,(R u113 Z2603 113),Z3879⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5528 u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1656 u80 80),Z6660,(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R Z2994 u124 124),Z4552⟩,⟨⟨Z1132,Z5742,Z1132,Z1132⟩,⟨Z2198,Z7546,Z2198,Z2198⟩,Z3294,(R Z5007 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5052 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1172,(R (R (R Z5807 u102 102) u112 112) u120 120),Z1172,Z1172⟩,⟨Z2249,Z7653,Z2249,Z2249⟩,Z3357⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R (R (R Z5318 u20 20) u84 84) u102 102),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1369,Z6132,Z1369,Z1369⟩,(R u113 Z2508 113),Z3707⟩,⟨⟨(R Z511 u106 106),(R Z5426 u112 112),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u29 Z1504 29),Z6470,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2714 113),(R Z4174 u120 120)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5613 u100 100) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1789,Z6849,Z1789,Z1789⟩,Z3051,(R (R Z4937 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5088,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1216,Z5960,Z1216,Z1216⟩,⟨(R u45 Z2297 45),Z7725,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3489⟩,⟨⟨(R Z298 u102 102),(R (R Z5341 u20 20) u84 84),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1408,Z6196,Z1408,Z1408⟩,(R u49 Z2525 49),Z3774⟩,⟨⟨Z565,Z5463,Z565,Z565⟩,⟨(R u93 Z1536 93),Z6534,(R u93 Z1536 93),(R u93 Z1536 93)⟩,Z2787,(R (R (R Z4296 u20 20) u84 84) u112 112)⟩,⟨⟨(R Z958 u20 20),(R Z5648 u120 120),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z7130,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u45 (R u29 Z3121 29) 45),(R Z4961 u112 112)⟩⟩,⟨⟨⟨Z88,Z5127,Z88,Z88⟩,⟨(R u93 Z1293 93),Z6012,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2323 109),Z7783,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3545⟩,⟨⟨(R u72 Z391 72),(R (R Z5367 u20 20) u84 84),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1440,Z6272,Z1440,Z1440⟩,(R u113 Z2558 113),Z3858⟩,⟨⟨Z599,Z5509,Z599,Z599⟩,⟨(R u93 Z1594 93),Z6582,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2921 113),Z4422⟩,⟨⟨(R u93 Z1082 93),(R Z5701 u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2029 103),Z7363,(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z3209,Z4991⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5155 u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1344,Z6066,Z1344,Z1344⟩,⟨(R (R (R Z2381 u102 102) u106 106) u112 112),(R Z7847 u64 64),(R (R (R Z2381 u102 102) u106 106) u112 112),(R (R (R Z2381 u102 102) u106 106) u112 112)⟩,Z3617⟩,⟨⟨Z475,(R (R (R Z5397 u20 20) u84 84) u106 106),Z475,Z475⟩,⟨(R u93 Z1487 93),Z6412,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2613 113),Z3883⟩,⟨⟨(R Z718 u80 80),(R Z5537 u112 112),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6668,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2999,(R (R Z4656 u106 106) u112 112)⟩,⟨⟨Z1140,(R Z5748 u120 120),Z1140,Z1140⟩,⟨Z2217,Z7583,Z2217,Z2217⟩,(R (R (R Z3315 u112 112) u120 120) u124 124),(R (R Z5016 u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5074 u20 20) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1187,(R (R Z5839 u106 106) u120 120),Z1187,Z1187⟩,⟨(R u60 Z2254 60),Z7673,(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3378⟩,⟨⟨Z247,(R (R Z5325 u20 20) u84 84),Z247,Z247⟩,⟨Z1382,Z6146,Z1382,Z1382⟩,(R u113 Z2512 113),Z3719⟩,⟨⟨(R u15 Z531 15),(R Z5434 u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u29 Z1508 29),Z6482,(R u29 Z1508 29),(R u29 Z1508 29)⟩,Z2748,(R (R Z4258 u20 20) u84 84)⟩,⟨⟨(R Z905 u20 20),(R Z5619 u102 102),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1815 u100 100),Z6869,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u60 Z3060 60),(R (R (R Z4943 u20 20) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5095 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1227 u8 8) u20 20),Z5974,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u45 Z2303 45),Z7734,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3500⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R (R (R Z5347 u20 20) u84 84) u112 112),(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1412,Z6210,Z1412,Z1412⟩,(R u49 Z2530 49),Z3800⟩,⟨⟨Z573,(R Z5472 u100 100),Z573,Z573⟩,⟨(R u29 Z1557 29),Z6546,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u103 Z2830 103),(R (R Z4308 u20 20) u84 84)⟩,⟨⟨Z979,(R Z5658 u112 112),Z979,Z979⟩,⟨(R Z1946 u40 40),Z7165,(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R u109 (R u93 Z3151 93) 109),Z4966⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5137,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1309,Z6022,Z1309,Z1309⟩,⟨(R u109 Z2328 109),(R Z7795 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3564⟩,⟨⟨(R (R u72 Z400 72) u80 80),(R (R (R (R Z5375 u20 20) u84 84) u100 100) u106 106),(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨(R Z1462 u124 124),Z6354,(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u49 Z2578 49),Z3866⟩,⟨⟨Z606,(R Z5514 u106 106),Z606,Z606⟩,⟨Z1639,Z6630,Z1639,Z1639⟩,(R u113 Z2939 113),Z4462⟩,⟨⟨Z1107,(R Z5724 u102 102),Z1107,Z1107⟩,⟨Z2150,Z7380,Z2150,Z2150⟩,(R Z3235 u64 64),(R Z4997 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5163 u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1350,Z6078,Z1350,Z1350⟩,(R u45 Z2394 45),Z3635⟩,⟨⟨Z486,(R (R (R Z5402 u20 20) u84 84) u106 106),Z486,Z486⟩,⟨(R u93 Z1491 93),Z6426,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2617 113),Z4052⟩,⟨⟨Z722,(R (R Z5567 u106 106) u112 112),Z722,Z722⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6678,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u60 Z3006 60),(R (R Z4905 u20 20) u84 84)⟩,⟨⟨Z1145,(R (R Z5772 u100 100) u106 106),Z1145,Z1145⟩,⟨Z2225,Z7614,Z2225,Z2225⟩,Z3323,(R (R Z5025 u102 102) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5040 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1154,(R Z5788 u100 100),Z1154,Z1154⟩,⟨Z2240,Z7638,Z2240,Z2240⟩,Z3337⟩,⟨⟨(R Z163 u8 8),(R (R Z5183 u112 112) u120 120),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1356,Z6094,Z1356,Z1356⟩,(R u109 (R u103 Z2422 103) 109),Z3645⟩,⟨⟨Z499,(R (R (R Z5411 u20 20) u84 84) u112 112),Z499,Z499⟩,⟨(R u93 Z1496 93),Z6450,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z4126 u20 20) u84 84)⟩,⟨⟨(R u16 (R u15 Z781 15) 16),(R Z5593 u112 112),(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R Z6700 u64 64),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,Z3042,Z4910⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5079 u20 20) u84 84) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1198,(R (R Z5853 u112 112) u120 120),Z1198,Z1198⟩,⟨(R u60 Z2259 60),(R Z7684 u64 64),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3427⟩,⟨⟨(R u72 Z275 72),(R (R (R Z5333 u20 20) u84 84) u106 106),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1394,Z6164,Z1394,Z1394⟩,(R u113 Z2517 113),Z3758⟩,⟨⟨Z547,Z5443,Z547,Z547⟩,⟨(R u93 Z1529 93),Z6496,(R u93 Z1529 93),(R u93 Z1529 93)⟩,Z2778,(R (R Z4272 u20 20) u84 84)⟩,⟨⟨Z927,(R (R Z5633 u106 106) u112 112),Z927,Z927⟩,⟨Z1827,Z6992,Z1827,Z1827⟩,(R u60 Z3072 60),(R (R Z4950 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5105 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1249 u84 84) u120 120),Z5992,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u109 Z2315 109),Z7752,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3527⟩,⟨⟨(R u103 Z345 103),(R (R Z5357 u20 20) u84 84),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u60 Z1420 60),Z6238,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u113 Z2551 113),Z3825⟩,⟨⟨Z580,(R Z5488 u106 106),Z580,Z580⟩,⟨(R u29 Z1568 29),Z6558,(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2844,Z4328⟩,⟨⟨(R Z986 u84 84),(R Z5671 u100 100),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u104 (R u103 Z2006 103) 104),Z7285,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,(R Z3182 u64 64),(R Z4975 u120 120)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5144 u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1327,Z6038,Z1327,Z1327⟩,⟨(R u45 Z2333 45),(R Z7832 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3579⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5381 u20 20) u84 84) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1473 29),Z6374,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2590 49),Z3876⟩,⟨⟨(R Z616 u80 80),Z5520,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1653 u80 80),Z6654,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u60 Z2962 60),(R Z4528 u106 106)⟩,⟨⟨Z1119,(R Z5738 u112 112),Z1119,Z1119⟩,⟨Z2159,(R Z7391 u64 64),Z2159,Z2159⟩,Z3260,(R Z5003 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5045,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1165,(R (R Z5801 u102 102) u106 106),Z1165,Z1165⟩,⟨(R u60 Z2245 60),(R Z7642 u64 64),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3352⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z5192,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1360,Z6122,Z1360,Z1360⟩,(R u49 Z2505 49),Z3674⟩,⟨⟨(R Z508 u106 106),Z5420,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1500,Z6460,Z1500,Z1500⟩,(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124),Z4148⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5606,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6841,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R Z3048 u124 124),(R Z4917 u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5084 u20 20) u84 84) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1203,Z5954,Z1203,Z1203⟩,⟨(R (R (R (R Z2289 u100 100) u106 106) u112 112) u124 124),Z7691,(R (R (R (R Z2289 u100 100) u106 106) u112 112) u124 124),(R (R (R (R Z2289 u100 100) u106 106) u112 112) u124 124)⟩,Z3458⟩,⟨⟨(R u72 Z285 72),(R (R Z5338 u20 20) u84 84),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1403,Z6186,Z1403,Z1403⟩,Z2522,Z3762⟩,⟨⟨(R Z560 u79 79),(R Z5457 u106 106),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u93 Z1533 93),Z6512,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R (R Z2784 u102 102) u120 120),(R (R (R Z4280 u20 20) u84 84) u102 102)⟩,⟨⟨(R Z932 u84 84),(R (R Z5643 u112 112) u120 120),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1834,Z7029,Z1834,Z1834⟩,(R (R u60 Z3077 60) u64 64),Z4955⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5117 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1286 93),Z6006,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2320 109),Z7761,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3533⟩,⟨⟨(R u72 Z385 72),(R (R (R Z5363 u20 20) u84 84) u100 100),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u60 Z1429 60),Z6258,(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u113 Z2555 113),Z3830⟩,⟨⟨Z593,(R Z5501 u112 112),Z593,Z593⟩,⟨(R u93 Z1583 93),Z6576,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R (R Z2864 u40 40) u64 64),(R Z4354 u120 120)⟩,⟨⟨(R u93 Z1070 93),(R Z5693 u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u104 (R u103 Z2011 103) 104),Z7337,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,Z3198,(R Z4984 u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5151 u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1336,Z6058,Z1336,Z1336⟩,⟨(R u45 Z2337 45),(R Z7841 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3596⟩,⟨⟨Z462,(R (R (R (R Z5386 u20 20) u84 84) u102 102) u120 120),Z462,Z462⟩,⟨(R u93 Z1484 93),(R Z6400 u64 64),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2604 113),Z3880⟩,⟨⟨Z671,(R Z5532 u100 100),Z671,Z671⟩,⟨(R Z1657 u80 80),Z6662,(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R (R Z2995 u106 106) u124 124),(R (R Z4593 u102 102) u106 106)⟩,⟨⟨Z1133,(R (R Z5743 u112 112) u120 120),Z1133,Z1133⟩,⟨Z2199,Z7558,Z2199,Z2199⟩,(R (R (R Z3311 u112 112) u120 120) u124 124),(R Z5008 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5053 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1175,(R (R Z5809 u102 102) u112 112),Z1175,Z1175⟩,⟨(R u60 Z2250 60),Z7667,(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3359⟩,⟨⟨(R u1 Z195 1),(R (R (R Z5320 u20 20) u84 84) u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1370,Z6134,Z1370,Z1370⟩,(R u113 Z2509 113),Z3708⟩,⟨⟨Z512,(R Z5427 u120 120),Z512,Z512⟩,⟨(R u29 Z1505 29),Z6472,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2720 113),Z4188⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5615 u100 100),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u103 Z1808 103),Z6850,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u60 Z3054 60),(R (R Z4938 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5090,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1222 u8 8) u20 20),Z5964,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u45 Z2298 45),(R Z7726 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3491⟩,⟨⟨Z300,(R (R (R Z5342 u20 20) u84 84) u100 100),Z300,Z300⟩,⟨Z1409,Z6198,Z1409,Z1409⟩,(R u49 Z2526 49),Z3793⟩,⟨⟨(R u16 Z566 16),(R (R Z5466 u100 100) u106 106),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1553,Z6536,Z1553,Z1553⟩,Z2796,(R (R (R Z4298 u20 20) u84 84) u120 120)⟩,⟨⟨(R Z959 u20 20),(R Z5649 u120 120),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1930,Z7138,Z1930,Z1930⟩,(R u109 (R u93 Z3141 93) 109),(R Z4962 u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5128 u100 100),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1299 93),Z6014,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2324 109),Z7784,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3546⟩,⟨⟨(R u104 (R u72 Z392 72) 104),(R (R (R Z5368 u20 20) u84 84) u112 112),(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨Z1442,Z6274,Z1442,Z1442⟩,Z2575,Z3860⟩,⟨⟨Z600,Z5510,Z600,Z600⟩,⟨Z1606,Z6586,Z1606,Z1606⟩,(R u113 Z2928 113),Z4428⟩,⟨⟨Z1091,(R (R Z5718 u102 102) u106 106),Z1091,Z1091⟩,⟨(R u45 Z2084 45),Z7377,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3211,(R Z4993 u102 102)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5156 u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1347,Z6068,Z1347,Z1347⟩,⟨(R u45 Z2383 45),(R Z7848 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3619⟩,⟨⟨Z476,(R (R (R (R Z5398 u20 20) u84 84) u106 106) u112 112),Z476,Z476⟩,⟨(R u93 Z1488 93),Z6414,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2614 113),Z3884⟩,⟨⟨(R Z719 u80 80),(R (R Z5544 u100 100) u106 106),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6670 u64 64),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u60 Z3002 60),(R (R Z4694 u112 112) u120 120)⟩,⟨⟨Z1142,Z5752,Z1142,Z1142⟩,⟨Z2220,Z7590,Z2220,Z2220⟩,(R (R (R Z3316 u112 112) u120 120) u124 124),(R Z5020 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5075 u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1192,(R (R (R Z5843 u106 106) u112 112) u120 120),Z1192,Z1192⟩,⟨Z2255,Z7676,Z2255,Z2255⟩,Z3382⟩,⟨⟨Z267,(R (R Z5326 u20 20) u84 84),Z267,Z267⟩,⟨Z1383,Z6148,Z1383,Z1383⟩,(R u113 Z2513 113),Z3722⟩,⟨⟨Z536,(R Z5436 u106 106),Z536,Z536⟩,⟨(R u29 Z1509 29),Z6486,(R u29 Z1509 29),(R u29 Z1509 29)⟩,Z2749,(R (R Z4260 u20 20) u84 84)⟩,⟨⟨(R Z906 u20 20),(R (R Z5620 u102 102) u112 112),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1820,Z6870,Z1820,Z1820⟩,(R u60 Z3061 60),(R (R (R Z4945 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5097 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1229,Z5978,Z1229,Z1229⟩,⟨(R u45 Z2306 45),Z7735,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3501⟩,⟨⟨(R u72 Z332 72),(R (R Z5350 u20 20) u84 84),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1413,Z6212,Z1413,Z1413⟩,(R u49 Z2531 49),Z3811⟩,⟨⟨Z574,(R Z5475 u102 102),Z574,Z574⟩,⟨(R u29 Z1564 29),Z6548,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u103 Z2832 103),(R (R Z4310 u20 20) u84 84)⟩,⟨⟨Z982,Z5661,Z982,Z982⟩,⟨(R Z1947 u40 40),(R Z7166 u64 64),(R Z1947 u40 40),(R Z1947 u40 40)⟩,Z3158,Z4968⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5139 u102 102),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1311,Z6024,Z1311,Z1311⟩,⟨Z2329,Z7818,Z2329,Z2329⟩,Z3566⟩,⟨⟨Z406,(R (R (R Z5376 u20 20) u84 84) u100 100),Z406,Z406⟩,⟨(R (R Z1463 u84 84) u124 124),Z6358,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,(R u49 Z2579 49),Z3868⟩,⟨⟨Z607,Z5515,Z607,Z607⟩,⟨Z1641,Z6632,Z1641,Z1641⟩,Z2942,(R Z4494 u112 112)⟩,⟨⟨Z1108,(R Z5732 u106 106),Z1108,Z1108⟩,⟨Z2151,Z7381,Z2151,Z2151⟩,Z3237,(R Z4998 u120 120)⟩⟩,⟨⟨⟨Z139,(R (R Z5174 u106 106) u120 120),Z139,Z139⟩,⟨Z1351,Z6080,Z1351,Z1351⟩,(R u45 (R u15 Z2395 15) 45),Z3639⟩,⟨⟨Z488,(R (R (R Z5403 u20 20) u84 84) u112 112),Z488,Z488⟩,⟨(R u93 Z1492 93),Z6428,(R u93 Z1492 93),(R u93 Z1492 93)⟩,Z2628,(R (R Z4058 u20 20) u84 84)⟩,⟨⟨(R u16 (R u15 Z729 15) 16),(R (R Z5577 u112 112) u120 120),(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨Z1712,Z6679,Z1712,Z1712⟩,(R u60 Z3009 60),Z4906⟩,⟨⟨Z1146,(R (R Z5773 u100 100) u106 106),Z1146,Z1146⟩,⟨Z2235,Z7624,Z2235,Z2235⟩,Z3325,(R Z5027 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5041 u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1155,(R (R Z5796 u102 102) u106 106),Z1155,Z1155⟩,⟨Z2241,Z7639,Z2241,Z2241⟩,Z3339⟩,⟨⟨(R (R Z164 u8 8) u20 20),(R Z5186 u112 112),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1357,(R Z6100 u64 64),Z1357,Z1357⟩,(R u16 Z2448 16),Z3649⟩,⟨⟨Z502,(R (R (R Z5413 u20 20) u84 84) u120 120),Z502,Z502⟩,⟨(R u93 Z1497 93),Z6454,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R (R (R Z2677 u84 84) u100 100) u120 120),(R (R Z4128 u20 20) u84 84)⟩,⟨⟨(R u16 (R u15 Z783 15) 16),(R Z5594 u120 120),(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R Z6708 u64 64),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,Z3044,(R Z4914 u106 106)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5081 u20 20) u84 84) u106 106),Z35,Z35⟩,⟨Z1199,(R Z5859 u120 120),Z1199,Z1199⟩,⟨Z2260,(R Z7686 u64 64),Z2260,Z2260⟩,Z3452⟩,⟨⟨(R u72 Z276 72),(R (R Z5334 u20 20) u84 84),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1395,(R Z6168 u64 64),Z1395,Z1395⟩,(R u113 Z2518 113),Z3759⟩,⟨⟨Z548,Z5448,Z548,Z548⟩,⟨(R u93 Z1530 93),Z6498,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R (R Z2781 u102 102) u120 120),(R (R (R Z4274 u20 20) u84 84) u100 100)⟩,⟨⟨Z929,(R (R Z5634 u106 106) u120 120),Z929,Z929⟩,⟨Z1828,Z6994,Z1828,Z1828⟩,(R (R u60 Z3073 60) u64 64),(R (R Z4951 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5108 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1254,Z5994,Z1254,Z1254⟩,⟨(R u109 Z2316 109),Z7755,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3528⟩,⟨⟨(R u72 Z380 72),(R (R (R Z5358 u20 20) u84 84) u112 112),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u60 Z1423 60),Z6246,(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u113 Z2552 113),Z3826⟩,⟨⟨(R u16 Z582 16),(R (R Z5489 u106 106) u112 112),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z6560,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,Z2847,(R Z4334 u102 102)⟩,⟨⟨Z988,(R Z5674 u102 102),Z988,Z988⟩,⟨(R u104 (R u103 Z2007 103) 104),(R Z7291 u64 64),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,Z3183,Z4977⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5146,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1330,Z6046,Z1330,Z1330⟩,⟨(R u45 Z2334 45),Z7834,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3585⟩,⟨⟨Z455,(R (R (R (R Z5383 u20 20) u84 84) u102 102) u106 106),Z455,Z455⟩,⟨(R u29 Z1474 29),Z6378,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u49 Z2591 49),Z3877⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5526,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1654,Z6656,Z1654,Z1654⟩,Z2965,(R Z4536 u112 112)⟩,⟨⟨Z1122,(R Z5739 u120 120),Z1122,Z1122⟩,⟨Z2162,Z7524,Z2162,Z2162⟩,Z3261,(R Z5005 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5046,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1167,(R (R Z5802 u102 102) u112 112),Z1167,Z1167⟩,⟨Z2246,Z7645,Z2246,Z2246⟩,Z3353⟩,⟨⟨(R u72 Z172 72),(R (R Z5313 u20 20) u84 84),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1362,Z6124,Z1362,Z1362⟩,(R u113 Z2506 113),Z3675⟩,⟨⟨(R Z509 u106 106),(R Z5422 u102 102),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u29 Z1501 29),Z6466,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2682 49),(R Z4156 u102 102)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5610 u100 100) u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1765,Z6842,Z1765,Z1765⟩,(R Z3049 u124 124),Z4919⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5086 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1205,Z5956,Z1205,Z1205⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),(R Z7722 u64 64),(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,Z3465⟩,⟨⟨(R u72 Z287 72),(R (R Z5339 u20 20) u84 84),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1406,Z6190,Z1406,Z1406⟩,(R u49 Z2523 49),Z3763⟩,⟨⟨(R Z561 u79 79),(R Z5459 u112 112),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u93 Z1534 93),Z6514,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R Z2785 u102 102),(R (R (R Z4286 u20 20) u84 84) u106 106)⟩,⟨⟨(R Z933 u84 84),(R Z5645 u112 112),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1838,Z7061,Z1838,Z1838⟩,(R (R u60 Z3078 60) u64 64),(R Z4959 u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5123 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1287 93),Z6008,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2321 109),(R Z7767 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3536⟩,⟨⟨(R u104 (R u72 Z386 72) 104),(R (R (R Z5364 u20 20) u84 84) u102 102),(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨(R u60 Z1432 60),Z6260,(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u113 Z2556 113),Z3831⟩,⟨⟨Z594,(R Z5502 u112 112),Z594,Z594⟩,⟨(R u93 Z1590 93),Z6578,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R (R Z2866 u40 40) u64 64),(R Z4356 u120 120)⟩,⟨⟨(R u93 Z1076 93),(R Z5694 u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 (R u103 Z2013 103) 104),Z7341,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,Z3207,(R Z4987 u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5152 u100 100) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1342,Z6062,Z1342,Z1342⟩,⟨(R u45 Z2339 45),Z7844,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3613⟩,⟨⟨Z465,(R (R (R Z5388 u20 20) u84 84) u102 102),Z465,Z465⟩,⟨(R u93 Z1485 93),Z6402,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2605 113),Z3881⟩,⟨⟨(R u16 Z682 16),(R Z5533 u102 102),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R Z1658 u80 80),Z6664,(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R (R Z2996 u106 106) u124 124),(R (R Z4608 u102 102) u120 120)⟩,⟨⟨Z1138,(R Z5745 u112 112),Z1138,Z1138⟩,⟨Z2209,Z7559,Z2209,Z2209⟩,(R (R Z3313 u112 112) u124 124),Z5010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5056,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1179,(R (R Z5810 u102 102) u112 112),Z1179,Z1179⟩,⟨Z2251,Z7671,Z2251,Z2251⟩,Z3372⟩,⟨⟨(R u65 Z226 65),(R (R (R Z5322 u20 20) u84 84) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1375,Z6136,Z1375,Z1375⟩,(R u113 Z2510 113),Z3710⟩,⟨⟨(R u15 Z518 15),Z5432,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u29 Z1506 29),Z6474,(R u29 Z1506 29),(R u29 Z1506 29)⟩,Z2734,(R (R Z4254 u20 20) u84 84)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5616 u100 100),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 Z1809 103),(R Z6855 u64 64),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u60 Z3055 60),(R (R Z4941 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5091,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1224 u8 8) u20 20),Z5966,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u45 Z2299 45),(R Z7729 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3495⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R (R Z5345 u20 20) u84 84) u106 106),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1410,Z6200,Z1410,Z1410⟩,(R u49 Z2528 49),Z3794⟩,⟨⟨Z567,(R (R Z5468 u100 100) u112 112),Z567,Z567⟩,⟨(R u29 Z1555 29),Z6542,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R Z2810 u39 39),(R (R (R Z4300 u20 20) u84 84) u120 120)⟩,⟨⟨(R Z960 u20 20),(R Z5654 u102 102),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1931,Z7152,Z1931,Z1931⟩,(R u109 (R u93 Z3147 93) 109),Z4964⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5133 u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1304,Z6016,Z1304,Z1304⟩,⟨(R u109 Z2325 109),(R Z7786 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3547⟩,⟨⟨(R u104 (R u72 Z395 72) 104),(R (R Z5371 u20 20) u84 84),(R u104 (R u72 Z395 72) 104),(R u104 (R u72 Z395 72) 104)⟩,⟨Z1445,(R Z6292 u64 64),Z1445,Z1445⟩,(R u49 Z2576 49),Z3861⟩,⟨⟨Z601,(R Z5511 u100 100),Z601,Z601⟩,⟨(R u16 Z1623 16),Z6590,(R u16 Z1623 16),(R u16 Z1623 16)⟩,(R u113 Z2933 113),(R Z4444 u106 106)⟩,⟨⟨Z1095,(R Z5719 u102 102),Z1095,Z1095⟩,⟨(R u109 Z2121 109),Z7378,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z3233 u64 64),(R Z4995 u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5158 u102 102) u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1348,Z6074,Z1348,Z1348⟩,⟨(R u45 Z2385 45),(R Z7851 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3620⟩,⟨⟨Z478,(R (R (R (R Z5399 u20 20) u84 84) u106 106) u120 120),Z478,Z478⟩,⟨(R u93 Z1489 93),Z6416,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2615 113),Z3885⟩,⟨⟨(R Z720 u80 80),(R (R Z5546 u100 100) u112 112),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6672 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u60 Z3003 60),(R (R Z4696 u112 112) u120 120)⟩,⟨⟨Z1143,(R (R Z5768 u100 100) u106 106),Z1143,Z1143⟩,⟨Z2223,Z7612,Z2223,Z2223⟩,Z3317,(R (R Z5022 u102 102) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5076 u20 20) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1195,(R (R Z5845 u106 106) u112 112),Z1195,Z1195⟩,⟨(R u60 Z2256 60),Z7679,(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3385⟩,⟨⟨(R Z268 u8 8),(R (R Z5328 u20 20) u84 84),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1388,Z6150,Z1388,Z1388⟩,(R u113 Z2514 113),Z3733⟩,⟨⟨Z541,(R Z5438 u112 112),Z541,Z541⟩,⟨(R u29 Z1510 29),(R Z6490 u64 64),(R u29 Z1510 29),(R u29 Z1510 29)⟩,Z2750,(R (R Z4262 u20 20) u84 84)⟩,⟨⟨(R Z907 u20 20),(R (R Z5621 u102 102) u120 120),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1821,Z6871,Z1821,Z1821⟩,(R u60 Z3062 60),(R (R Z4946 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5101,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u72 Z1230 72),Z5980,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z7740 u64 64),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3503⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R (R Z5351 u20 20) u84 84),(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1414,Z6214,Z1414,Z1414⟩,(R u49 Z2532 49),Z3818⟩,⟨⟨(R u16 Z576 16),(R (R Z5476 u102 102) u112 112),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z6550,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,(R u103 Z2833 103),(R (R Z4312 u20 20) u84 84)⟩,⟨⟨(R Z983 u84 84),(R Z5666 u100 100),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1948 u40 40),Z7250,(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R Z3179 u64 64),(R Z4970 u102 102)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5141 u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1316,(R Z6028 u64 64),Z1316,Z1316⟩,⟨(R u45 Z2330 45),(R Z7822 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3570⟩,⟨⟨(R u1 Z408 1),(R (R (R (R Z5377 u20 20) u84 84) u100 100) u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1464 u84 84) u124 124),Z6362,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,(R u49 Z2587 49),Z3873⟩,⟨⟨Z611,(R Z5516 u112 112),Z611,Z611⟩,⟨Z1645,Z6634,Z1645,Z1645⟩,Z2946,(R Z4498 u120 120)⟩,⟨⟨Z1111,(R (R Z5734 u106 106) u120 120),Z1111,Z1111⟩,⟨Z2156,(R Z7382 u64 64),Z2156,Z2156⟩,Z3242,Z5000⟩⟩,⟨⟨⟨Z141,(R Z5176 u106 106),Z141,Z141⟩,⟨Z1353,Z6082,Z1353,Z1353⟩,(R u45 (R u15 Z2398 15) 45),Z3641⟩,⟨⟨Z491,(R (R Z5406 u20 20) u84 84),Z491,Z491⟩,⟨(R u93 Z1493 93),Z6430,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u60 Z2645 60),(R (R Z4060 u20 20) u84 84)⟩,⟨⟨(R u15 (R Z750 u13 13) 15),(R Z5580 u112 112),(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨Z1723,Z6682,Z1723,Z1723⟩,Z3018,Z4907⟩,⟨⟨Z1147,(R (R Z5781 u100 100) u112 112),Z1147,Z1147⟩,⟨Z2237,Z7625,Z2237,Z2237⟩,Z3327,(R Z5036 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5042 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1158,(R (R (R Z5797 u102 102) u106 106) u112 112),Z1158,Z1158⟩,⟨Z2242,Z7640,Z2242,Z2242⟩,Z3341⟩,⟨⟨(R Z165 u20 20),(R Z5188 u120 120),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1358,Z6114,Z1358,Z1358⟩,(R (R Z2456 u40 40) u64 64),Z3651⟩,⟨⟨Z506,(R (R (R Z5414 u20 20) u84 84) u120 120),Z506,Z506⟩,⟨(R u93 Z1498 93),Z6456,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R (R (R Z2678 u84 84) u100 100) u124 124),Z4138⟩,⟨⟨(R u16 (R u15 Z784 15) 16),(R Z5601 u106 106),(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6712 u64 64),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R Z3046 u124 124),Z4915⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5082 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1200,(R (R Z5864 u112 112) u120 120),Z1200,Z1200⟩,⟨(R u60 Z2261 60),(R Z7687 u64 64),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3454⟩,⟨⟨Z281,(R (R (R Z5335 u20 20) u84 84) u112 112),Z281,Z281⟩,⟨Z1400,Z6170,Z1400,Z1400⟩,(R u113 Z2519 113),Z3760⟩,⟨⟨Z558,(R Z5449 u112 112),Z558,Z558⟩,⟨(R u93 Z1531 93),Z6500,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R Z2782 u120 120),(R (R (R Z4276 u20 20) u84 84) u100 100)⟩,⟨⟨(R Z930 u84 84),(R Z5637 u106 106),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1832,Z7002,Z1832,Z1832⟩,(R (R u60 Z3074 60) u64 64),Z4952⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5110 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1255 29),Z6002,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2317 109),Z7756,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3530⟩,⟨⟨(R u72 Z382 72),(R (R (R Z5359 u20 20) u84 84) u120 120),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1425,Z6254,Z1425,Z1425⟩,(R u113 Z2553 113),Z3827⟩,⟨⟨(R u16 Z583 16),(R Z5492 u106 106),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u93 Z1580 93),Z6564,(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2853,(R Z4336 u102 102)⟩,⟨⟨Z1042,(R (R Z5675 u102 102) u112 112),Z1042,Z1042⟩,⟨(R u104 (R u103 Z2009 103) 104),Z7325,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,Z3195,Z4978⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5147,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1333,Z6050,Z1333,Z1333⟩,⟨(R u45 Z2335 45),Z7835,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3589⟩,⟨⟨Z459,(R (R (R Z5384 u20 20) u84 84) u102 102),Z459,Z459⟩,⟨(R u29 Z1477 29),Z6382,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2602 113),Z3878⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5527 u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1655 u80 80),Z6658,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R (R Z2993 u106 106) u124 124),Z4548⟩,⟨⟨Z1131,Z5741,Z1131,Z1131⟩,⟨Z2189,Z7532,Z2189,Z2189⟩,Z3263,Z5006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5049 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1170,(R Z5806 u102 102),Z1170,Z1170⟩,⟨(R u60 Z2248 60),(R Z7651 u64 64),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3355⟩,⟨⟨(R u72 Z178 72),(R (R (R Z5317 u20 20) u84 84) u100 100),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1368,Z6130,Z1368,Z1368⟩,(R u113 Z2507 113),Z3677⟩,⟨⟨(R Z510 u106 106),(R Z5424 u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u29 Z1502 29),Z6468,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2708 113),(R Z4172 u112 112)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5612 u100 100) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1788 u39 39),(R Z6847 u64 64),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R Z3050 u124 124),Z4920⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5087 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1210,Z5958,Z1210,Z1210⟩,⟨(R (R (R (R Z2294 u100 100) u106 106) u112 112) u124 124),Z7724,(R (R (R (R Z2294 u100 100) u106 106) u112 112) u124 124),(R (R (R (R Z2294 u100 100) u106 106) u112 112) u124 124)⟩,Z3488⟩,⟨⟨Z290,(R (R Z5340 u20 20) u84 84),Z290,Z290⟩,⟨Z1407,Z6194,Z1407,Z1407⟩,(R u49 Z2524 49),Z3767⟩,⟨⟨(R Z563 u79 79),Z5462,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 Z1535 93),(R Z6532 u64 64),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R (R Z2786 u102 102) u120 120),(R (R (R Z4294 u20 20) u84 84) u112 112)⟩,⟨⟨Z936,(R Z5646 u112 112),Z936,Z936⟩,⟨Z1871,Z7112,Z1871,Z1871⟩,(R u45 (R u29 Z3115 29) 45),Z4960⟩⟩,⟨⟨⟨Z87,Z5125,Z87,Z87⟩,⟨(R u93 Z1292 93),Z6010,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2322 109),Z7776,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3540⟩,⟨⟨(R u104 (R u72 Z389 72) 104),(R (R (R Z5366 u20 20) u84 84) u106 106),(R u104 (R u72 Z389 72) 104),(R u104 (R u72 Z389 72) 104)⟩,⟨(R Z1434 u20 20),Z6270,(R Z1434 u20 20),(R Z1434 u20 20)⟩,(R u113 Z2557 113),Z3854⟩,⟨⟨Z595,(R Z5504 u120 120),Z595,Z595⟩,⟨(R u93 Z1592 93),Z6580,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u49 Z2895 49),Z4364⟩,⟨⟨(R u93 Z1077 93),(R (R Z5698 u112 112) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2022 103),Z7355,(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z3208,Z4989⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5153 u100 100) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1343,Z6064,Z1343,Z1343⟩,⟨(R u109 Z2365 109),Z7846,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3615⟩,⟨⟨Z471,(R (R (R Z5389 u20 20) u84 84) u102 102),Z471,Z471⟩,⟨(R u93 Z1486 93),Z6410,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2612 113),Z3882⟩,⟨⟨(R Z696 u13 13),(R Z5535 u106 106),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6666,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R (R Z2998 u106 106) u124 124),(R Z4616 u102 102)⟩,⟨⟨Z1139,(R Z5746 u112 112),Z1139,Z1139⟩,⟨Z2212,Z7576,Z2212,Z2212⟩,(R (R Z3314 u112 112) u120 120),Z5011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5073 u20 20) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1181,(R (R Z5838 u106 106) u112 112),Z1181,Z1181⟩,⟨Z2253,(R Z7672 u64 64),Z2253,Z2253⟩,Z3375⟩,⟨⟨Z244,(R (R (R Z5323 u20 20) u84 84) u120 120),Z244,Z244⟩,⟨Z1380,Z6144,Z1380,Z1380⟩,(R u113 Z2511 113),Z3716⟩,⟨⟨(R u15 Z519 15),(R Z5433 u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u29 Z1507 29),Z6478,(R u29 Z1507 29),(R u29 Z1507 29)⟩,Z2743,(R (R Z4256 u20 20) u84 84)⟩,⟨⟨Z883,(R (R Z5618 u102 102) u106 106),Z883,Z883⟩,⟨(R u103 Z1810 103),Z6863,(R u103 Z1810 103),(R u103 Z1810 103)⟩,(R u60 Z3056 60),(R (R (R Z4942 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5093 u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1226 u8 8) u20 20),Z5968,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u45 Z2302 45),(R Z7731 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3498⟩,⟨⟨(R u72 Z329 72),(R (R Z5346 u20 20) u84 84),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1411,Z6206,Z1411,Z1411⟩,(R u49 Z2529 49),Z3799⟩,⟨⟨(R u16 Z570 16),(R (R Z5469 u100 100) u120 120),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z6544,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,(R u103 Z2827 103),(R (R Z4306 u20 20) u84 84)⟩,⟨⟨Z962,Z5657,Z962,Z962⟩,⟨Z1943,Z7156,Z1943,Z1943⟩,(R u109 (R u93 Z3150 93) 109),Z4965⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5136,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1307,Z6020,Z1307,Z1307⟩,⟨(R u109 Z2326 109),Z7789,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3550⟩,⟨⟨(R u104 (R u72 Z398 72) 104),(R (R (R (R Z5373 u20 20) u84 84) u100 100) u102 102),(R u104 (R u72 Z398 72) 104),(R u104 (R u72 Z398 72) 104)⟩,⟨Z1451,Z6350,Z1451,Z1451⟩,(R u49 Z2577 49),Z3864⟩,⟨⟨Z605,(R Z5512 u102 102),Z605,Z605⟩,⟨(R Z1628 u64 64),(R Z6600 u64 64),(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u113 Z2934 113),(R Z4450 u112 112)⟩,⟨⟨Z1101,(R (R Z5720 u102 102) u112 112),Z1101,Z1101⟩,⟨(R u109 Z2122 109),Z7379,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z3234 u64 64),Z4996⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5161 u102 102) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1349,Z6076,Z1349,Z1349⟩,(R u45 (R u15 Z2386 15) 45),Z3633⟩,⟨⟨Z483,(R (R (R Z5401 u20 20) u84 84) u106 106),Z483,Z483⟩,⟨(R u93 Z1490 93),Z6424,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2616 113),Z3886⟩,⟨⟨(R Z721 u80 80),(R (R Z5552 u102 102) u106 106),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6674,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u60 Z3005 60),(R Z4716 u120 120)⟩,⟨⟨Z1144,(R (R (R Z5769 u100 100) u106 106) u112 112),Z1144,Z1144⟩,⟨Z2224,Z7613,Z2224,Z2224⟩,Z3318,(R Z5023 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5077 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1196,(R (R Z5846 u106 106) u112 112),Z1196,Z1196⟩,⟨Z2257,Z7680,Z2257,Z2257⟩,Z3417⟩,⟨⟨(R Z269 u8 8),(R (R (R Z5330 u20 20) u84 84) u100 100),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1390,Z6154,Z1390,Z1390⟩,(R u113 Z2515 113),Z3735⟩,⟨⟨Z542,(R Z5439 u120 120),Z542,Z542⟩,⟨(R u93 Z1527 93),(R Z6492 u64 64),(R u93 Z1527 93),(R u93 Z1527 93)⟩,Z2754,(R (R Z4266 u20 20) u84 84)⟩,⟨⟨Z908,(R Z5623 u102 102),Z908,Z908⟩,⟨Z1822,(R Z6873 u64 64),Z1822,Z1822⟩,(R u60 Z3066 60),(R (R (R Z4947 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5102,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u72 Z1235 72),Z5982,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u109 Z2313 109),Z7748,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3505⟩,⟨⟨(R u103 (R u72 Z336 72) 103),(R (R (R Z5353 u20 20) u84 84) u100 100),(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1416,Z6218,Z1416,Z1416⟩,(R u113 Z2549 113),Z3821⟩,⟨⟨(R u16 Z578 16),(R (R Z5477 u102 102) u120 120),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u29 Z1566 29),Z6554,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R Z2835 u120 120),Z4314⟩,⟨⟨(R Z984 u84 84),(R (R Z5667 u100 100) u112 112),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1950 u40 40),Z7258,(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R Z3180 u64 64),(R Z4972 u106 106)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5142,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1321,Z6030,Z1321,Z1321⟩,⟨(R u45 Z2331 45),Z7825,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3572⟩,⟨⟨(R u65 Z434 65),(R (R (R (R Z5378 u20 20) u84 84) u100 100) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1465 u84 84) u124 124),Z6366,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,(R u49 Z2588 49),Z3874⟩,⟨⟨(R Z612 u80 80),(R Z5517 u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1647,Z6640,Z1647,Z1647⟩,(R u60 Z2958 60),(R Z4516 u100 100)⟩,⟨⟨Z1114,(R Z5736 u106 106),Z1114,Z1114⟩,⟨Z2157,Z7385,Z2157,Z2157⟩,Z3243,Z5001⟩⟩,⟨⟨⟨Z150,(R Z5177 u106 106),Z150,Z150⟩,⟨Z1354,Z6086,Z1354,Z1354⟩,(R u109 (R u103 Z2419 103) 109),Z3642⟩,⟨⟨Z496,(R (R (R (R Z5408 u20 20) u84 84) u112 112) u120 120),Z496,Z496⟩,⟨(R u93 Z1494 93),Z6434,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R Z2651 u20 20),Z4080⟩,⟨⟨(R u16 (R u15 Z778 15) 16),(R Z5588 u100 100),(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,⟨Z1735,Z6684,Z1735,Z1735⟩,Z3037,Z4908⟩,⟨⟨Z1148,(R (R Z5782 u100 100) u112 112),Z1148,Z1148⟩,⟨Z2238,Z7636,Z2238,Z2238⟩,Z3333,(R (R Z5037 u106 106) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19751 ok19751)
