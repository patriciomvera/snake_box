import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s35902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3293509) (lf 8707908128071660404772) (lf 286739)) (node (lf 990895282651873420) (lf 94567664025616) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 581699) (lf 954868679756546112) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 118761215713360) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 83572548509828) (lf 3252619) (lf 9445777908613570691140) (lf 83572548509828)) (node (lf 11611234443) (lf 105563317338136) (lf 11611234443) (lf 11611234443)) (node (lf 130306960629957) (lf 1130537656016338952) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449927727) (lf 936823494652854280) (lf 7449927727) (lf 7449927727))) (node (node (lf 26939175854093) (lf 918841536836894748) (lf 26939175854093) (lf 26939175854093)) (node (lf 31339638579237) (lf 6420241643651337650206) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510330671253) (lf 828747553654112278) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249001705) (lf 972868788506902542) (lf 17249001705) (lf 17249001705))) (node (node (lf 17044108140551) (lf 112155286896675) (lf 17044108140551) (lf 17044108140551)) (node (lf 1564861) (lf 11543314476) (lf 1564861) (lf 1564861)) (node (lf 14832804045) (lf 891803996086911014) (lf 14832804045) (lf 14832804045)) (node (lf 3227913) (lf 15838576688) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7158066364012550996100) (lf 3408207) (lf 9445777892120896274470) (lf 7158066364012550996100)) (node (lf 1351843) (lf 105562780467216) (lf 1351843) (lf 1351843)) (node (lf 117111747289221) (lf 954875276826345544) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547813) (lf 1130537662458789992) (lf 16443547813) (lf 16443547813))) (node (node (lf 42334217805837) (lf 878285499884830736) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304812884133) (lf 6641539521041959993372) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449698319) (lf 1130512367516958732) (lf 7449698319) (lf 7449698319)) (node (lf 15906709713) (lf 972886380290555912) (lf 15906709713) (lf 15906709713))) (node (node (lf 114908697043081) (lf 954849988058832926) (lf 114908697043081) (lf 114908697043081)) (node (lf 103915996881045) (lf 7084360459103108497438) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748167) (lf 16845832248) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153056760913526968) (lf 135249863294996) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 14429642899) (lf 963886874261880899) (lf 14429642899) (lf 14429642899)) (node (lf 1548349) (lf 98967723868206) (lf 1548349) (lf 1548349)) (node (lf 17114603743) (lf 108862053597232) (lf 17114603743) (lf 17114603743)) (node (lf 3326231) (lf 129755526299716) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221666949) (lf 3440987) (lf 1153030364848504880) (lf 13221666949)) (node (lf 1368103) (lf 7526974227183351070744) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 123159664394326) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911015) (lf 82472499068936) (lf 16040911015) (lf 16040911015))) (node (node (lf 112710479093893) (lf 963877532305375248) (lf 112710479093893) (lf 112710479093893)) (node (lf 91277957943850287122169870) (lf 783712101901647900) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53331750395921) (lf 137998239137806) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577880243) (lf 9395634188) (lf 16577880243) (lf 16577880243))) (node (node (lf 46731190509587) (lf 918828887084204067) (lf 46731190509587) (lf 46731190509587)) (node (lf 1107989974287270054) (lf 9371864810638310735902) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 9076798001593970114710) (lf 16846225512) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445881521099734106302) (lf 130851950936086) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 119307280507029) (lf 17047249022) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362592287) (lf 9371900848231422787630) (lf 4362592287) (lf 4362592287)) (node (lf 141302345474265) (lf 936849887965347896) (lf 141302345474265) (lf 141302345474265)) (node (lf 3326245) (lf 135253889826896) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355901063) (lf 3178857) (lf 972891881070002232) (lf 13355901063)) (node (lf 7046750217) (lf 8264916047727113371672) (lf 7046750217) (lf 7046750217)) (node (lf 59928820162635) (lf 85221278351368) (lf 59928820162635) (lf 59928820162635)) (node (lf 59930162339885) (lf 135249057988616) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 2080497671) (lf 107212584845336) (lf 2080497671) (lf 2080497671)) (node (lf 3288719377) (lf 105563585773596) (lf 3288719377) (lf 3288719377)) (node (lf 16309215443) (lf 828747553519894548) (lf 16309215443) (lf 16309215443)) (node (lf 1684411689229664342) (lf 82472901722126) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 99516071190661) (lf 954862087988478004) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115288703129) (lf 7084360466799689891884) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810635) (lf 882795697320525860) (lf 1810635) (lf 1810635)) (node (lf 17248821441) (lf 130852890460196) (lf 17248821441) (lf 17248821441))) (node (node (lf 253979) (lf 7526974222785304559632) (lf 253979) (lf 253979)) (node (lf 70922862534705) (lf 1008905279020531764) (lf 70922862534705) (lf 70922862534705)) (node (lf 876611) (lf 1130533261996294212) (lf 876611) (lf 876611)) (node (lf 3359035) (lf 747687701318516772) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 936839987327270950) (lf 1204357)) (node (lf 10551960982613777399830) (lf 8264925050528321617936) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1630403) (lf 8265060184905422045248) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 1062963871671484496) (lf 7852630117) (lf 7852630117))) (node (node (lf 9597722763) (lf 3187075) (lf 9445669823322025230406) (lf 9597722763)) (node (lf 8633859947400709554314) (lf 1143997876692123672) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854109071898132676) (lf 10403020812) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114718439) (lf 7231952413996934955016) (lf 17114718439) (lf 17114718439))) (node (node (lf 44533509398543) (lf 10940022812) (lf 44533509398543) (lf 44533509398543)) (node (lf 64325255864341) (lf 7527046288075924013086) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002018649834406036) (lf 1044920335768289302) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577798329) (lf 7674737325460087685134) (lf 16577798329) (lf 16577798329))) (node (node (lf 10256777027746147745798) (lf 117653516124227) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 2056381) (lf 112161729380396) (lf 2056381) (lf 2056381)) (node (lf 1826911) (lf 138003206160422) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 107764488110136) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630585349) (lf 3342675) (lf 118759604289584) (lf 4630585349)) (node (lf 1351717) (lf 112159850332176) (lf 1351717) (lf 1351717)) (node (lf 1026937276495052932) (lf 1144030862041055304) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449944167) (lf 76974940848136) (lf 7449944167) (lf 7449944167))) (node (node (lf 95117487743115) (lf 878288798419763216) (lf 95117487743115) (lf 95117487743115)) (node (lf 1062944631225090188) (lf 7895918118056491204636) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12322920488879407054862) (lf 1130531059214909452) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 140753462198504) (lf 972891877848776712) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 114358941237388) (lf 10940039198) (lf 114358941237388) (lf 114358941237388)) (node (lf 9002857885867424759956) (lf 98966650126366) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415303) (lf 16845930564) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153055660596461752) (lf 7231952420594004721684) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 14429642887) (lf 1144030866671910996) (lf 14429642887) (lf 14429642887)) (node (lf 4094074925) (lf 7896071250339426730030) (lf 4094074925) (lf 4094074925)) (node (lf 17114587295) (lf 14496784432) (lf 17114587295) (lf 17114587295)) (node (lf 3375389) (lf 140750642741316) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617319431) (lf 3318163) (lf 129756868476976) (lf 2617319431)) (node (lf 127005338427527) (lf 9371648634557661675544) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729796874309) (lf 108862054031430) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266164902) (lf 8559964864919107715080) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7526974222789667537028) (lf 1144003925214478352) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 131404458746023) (lf 95667980976156) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027432081) (lf 936833944174329870) (lf 14027432081) (lf 14027432081)) (node (lf 1675403390463279156) (lf 14496661516) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 29139004465157) (lf 963877534184423468) (lf 29139004465157) (lf 29139004465157)) (node (lf 1107989973884518550) (lf 9371909846634584522782) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 15101272279) (lf 15973179502) (lf 15101272279) (lf 15101272279)) (node (lf 2105473) (lf 7674674279463350894614) (lf 2105473) (lf 2105473))) (node (node (lf 101715094446217) (lf 6420151563962208682000) (lf 101715094446217) (lf 101715094446217)) (node (lf 8523341855) (lf 123156980039726) (lf 8523341855) (lf 8523341855)) (node (lf 1013431976714764496) (lf 1130531062167699512) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3375405) (lf 15973679214) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1677860873) (lf 3195245) (lf 8707908139066776682552) (lf 1677860873)) (node (lf 3825508361) (lf 7527055291976643887128) (lf 3825508361) (lf 3825508361)) (node (lf 59928820162573) (lf 882790748243132424) (lf 59928820162573) (lf 59928820162573)) (node (lf 1639370194458083372) (lf 6789140484234552836104) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 87420906365063) (lf 10200834072) (lf 87420906365063) (lf 87420906365063)) (node (lf 35737416605713) (lf 10469572636) (lf 35737416605713) (lf 35737416605713)) (node (lf 46734814781461) (lf 1130512368053829652) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114783975) (lf 101164599672846) (lf 17114783975) (lf 17114783975))) (node (node (lf 117108525670533) (lf 13087703092) (lf 117108525670533) (lf 117108525670533)) (node (lf 516157) (lf 7896017206044386557996) (lf 516157) (lf 516157)) (node (lf 1827019) (lf 118758262661156) (lf 1827019) (lf 1827019)) (node (lf 3219847) (lf 101166210285606) (lf 3219847) (lf 3219847))) (node (node (lf 1269907) (lf 6346391609265000529936) (lf 1269907) (lf 1269907)) (node (lf 11806492703664705601584) (lf 8265060178308352278580) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1925349) (lf 118760544624710) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 9445480653445977653284) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3457353) (lf 7231952430489609371686) (lf 1204359)) (node (lf 999886538786652302) (lf 7527082309176361648144) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 46734412161093) (lf 116561118134336) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906709733) (lf 127557845606504) (lf 15906709733) (lf 15906709733))) (node (node (lf 7453250302387237781643) (lf 3383707) (lf 9445777909713082318918) (lf 7453250302387237781643)) (node (lf 59926672416805) (lf 8265096191712208519192) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854107422429315212) (lf 1130493675819008012) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1144045712696983726) (lf 8560117987306438590472) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 44533509398537) (lf 774708756708950046) (lf 44533509398537) (lf 44533509398537)) (node (lf 101716973740181) (lf 9371720695450234617886) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761367) (lf 16845668388) (lf 1761367) (lf 1761367)) (node (lf 16443580633) (lf 7674521155976508391444) (lf 16443580633) (lf 16443580633))) (node (node (lf 87421443301511) (lf 954875284275494988) (lf 87421443301511) (lf 87421443301511)) (node (lf 2056383) (lf 117659287601196) (lf 2056383) (lf 2056383)) (node (lf 6510338079) (lf 1071947981182058534) (lf 6510338079) (lf 6510338079)) (node (lf 3440913) (lf 127555697705016) (lf 3440913) (lf 3440913)))) (node (node (node (lf 9463472261) (lf 3473749) (lf 891820483057057840) (lf 9463472261)) (node (lf 125906229502117) (lf 117657408552976) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821732469624815622) (lf 17046683720) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986864231) (lf 639585917098639368) (lf 7986864231) (lf 7986864231))) (node (node (lf 112711552835723) (lf 878297594512916496) (lf 112711552835723) (lf 112711552835723)) (node (lf 1433647) (lf 7084324429206577840156) (lf 1433647) (lf 1433647)) (node (lf 5436448841) (lf 1098963530625744908) (lf 5436448841) (lf 5436448841)) (node (lf 140753327947984) (lf 9445669789237164769288) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 82814444134824463330082835) (lf 1144001175226966046) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12416606375) (lf 7822284265248361283614) (lf 12416606375) (lf 12416606375)) (node (lf 135804653068487) (lf 16845946950) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056427) (lf 8560181044298291658772) (lf 2056427) (lf 2056427))) (node (node (lf 31337759301653) (lf 1144031961552699459) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953559213) (lf 918829986596061230) (lf 12953559213) (lf 12953559213)) (node (lf 193520556818512) (lf 129752774836272) (lf 193520556818512) (lf 193520556818512)) (node (lf 3490077) (lf 129755660517446) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9597689991) (lf 3473761) (lf 1153049056546455600) (lf 9597689991)) (node (lf 3825524773) (lf 7895918115857467949080) (lf 3825524773) (lf 3825524773)) (node (lf 12101424440460528091144) (lf 1130481580922486792) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1908965) (lf 101164197019656) (lf 1908965) (lf 1908965))) (node (node (lf 7527046286980976582788) (lf 711652308504789016) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1071952929991475342) (lf 7896017197248293535772) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5839167571) (lf 1130533258372415502) (lf 5839167571) (lf 5839167571)) (node (lf 134706483601589) (lf 6789140486433576091660) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 99516071190675) (lf 1144008874291871788) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825639449) (lf 6641611587432091074604) (lf 3825639449) (lf 3825639449)) (node (lf 123709622493337) (lf 16846340214) (lf 123709622493337) (lf 123709622493337)) (node (lf 17249067233) (lf 91270471270436) (lf 17249067233) (lf 17249067233))) (node (node (lf 828746454143238280) (lf 7822104113566684741648) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 17114341567) (lf 7527136372163099492404) (lf 17114341567) (lf 17114341567)) (node (lf 1153045214430691536) (lf 1130512371275055172) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3359023) (lf 135255500439656) (lf 3359023) (lf 3359023)))) (node (node (node (lf 79791760533807327459983364) (lf 3285391) (lf 9076689904751377694788) (lf 79791760533807327459983364)) (node (lf 7046897713) (lf 7084360455804573614104) (lf 7046897713) (lf 7046897713)) (node (lf 12249124497688531386380) (lf 936833943771676680) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15906676941) (lf 6789149491433807593480) (lf 15906676941) (lf 15906676941))) (node (node (lf 96217938911367) (lf 1143997876692082712) (lf 96217938911367) (lf 96217938911367)) (node (lf 3557187603) (lf 9371864809538799108124) (lf 3557187603) (lf 3557187603)) (node (lf 1531287650685304852) (lf 1130531059751780372) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2023655) (lf 14496677902) (lf 2023655) (lf 2023655))) (node (node (lf 7822122132367603810436) (lf 954868679756505152) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 516147) (lf 7527136367765052981292) (lf 516147) (lf 516147)) (node (lf 2056403) (lf 1071946881670430756) (lf 2056403) (lf 2056403)) (node (lf 3326211) (lf 135251071254566) (lf 3326211) (lf 3326211))) (node (node (lf 10478020865789331144716) (lf 86871082516496) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 106115624304824) (lf 8265096207105371308084) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925351) (lf 1130531063107223622) (lf 1925351) (lf 1925351)) (node (lf 3473729) (lf 1062939679261065252) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335435) (lf 3457357) (lf 972885282792177702) (lf 1335435)) (node (lf 303139) (lf 864770298124697616) (lf 303139) (lf 303139)) (node (lf 97926681079912863791333380) (lf 9371909865326282195008) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 1062977065811017832) (lf 16443613413) (lf 16443613413))) (node (node (lf 24740152582149) (lf 3506559) (lf 1062977069904658536) (lf 24740152582149)) (node (lf 90673421184014633310388236) (lf 123155503644696) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5436399631) (lf 137998104920076) (lf 5436399631) (lf 5436399631)) (node (lf 17248936169) (lf 8560172030501967134728) (lf 17248936169) (lf 17248936169))) (node (node (lf 10035389090457605734408) (lf 810734798842003486) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 103916265447573) (lf 7895990176750040891422) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426780905495) (lf 1269808) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248886969) (lf 108861583835156) (lf 17248886969) (lf 17248886969))) (node (node (lf 118207768879239) (lf 13690830915) (lf 118207768879239) (lf 118207768879239)) (node (lf 1400987) (lf 139649520484396) (lf 1400987) (lf 1400987)) (node (lf 1040479) (lf 101165472088112) (lf 1040479) (lf 1040479)) (node (lf 3522835) (lf 108864805060676) (lf 3522835) (lf 3522835)))) (node (node (node (lf 10000375941) (lf 3473751) (lf 1153029265336860720) (lf 10000375941)) (node (lf 1026919682631049378) (lf 6420169582758764707864) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1035945575395639430) (lf 139651667968076) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577798375) (lf 7305577260705321746440) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293082253) (lf 107212047974416) (lf 95118293082253) (lf 95118293082253)) (node (lf 61026049777679) (lf 7895981168451274506268) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436416017) (lf 738675560569667598) (lf 5436416017) (lf 5436416017)) (node (lf 16577896691) (lf 9445777875628221857800) (lf 16577896691) (lf 16577896691))) (node (node (lf 7748434236364146507923) (lf 810742501865848876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16577355927) (lf 9371810767442782191646) (lf 16577355927) (lf 16577355927)) (node (lf 8191327264458147414166) (lf 1769627) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 115457138711704186634616894) (lf 108861718052886) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1261038683667218452) (lf 15033172035) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 12684992669) (lf 112161863598126) (lf 12684992669) (lf 12684992669)) (node (lf 123710025179345) (lf 882806692436803640) (lf 123710025179345) (lf 123710025179345)) (node (lf 3440927) (lf 14497218640) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134610055) (lf 3162467) (lf 8560172056890246201400) (lf 10134610055)) (node (lf 3288653833) (lf 7084324427007554584600) (lf 3288653833) (lf 3288653833)) (node (lf 13758980235) (lf 738675560167014408) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 14496628744) (lf 16040943819) (lf 16040943819))) (node (node (lf 2080514063) (lf 864780748853870616) (lf 2080514063) (lf 2080514063)) (node (lf 3288719405) (lf 864776895194464284) (lf 3288719405) (lf 3288719405)) (node (lf 102158438002440724053245970) (lf 16845537300) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 134705544077493) (lf 9445561705045130936332) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117110136283283) (lf 11677491246) (lf 117110136283283) (lf 117110136283283)) (node (lf 1515701) (lf 7895990184446622285868) (lf 1515701) (lf 1515701)) (node (lf 680011) (lf 90170355744804) (lf 680011) (lf 680011)) (node (lf 141304358772929) (lf 114360215797796) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 972878684850667656) (lf 6346382602065745772560) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12819226783) (lf 105565196386356) (lf 12819226783) (lf 12819226783)) (node (lf 827459) (lf 138003206406212) (lf 827459) (lf 827459)) (node (lf 3244337) (lf 140753461313646) (lf 3244337) (lf 3244337)))) (node (node (node (lf 684626317392527492) (lf 3277173) (lf 9076734940747651481668) (lf 684626317392527492)) (node (lf 10920940896786848186376) (lf 98966247473176) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 121510062301381) (lf 1130531058946473992) (lf 121510062301381) (lf 121510062301381)) (node (lf 1957999) (lf 9445480638052814864392) (lf 1957999) (lf 1957999))) (node (node (lf 783713206245908614) (lf 810733699330375708) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 16308936883) (lf 117658213859356) (lf 16308936883) (lf 16308936883)) (node (lf 121510599237781) (lf 16845553686) (lf 121510599237781) (lf 121510599237781)) (node (lf 17114783959) (lf 140747018862606) (lf 17114783959) (lf 17114783959))) (node (node (lf 7822230220957885309060) (lf 12886237248) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 417835) (lf 105564659515436) (lf 417835) (lf 417835)) (node (lf 9224371956932425629850) (lf 137999849750566) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3514795) (lf 13288128560) (lf 3514795) (lf 3514795))) (node (node (lf 103914386137229) (lf 7084324422609508073488) (lf 103914386137229) (lf 103914386137229)) (node (lf 140750441922744) (lf 9371909858729212428340) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990891) (lf 1098987171132375110) (lf 1990891) (lf 1990891)) (node (lf 3178821) (lf 9445561718239270469668) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 9445777891021384646692) (lf 77978150488493595035746308)) (node (lf 8117414155484147122316) (lf 9371720687753653223440) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 614467) (lf 12885491776) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 138003206504528) (lf 7315726437) (lf 7315726437))) (node (node (lf 1006739467) (lf 3309943) (lf 972891882009526342) (lf 1006739467)) (node (lf 15772000427) (lf 9371810764144247308312) (lf 15772000427) (lf 15772000427)) (node (lf 121509793800333) (lf 1130538755527983112) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735087) (lf 118756382998536) (lf 8523735087) (lf 8523735087))) (node (node (lf 44531361898509) (lf 954848888547205148) (lf 44531361898509) (lf 44531361898509)) (node (lf 31339638579221) (lf 6641602572536254922782) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704470204565) (lf 891797948437413910) (lf 134704470204565) (lf 134704470204565)) (node (lf 17249001689) (lf 118756785651726) (lf 17249001689) (lf 17249001689))) (node (node (lf 47830836387863) (lf 112163272884296) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548467) (lf 1144008871808401452) (lf 1548467) (lf 1548467)) (node (lf 14832803997) (lf 1130512369261789222) (lf 14832803997) (lf 14832803997)) (node (lf 3326217) (lf 15972810800) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1089541) (lf 3457359) (lf 882806686598234160) (lf 1089541)) (node (lf 1368227) (lf 9371810759746200797200) (lf 1368227) (lf 1368227)) (node (lf 1026937276964839618) (lf 13690830920) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15369543845) (lf 1071986464089030764) (lf 15369543845) (lf 15369543845))) (node (node (lf 81000834017446539126980612) (lf 702640711203520528) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 7084261378811794538524) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449665551) (lf 936833944040112140) (lf 7449665551) (lf 7449665551)) (node (lf 17248919761) (lf 8560181037701221892104) (lf 17248919761) (lf 17248919761))) (node (node (lf 79724123619464) (lf 963857187447791646) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702322458773) (lf 810734799177547806) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441748119) (lf 13153894427) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153056760913395896) (lf 140747421515796) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 10671546503) (lf 14228414548) (lf 10671546503) (lf 10671546503)) (node (lf 4362575925) (lf 864786790799114286) (lf 4362575925) (lf 4362575925)) (node (lf 15101321375) (lf 138001997414448) (lf 15101321375) (lf 15101321375)) (node (lf 3408153) (lf 130855037943876) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221798021) (lf 3473755) (lf 118761215098928) (lf 13221798021)) (node (lf 10847144907794593103878) (lf 7895909108658213191704) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874311) (lf 139652339056726) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781959) (lf 7231799291609604079624) (lf 16577781959) (lf 16577781959))) (node (node (lf 112711552835717) (lf 10939924496) (lf 112711552835717) (lf 112711552835717)) (node (lf 91277957943850287122137102) (lf 7527055294175667142684) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 53331750363153) (lf 828747553117241358) (lf 53331750363153) (lf 53331750363153)) (node (lf 9224480056519836713138) (lf 101164465455116) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 29139004497941) (lf 918828892922937388) (lf 29139004497941) (lf 29139004497941)) (node (lf 1107989974287270038) (lf 116558836432926) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 123709622509781) (lf 15838961772) (lf 123709622509781) (lf 123709622509781)) (node (lf 9445881521099733975230) (lf 135249997512726) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 101715094462601) (lf 5756068777307456864272) (lf 101715094462601) (lf 101715094462601)) (node (lf 8523358271) (lf 8265105211006091182126) (lf 8523358271) (lf 8523358271)) (node (lf 141302345474257) (lf 1130517868027969592) (lf 141302345474257) (lf 141302345474257)) (node (lf 3211559) (lf 140751448047696) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13356032135) (lf 3211625) (lf 8560226100085774745656) (lf 13356032135)) (node (lf 3825606693) (lf 94568200896536) (lf 3825606693) (lf 3825606693)) (node (lf 42336231399437) (lf 137997836484616) (lf 42336231399437) (lf 42336231399437)) (node (lf 1639370194860933196) (lf 140746616209416) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 3154370575) (lf 918841536568459288) (lf 3154370575) (lf 3154370575)) (node (lf 35737416622097) (lf 9371810766343270563868) (lf 35737416622097) (lf 35737416622097)) (node (lf 14430134419) (lf 1130504671472320532) (lf 14430134419) (lf 14430134419)) (node (lf 17114783987) (lf 90169483231246) (lf 17114783987) (lf 17114783987))) (node (node (lf 117108257235077) (lf 963869282075697204) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953526453) (lf 810742495758942252) (lf 12953526453) (lf 12953526453)) (node (lf 2056413) (lf 891802896575283236) (lf 2056413) (lf 2056413)) (node (lf 3162371) (lf 135250937036836) (lf 3162371) (lf 3162371))) (node (node (lf 221203) (lf 7822122127965194256400) (lf 221203) (lf 221203)) (node (lf 11806208975238779568176) (lf 12080185396) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 942147) (lf 1071964473856475204) (lf 942147) (lf 942147)) (node (lf 3391803) (lf 6789149506826970382372) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 118758396264486) (lf 1335429)) (node (lf 10551960982613777399822) (lf 95667175669776) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1663171) (lf 112163071557696) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 1071971070926241872) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624254603) (lf 3219847) (lf 1044953874094161990) (lf 13624254603)) (node (lf 1417261) (lf 7896125281440327368728) (lf 1417261) (lf 1417261)) (node (lf 8117504253868195217548) (lf 9396248588) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911023) (lf 7305739390291907379208) (lf 16040911023) (lf 16040911023))) (node (node (lf 26939175837705) (lf 10469531676) (lf 26939175837705) (lf 26939175837705)) (node (lf 64324987297813) (lf 7822194193255813709854) (lf 64324987297813) (lf 64324987297813)) (node (lf 9002984002601856041108) (lf 1071941933532561430) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577667257) (lf 1071975468100337678) (lf 16577667257) (lf 16577667257))) (node (node (lf 87421443301523) (lf 1335368) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564851) (lf 9371864818334892130348) (lf 1564851) (lf 1564851)) (node (lf 6510338135) (lf 1044926383417786406) (lf 6510338135) (lf 6510338135)) (node (lf 3293453) (lf 108863999754296) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1409392645) (lf 3375445) (lf 1044936275599491120) (lf 1409392645)) (node (lf 3557138469) (lf 9371864802941729341456) (lf 3557138469) (lf 3557138469)) (node (lf 8412670172895966150788) (lf 14362001480) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986815079) (lf 6789032397843495747592) (lf 7986815079) (lf 7986815079))) (node (node (lf 112709673787531) (lf 774708755769425936) (lf 112709673787531) (lf 112709673787531)) (node (lf 1062952877763674252) (lf 86871887822876) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12322920488879407022094) (lf 1062934733606715404) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 130857723298000) (lf 8560226073697495678984) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 114358941237384) (lf 10603749406) (lf 114358941237384) (lf 114358941237384)) (node (lf 9002839869819446395028) (lf 9371756724247253647390) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441649815) (lf 13288128539) (lf 119311441649815) (lf 119311441649815)) (node (lf 1040507) (lf 7305739396888977145876) (lf 1040507) (lf 1040507))) (node (node (lf 7895918115861830975622) (lf 14362632278) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094074909) (lf 8265006131814288850990) (lf 4094074909) (lf 4094074909)) (node (lf 1144037465621446814) (lf 16846094384) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3391773) (lf 114362497499206) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764803079) (lf 3375457) (lf 130856380121136) (lf 4764803079)) (node (lf 15503515783) (lf 6420178589958019465240) (lf 15503515783) (lf 15503515783)) (node (lf 44535120437257) (lf 130852286586990) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 90169080578056) (lf 1908841) (lf 1908841))) (node (node (lf 7527046280383705464964) (lf 1143993478645571600) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131403384938639) (lf 7084360458003596869660) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101206673) (lf 138003205963790) (lf 15101206673) (lf 15101206673)) (node (lf 13724904574675183108148) (lf 127552744914956) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 46732801187861) (lf 11544059948) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515577) (lf 123155906297886) (lf 1515577) (lf 1515577)) (node (lf 123709622509721) (lf 16846274670) (lf 123709622509721) (lf 123709622509721)) (node (lf 70927023611969) (lf 7305793441184017317910) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 119307280490633) (lf 6641512492847125954576) (lf 119307280490633) (lf 119307280490633)) (node (lf 1581247) (lf 9371954891426951331886) (lf 1581247) (lf 1581247)) (node (lf 1153045214564942040) (lf 1071957876786708536) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3391789) (lf 16510550134) (lf 3391789) (lf 3391789)))) (node (node (node (lf 40133852274697) (lf 3244397) (lf 7674737355146901635140) (lf 40133852274697)) (node (lf 7046897701) (lf 7895990173451506008088) (lf 7046897701) (lf 7046897701)) (node (lf 59928551661581) (lf 1130511267736879112) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726093) (lf 8560027915313891016712) (lf 15906726093) (lf 15906726093))) (node (node (lf 96216999387271) (lf 10939990040) (lf 96216999387271) (lf 96216999387271)) (node (lf 4362477585) (lf 1144000075715379228) (lf 4362477585) (lf 4362477585)) (node (lf 64327135043605) (lf 936833944576983060) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783959) (lf 107761669537806) (lf 17114783959) (lf 17114783959))) (node (node (lf 117110136348821) (lf 105564055601216) (lf 117110136348821) (lf 117110136348821)) (node (lf 499755) (lf 8264952087519248678956) (lf 499755) (lf 499755)) (node (lf 2056415) (lf 1044925283906158628) (lf 2056415) (lf 2056415)) (node (lf 3260675) (lf 14496874534) (lf 3260675) (lf 3260675))) (node (node (lf 1269899) (lf 6420178585559972954128) (lf 1269899) (lf 1269899)) (node (lf 11806492703664705568816) (lf 112162266251316) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1990885) (lf 118760544362566) (lf 1990885) (lf 1990885)) (node (lf 3375425) (lf 828752495148138532) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335431) (lf 3375437) (lf 7674674288259443916838) (lf 1335431)) (node (lf 999903581552459926) (lf 7822230214356251344912) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 55531042086981) (lf 9371900858127027437632) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443580645) (lf 138004280311912) (lf 16443580645) (lf 16443580645))) (node (node (lf 1155085) (lf 3408255) (lf 1044953874765250640) (lf 1155085)) (node (lf 59926672416781) (lf 116558433779736) (lf 59926672416781) (lf 59926672416781)) (node (lf 8707854109071898083468) (lf 747682759690207244) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040960233) (lf 7305793433487435923464) (lf 16040960233) (lf 16040960233))) (node (node (lf 10035389073414974177288) (lf 878296495940796446) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 99517816152213) (lf 6641611579735509680158) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426781003847) (lf 11141341222) (lf 65426781003847) (lf 65426781003847)) (node (lf 16443580601) (lf 9932505108) (lf 16443580601) (lf 16443580601))) (node (node (lf 10671562903) (lf 963882476215304259) (lf 10671562903) (lf 10671562903)) (node (lf 1466539) (lf 9371909854331165917228) (lf 1466539) (lf 1466539)) (node (lf 778327) (lf 1130534359494672422) (lf 778327) (lf 778327)) (node (lf 3457297) (lf 130854232637496) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10000343173) (lf 3359063) (lf 936856480001851440) (lf 10000343173)) (node (lf 125905692565637) (lf 123154966773776) (lf 125905692565637) (lf 125905692565637)) (node (lf 126458200121538) (lf 8265105227498765598796) (lf 126458200121538) (lf 126458200121538)) (node (lf 7449927751) (lf 7674485120582419595272) (lf 7449927751) (lf 7449927751))) (node (node (lf 86321394720901) (lf 864780748316999696) (lf 86321394720901) (lf 86321394720901)) (node (lf 26941189316623) (lf 774704902646890524) (lf 26941189316623) (lf 26941189316623)) (node (lf 6510223437) (lf 698139315632504846) (lf 6510223437) (lf 6510223437)) (node (lf 1990771) (lf 1044953869933412360) (lf 1990771) (lf 1990771))) (node (node (lf 10134659219) (lf 1144021518340046878) (lf 10134659219) (lf 10134659219)) (node (lf 12416508055) (lf 7896071241543333707806) (lf 12416508055) (lf 12416508055)) (node (lf 122609976533143) (lf 13959913552) (lf 122609976533143) (lf 122609976533143)) (node (lf 2089087) (lf 8560226080294565445652) (lf 2089087) (lf 2089087))) (node (node (lf 31337759301641) (lf 1144031966183538774) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953559197) (lf 11677532206) (lf 12953559197) (lf 12953559197)) (node (lf 193522637217886) (lf 138004547862576) (lf 193522637217886) (lf 193522637217886)) (node (lf 3522845) (lf 130855172161606) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10134560903) (lf 3490145) (lf 7305793459875714990136) (lf 10134560903)) (node (lf 2617548809) (lf 86871619387416) (lf 2617548809) (lf 2617548809)) (node (lf 12101532526851584983048) (lf 1130484879457419272) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7449976939) (lf 107761266884616) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171471) (lf 878288798956634136) (lf 1171471) (lf 1171471)) (node (lf 1071961176664260750) (lf 8264952078723155656732) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7718215763) (lf 1071941932995690510) (lf 7718215763) (lf 7718215763)) (node (lf 16443547861) (lf 828739301008605196) (lf 16443547861) (lf 16443547861))) (node (node (lf 117108257235091) (lf 878307492130979886) (lf 117108257235091) (lf 117108257235091)) (node (lf 4362543129) (lf 7084333445201925619756) (lf 4362543129) (lf 4362543129)) (node (lf 14564368537) (lf 17181139072) (lf 14564368537) (lf 14564368537)) (node (lf 17249067201) (lf 11006246948) (lf 17249067201) (lf 17249067201))) (node (node (lf 972861642219094152) (lf 83572547584016) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564847) (lf 7822284277342989189172) (lf 1564847) (lf 1564847)) (node (lf 843877) (lf 936856485035114564) (lf 843877) (lf 843877)) (node (lf 3457327) (lf 140753058660456) (lf 3457327) (lf 3457327)))) (node (node (node (lf 84122371432583) (lf 3482023) (lf 9445624786226239815748) (lf 84122371432583)) (node (lf 7046832137) (lf 810731500642664472) (lf 7046832137) (lf 7046832137)) (node (lf 114912724082885) (lf 118757658787848) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676909) (lf 7231871349203642138632) (lf 15906676909) (lf 15906676909))) (node (node (lf 711647915559436422) (lf 711654507528044572) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 11289920812058490978322) (lf 8265096193911231774748) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 119311307530437) (lf 1071941933398343700) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023639) (lf 127552879132686) (lf 2023639) (lf 2023639))) (node (node (lf 7822230220957885309074) (lf 954870336271843392) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 516139) (lf 7822284272944942678060) (lf 516139) (lf 516139)) (node (lf 1728667) (lf 1130537657895387172) (lf 1728667) (lf 1728667)) (node (lf 3350935) (lf 140748629475366) (lf 3350935) (lf 3350935))) (node (node (lf 1279038238836817932) (lf 9371657637358869921808) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1153027620231151800) (lf 116560312827956) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990887) (lf 1130533262130511942) (lf 1990887) (lf 1990887)) (node (lf 3506497) (lf 1153011673150652452) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597579) (lf 3490125) (lf 972891879862042662) (lf 1597579)) (node (lf 319523) (lf 7527136352371890192400) (lf 319523) (lf 319523)) (node (lf 97926681115941660810297348) (lf 123158187999296) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 1130533264412213352) (lf 15906676933) (lf 15906676933))) (node (node (lf 24740957921293) (lf 3539327) (lf 24740957921293) (lf 24740957921293)) (node (lf 90673421238059478307651596) (lf 139648178307096) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7449747471) (lf 828747552983023628) (lf 7449747471) (lf 7449747471)) (node (lf 16040927441) (lf 9076680864566774104072) (lf 16040927441) (lf 16040927441))) (node (node (lf 79724190736521) (lf 878300893987373086) (lf 79724190736521) (lf 79724190736521)) (node (lf 101716973625493) (lf 8264925058224903012382) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856248672326) (lf 1007664) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17248755897) (lf 114359142055956) (lf 17248755897) (lf 17248755897))) (node (node (lf 14429659287) (lf 13691805772) (lf 14429659287) (lf 14429659287)) (node (lf 2056363) (lf 7084360467899201519662) (lf 2056363) (lf 2056363)) (node (lf 778271) (lf 138001057775664) (lf 778271) (lf 778271)) (node (lf 3277077) (lf 114362363281476) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074117765) (lf 3539287) (lf 936857579513495600) (lf 11074117765)) (node (lf 1026915284114751620) (lf 6641530511643681980440) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035945575395639430) (lf 117661971955796) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257863) (lf 7674512142180183867400) (lf 15638257863) (lf 15638257863))) (node (node (lf 112710479126669) (lf 918841536031588368) (lf 112710479126669) (lf 112710479126669)) (node (lf 91276186993368266130636814) (lf 94568469331996) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 6510223377) (lf 747682759824424974) (lf 6510223377) (lf 6510223377)) (node (lf 16443662547) (lf 78074720927756) (lf 16443662547) (lf 16443662547))) (node (node (lf 1220629) (lf 864785697394393132) (lf 1220629) (lf 1220629)) (node (lf 12819161239) (lf 963857187447832606) (lf 12819161239) (lf 12819161239)) (node (lf 9076798002144061571222) (lf 1769595) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 115457138711704186097745982) (lf 114359276273686) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1261038683667218440) (lf 15033983072) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 864795044384964764) (lf 9371864819434403758126) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 141302345490649) (lf 1130511270958104632) (lf 141302345490649) (lf 141302345490649)) (node (lf 3473695) (lf 127557308317776) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208351879) (lf 3195235) (lf 9445615772429915291704) (lf 11208351879)) (node (lf 7046832167) (lf 7527046284777389129752) (lf 7046832167) (lf 7046832167)) (node (lf 1053954476615417994) (lf 1130493675550572552) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040943787) (lf 127552476479496) (lf 16040943787) (lf 16040943787))) (node (node (lf 3154255887) (lf 878307490654584856) (lf 3154255887) (lf 3154255887)) (node (lf 35737416622125) (lf 7822284264148849655836) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430150867) (lf 1130493676355878932) (lf 14430150867) (lf 14430150867)) (node (lf 1103514964915290292) (lf 972891878117212172) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 86321931657349) (lf 13087653934) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953526425) (lf 8264925065921484406828) (lf 12953526425) (lf 12953526425)) (node (lf 12765696389844098957338) (lf 137999715532836) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 2105569) (lf 14496858148) (lf 2105569) (lf 2105569))) (node (node (lf 972878684850651272) (lf 6420169578360718196752) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 17114325167) (lf 9371810779537410097204) (lf 17114325167) (lf 17114325167)) (node (lf 827427) (lf 1044942876092203076) (lf 827427) (lf 827427)) (node (lf 3326257) (lf 135256305746036) (lf 3326257) (lf 3326257)))) (node (node (node (lf 79174032212100) (lf 3309941) (lf 9445669822222513602628) (lf 79174032212100)) (node (lf 1400875) (lf 7527136356769936703512) (lf 1400875) (lf 1400875)) (node (lf 130306155323589) (lf 1130533257969762312) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735147) (lf 828737101985349640) (lf 8523735147) (lf 8523735147))) (node (node (lf 783713206178758790) (lf 878307490923020316) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1466515) (lf 9371909845535072895004) (lf 1466515) (lf 1466515)) (node (lf 134704738771141) (lf 738675561106538518) (lf 134704738771141) (lf 134704738771141)) (node (lf 17249001717) (lf 738668407435853838) (lf 17249001717) (lf 17249001717))) (node (node (lf 1237015) (lf 12885450816) (lf 1237015) (lf 1237015)) (node (lf 352283) (lf 9371810775139363586092) (lf 352283) (lf 352283)) (node (lf 15101305045) (lf 828753601303609382) (lf 15101305045) (lf 15101305045)) (node (lf 3547567) (lf 13959299120) (lf 3547567) (lf 3547567))) (node (node (lf 846763051944411276) (lf 774698305577123856) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 140750441906360) (lf 123157382692916) (lf 140750441906360) (lf 140750441906360)) (node (lf 1925315) (lf 1130537660177088582) (lf 1925315) (lf 1925315)) (node (lf 3195205) (lf 972885282657959972) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 1106053) (lf 3211591) (lf 828753594659766310) (lf 1106053)) (node (lf 1302559) (lf 7084333429808762830864) (lf 1302559) (lf 1302559)) (node (lf 680003) (lf 1144019866924679232) (lf 680003) (lf 680003)) (node (lf 7852597349) (lf 1044949473161969744) (lf 7852597349) (lf 7852597349))) (node (node (lf 2885787659) (lf 3342711) (lf 8560226107782356140102) (lf 2885787659)) (node (lf 11745452171) (lf 954846689523990552) (lf 11745452171) (lf 11745452171)) (node (lf 130305886822541) (lf 698136016963354636) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718443) (lf 1044909887320358920) (lf 17114718443) (lf 17114718443))) (node (node (lf 26939175854089) (lf 963856087936163868) (lf 26939175854089) (lf 26939175854089)) (node (lf 31339638464533) (lf 7084324430306089467934) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834406084) (lf 936833944711200790) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17249001657) (lf 1062927584633159694) (lf 17249001657) (lf 17249001657))) (node (node (lf 47830836371475) (lf 116553870278723) (lf 47830836371475) (lf 47830836371475)) (node (lf 1548459) (lf 7822338316140471222316) (lf 1548459) (lf 1548459)) (node (lf 14832738461) (lf 936839992360697894) (lf 14832738461) (lf 14832738461)) (node (lf 3178765) (lf 16509747248) (lf 3178765) (lf 3178765)))) (node (node (node (lf 872488965) (lf 3539279) (lf 891813885987192880) (lf 872488965)) (node (lf 1400995) (lf 1008885487811231760) (lf 1400995) (lf 1400995)) (node (lf 954875284410613892) (lf 1144026463994478664) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9003074085041038983332) (lf 1130534364192292972) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 81000834017453136398098436) (lf 734173610343907344) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 846771849111306380) (lf 711654507863588892) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12322920488879407054918) (lf 118757658820620) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 17248886993) (lf 9076689871766028861448) (lf 17248886993) (lf 17248886993))) (node (node (lf 936828446616682632) (lf 963877533244899358) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 6936804533563976614036) (lf 7527082316872943042590) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610110881991) (lf 13154607172) (lf 122610110881991) (lf 122610110881991)) (node (lf 1108019664322756792) (lf 6125057704176870785044) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 118208171532423) (lf 14227767363) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362575917) (lf 7527136368864564609070) (lf 4362575917) (lf 4362575917)) (node (lf 17114587351) (lf 114359611818032) (lf 17114587351) (lf 17114587351)) (node (lf 3424537) (lf 134153572876356) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1105927) (lf 3490139) (lf 1153035862406725680) (lf 1105927)) (node (lf 11745419399) (lf 8264843990133075312664) (lf 11745419399) (lf 11745419399)) (node (lf 44535120453641) (lf 139653010145376) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781927) (lf 7305586267904576503816) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552966797) (lf 9664225296) (lf 112711552966797) (lf 112711552966797)) (node (lf 131403384971431) (lf 7822203199355556839452) (lf 131403384971431) (lf 131403384971431)) (node (lf 15101206733) (lf 882790748645785614) (lf 15101206733) (lf 15101206733)) (node (lf 2007157) (lf 108861046964236) (lf 2007157) (lf 2007157))) (node (node (lf 46731190542357) (lf 918841537910636588) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107986675349635222) (lf 9371900839435329765406) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 14564384981) (lf 15838699628) (lf 14564384981) (lf 14564384981)) (node (lf 9445881521099197104318) (lf 140747555733526) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 119307280507017) (lf 5829855753602429288464) (lf 119307280507017) (lf 119307280507017)) (node (lf 4228243487) (lf 117659421818926) (lf 4228243487) (lf 4228243487)) (node (lf 141302345441489) (lf 138003206307896) (lf 141302345441489) (lf 141302345441489)) (node (lf 3326247) (lf 15571026024) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7305658333200028598407) (lf 3309929) (lf 9445669815625443835960) (lf 7305658333200028598407)) (node (lf 3288637449) (lf 9371720692151699734552) (lf 3288637449) (lf 3288637449)) (node (lf 59928820162629) (lf 828747552714588168) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429720636300764741676) (lf 6125057697579801018376) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 87420906365067) (lf 954846689523949592) (lf 87420906365067) (lf 87420906365067)) (node (lf 4362477613) (lf 918820090991411228) (lf 4362477613) (lf 4362477613)) (node (lf 8929188018558074372242) (lf 1130511268542185492) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880279) (lf 91268994875406) (lf 16577880279) (lf 16577880279))) (node (node (lf 117110136316053) (lf 12080930868) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416622745) (lf 7527082324569524437036) (lf 12416622745) (lf 12416622745)) (node (lf 1810587) (lf 1130512369127571492) (lf 1810587) (lf 1810587)) (node (lf 3187075) (lf 140748495257636) (lf 3187075) (lf 3187075))) (node (node (lf 1286299) (lf 85771570872336) (lf 1286299) (lf 1286299)) (node (lf 96718788228421268288241712) (lf 1144013269854912564) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 106994141370981130044981282) (lf 936857584546742342) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473723) (lf 972868789983297572) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1597573) (lf 3375433) (lf 1044926379994775590) (lf 1597573)) (node (lf 86441664369572064459407374) (lf 9371729694952907980816) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1728707) (lf 9371864829330008408128) (lf 1728707) (lf 1728707)) (node (lf 7315693605) (lf 1130534362313244752) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476787339) (lf 3416479) (lf 1062968272603676742) (lf 11476787339)) (node (lf 26941055131661) (lf 112160387203096) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707800064226900869260) (lf 16845471756) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718383) (lf 7674674271766769500168) (lf 17114718383) (lf 17114718383))) (node (node (lf 44531361882121) (lf 13087506460) (lf 44531361882121) (lf 44531361882121)) (node (lf 93089501971846011145191444) (lf 7895981169550786134046) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9003002017000365523092) (lf 11007123492) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248985321) (lf 1153040261393154062) (lf 17248985321) (lf 17248985321))) (node (node (lf 10268893331) (lf 589891) (lf 10268893331) (lf 10268893331)) (node (lf 1564843) (lf 116559775957036) (lf 1564843) (lf 1564843)) (node (lf 794719) (lf 1130531060959739942) (lf 794719) (lf 794719)) (node (lf 3375377) (lf 114361557975096) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630618117) (lf 3391829) (lf 1062950674377408560) (lf 4630618117)) (node (lf 88255274414894044026257412) (lf 116557896908816) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630279) (lf 15033172040) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 8559919828922833928200) (lf 7047274567) (lf 7047274567))) (node (node (lf 95118293049483) (lf 783715955024183312) (lf 95118293049483) (lf 95118293049483)) (node (lf 8707709974640019669132) (lf 9371657643955939688476) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12322920488879004368910) (lf 1130533258238197772) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 140753462198480) (lf 9002947931467330224136) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 114358941221000) (lf 13087522846) (lf 114358941221000) (lf 114358941221000)) (node (lf 9002857884217955877012) (lf 864777994706092062) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116164807) (lf 13288824902) (lf 135804116164807) (lf 135804116164807)) (node (lf 2089211) (lf 7674674278363839266836) (lf 2089211) (lf 2089211))) (node (node (lf 1253401) (lf 14362001475) (lf 1253401) (lf 1253401)) (node (lf 4094009373) (lf 105564793733166) (lf 4094009373) (lf 4094009373)) (node (lf 1843297) (lf 127553751547952) (lf 1843297) (lf 1843297)) (node (lf 3440925) (lf 14497136710) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1543626759) (lf 3408225) (lf 140751984918576) (lf 1543626759)) (node (lf 1035923583015338118) (lf 7084261376612771282968) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259970569) (lf 698134917183275016) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621353597059760200) (lf 91268592222216) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7527046286980976582794) (lf 702645109250031640) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 855780147877691534) (lf 810733699665920028) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 123159329734800) (lf 1044920335231418382) (lf 123159329734800) (lf 123159329734800)) (node (lf 16443662549) (lf 129751768203276) (lf 16443662549) (lf 16443662549))) (node (node (lf 83418980840614172431630340) (lf 11543273516) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4362543157) (lf 9371954882630858309662) (lf 4362543157) (lf 4362543157)) (node (lf 14564384921) (lf 16846323828) (lf 14564384921) (lf 14564384921)) (node (lf 1729453183866765376) (lf 7674728322658879438870) (lf 1729453183866765376) (lf 1729453183866765376))) (node (node (lf 119309428007061) (lf 7084234350616960499728) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953575599) (lf 139649654702126) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214564942032) (lf 1130537659237564472) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3457325) (lf 17181638784) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4899086345) (lf 3309933) (lf 972886384317087812) (lf 4899086345)) (node (lf 7046733833) (lf 95667712540696) (lf 7046733833) (lf 7046733833)) (node (lf 12249124497688531386436) (lf 891797947497889800) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906726061) (lf 9445471630853560107016) (lf 15906726061) (lf 15906726061))) (node (node (lf 96217938927759) (lf 10201096216) (lf 96217938927759) (lf 96217938927759)) (node (lf 11215908654132681342992) (lf 7822338307344378200092) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1531287650685304900) (lf 138003206012948) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2089207) (lf 108861181181966) (lf 2089207) (lf 2089207))) (node (node (lf 117110136283269) (lf 107215269199936) (lf 117110136283269) (lf 117110136283269)) (node (lf 499739) (lf 98967589650476) (lf 499739) (lf 499739)) (node (lf 1826971) (lf 1062939682415673380) (lf 1826971) (lf 1826971)) (node (lf 3293443) (lf 127554489745446) (lf 3293443) (lf 3293443))) (node (node (lf 1286173) (lf 7084261372214724771856) (lf 1286173) (lf 1286173)) (node (lf 11806492703664571351088) (lf 9371864822732938641460) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1876163) (lf 138003206422598) (lf 1876163) (lf 1876163)) (node (lf 3408193) (lf 118758262046756) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597575) (lf 3391821) (lf 8560118003799113007142) (lf 1597575)) (node (lf 999903581552459918) (lf 98965710602256) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 46734412128261) (lf 8265105220901695832128) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638241477) (lf 130856380489838) (lf 15638241477) (lf 15638241477))) (node (node (lf 24740957888523) (lf 3441023) (lf 1153040265822339152) (lf 24740957888523)) (node (lf 59926403915789) (lf 9371900836136794882072) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436432455) (lf 1130494775330652172) (lf 5436432455) (lf 5436432455)) (node (lf 17248936173) (lf 7674728314962298044424) (lf 17248936173) (lf 17248936173))) (node (node (lf 10035389090457605750796) (lf 783713201077731358) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 134702322573477) (lf 7084333437505344225310) (lf 134702322573477) (lf 134702322573477)) (node (lf 47834326425623) (lf 16845684774) (lf 47834326425623) (lf 47834326425623)) (node (lf 16443449529) (lf 101165002326036) (lf 16443449529) (lf 16443449529))) (node (node (lf 118208171548823) (lf 963882483530252364) (lf 118208171548823) (lf 118208171548823)) (node (lf 1466523) (lf 123156845821996) (lf 1466523) (lf 1466523)) (node (lf 8523604055) (lf 1098969578946330662) (lf 8523604055) (lf 8523604055)) (node (lf 3490065) (lf 135252279214136) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11074084997) (lf 3408215) (lf 118760409694256) (lf 11074084997)) (node (lf 125906229436549) (lf 139647641436176) (lf 125906229436549) (lf 125906229436549)) (node (lf 117661100425350) (lf 117661435084876) (lf 117661100425350) (lf 117661100425350)) (node (lf 7986798663) (lf 81372987424776) (lf 7986798663) (lf 7986798663))) (node (node (lf 95117487743109) (lf 878307490117713936) (lf 95117487743109) (lf 95117487743109)) (node (lf 61026184060967) (lf 7527046286976412385308) (lf 61026184060967) (lf 61026184060967)) (node (lf 5436448785) (lf 698140415144149006) (lf 5436448785) (lf 5436448785)) (node (lf 7986913395) (lf 1062968268442927112) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161191059) (lf 783720904101576748) (lf 14161191059) (lf 14161191059)) (node (lf 16577405095) (lf 8265006123018195828766) (lf 16577405095) (lf 16577405095)) (node (lf 135804116066455) (lf 16846028880) (lf 135804116066455) (lf 135804116066455)) (node (lf 70927023792239) (lf 101165136543766) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 31337759285257) (lf 15033172003) (lf 31337759285257) (lf 31337759285257)) (node (lf 12685058221) (lf 7822338317239982850094) (lf 12685058221) (lf 12685058221)) (node (lf 1585337444088922192) (lf 130852286480432) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 3359007) (lf 135253218738246) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208302727) (lf 3514795) (lf 7674728341350577111096) (lf 11208302727)) (node (lf 7046750245) (lf 9371657641756916432920) (lf 7046750245) (lf 7046750245)) (node (lf 630859) (lf 10402988040) (lf 630859) (lf 630859)) (node (lf 16040960235) (lf 108860778528776) (lf 16040960235) (lf 16040960235))) (node (node (lf 1140973575) (lf 783709901133471768) (lf 1140973575) (lf 1140973575)) (node (lf 1071961176664227982) (lf 98966515908636) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5704933395) (lf 1130534357884059662) (lf 5704933395) (lf 5704933395)) (node (lf 16443547829) (lf 118756651433996) (lf 16443547829) (lf 16443547829))) (node (node (lf 99516339626131) (lf 11677319203) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953526453) (lf 7527055302971760164908) (lf 12953526453) (lf 12953526453)) (node (lf 15101272217) (lf 17181925504) (lf 15101272217) (lf 15101272217)) (node (lf 17249067233) (lf 101166076067876) (lf 17249067233) (lf 17249067233))) (node (node (lf 972878684850667668) (lf 9371630615761105649680) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564831) (lf 7896071253637961613364) (lf 1564831) (lf 1564831)) (node (lf 876645) (lf 1130517868833275972) (lf 876645) (lf 876645)) (node (lf 3506479) (lf 140753327095916) (lf 3506479) (lf 3506479)))) (node (node (node (lf 84122371432581) (lf 3195253) (lf 972891881875308612) (lf 84122371432581)) (node (lf 7046897673) (lf 7527082313574408159256) (lf 7046897673) (lf 7046897673)) (node (lf 114912724082829) (lf 138003205914632) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906480301) (lf 7674593206973476683784) (lf 15906480301) (lf 15906480301))) (node (node (lf 783705509597364358) (lf 878288799225069596) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1482931) (lf 116558702215196) (lf 1482931) (lf 1482931)) (node (lf 119311307530389) (lf 1130537656821645332) (lf 119311307530389) (lf 119311307530389)) (node (lf 17114783987) (lf 130851414065166) (lf 17114783987) (lf 17114783987))) (node (node (lf 7822230218758660702340) (lf 963877535526600768) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 516123) (lf 7896071249239915102252) (lf 516123) (lf 516123)) (node (lf 2056395) (lf 1107975678689460260) (lf 2056395) (lf 2056395)) (node (lf 3449251) (lf 12348489776) (lf 3449251) (lf 3449251))) (node (node (lf 1279055281468424212) (lf 6420241635954756255760) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1153027620231151800) (lf 8265105214304626065460) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892547) (lf 1071965573368102982) (lf 1892547) (lf 1892547)) (node (lf 3522881) (lf 8560118002699601379364) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335443) (lf 3539277) (lf 1044953871946678310) (lf 1335443)) (node (lf 352291) (lf 7822284257551779889168) (lf 352291) (lf 352291)) (node (lf 97926681115943859833552900) (lf 9371954901322555981888) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676901) (lf 1071984265065775208) (lf 15906676901) (lf 15906676901))) (node (node (lf 42333143965709) (lf 3211649) (lf 42333143965709) (lf 42333143965709)) (node (lf 90673421238059478307602444) (lf 6346391615862070296604) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7449698375) (lf 882790748511567884) (lf 7449698375) (lf 7449698375)) (node (lf 17248936145) (lf 9445615746041636225032) (lf 17248936145) (lf 17248936145))) (node (node (lf 114908697059469) (lf 878307491057238046) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702591025317) (lf 95668115193886) (lf 134702591025317) (lf 134702591025317)) (node (lf 12617996332616565440534) (lf 2056240) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 15638143161) (lf 14496727060) (lf 15638143161) (lf 15638143161))) (node (node (lf 10671546515) (lf 1144026463994478659) (lf 10671546515) (lf 10671546515)) (node (lf 2056347) (lf 7896017207143898185774) (lf 2056347) (lf 2056347)) (node (lf 8523603999) (lf 107762541953072) (lf 8523603999) (lf 8523603999)) (node (lf 3162391) (lf 14497120324) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221601413) (lf 3359067) (lf 118760543928368) (lf 13221601413)) (node (lf 1026919682161262724) (lf 7084252369413516525592) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535120453701) (lf 123159530176596) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257831) (lf 972858892499451912) (lf 15638257831) (lf 15638257831))) (node (node (lf 112711552868493) (lf 954842291477438480) (lf 112711552868493) (lf 112711552868493)) (node (lf 91277957943850287122169894) (lf 9371720694350722990108) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53331750395977) (lf 1130494775464869902) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443662515) (lf 90169349013516) (lf 16443662515) (lf 16443662515))) (node (node (lf 29138736029715) (lf 878307491996762156) (lf 29138736029715) (lf 29138736029715)) (node (lf 16577257623) (lf 10603790366) (lf 16577257623) (lf 16577257623)) (node (lf 9076770979996205891734) (lf 2056408) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 115457101795695841518534718) (lf 14496743446) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1261038683667202056) (lf 17046986878) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1564735) (lf 8265096203806836424750) (lf 1564735) (lf 1564735)) (node (lf 141302345490641) (lf 891813891691561016) (lf 141302345490641) (lf 141302345490641)) (node (lf 3490079) (lf 129756331606096) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355835527) (lf 3309923) (lf 7674737348549831868472) (lf 13355835527)) (node (lf 3825524745) (lf 7822194189957278826520) (lf 3825524745) (lf 3825524745)) (node (lf 1679437) (lf 747682759421771784) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 130851011411976) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2080497675) (lf 89620398800920) (lf 2080497675) (lf 2080497675)) (node (lf 26941189365777) (lf 7896071240443822080028) (lf 26941189365777) (lf 26941189365777)) (node (lf 16309199059) (lf 747682760227078164) (lf 16309199059) (lf 16309199059)) (node (lf 2023543) (lf 1044953870201847820) (lf 2023543) (lf 2023543))) (node (node (lf 99516339658901) (lf 878307492533633076) (lf 99516339658901) (lf 99516339658901)) (node (lf 1581241) (lf 95669054717996) (lf 1581241) (lf 1581241)) (node (lf 1827037) (lf 828752501791981604) (lf 1827037) (lf 1827037)) (node (lf 2105537) (lf 127554355527716) (lf 2105537) (lf 2105537))) (node (node (lf 1269787) (lf 6641530507245635469328) (lf 1269787) (lf 1269787)) (node (lf 17114325151) (lf 918833285130944564) (lf 17114325151) (lf 17114325151)) (node (lf 942183) (lf 1130531062973005892) (lf 942183) (lf 942183)) (node (lf 3162419) (lf 140753863966836) (lf 3162419) (lf 3162419)))) (node (node (node (lf 83572078723204) (lf 3162487) (lf 1044953873959944260) (lf 83572078723204)) (node (lf 3154485291) (lf 7822284261949826400280) (lf 3154485291) (lf 3154485291)) (node (lf 114912724033677) (lf 1071941932593037320) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449960495) (lf 882780298319101960) (lf 7449960495) (lf 7449960495))) (node (node (lf 1187857) (lf 85766739353628) (lf 1187857) (lf 1187857)) (node (lf 1990835) (lf 123155772080156) (lf 1990835) (lf 1990835)) (node (lf 119311307415701) (lf 747682760361295894) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577896681) (lf 972867688995258382) (lf 16577896681) (lf 16577896681))) (node (node (lf 17044108140563) (lf 13087801408) (lf 17044108140563) (lf 17044108140563)) (node (lf 1007659) (lf 918828887084433452) (lf 1007659) (lf 1007659)) (node (lf 15101305037) (lf 882796796832153638) (lf 15101305037) (lf 15101305037)) (node (lf 3178761) (lf 1769520) (lf 3178761) (lf 3178761))) (node (node (lf 990878240020267148) (lf 7527046280379342618640) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1597507) (lf 9371954894725486215220) (lf 1597507) (lf 1597507)) (node (lf 1925283) (lf 1130538759688732742) (lf 1925283) (lf 1925283)) (node (lf 3227973) (lf 1044953871812460580) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 1138821) (lf 3260743) (lf 882796790993518630) (lf 1138821)) (node (lf 10551960965571011592206) (lf 783705504831881232) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1614019) (lf 7822338327135587500096) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 1130531063778312272) (lf 7047258181) (lf 7047258181))) (node (node (lf 5033271307) (lf 3449251) (lf 9076734941847163109446) (lf 5033271307)) (node (lf 15772016811) (lf 10201137176) (lf 15772016811) (lf 15772016811)) (node (lf 130306960629901) (lf 698139315498287116) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040943791) (lf 1152996279987863560) (lf 16040943791) (lf 16040943791))) (node (node (lf 44531361898505) (lf 963877533110681628) (lf 44531361898505) (lf 44531361898505)) (node (lf 64325255864357) (lf 774706002158518302) (lf 64325255864357) (lf 64325255864357)) (node (lf 8117540287063797563540) (lf 138003206029334) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577798361) (lf 972885281181564942) (lf 16577798361) (lf 16577798361))) (node (node (lf 10256524826167014998022) (lf 116561319460936) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1548443) (lf 7896125292435443646508) (lf 1548443) (lf 1548443)) (node (lf 1008927826794610844) (lf 1130517866820010022) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3195149) (lf 17180917808) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483101701) (lf 3195219) (lf 936849882931986480) (lf 2483101701)) (node (lf 1466531) (lf 9664266256) (lf 1466531) (lf 1466531)) (node (lf 1026932878448541828) (lf 14227767368) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892455) (lf 1099009161364930670) (lf 1892455) (lf 1892455))) (node (node (lf 86321394720907) (lf 711647910458277904) (lf 86321394720907) (lf 86321394720907)) (node (lf 1062952877763674276) (lf 7526983236581629083676) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12322848423588385046542) (lf 1044920335097200652) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 1153052362330144976) (lf 9445624753240890982408) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 936828446616682632) (lf 10603487262) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9002857885867424759972) (lf 8264952079822667284510) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610110881943) (lf 13154345028) (lf 122610110881943) (lf 122610110881943)) (node (lf 1153056760108089528) (lf 738671705970737172) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 14429708439) (lf 14228676692) (lf 14429708439) (lf 14429708439)) (node (lf 4362575901) (lf 7822284274044454305838) (lf 4362575901) (lf 4362575901)) (node (lf 14967038111) (lf 138002668585008) (lf 14967038111) (lf 14967038111)) (node (lf 3490073) (lf 135253084520516) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1543577607) (lf 3539291) (lf 127557845188656) (lf 1543577607)) (node (lf 15503581351) (lf 85772107743256) (lf 15503581351) (lf 15503581351)) (node (lf 57729259986953) (lf 85221278965768) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503777959) (lf 7674521149379438624776) (lf 15503777959) (lf 15503777959))) (node (node (lf 6346382602072256233604) (lf 13087408144) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131403384971407) (lf 7895990175650529263644) (lf 131403384971407) (lf 131403384971407)) (node (lf 123709085556881) (lf 1130512367651176462) (lf 123709085556881) (lf 123709085556881)) (node (lf 1675403390463279188) (lf 114358605185036) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 46732801155093) (lf 954870334929666092) (lf 46732801155093) (lf 46732801155093)) (node (lf 1107989974287171734) (lf 117658348077086) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 119311441764505) (lf 16846258284) (lf 119311441764505) (lf 119311441764505)) (node (lf 9408965512754617893054) (lf 7305739397988488773654) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 119309428007063) (lf 6346364587667236257808) (lf 119309428007063) (lf 119309428007063)) (node (lf 8523341871) (lf 9371909855430677545006) (lf 8523341871) (lf 8523341871)) (node (lf 9445746397716005191888) (lf 1044936279022436408) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3457321) (lf 15839461484) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1122313) (lf 3178861) (lf 1044953873154637880) (lf 1122313)) (node (lf 7046832165) (lf 7084333434206809341976) (lf 7046832165) (lf 7046832165)) (node (lf 44535388872717) (lf 1130504670667014152) (lf 44535388872717) (lf 44535388872717)) (node (lf 1639370194860736556) (lf 738665108900970504) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 96216999387275) (lf 963853888912908312) (lf 96216999387275) (lf 96216999387275)) (node (lf 3288702993) (lf 954848888547246108) (lf 3288702993) (lf 3288702993)) (node (lf 1744981) (lf 891797948303196180) (lf 1744981) (lf 1744981)) (node (lf 2023667) (lf 9529851918) (lf 2023667) (lf 2023667))) (node (node (lf 99516339626117) (lf 12080144436) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953526425) (lf 7822230229749414133804) (lf 12953526425) (lf 12953526425)) (node (lf 1827027) (lf 118758262923300) (lf 1827027) (lf 1827027)) (node (lf 3195139) (lf 11140464678) (lf 3195139) (lf 3195139))) (node (node (lf 1302683) (lf 9371648630159615164432) (lf 1302683) (lf 1302683)) (node (lf 11806492703664705601592) (lf 7822338320538517733428) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892581) (lf 1130517868967493702) (lf 1892581) (lf 1892581)) (node (lf 3506491) (lf 8560036937906308562980) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138823) (lf 3424585) (lf 1153012772662280230) (lf 1138823)) (node (lf 855771350710796430) (lf 7084360451406527102992) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1613893) (lf 8265096213702441074752) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 1107999867945271376) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624270987) (lf 3359103) (lf 1153040265151250502) (lf 13624270987)) (node (lf 26941055082509) (lf 9371864807339775852568) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132620) (lf 738675560435449868) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203773485231) (lf 972878683709046792) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 44533509398541) (lf 1144000075715338268) (lf 44533509398541) (lf 44533509398541)) (node (lf 101716973740197) (lf 94568603549726) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834291348) (lf 11006861348) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17248985305) (lf 82473304375316) (lf 17248985305) (lf 17248985305))) (node (node (lf 118207768879251) (lf 1597512) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564827) (lf 9371900847131911159852) (lf 1564827) (lf 1564827)) (node (lf 8523620447) (lf 1062940781927301158) (lf 8523620447) (lf 8523620447)) (node (lf 3408145) (lf 14497022008) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630683653) (lf 3424597) (lf 1153022668266995760) (lf 4630683653)) (node (lf 99517413499013) (lf 9371900831738748370960) (lf 99517413499013) (lf 99517413499013)) (node (lf 5839069255) (lf 1144037459110920264) (lf 5839069255) (lf 5839069255)) (node (lf 7047274535) (lf 78074452492296) (lf 7047274535) (lf 7047274535))) (node (node (lf 112710479093899) (lf 783705504496336912) (lf 112710479093899) (lf 112710479093899)) (node (lf 1062952877763625100) (lf 6641602571436743295004) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1712209) (lf 1071941932861472780) (lf 1712209) (lf 1712209)) (node (lf 140753462165712) (lf 9076734907762302648328) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 1543675923) (lf 1144003926154002462) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424645268) (lf 7527136360068471586846) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116164759) (lf 13288562758) (lf 135804116164759) (lf 135804116164759)) (node (lf 2056435) (lf 7674737328758622568468) (lf 2056435) (lf 2056435))) (node (node (lf 13745439023113) (lf 14362894422) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559221) (lf 9371810776238875213870) (lf 12953559221) (lf 12953559221)) (node (lf 1585337444088922192) (lf 138004279394352) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 3473693) (lf 127556637229126) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764917767) (lf 3440993) (lf 1062977062656868400) (lf 4764917767)) (node (lf 3288653861) (lf 711652308840333336) (lf 3288653861) (lf 3288653861)) (node (lf 57729796874249) (lf 1130480481410842632) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908967) (lf 9127198728) (lf 1908967) (lf 1908967))) (node (node (lf 7527046286980775231620) (lf 878287699444989976) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1071961176664260774) (lf 7527082315773431414812) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1728595) (lf 1130531059349127182) (lf 1728595) (lf 1728595)) (node (lf 16443662517) (lf 140746884644876) (lf 16443662517) (lf 16443662517))) (node (node (lf 86321931657363) (lf 13087637548) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737953542169) (lf 139648580960286) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101272277) (lf 16510050422) (lf 15101272277) (lf 15101272277)) (node (lf 2105599) (lf 7674737329858134196246) (lf 2105599) (lf 2105599))) (node (node (lf 119309428007049) (lf 7526956208386795044880) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953575583) (lf 864790089333997620) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564909264) (lf 891820488761327684) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3506477) (lf 130857453863016) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4899151881) (lf 3342701) (lf 8560181070686570725444) (lf 4899151881)) (node (lf 3825606665) (lf 9371729699350954491928) (lf 3825606665) (lf 3825606665)) (node (lf 12248998395249496195084) (lf 1130512367248523272) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 130307900154029) (lf 747672308155727880) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 96217938911371) (lf 13087473688) (lf 96217938911371) (lf 96217938911371)) (node (lf 1466419) (lf 112160655638556) (lf 1466419) (lf 1466419)) (node (lf 1531270608053633044) (lf 1044920335634071572) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16577781975) (lf 114358739402766) (lf 16577781975) (lf 16577781975))) (node (node (lf 6641530511650192507012) (lf 918841539252813888) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1007677) (lf 9371756731943835041836) (lf 1007677) (lf 1007677)) (node (lf 1728715) (lf 1130533259848810532) (lf 1728715) (lf 1728715)) (node (lf 3318163) (lf 130853024677926) (lf 3318163) (lf 3318163))) (node (node (lf 33537050976269) (lf 7526983229984559317008) (lf 33537050976269) (lf 33537050976269)) (node (lf 141300197728441) (lf 7896161325630509187124) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876131) (lf 1044943975603830854) (lf 1876131) (lf 1876131)) (node (lf 3440961) (lf 1044925280483147812) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204363) (lf 3440973) (lf 9445561719338782097446) (lf 1204363)) (node (lf 8191210140077751713934) (lf 9371756716550672252944) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926090784102505085681668) (lf 117660629778496) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638241445) (lf 138005085618292) (lf 15638241445) (lf 15638241445))) (node (node (lf 42333143932939) (lf 3473791) (lf 9445777915210640457808) (lf 42333143932939)) (node (lf 90671650296583557193433100) (lf 117657945423896) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7449747527) (lf 85221546786828) (lf 7449747527) (lf 7449747527)) (node (lf 16040960209) (lf 972885280778911752) (lf 16040960209) (lf 16040960209))) (node (node (lf 10035389090457605750792) (lf 878297595452440606) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 103916265447589) (lf 783713201413275678) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426781003799) (lf 393243) (lf 65426781003799) (lf 65426781003799)) (node (lf 17248887001) (lf 107762072190996) (lf 17248887001) (lf 17248887001))) (node (node (lf 10268893319) (lf 13691543628) (lf 10268893319) (lf 10268893319)) (node (lf 2056371) (lf 9371954890327439704108) (lf 2056371) (lf 2056371)) (node (lf 6376054815) (lf 1130537658029604902) (lf 6376054815) (lf 6376054815)) (node (lf 3522833) (lf 140749837434936) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221568645) (lf 3424599) (lf 1044942872669356080) (lf 13221568645)) (node (lf 810742502000967812) (lf 6346382606463792283672) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 126457193447558) (lf 123158993305676) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040927463) (lf 6051198663690790535176) (lf 16040927463) (lf 16040927463))) (node (node (lf 112709673787525) (lf 79169669586960) (lf 112709673787525) (lf 112709673787525)) (node (lf 61026184060943) (lf 7822194192156302082076) (lf 61026184060943) (lf 61026184060943)) (node (lf 6510223433) (lf 10403037198) (lf 6510223433) (lf 6510223433)) (node (lf 7986896979) (lf 1071975467697684488) (lf 7986896979) (lf 7986896979))) (node (node (lf 14161207443) (lf 878297596391964716) (lf 14161207443) (lf 14161207443)) (node (lf 12013854871) (lf 105563719991326) (lf 12013854871) (lf 12013854871)) (node (lf 9076798002144061571270) (lf 1769499) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 115457138711704186634747998) (lf 107762206408726) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1261021641035644936) (lf 15033720928) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12685058205) (lf 8265060175009817395246) (lf 12685058205) (lf 12685058205)) (node (lf 193522637217872) (lf 138004682096688) (lf 193522637217872) (lf 193522637217872)) (node (lf 3408159) (lf 140750776959046) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355786375) (lf 3539297) (lf 972885284000137272) (lf 13355786375)) (node (lf 3825606695) (lf 6420241640352802766872) (lf 3825606695) (lf 3825606695)) (node (lf 15772262603) (lf 16845438984) (lf 15772262603) (lf 15772262603)) (node (lf 15906726091) (lf 114358336749576) (lf 15906726091) (lf 15906726091))) (node (node (lf 25840603766799) (lf 810731500307120152) (lf 25840603766799) (lf 25840603766799)) (node (lf 8781505959233624260750) (lf 9371756723147742019612) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839151123) (lf 10403086356) (lf 5839151123) (lf 5839151123)) (node (lf 16443416757) (lf 8707691942095406694412) (lf 16443416757) (lf 16443416757))) (node (node (lf 117108525670547) (lf 11678277678) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416622745) (lf 7822203208151649861676) (lf 12416622745) (lf 12416622745)) (node (lf 1008925627905638552) (lf 747687708499165220) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 17249067201) (lf 108862657576996) (lf 17249067201) (lf 17249067201))) (node (node (lf 7969822186296669536392) (lf 5829873768000938803216) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 2089151) (lf 8265006135112823734324) (lf 2089151) (lf 2089151)) (node (lf 942181) (lf 118760410406980) (lf 942181) (lf 942181)) (node (lf 3522863) (lf 135255903092846) (lf 3522863) (lf 3522863)))) (node (node (node (lf 684626317392527492) (lf 3228021) (lf 8560226106682844512324) (lf 684626317392527492)) (node (lf 10920724719606016802824) (lf 8264952076524132401176) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 112713566560397) (lf 1044920334828765192) (lf 112713566560397) (lf 112713566560397)) (node (lf 1067481769849749676) (lf 8560036922513145774088) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 783713206245908618) (lf 783712101566103580) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12148170899) (lf 9371900838335818137628) (lf 12148170899) (lf 12148170899)) (node (lf 117112149942421) (lf 10403102742) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783975) (lf 135249460641806) (lf 17114783975) (lf 17114783975))) (node (node (lf 7822230220957683957892) (lf 12885426211) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1007679) (lf 8265006130714777223212) (lf 1007679) (lf 1007679)) (node (lf 1663131) (lf 91269867372582) (lf 1663131) (lf 1663131)) (node (lf 3482023) (lf 13153894448) (lf 3482023) (lf 3482023))) (node (node (lf 1279055281468424204) (lf 6641602564839673528336) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 140750441922748) (lf 117659824472116) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892515) (lf 1130534361642156102) (lf 1892515) (lf 1892515)) (node (lf 3547567) (lf 8707691955289546227748) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597587) (lf 3359055) (lf 1071975469710950438) (lf 1597587)) (node (lf 417827) (lf 8265006115321614434320) (lf 417827) (lf 417827)) (node (lf 125908377247941) (lf 139650862661696) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547845) (lf 1130534363923857512) (lf 16443547845) (lf 16443547845))) (node (node (lf 42334217707533) (lf 139651063988259) (lf 42334217707533) (lf 42334217707533)) (node (lf 103915460010125) (lf 6420178592157042720796) (lf 103915460010125) (lf 103915460010125)) (node (lf 5033746447) (lf 891797947766325260) (lf 5033746447) (lf 5033746447)) (node (lf 17248919785) (lf 7674737322161552801800) (lf 17248919785) (lf 17248919785))) (node (node (lf 114908697059465) (lf 86866250981406) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702591025301) (lf 9371729702649489375262) (lf 134702591025301) (lf 134702591025301)) (node (lf 12618104422856248672278) (lf 12349300792) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153056760913527000) (lf 127553281785876) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 118208171532435) (lf 1144026468625399884) (lf 118208171532435) (lf 118208171532435)) (node (lf 9224227824150015983770) (lf 8264952088618760306734) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321431) (lf 138001863180336) (lf 15101321431) (lf 15101321431)) (node (lf 3277079) (lf 127556503011396) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074183301) (lf 3391835) (lf 1044943972181000240) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 702645109585575960) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259987013) (lf 139652204838996) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 8559955857719852957704) (lf 16040911047) (lf 16040911047))) (node (node (lf 95118293049477) (lf 963849490866397200) (lf 95118293049477) (lf 95118293049477)) (node (lf 91277957880799342247591950) (lf 7084333436405832597532) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 44535388905489) (lf 85221681004558) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577880275) (lf 91268860657676) (lf 16577880275) (lf 16577880275))) (node (node (lf 29139004465171) (lf 107213927022636) (lf 29139004465171) (lf 29139004465171)) (node (lf 855785096216887446) (lf 112160789856286) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 9076798002144061472918) (lf 15570526312) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445881521099734106334) (lf 127553416003606) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 84122774184073) (lf 17046683715) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362592303) (lf 116559910174766) (lf 4362592303) (lf 4362592303)) (node (lf 123709890961617) (lf 1130512370469748792) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522847) (lf 130855843250256) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208417415) (lf 3342691) (lf 8560181064089500958776) (lf 11208417415)) (node (lf 7046897703) (lf 7895981166252251250712) (lf 7046897703) (lf 7046897703)) (node (lf 44535388921925) (lf 1130494775062216712) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941613) (lf 134149546344456) (lf 1941613) (lf 1941613))) (node (node (lf 3154239499) (lf 83567716098072) (lf 3154239499) (lf 3154239499)) (node (lf 4362477615) (lf 8265006121918684200988) (lf 4362477615) (lf 4362477615)) (node (lf 14295916691) (lf 1130494775867523092) (lf 14295916691) (lf 14295916691)) (node (lf 13798732086116386390102) (lf 1062968268711362572) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 117108525703317) (lf 98960878886964) (lf 117108525703317) (lf 117108525703317)) (node (lf 1515673) (lf 9371729710346070769708) (lf 1515673) (lf 1515673)) (node (lf 1810643) (lf 1130504672546062372) (lf 1810643) (lf 1810643)) (node (lf 17248821441) (lf 129753378816036) (lf 17248821441) (lf 17248821441))) (node (node (lf 237595) (lf 7084252365015470014480) (lf 237595) (lf 237595)) (node (lf 1581121) (lf 954862082686779444) (lf 1581121) (lf 1581121)) (node (lf 942187) (lf 1062957274601717828) (lf 942187) (lf 942187)) (node (lf 3424565) (lf 140753998184566) (lf 3424565) (lf 3424565)))) (node (node (node (lf 83572548509830) (lf 3211639) (lf 1071975471724216388) (lf 83572548509830)) (node (lf 11745468587) (lf 8265006119719660945432) (lf 11745468587) (lf 11745468587)) (node (lf 121510062301325) (lf 1130534357481406472) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523735143) (lf 891787497708060680) (lf 8523735143) (lf 8523735143))) (node (node (lf 9346855575561) (lf 107212853280796) (lf 9346855575561) (lf 9346855575561)) (node (lf 1482805) (lf 139648446742556) (lf 1482805) (lf 1482805)) (node (lf 134704738771093) (lf 85222217875478) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577896665) (lf 747675606690611214) (lf 16577896665) (lf 16577896665))) (node (node (lf 47830433718291) (lf 1144019866924638272) (lf 47830433718291) (lf 47830433718291)) (node (lf 94905178124558540946620442) (lf 963864884029227052) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101304989) (lf 1130511269750145062) (lf 15101304989) (lf 15101304989)) (node (lf 3211529) (lf 15570108464) (lf 3211529) (lf 3211529))) (node (node (lf 990895282651873428) (lf 8264916043329066860560) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 565315) (lf 139650057355316) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 1153059506604736582) (lf 1990819) (lf 1990819)) (node (lf 3260741) (lf 1071975469576732708) (lf 3260741) (lf 3260741)))))))
set_option maxRecDepth 524288 in
private def p35902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10da000c6310ca61b8443f888511161fa442d87a10bca00040c44869911621a2365c60f09d61b2a8f0c2930c1611ac8e751df83964776019807ca38b18548e251db8eaa47662d085cca38b13f48e247e191221f841bf51d787a21d5c1fb51d5839600cc03c51d38de60d12287c1bf00f9142e285855f0a1d4746379853c8853101c21448838b0607f2404c39305991e76444879c8907101c01e84828633202444186e086230c64188839ea39f194c332448589be15e2241c485084d11de24184770af114b62968578a39b1b8c30051cb9116216c2f248839092220a3b7c76f100121f6444887ca3930ffc014841aa38b101c8e251c78f2a1eda440c287073d1fee44087faa38b010421451c387ba47062d48212a37f13f40b8486590ca19328b9c5690911149e2fc86908a47149c291857890cb2124432453f881245ca29ec53d0ace14fa8dec04103a146ee031911ca373151c8dbc4db0a75201e1ff804f087e146421c8807031146d630f84fb22e921662038858900f1e7c40344398c6a146421841c5838a014c03e43478c86015c21c4345868a0e2c1a34871800a06aa219c40908651e7e438879e865f017421b432b865e0e0c19551b3832a169c29d51b182be160c28446df8bca1b7c42d888b10fd46be5ec91ad87460e945b651ab8ac615741eb8742a27f1bb489f51a9a35246ac7ae82691f2146ae13682751ea946a672d8e5104d6392a8d3ce351cbe0c2c72551a5844200ec11b51a3878216448ab51a1826605ba8cfc017015e43223e6c8730f99467613e82c0a337188c11f519989ee15e28cbc3d3067d465609981aaa3271d6c2e750c185821cac8605191826605d28c7c75d0101463604480caa317055c8c545d18ebe173e2e8855d0b9d462e2c183ec840307941005189811203228c3c4dd0d8521d64458874a30b02240795183844a0a040105181879a0fc243cc87110f145fe17a839ea2fb01040b8517b844619043005179826e148c27251778c820154126488191161dfa3ecc8810fb1200e40188890ef9373613f82cc99eb37341828cf4905f221c4175175880e45ce01b8428a2e3180439786bf0af10f961df83e4a2df0e9c1f3441987fe10628b6c889100545ae8b5916d1eda093c7ae516d84ce096c7a8516b9ea63dfc12a8f668d771cbc35d516987fe181c22484188d771aec2bc5167a2ce043c0808eeea2cf3aec0848ec6a2cb04cc0b8516388aa11ba068c5a907ba1d12066c0cd000e03428b0c4c10229431e1ea90c6a2af455c2d9515f8e5a169437c8742a2bb07841e280e30415456e1e8872d0dc61d4c3a151598b6a455e1f4915590a621543f9421383ce084a8a9c5a10e5a1d648a8c3d10e890fee28f81798eea1ee20b9c173001205e21fcc221006a188418e823c81030fec1c083f880ff0204002807ea29f0104212476989c6007c008853b0a72190c21b476780061da43b3514d8cb2116a21dc0610875452e39686e30e86159c36151498b6a1cec8a3c88f1095451642787a5910e1e9221dc4090a6a190c21d514387b61d1a8a0c615084544fe1eb8740a27b0bf41cf513b8b02123a89cc6d70e4944de17a8340a26b01040ba47478e5a1d1a21ac409086944ce203822100860082240c61b0902108a43dc27f05491dbe3b7887a99a733546698578a263188c0218426a25f212440044358a5610d23e0c63b22551dce3b987c0812307ac048512d881210d2895c409086d448e31f8647059d44762049122862b0c5431086bd0db51dee3df85b50ef6215a3dad11d0f6944a633c82d2a24f129c892c7770f75431642585b49047431441151238c8e10da853c57f214d44861dc81fea23f163425385b5103f207c88ec8911095446e0b48157004144660a981630041445e13f82d283ff160c0ff51158b02141a889c7490b694446204843aa21f1024323843aa1fb079487e510d87660fda885c7fd0f1322043c450fb83ca43ea884c891103d441e0a687ff0f3721c43cd486b910221aa882c57d0915440e44587faa203212c419c891106543fe3ca884c8eef1ddc41147cb911a1f2a3bac775106d43f62c290fb8766080287cc3b121c542a62c290a88e831cb43a050f783ce07ac07950f584562f8a879c27f059d43c60348e4ea1df05b4210850ea1db0ec41f850eb86c242c2874c34907260b5a873c0c1040143961128227073d438e13f82aaa1c3014403d800701e5437e3bb879302291eae3f68795911a1eaa3bcc7f3022a1de43ca50dd876a0a9210ac0f10429436e205840d0af14366268851ea1af030c11782aca1ab102431f8061086d434e17a90cea1a30e9c57450cf84fe0ed41cf50cd876e432e0ae83eca19308040fe83b702e9431e0f381930425216630f842881f3035c77340f781ee003c07c47f58ef61fd23ebc77b0fad1d963b288590bc94306860873aa18b21cc44b50c38582430644b87d390e61f4a3e8c8910fa142fe0998020a17b079c10a50bb89b6142285cc7eb216f22443da50b591321ef642a87bc911f224444750b387060d02858c3af07e142be1da82a6a15b0fa4855c88f11221faa854c1e5018a429e1dc82008f631de43d850a583be026c0fb81150f5622343c750a38b1a16d20ffc1e502be07fa1f6c1e503fd0fae1f6836907d542860ef83a703e9427e0f085910782082284ec4570911426e32e83990af1) (ReplayFast.packedGroup 6 0x4aba965d0b504154b263218432912f038c2cd872b0d0612a441088250eee1f743df8897041a145c39e52c38b32115496152c78d061cea962c14303e94b0e39d882309514b061e8875907ed4afe0b583eca57b0d8c04047e98fd2226295dc59f0a92172a95cc3cd07ed4ade2bf9200a56b1d7c95845438b3e150a959d2a908dd4ac62a792aca55f03b443952ad8af6172a2a1c5430b954aae07682d28faf1f5c41252a990321eba953c03500f94a963108238a547116c2bc52a1817208023d1c7950f4542c61e5835521614a7e1ae8080a53b00fc11b529b82f61b741a152998c2e08e294bc57f21f54a562bf8200a5270184896529187960d6c1fa5161813e035c16e820b22c24a3e3c987baa51b06fc8ca528b8c2e00d411d50bf80b242fa944c05d21a5106e275841a907f188c41f523180b648c2943c3b307e14a1601d823aa5071fac1f445258c461492939c03f24e54a062d390bca4ff188c0219240864700fc3108323047949f641a851aa4f700f421245338a66444232dc623008610aa144c65b051149e6099831b02e9149602184288a4314942908578a4ef13f48a752758086490a281c0410a0520fe01e883e8fcb20643f252738c2e49c618d823ca4df018c3e0526d80c21f02935c63b065d49a622b865ca4cf0bd41a1526580be490a931c6470499200e4018070a4c3015403e525f806a071292ec82f104d496e310823ca4b30bd41e98342a4af157429d52558bce44aa929c5e7047549461da90e2a49f02f4246524d831e04e2925c03500aa490a924c6170475491e86987c10d55491636b850aa48718f430b9241849a08f43f3823aa47f188c11e523d871a0aaa91dc6230475070e02981c300ed48e601a8236a46f0d2c0ea523582ba124e1db858507d912362468561092548ce33a86aaa4630b2c42944f987aa0d0a27ac4f909e948be1ad83f086ff1f341bf522d8b6648ae3ee884ca45304cc89a522785ea0c92912c6450499488e17e9186a4430a1c300521f8272008222fc45f0fc548761e783f6a4371c6c7f9510b8c16020c01682930146442c20c521984b63ff290bc3d7073d48563ca90a0a4270e1410052118c061932907c8630c9948361e683f4a4170f742d490bca413056409c488d805a223220dc60f0835481e01b92058c2a109a901c5690b9948061d983eca3ff0bdc09c51fd844600848fdc2fb0271215642a8ff51fc6096c7f551f989d63082771c56f0915222e4458ee2a3e70d7c1a251698b460842445d16311163d62281c50310b1458e02b912ca1df16a410b50e988b202426b2cd631aca15e2873c3d321d14326388850ca1671fac1f350a58c7e444284dd0b307e5224614683030ed522362339168911712647ab488987a60d02443c0a7004121ce2d190bc90bf1d7c040485d8afe07f242ac8551fde095c7f3485584be09c47f048538c82093235dd0db0d752126028912a908f07948644843875a4292420c731213520fe20391f28873100421c483d8966458a3fbc58121dd07d60ef81f484170784105422d8b0a439a10cc219045907de0ef81f683e3077c0f841f383be07ca20bc3ff082d10761ff841c841b0784106420983c20822103c1e1040d090e10d824288631004218421587b2085239ec72b0e791ce639587388e6f1cac39b473b8e561cea098c7f702611efe3fb87be8f671fdc3d947978fee1e5a40dc85510a51fa642a881a8f4f21543d347718fd21dc23edc7e90fb51e0e3f487828edb21243b6478b90921e2a40cc8731031204643988108f8f21cc3e3479390e61e4a407c887101d1f7e44387de8fbb22343ee476b911a1daa40ac88d10291f8e44887e28f33222c3cc478791161e1a179c88905e51d8e44487628bcb217c2f2482990ba17922adc8470ab5209e420855a8fcb210c2ad47e3907a156a3eec83f0ab5136641484d88f33209c26c437f8fca0dfa3b5c7e306fd0bce3ee82f282631e6409840038ed6000a3b1c76300051db63b680028ee31dc4001488383ca220a8fbc63f08650cbe204832ea33708848cd51878e5e461a8bcc40d22f14536205914ca2bb166c8ae514f880e453a876c3cd21d945463969150886b018421a4481880e12028a0c4072281429e0f290a6827307a409c46c38e5e1b0a144c22505111cfe396873e8e871cb43a147458e5a1d12126c2230499116e205845a83f707940fd41fd83ca07f2101c1e5040508fe110823e847b088411e4239844208e211dc2210475109620384248857101c215465d8e621972272c40d09c908de11082368423079c108421783ce085a107c1e7041d109e20384268847101c21151f587ae457a068c72d01a144c62039130a3e711f421351f187260e341a051ef83160082157c58302e90aa61548385055d47b63798724908b04ec0ea43318ab60dfc1988844a2ef015c869c63f22550d1e2048529068d120e30d84828fcf0f4c869433190aa1f9a164c22322ee0b1416483308f8b1fa43e251eb8abe14da198c331073d219601b81c49003219440051e98b4a450a8a4c58f2291479e03b800701e9467e2c2919ea3cb13b48f1c84d105b223441651dd8f560f8a35dc6bb0af204dc272519980c6443a280c5012331106e1ff841a906f156c41b88871081221604585788a6307248ee452d8a6214b227ac4f50af1216e2c085088f4318ec21bc40900ae)) (q (ReplayFast.packedGroup 6 0x11ac5aa82b51ada355a10cc03704ce093c10c846b1bb6363c6be4219849e18340198653004607945aa8ab50cca0b8443789fd0ee601d46b6821914b6050c66e4cd381f6334a64bcc971a91363e31e824c992f15942bb81eb03d244cc2488913006a0e1c1cc82ab192e313412c8c93049a18f41398ca6992f07ac0f38293192e11ac5aa8d6d01f636c26b6cb550ada0e3c12686450e8e1a0c5c54c9798d209646be824d0c7a09cc6ed4913870e0e641558e091bbe0e1c1cc82ab03d20e3c0f58c971c3232ac48982cf0446253c0104913995607a40f593c91226388c15a8d8f044600842fa824c92274f240f581e701f607a40f58db1044600842038912995735b49e38caa9c33325c6ef838707320aac2bb81e9071e15940f58491080e008411182cf1b3a36c49e48d6d1c3232aa6b6c28f052635b26d8cdb1056e0acc6c84db18aee15b42b2857319760ad46694d9d83d6079c07d4c979bbe0e1c1cc82ab0aee07a41c7856503d6079c6d88c971b6a35646ce82950922101c0108223059e35dc9e482b901f632fa6efc38707320aac2bb81e90aca07ac6ef8db1192e4f2c6ac8d9d091e12442038021044635dc12a869b1b5936766ac829503d207ac9e8846b1b3a101c01085ef084d4f2e1c383990556382270ccc93190a323c1598291279138260f481eb27a9377e704838707320aac0f481eb1bbe0a4414993d5191d377e704838707320aac6ef857703d215940f593cb09224f3c9e884691c3231749eac23b044217b401053d387820f9a9e8c1e903d6250c4a2802088d34f44234846519394f46651846b1ba54f3e1cc81e9071e07ac0f382cd2792244c0108911279e250a489c1e7128a244c9e7c0e3198a11ac6424c5da79e093c1328c5ca79f355c12c8c58a79b4f34133825b1aad4f366b5824f1b154f2e1c38399055607ac0f48407004217bc6ef85770aca109c24793cb04ce093c34d8d8aa79707ac0f491331a19386608f90f69c130e1c1cc82ab1bbe07a40f58d8f1c1200841108e189c130e1c1cc82ab1bbe363c7048e19849e35b2704c5ed0475377e2bb81e90aca07ac1118021080e17b424893cb1956377c11d8d6c9bbf101c6ef828f128a119c70482670d3638629e5c5650aee101c24893cb052225149e693cf04ce329a9e7c5650aee101c2488291128a4f3464e84650d36328a9e6c40708d611a46e982670d36376a9e5c5ed080e4f2c149894508d608ec6b053cb8476323a9e4c1e903d624dc49a8020a78f0a4464753c58306081a93fc64700c649fa9e1c31d04714f0605081f6a77f19ac3388600a77b186c30c8504a777169c37981a70a754ee639886590af14ede2c1808f011215e41c48200a48b05b492253b5833e069401053b38b1e1cac0ef87dca7630a1416953af880e102c24453ad85ce01a408c539f84fa036c9cf53ab87aa169c0d382129833162c2c78c18a7530f540c9820ea74f169c0ca8210a74b129c9d1c77710714e862d3819504254e7e16e939d878e1a0c860539b87aa068c1075399a70a4e5e87f85b2a72b12ec2c69393a70a4e4687f85b4a71f16dc08a938d8f2e215a9c5c2e700da04629c4c0c104054e1e105829d8f6a16ca14cc29d06d60a629b8c54726e14e161d6809b03ed41de2c7859116713aae83b8eab088242129c1c43d08963a2a9c0c09301a604a232bc65708b54dfe2a492e4a6fb167c2a485c889e31344278537b8a9e173a14dc3a505b60a6a16ac3db22bd0b4616a838d05a14de60af8882a6af0edc9ab429b84fa0a6a9bbc4d10fc54dd63aa93738d1a4dba9aec6f926b94dc60af8506a6df0f6c3a2536d8afe433244ac8950e714dae07193698d060b029b3c0bb03f94d963ad85ca86c30f443ac8360a1871a0c861873ca6c70f341675361879a0ecc1b3875f07e94d7e1b3934086c30ebc1b083f4a6bb066c1a1535b8792167439d53598b42172a9abc15d03f51f5e16087d709514d561e690eaa6a704d435f84e4a3b31d648ec512981a644a29a5d34b05814d461b183f4a69f187411c534d8dda1d0a9a5c7bd0fa94d261d992cca68f0ebc9485345898a15f48ed45438af6150a9a1c13b03f54d061d983f4a67f1f44160533d817643f2998c4af26614cee2d087510b954ce63a793378d1a44fa238c45508e14cd62aa85caa66715542e753318b3e1732997c57f265b1d442d0932b89961732994c245232d4c9e33993258cda1802991c3c30e714c861a683e4a45f0f2c917531f8a9e4b9298ec3b9017207ec0a7815b00e6460c97a484582f6211298cc0b526314c6e2aa92e4a63302a4010531785ea0ca298ac569091d4c4e265812ca6231164247848b261f186c214530d8dba05ec1a2530b8ade123a972c75b25c911b622a846ca613059428453058afe4c12983c75525c94c1685383ed007202b40a78020a607187c21353018d1a0f6c167805b05a54bde1dc92f6a5ff223c39d52fd89be04e297dc25320194be612280eb05994bde2bf92a0a5eb02e40fd82ab054a056c979c61d04794bc60ae8328a5df0ec495c52ed89b614e2975c0b903f54ba63ae92daa5cf0d9c42f52e58996173a971c59f0a96172a970c45509514b7e0b28328a5bb016c01052db86ce020296cc129025a0a9402892a6a5af19d405e82aaa5ab449425452d387964b461ae83f0a59f168c86352cd87960d741fa52af87b2) (q (ReplayFast.packedGroup 6 0xccc93982b11a0602146734071993a07ac0f491330092009468c8c4d190e1c4c043804b030e201440591030f0e1e0c10c80a500e2096413781ad092e0bb420b84e7028a308405142ed9bc60bb466240a3814633749188cb2830f32740248d19189a321c3898087004609bc0c342eda46235f20c3c18705da125c24c86930aee0e642b6838f0aca15cc0f581e7059e334a176c1eb03d244cc01281dd0c7a093419982b10d2607bc24b80a31a16312c04241ef892e378a0c3c04b004a09646bd81ef0efe01c417687fd0f12061a176c1ad03d607a48998db903ce106420b85d309ce10c4610851119c206ac0d78d0083df1e1c0c3c219198648c424b8dca8093009468c8c9d0046321c38980870c220a2c14780490efe1df4881916d030e07bc34981eb03d244cc704803f05da125c6de8dcf19ce4f0c20d8df885db378c0518dcb08364f0c71341ef8aee15b42b285731aca35740258c5d06660cd467d84391ae9061e1378d18812b1a4c6b840499a321c4c04a804b0092011c6c08d03066605061378dbc812b34641478025193a31346438713010e01c412c826f012a36046b18dbd066649cc68181af19cd025668c826f04b20a3c0f481eb092e126404a91331aae35c430682cb1971025668c828f190e32743898087004615dc2b2848b0d260254051cd711b9649cc67940958276079457281450d26210470a40878aee07a40f2856503d6329c63b8e051bde009462684450802012c04380a3051e35ac11091330916376c572898113060254010803f19de05043bf807104b209bc0d78d8b1936371a0a0d1030ece050420b40a3994e31dc7028def189a021c0258445004a15dc0f481e50aca07ac1328d6b044244cc2458ddb15ca2df44c18021007e08bc6778bdd0286052c03887fb082d021e0f481eb08ce376c899878a810b011c09781af00e21dfc3be878122061e1c3ce87d90832105c05180a50312061c17685d70bb613a40a58087010a07bc2cb83c105e60cc2389cc870f8234fa32ac611072a15cc32a86010e261c243614ca58d2632ba64ecc8708d234fa64dc3331a1100a601280291939325e69284411a59323e132826f1ab9009e0138025191d31a6636843f18d1324e27d8422990f34641398c54989b04440858ca2988f01048d04431809610c2610c1e903ca00fc0b84b878caa45ea5c2c2551ab1200e21c81af10052d560f481e70a5606aa4a0c22f0549244e30d886f88f6109a436c735184921062b28573219230823b9c5f10ced11a635080239a32350c0118d388433020c08080a280470e1c1cc82ab1226008c10c8c550ee600dc69285650aee00dc2488033052611ac420846b0aca15dc24890d316fa339c21f846919dd21068698b7d108234b421f8d3e8fb7210401b803500661f6c0f28ab5279a48c44368a5b028605145b286d7170921b603a916713f9210601b803500661c443edc1e5156a0e1c2b283950ae60cb42868b6502962e123b9cc4d006e00d40198cab191e099c65387730e2232923b9cc87191e32741c38565072a15cc658832d0a1a2d5210cc21919111ace0f581e701f60b2c12c8c928433008c48982190d661dcc1398ccd1b3a0b2c12c8d8a8ee709cc3b98ddb00861e2e1328d6a8ee7042c22087728d67434c1398dee8433099410c44698aca15dc24884691711086610c806718ba0a4c489838707320aac2bb81e90aca15cc0f59133007e185c248826f0d664f0c28682591afa33746ca846b09d62e12234c69b08d11ace12c8d7a843309bc011863712260e1c1cc82ab049a1acc34382188ee711ac88546b39aba107638e8d66843300341c38395007e185c94c917b04321b3c1944219872a15cc19a8c968047244c005800d070e0e6415585770ada0e3c2b283950ae6210410c82cf0ee60994139826f0d66008c6b88e1d083a372a359c3950ae6323c6538c9b083b185c31e83351ac1008e2b28577122615b42b9884107320e3c10c82cf0ee60994139826f188e12441698023001600341c382ab02161acc69f841d08d649ac6e7441d8c7a0a4c2b6857313fa10746dc8dcf06660cd4887871d0a75107614981e71612079455a81dd0c164784436886f0f1644bc3ed841d1ada44ac62446b38d66376c30591e108d61104433c86d225e1062359c63308020a4c329863d170e35746dc86170c164784235860110ce25043598764970f18f41ca857306660cd45c386171ac3180464bd3c30d852e1e2b6842d0ae615046b08cfb1aea11ac28c8b86988f002c00683950ae6010c6b58db11ab91dce1cc838f04320b3c2b2856d0aee15cc4208913001600341ca8c97188e103c3b9826704c631dc6328db18c7a185419a86010e261b0a623cc97189a0a4c623838707320aac489838f04320b4c6a480230aee07740f2856503d6079c2488c690c164784235886d10de2ad4584878b225e1f6c20e80f31adb034c15880fd01460bb404383c1074e166c10587b70f2a1f7427481f4992f0e641c7821905a6352464b811f0d561f0469984971a59325e0f581e707320e3c10c80f305a52d56275830b16cd1dce3b98043006e31623b9cc69006a358210ccc9704323432332c591270d183662c8c5d04e6093431e8d6a8433086464b8c5d04ca099c126863d18ed086664485650aee244c01b8491070e0e641558c971a9232ac01b82191ac2) (ReplayFast.packedGroup 6 0x31ce1d282e907c531c63a5858f0b6531b61dc930498d302e49ab4c658eae4542630c0bb26f13176376834298b3162c2d94c4d8d1a312e3a780d087f70fec1044c49871a0e041534c2184164a3c08b4b85876e07fa5bec597030608224c0c5a30ec2173245dc5b310df451c39c48498b520f743a1484188aa156a405c6d7261120168aa85b49007064c1ea833e8ffb0b3c169808925b91fee1c683810cea0aaa3edc6eb0e451f662c282008f8302740fb479d87b61a343a0478b8a261f723c4c59b0e861cfc1de867925aa082a3c3c6e923991e0e1ee85a901a21d0c34491cc8f030f74877477f8c322e1a3b7c3d504251b2e2c984d1274a14722b9c03700f910c677d8eff04a638c20a0c1e903d6050220ec05901f507766f48dd7087a38020c3c187139605144ee41878296051c4e14141844200ec01040959a86012e04a804b03ba0504052802300c602540258141014a008c0ee805b030e09cc6668def0946126470e86971c09061e04a804b03ba0504052802300b6368465f84a3093236d434b8da4828305046d6826d1ab10506139878a8097012c62a40958d26012c62a8095028236d41378dca8283012c20e80a518aa0254011818700c6050402d84a3086105060a08da08863330c1378cbe812b1c242b9804b083a029462a802300be018402c8187012a10c436584a31b4209646c046cb997e096465d45738ae60e541c7863d069115ce20e80a5004600149248611047a005411083950ae61dbc18e86ca8edf0e3c1ca8342830f1dbc0c38d768edf096412e8d988d971b0c99240a58076029220ec04b083a318462c804b04c6319438e8c72883b1b2c6ac841d191d1b2e13482651b321c746d441ef808207ba179c76f0d950ac60cd81d4854706fc03b40a58c3a0a8c11d404b85e6344c02a82b11a32008c052804a85e70ac468f82571a310ac61af82b10efe014402a805700a633f467f8cb51a06096c179477f80461df6018807c814b0a8c05242f39a1202542518d0a85630ac400280310045009e0f481eb004d0ac63be82b100fa05ec2b6857300a2015402b877f012a1c242a0888b0f02093c6c282f319751e066d282f3197d1dfe9e68dad170a35da3bec2b10c3a08ec1518399070e4b6403f42b180fe048401180550d420ac2389c71d06511ace06981228cab187c649460d824200c403d45db83d207ac11180630041175e18d85088ba7167410544e9800a03ea234c05b01f510c66da82591b2110668ae8417a1720f9a198c06324c50bce24d84991be90bb619a853a8563346469f825b1a2507be0f481e5237d07760ee8d7704e6362a0eec25904c236b20c3c26f1af5025600980150c6e1952043c4630fc501266348c7680531bac29b40278bda17bc01040258c3600dc437402380463464012822104464f32012c025005200d401380871a3100a60138d1903d607a401085ed004a099c138807d1a1a347c1ab823c804f34fc011c469004600a401380490d263812024c025004e346401180490c3a00d411e827106b23702024c0271a32099c7ac4027812a009c0148679004a088c03882410092373c24c82ec809307ac0f48027044601240108d19005248c4644810f0aee159401280710916119c09488ba8093025468c8049004e00940149231006a099c65c84991ac5025668c8049004e009411181e903d610240108035010f099c68640498046009c2bb8565004a088c038848b00521a4c9188d1919120e640f4838703d6376c23380490812008401a8033054a35ac677828f0fb63842024cccd093237ba014cd33004a009c11181e903d600a401a80210812021a014cd19004a009c04a8049044601c41cc8387054a44742bb8565091600a40c3846716fa10f42248dee830f07bc6e740a38bda17ec33b40498516029402480a2814b00d47044049814a447402440a5885a00a414784971ae1028e651828f1eb102561cc838f004e18f4012824d05a62124043cd331a5a125c6a44085828a335a025cd0d04c6347a024c5770ada15942b98c9f051e3592013cd190092009c9e685770ada15942b987c1009501c60f481eb080e00dc010404b9b02093c6b24049809234cc24c8cb680930e6401380231a320e3c6ce82cf0d264f32013cd3303d607a489985770aca122c1108025006a00840138c8903d607a41108035004244cc6928467087a260a013c4091a5900961cc838f03d6079c64e8713004a37940518e0b004e0b3c07d84a31991009e64e802518e21c4c6f280271a3231346438087009607a40f5826504de3d646e0913324e60ccc19a8dd319d6341470784411005009605280251a32321c64e8713010e008c038804908ce327c042802880e3029468c8c9d190e1c4c04380230aee07a42b685650ae607ac899869300e2125c1328d708053025464f402783d207ac01391330051009601280a58e2631b4051849718f9028e68c8023190e32743898693010d009668c87130aee07a42b685650ae607ac01284450896373c899807184ca3592012cd19193a321c3898087004a01c464f4095892e32ba042c4990d663212038c023092e3292024cdcf0d2607ba012cd1904ca346464e8c870e26021c01185770ada15942b980251aca125c04a40258092346464e8c4d190e1c4c043807103d607a48998dcf189200940ee825904de36046de863d049a)))) (q (q (ReplayFast.packedGroup 6 0x306a96cc0330655492685a935aa19f0f648674cfb8ce633ea91dc0bf054945860bd8216834f1bcc0d38342a1ef05ec1094d6b8b0635aa68cc4b9022d031617580c48f9f0bd48a587e70e5e1f3a062c359018a342c54c47c9a6723112334d2310681199e37c87468bab47740f842c58cd2175433342998cf248ca062c2c5078626dc4dd829903ca0edc0ae80c5172a0e94174932506ca0bd465a83250daa1b3c11487c917920f4c68287310be236a23e4c27d26961f2414b40c585d60d9414c815d225e0edc0f289bb136e0b141e182f522c232d45a586cf0f9e2f246c880d70f761e4c0628c3703f6024c08a84bf18591f3e17a87e707a61cc468245778a9a06540ea429995fa34645ca809b074e0a6496c87af0f262e5491d8c2c853343dc68c8b9505d20d9457e83a7058a0f0c39593710f521ebc3ca888f0f261f343f683e90e9215dc1c283d305ea2bf45ca809b06ca26ec4db82990daa1b3c6778d05185a4c1461b866b8cd649a214ccb9506ca0cac1148ca50532197c3e79249185a00ec982938b186e12bc24647cf8e521c842a686dd185a31049c58595095e1cf433c86a68aef0f4c17a809b137626dc3e78329064a09ec36a86cf045233bc68282990e62197c98e85770cb94dc69c28b94a1ef2bf468c8b9505d20d9416283c3179209f417a90f7269742dc3e88d911696200c120868305794b1636b816506551f3e04d81df0f9e0a5c114832505de1f8487bc7a927091f3e3e787b12709346687b82eb1a3143de1da836515fa0e9c4dd89b7058a0f0c5e482e305ea452c8b08b4b0b3a364406b87b70f2a4b643e08329064a30dc36b867503ee024c616852500da12342578c209a0714942464cb7876a340c19242c5a6960d9496280fd188a0f6c17a82c50dda2bf41a1819703262d2c1e08d7701b21edc9b887e721ee32da9b8cb9526bb1e549c2534b86ca0bd46228bc907ae331437682e3077e31041a18341032609045a580d71aba1eec85b87d30fd60aec161836b0cf20fa43a4913ea64b024c04f82030b0a30da713c0d310851e0e33a82a88deb03443428782858b0bd40f283b7258a0f4c1cf87e702ba0d5c1928cb50c4231144dd86f506820b14713531d864a0e7c114827b052d4c566bb930981b2437a982c4bf27154bc670487c0a5bb026c76052d9827607d2963c09303ed4b163968c44a57f0e9c3e052a18cf21b746b6529b8b324b1a6b0cd6111354a363f59263a16e35da91dc4b9271548861e08d76a3df321c94d8208a3d3157c2b78490a39b1fb41f451bf844e36f28cfc68d01a1432e1da83d926ae432c05680bf0aba158c10a8eff004144a69ad91290ba5346668e8d18a33705ec1a151678aba4c5268ccd190fcd45860f383d503260d0c68091518e620a0c1cf514b876a08c436a83269b2316746c85149832247ba6d6c05100f503160628daca28f10bc7d54db184fa36c28a1c74f1df144be11886d5065544763a7913ea1bf437c3dd510f8972210a885c18b25f943be25c842f094d151e2a384db236143261e2820a9dff07a417b90ce9bb703c46ed4efb82ce4e22713c2f503ca0edc0ae8cb5064a188437a823b228600ec7054d5d81ae0f146ae4e2381ee3b9a14dc29b0f9a1eba70ec22f2311386685e80891af90ab61da867304620ab270ac05f049938462d490c69c1f05540b380209c1715741014e098f560fa2702d0b907d1380685c820a9bf30efc1e08b1a9beb4ed41094def876a0e4c18982a49bd342dc8ae4de58dda21226f1c393070a0e646d44ddf87260e141934ddb81de00826e9c1510041373e17c86c285e70bcc20d4dcb864e0ca401f823a8f4f1e9c3f94dc785f21b3c8a54dc18dd647a26dec2f7004136e636a87209b6b45741e2934a9b634cfc3d44dad8b0a080a37bc15500411bd61ed872d0dee1bd46d44d9d87da36741004da9a1ca48841cf4da585c60ba45ad4da1807649226cec0390195366610083ed007246326cac2f9073d364606b820a9b17340c1964d85873e439414186009ae30ed46b84d8184620aa26bec213217a016407a4d7ba1720f8a6bbc0d90b36082a6bac22f055135c6153830f861e0e7a6b6c5a907ba1d1a6b5c16b0405359e06d8d65896a045a649c583192511c625a84709ac70a0c9344d618fea0f9a6aec597041535661e0820a9aaf0ee406282aa8d1f1a3c9344d438d1a1aa269fc3d5073d347e141865c9a271efc4204439876e10e2686c1650a15342e1a98f749a130d4c1f54d058c02340412383409a070e4c1564d018dce1bc430044f985ea13e267fc797104933f61db83ec99f70ed4118827f054d33ce04f93ac99df1a1c345860099d70f148b04ce798d24c72670c72b229133760f293b699a7001c8cf4ccd8b164362664c629242133161eb935c9987136c9b84cbf896611c265dc599273d32e62cb93c4996b0edc97841e387564b12098c1e302611e66202879889b3101426c4cb3875a4f02643c59d190d32c602b860c96ab01845aa441b805e106a299c63f0a6532be029928c99570ee495044398b064afa027c04f0871329e1e78872845b0794116421583ce08522edc4090bb53296021923a9947010c8cd4c9f879e4e8264ed1dd2781326e898848389060a92649c3ed0402022488d4c8f82d2080a643c3c90e71321637386f1277d31f62d083d70e8531de2be84c50b8d) (ReplayFast.packedGroup 6 0x538640d85b496a753845a982e7140953e615b82b3203d539e17594e696030ae482547d981761f624f5c9eb16020b8c4f449eb85b60ba44f554f7a0923b5414a8feca9eb16441e094f38b6a1ed410554f1960a0b9c4f654ef882e082a332c3c50cc953b61df9413161d53ae2af8138a9d30b7c1728b00a70f16441e09386a9cf0b7c17289f4a9cb0e9450054e38b16146aa70c2e105b227e2894c88f216e09fc1e99128a9bf160c65554538d9a514aa6eccb30f56504a5a6c3c307822d3215ec2d90579536e155803f25e50af613e82bca9b332949a791a50919535e2a9911903b553560cb82450689534e9468c72a9a3469494e81faa99f057c1014cc38b06330aa66c58304013c262178f0886730ce41cf54cb8b06141aa64c0bf298f056c0fd54c59d82393c07f8ee6a82b001ca0a54c3800e001407954c1806a01daa5fc227003a004c0d58348a943166406d94a0a97b034c9d446198c321b6aa56c58502b652b296fc6d725bd37d62d38df486ff00c40e8430183be0c041bf81f0a977036408a54b984c2403a647c583077202fc6474d91878e3642a5bc3b125992bce0a18af2a96b4494a4451b78b4e46da161c3d3058552ce952934f234a328c94e8490a96300440ba54af84563d4aa56c0c103f952ae0c981d4a95300f48c654a78dca138429b51718c8645c2a52c4bf02310bbe39e86dd05dd528e13e82dd1b4948761d9921c9aaf19d46ab54a18d065222293c5f30a4d527e003801702e9527637985450e45526e0a18f14a90b1baca4254998f5e525e3c993e6861b0eac0a1830d03c552563d490b728e1524e3a492eea9230bf41a0548f8d2e0aa26b0c3c31ac1523628385090da6109aa45d0b7111e44a2978c3a725e151ce3ca945a95e7051c5794379869e4bec0f142ef86f20bbca39548988aa12d4254548785f60d0aa42c545236d520e1e7948187620fdaa30d4610fd551fe0c181b88ef31de41f5547d8aa6075aa3dc0d91971199e1eb8666a8f318ec300547787060d0aa3ac3d525010dfe182830306fe0a5a180c3a90601426e1e587530dda426aa07c7570101200ea0787ac8ed709f41df82bb0ed6090417788028f9b1d3c6f24289858e0a22180c7a90f5e1f843e68300a8e70d0412082bc86030de41808296a7ef4ea40c993f7100551c61e48d76a8df0a941b9c61d06e551b612282cca8d709fc8719469854e00eca33c6170479519617e94638d9a461aa30d0b70ba50dce01a823c858742dc44791ef072644a215fc2c306e60afaa2fc6f30336474c19893d6a8bb185c154545b8756052c0fa5129879244a2a2cc79503e91f7e021923e861b1eb43ef830ca8af01b4610545580a203d2a29c6d30c01514615582a7289f00ec92d544d8032002c064544b807600e41925449820e393aa23c00502e151168b29424a8870ca401f8326a8830b4c167805b230950fe0078005019550f600d800d018d50ee2ce83c90411174e1e485d289231604248856f0a1950e62178faca86f0d4c6395435a84a00d41925433850a02bc87454318cf2034c168542f83464ca2a16c167046b08d4195542b80be0b426b0cd610e7550a61128223059d509e122932900b20b42769d02d1fd60a5476952cba6b60f242ce92caa84b0c94a06823aa8470bd436a86cf1a0922063988880a84312bc355541f83460674010541d8b0242ea6cac72f1b29506e01c803b0655506672d8e4d04aa392aa0bc3dd1c31505600280f4851302341444efb8b0a0edc77d5413874a0fa2a08c7b9281f1e940dc46f788720edc0f28585246a08b466986f719f9069e1ea81a682d71b5c2c1816aa50b50349428324a3df16741e490b7111e47ba9a6c3d7269950361928621065136961e380db0d06166425a84550fad34fe17a8d3e96ef36945bb8baa82d705ac85d540b864e18746e550c38b32430aa04c09321f9501e44c873ca80b00cc0b84b7785c60b745bb540380d206f2a00c7531bc942ee2a290ba8a3f164c88488330952156428f53ff8cf244729fec27d26d30f1c06d9368a7f70f3c85e53f98b02122298ec3c5216e1f4410582c10b124c723d8c7b111314036135900ca7ef4f041a153b787a24eda73bce711cca09ac73b466b8d0a19aa9fac5710ac6141a9d2d3a51ca23da41308f90a7cf12d47f752fb8f560f9a1fdc4d10b2e0fea7f7c0db02291e8e3d181bc9fc33f847f792fb1d093f869f3826104da3f829f9c3a727e305140fa53ef80a2015416653ed832e4ca29f5c2eb05c22eaa9f4ce87201e094c7f953e79cce095473753e5828a13c29f1c03d054948ee1da822f24754f86006801f02e14f7e1e783f4834b169c0d28216a7bb02740f953db8ad202b404853d984ae39ca6e7c4e10dca1b3c6e74e6d9d72099c73653d78a9a14f29eac43f1d3d49261e492489cf339e4743825b1d714f4617a833ea79f084c02c90bca79b0ed40b380bf03f54f2e03b93c3006607ea9e4cf671dce0ae47c153c7a78a319c1388c78a78b318c6cd82751b5d4f0e0188078a783191402d824ca76f1d4c1fa53a5a74a097c12e8e5aa74b3db413a8e4c86270c4c1cf51e780a2479a9cfc3b5045e059c192538b85ea1bb41a0531d8cf21d12062c0c518360d8c98e538980620a92924c27f059a43cc06986792492174a9b8c247059d4d2e1e783f0a64b0154912531d818a306c3ae80c50102)) (q (ReplayFast.packedGroup 6 0x56ae8da87c4ab53329496b91309af31794acf8d791bba568eacf82210c4638bcacccd8d04b236ba6bcc5e504e609846bc91bb1afd35e611086231c5e35e28b8c2210bca31ac3118c519c5e317cacf959918f1179620487310aea0e742b583910ac60e5c11085e51c5e45c4628806106913146ad1844d04421794717844918a2569e62f959984b6318a628c221081238bc1cd8575072e15c401a9501047631440e291df0272008498c8091023e369c12d8d8698a336ac12d8d888f8b477c0e783288bcb568c22680458c4218742f3860707fe0e441cb832f24aa0114030806300ae317c63a8c7b19023144317959918fe194c15c85e519061c2c19f45e584361ad42f287c504855696204839b0aea0e241108cb100fa02441558021249a08daad1d59f1a8156861cd8575072e15c408f812101220084a828139038a384aacfc2210c2e51e236fc6530dbd38be398872f081238baacec8690cc549e601f9278ab3710fc20d483f80860e6c1c4883eab331cc41cd83910e5a18fc94482cd0d2120fe41f8913055551e6398872f081251e2acbc447089a3742acac43f1a6137566ea8443089237426eacde7087e3752ac9cded087e3762ac8c1bf2321563e398872f0442101c3118600ab1b18b43178d82ab1737c46ee844118f1562634d958b09961314ac4558bab16132c26280cd1c52563426584c5019a3b0426584c5019a096c75f558d899613140668ec129fe099c75e54ff80aa53faac5c4cb098a03347608273098a132c34d9589819a3b2a991c74b2645561e3ae83632419501e1d981fa9dc71604771850c9ea3506413682611ea11ef62ce83c722ba1a0c3de94069007051440193f0ab0b132433a86acab070f042c89158ab03036425d94f4aaff168c1e78212a89f0c74a27450f80a600cc287557d872a0e3c19f51e18e0e1c047e6486784a2403a016c46b005a219c8f04e099c124282abdc2e507c555e644c9322aaef466419f557587665332ab9c5670b8d21be2c7886eaae31604282556f80aa0932a23c011288d55b60f9956ba1fe16c2ab4c57d22e6171aab3d1e30b6137d61e78df48ba315542e8556583c6471c5be5461a8c20faa3a0c3db0e81558e1158f58aac318ec219555f81c64b52aaec3ab03e9555e02d8d8e841b0f241065531aa6211342239030a7170d649c54cd383ca334aa7cc3a72aad4f7e1d993dea217054c885468f850e1a3a94dc3c7253514ce0308532870f0e6404a865f070e0aaa3fed4290ff9225e1e48896a5eb0ee497a4c9d875a327297fc58f25fe16ca759ce9708923aca785c3270a060c92580cb011e023c2c15a8f02960353e4580900aaab70eb40fb555983364742aabc3ad16f155562a69110a58b0d9496253d9801e0014067524d82a24932808d3d92022096474453d984de4f62803ce7d200e097481155538b1e16442c58b48aaa340cc74084412075553e2c7859113e553161e08b7ca2df0f048b750c981ae432275dc84d0b6938be3238600821316443d48795216e213410581090b690436a62810d1c5e042c75d5217807a109a088c3c919c1041690b81051c5e04447775531a06e110481f4e8f9d1e411c74182752051189636a86249b17362c212462584621892845d08b2a6155362c79158aa970e9c8ac55319d2e54c4759554980c20842aa3ce851cfa10fc73f55458bce4442aa1c56f0ac21422a70c3ad03e92266a70889890df21bc2da52ffa5fe212a5afc2e305d22d7aaa0c38b217954fe8aa83eaaa7b11ac7635533826a05c27f0c2212a6538761da82a71c3a0aaa187cfe1061e36bc631953b84c235e29e3c3c319c14f169e393c49ad70edc6b542f789be0bda8c3c06b03753dfe7278f7f04c23d9a17cc2f9230d41d622690749a7f079c69f553982e20caa9e3d3c704de09cc6e45537a89a0a92a9ace0f07d954361d381f6a117543483e8441211554ce11282a6aa6310fc750550d888e113483654f1a9e20baca86552fa0523a0c1348fecaa5b506c8c6524d89c64932a95c525065548969129266a0cf44c4211914f0c3e0caa747ce8f04de09c47594e8f9d1e09cc83350099d02097480446138c26185c19355298c2a10a2a93d0b92825362e0218d8aaa4b0eb41728c9c9177163c45d5523876e46fc19483270442383aa90c5850911547e08393d2aa3b0f147fa551b9cae3eec1368f58aa3327a44eb8cb313dd545e04e8a9caa2b16443bd8206aa27109c0058600aa232c146598aa2a41302dc01042f785ee4822926c2f724991dce2f38772853b164414e8206aa1f512c0644105a42e04140848e56aa1b27a417294f0a30f1b448c34d85876a36126e9c0391ba5542e3ca8cb2974b0f145d255098016033aa83c61b084554160198dd300f9540e0c693d0821b04140808e28820f0e9c1d28aba81ff04340838ec701fe395a083c103020e38a2a80c05729ff00d403d54498f6a0822086ceef1d76043471752179dce51247bd4ff58b220a74104431787823802187c317061d3f9e39682f5242d39de0e9831b03b139ae7358ff51fce09541368e769feb39ac13a825f1ced3f9e73482611fc539ae7358fe704a209a473b4fe7a02a094c7484e6b9fea3f9c12e8e6a9b170ed401e80411b1553f602c805b27a1539e1288f5296a7539c5a950e5876e07946ded0e51b7a0e7aa7dc05702553dbe15b82b31edd) (q (ReplayFast.packedGroup 6 0xb40128c7918fe31ac301846505724844431886110fa31d4ace85df2b4e18fc03191110a2214a43708c82857331e4317862b18be320c19a93c48437046c044918900ee00840a783ec8397197c33c9421005b071c0128d3505e6197c016821b039637c46ee8c790c1634746588dc90bb9072eacf8c6f25161a6c0e580451bed086e0168d3505e6071c01287310e5e158c2b88221063637446f883ff0c16185c1919273057233a42868dfb083613ac3fc821b134e180210dc6270c6e18e431e8df71bfa360c32986b504361d92191c1c71b7e071c1378da2863700b4acf8daf04b246ec6c6402d805a34d4191831a8547014c151431b8c96071c18d8d310bba4f1218dc31b0bba318c8dd88748bbb45dc6a5431b85e6180c0e3802518de0c6c88188630c9a18acac683351bf90c8e0e38ccf23760b5e139953a805b00b468e42b98e5e188419185dc808b00d433c8025073615ac1c894ff1b5a01ec6c18cc705ae014c15c8a07042e036458b402d9a6a0bcc32f85e5005a00d402b9501023e072cad29545047500b6016827318d500b669a85e50c520bcc3018025005a33041398c4f289e320440080250836314c0228d869983192c9e245e5838e34c218dc1c71ba20bcc32f802507f237ec20d8ce903920c6c2f2929c85e7071c0128cc11ba237cc30e8da30d4237c46768c6f006a08f417f82711b7e0fe418d8dfb05e633a2676c6a11be2333e1398da299830884204959f1982386c30e8e2f1b5e363412c8c79006a015ca8095a1047933068dd8d1d10eb096c68a45dd8e2a21d2179c60708360bcc88185dd241d325664c825b192932f66678cc104b632f243cc051006a158c08d9189219a530243ac31d27ea1b6a3ffcd7f04b6367a0e3c1c71b7609861308d208d8f16c4425862da2125282130c2711a39071e0e38d510e1609822f2c1cb00fd09862f28e130c5a384c6d38dd9004a158c2b8803507f2141470b826119da14c418d81c92961098630386c6838f34f46838d290e2a179467c81c704c2139c93c8d4d09d63362130c7ff0bca33e492f87150c6a0982363c8010835098601283330d8e32041308d968d8f181c35a864d10c621d436347ff8bca33e40e3925f0e2a388463c860f0d6a37543ff88790d8e139c275927919e1375630780250836472467884e724f133e66a080250c6a181c326886122da013c67c4d078bca384c69e8d071b4f31d41398daa9a7b369c69e4dc9805a32a26d3cda71b75371624e87e29b7717946a04da79b4e181c31a85e5004a1934430916d009e4f1492f8cf89b4f17946ee8dbb04e2367a683c0351bb2181c31a80250ac615c41fc85051c2e19344318861220645b4acd804f19da341c18d95909b0f00fc9384ccb88aa48aa2f2c64f0c2e0094398872f0442263c30041cb87360e246654025839600943ef85250e26471469e4025804a17946bccd3118ae110469447c58aea158c24580a509111c4e1c48563072e15c436b87130a11072e0e58d408baf565c637843f18d5072e2f280251a62111c62b40258bca0e6c1c480350f8a0094a3382370fbe08f430e81cb1be23754ac985d700fe332e09082aa8baf01546c181cf04be36fa0e5c0250fbe00d4a3387c500aa17940e59171024201fc694843f1b5e384c0e78da6839737546c340258f8a01442f28025002a1cc43978221039637542eb8de7198e37c430b8d790c01175e3e285e5004a072c6ea80150e621cbc1108d870c2e193c30041cb8f8a01542078ca52262371403f81cb00a2014c2eb8cca839736240e781ca999701fc1c883971996073c19f45d78bae0094652958f2262371403f840f0932128c70686371a82097c6e445d78bca1f140128ca52b1e44c46e2807f00a2379c66385d71be235e631b8d789b8b0e6c1c492d69af3126c6fb4cd5892e3352012c5e507360e246bc807f024234c46e2843f1a52329401282aa907f20fc6524dc58bca1f14028805500a600541c887310e5e0e5c1108e031b8a333a701cd310e621cbc1108d410c2e180431b84a31a9535e61c887c500a6015400a85e50e621cbc1cb82211af2175c6f88dc58c2e180431c83488baf1f142f280551b06097c6df81cf0bad35e63e280551af210fc6e4834b04be072e1c483971b1235fc0e58dc49b930e241cb85d7039e072c6dd8dc5a36a0ca22ebc5e50ac615c4ac98dc50a4a0fe42eb4d798f8a014c02a8d791a8218e41c883970691369e6c682571b9135e61c8839b0f8a014402a82cd00e60054398872f0442180430b82311b5e43ac5a947c5806a17941cd838900fa35e420385ed047608f46d3860d05561f14ac986a11c251f1603e8389072e1f143888dc39a8256542038d289b4f0e241cb8ded1baa1f143888df11b0f377421e8e069af300d403d807d073615d41c483971af254146c38e032b561f7a6c3c575073600d403d8d792a0a005c03e85e507120e5c1108ded23be073c6c39319250a08da6c3c03500fa17942ba839b00f635e4a828ded039e07141c8809101ce45c49128d871a5210f46984d879b4e370c12b8d86aa0b183408f80909af300d403e83970ae208840108d791c0618348b89505031a04e2701c03500fa17942b185711bda1f7c40585249bdb37646f6843d1c0545c61cd8389046e08f430e82aa9af307148ef81388bcb17946948d7922e254041cd83892b51) (ReplayFast.packedGroup 6 0x543e2807d10ea0d94430823b004a01ec0ee860d023e1a6c011834710fa095c7c7487da03e128c78041dd801a00543e2807d107e21842f6823d0bea0d9443e843d004a102420381dd20c2490412b901a90fb17b400685f5004a00542038dd720ae490412b901890eb101c7ce886d087e3f12436c4091f592186204840710c221d481e4861801a00543e2807b0812101c81e886d023e1a6c78184a3209520fe2048fad080e20fc4308875a08e10fc81a4861907e101c43a886d001a00543e2807b080e183435084c905523b5481a8861209121d641f80150f8a21d430686a129ed21d6203886da08610f481a483f907e21b4350887490f30ec48eb486d880e3f1421f8f9c907f101c436883f1f8921b6436869b10eb003400a87c500fa101c43a843d06be21e243acf5904c60d7c830486d8f8a0054203883f10da21f430682a910e921f6356871910f210f47ac826320c121e67fd826320ad21d600680150f8a01ec08f88751ffe128c77e487590ea0a441478ede90eb003400a87c500fa10242179559129121b600680150f8a01ec20386ab20fa3ff484c860d09920a441548edd10c311ac4a2483f887e099c7fd441b883640d2400d1e309dd1ffe1d793b68ff3269c208899a8053169401447c58812101c3d8cf9d1f5a110472c4765935e23bc00f8015125a06ac0c18f0e8e2724b48ae895a8c530f6485e460f892e3f5a2e0c57d275d16f60f288fe85db102430785bd05da34e4696843d0a5116f62048d31087e10f40008d4085db18a4307840b081a16f417685bb0b8215e2176c4090e26000417645bd881610342de85c30af118a632685291f99183e2038d291f5234943148f9c800310240008fab0d4a3eda000c76507fa005400684410f623f0c7e68e6323c21c447ef8fdd0c1e1ad434d86a100f601f40e28fd91faa047c0d68f451df2013428c80008f631c5c3528fb88ecb101c7d486a51f351c4e21e8fac8ca7102420386531f32110c7cf4653887a11247d7464d8812101c7d4843d1f6d192e22693d48c8f0ebcac345298a5234cc69a86291f8517961e085e48c6f0f64109402988121034014462b813a4aca314c5c10b76436a313c7ad105e13ba310c84d0c15185e1d783f68c1716342d9460787860f9a2f2c35307cd177e64690da8bbb1ecc42045db8e5a168486d45298b8a354c2e285b90b7e355486d4465a022401a20dc44120790fe676d8f59051e410a1a3d24b0d420aa2191c4eb08360c24883431b87664ae2187c5a30b950bcea98954685db3f147dc84431f590b5e7d782671ef10ae624c8ef6838f0d7c0ea40638af61722022c043004a176c93f402d8fbe1b5c2924025804a00b469a4025907e0092016c02d004a1f7c65291310a4a018c1cd8389038e059402241c787120e5c36b832880c700942929131005a188c652839b071215c41fc8d8710b6073c022d2d700fd00b6012802d008a018cad180252b1e37c431e8da304b2360a031c045005a333c01287df008a08843118e2f0c96071a022c025005a188c1108c5118dd00b6012958f0c46101c398872f005a18f48bd8025194a12bc9199130805b0094ac78045005a329415c863700c6386a15cc02d004a329424b8e2500c719d489840458c9600943ef81c72b4d00b625780252b1e197c01682d7008a018c637802d05ae011463c8c6305da00b402280250c46101c398872f22f60ae2022c2d7004a329432f839b07120aacac7831b008a19041798df11b46096c6c142f3808a0094652865f07360e24155830f2b1e190416b8499197901160128ca50cbe0e6c1c482ab008a0bcc187c0250fbe010c20383970ae208841874045804a329432f839b07120aac18d80451bed0c6e0128ca52a0202f489840458cbe0094652839b07120114155430f80a2046c044918500ee44cc8a48dd3027101160128ca5226202f4a80804485af0094652865f07360e24155802d2b1e1f7cacf863705ae481c29280bd00fe059438942f38932335216bcc6f0573125c63f421b8f624a6a0e3c06707360e741c893c504e60c3a016c65f095e0094ac7802d2b3e018e31f86aa805b00b46a584971a6100b6012958f0c8218dc01640258bca46ec01285e52b3e00b616b9598804b00b425787c5038e00941cd83890442018c30b959f1ba231bc01a928b28ce0ae46f982ab08ca0bcc6fb887904350bce398872f0c6e260c30042b9838e567c6e88617005a12bc3e280250e621cbc3968221014a1a4c650869f1bee119c6ff89830c0218e44368dfc80c7018c2f2421b8936331a031c22100c60ae410d8c7b0c3a38bcad342ed84b6317a10dc21b1a8e1024398872f0442187471786010c7e36dc12d8d928437088410d8de10c3a38bc3ff421b804a18a401686070c9a218c881888d00ae00d420484af0f8a088410d80a50c3a38bc64a421b8712158c656821b0936334215cc063081200b425787c5004a1cc41cd872f0722088470d8ddd014a18746548e2f0c0236bc2338d8d0c7e387c16782b51761018e0318d411a5200d41c883970572015c1a3807d038a073c1a142b98572015c1108e2f0c42191c88891ed0ad615c419982ec857300b423280350cbe102425787c5004a1cc439782210d5618fc3008621057236246cb80570ac615c48ef8cdf0a1a47e215cc05704b6097c6cd8dab0397073c03e40638396))))) (q (q (q (ReplayFast.packedGroup 6 0x3d640f286771a6a3e6c7bd8fbd21b60a442c18945127e10444a34e2f8e924d22701c0a5133712cc4cd49759af653123c5c0291c2d1cee01489c0822341ec84484411d61012601489c11c0612bc33c81110091144e39586791096213444791090e761cdc1ba83c312de25d422a878b094901262c7872b0092029470184af0cf24f1c67085b512de24741ba884b109a223c884873708aa12a425287dd01a6144ca3a89749c4b3fcc801825b1fd138862c78736932326440f14e038052012470b48a9805217ec2fa8690809300a44c786970d361a7425780a50bf617d4204840711524b6c58b88ef0d22175c03783cd009244347018e1393362704486894f0b1e31e6ab58cb291530294179c5ad0999029601485fb0bea17b42048015001a101c05288a909921a6c34b86911c2e263c463807b05e60b9c4a783b104fe561c11e82a6915322a401480a51c2e1d247098015001a102c203898f03ba2704486858f25b623bc03e806f116216c474a86930e2221349fc848d1d5a1e544d3809309d607ca454c029014a385c1b4c7490bf617d418d8690814b384c205840706d222a42c28e212a42122c34a9045212e099c0528f5886d3384c01486790816101c4e0858f1c42243467085b506d20f24426892d0f2a07dc0fa8093091615742c090c718f13886709869d1c41381e74e8e071d4d388648d898e9c3f034c965462981da18a270dc0ed2179385e4e0874b12f9384e25b898e9c1b024c0944cdf8816101c66f4e07887e3ae26fec4071bfa266a164c3b11a660b22701c27f0bea17b400a800d07620aac153811d24820b326ffc3bf07d137f67cd953d1f7937de97f935b1bed0b2644682c921d9370e2048dc2992f10242038c969bf705149ee45d78bae562a6fbc3c3123924ce2c78591126537ce425888f125a4d6c4e04df1804a0e6c1c482a69baf437c1054cdf8b0a337a6e8c0291375369e076920a9b3f31e48504d39a98a42e49e94ccb8ca610242038f9b1f5610fc7dd4ca1874e560a63fd56b28b52496486945b12d123d647a89749237101c63f8fa8922f0ee469c48a187a2228247ac42f12d922c6204840711623aac21f88d3888e3a52450c75326bd1d9620484071f563e6c2208e5689ff036478440299b3e13fc450802911ea1634469876491eb13fc65048d389fe005400d80f3125a263c204842f1dda036446348c189a2332a458c409080e41ac32590849153102c203869b0d265482450c4ff1b3e005400d87cd01e6230445088a92672245c06d82e31dcd22863e6801b002a03cc690801f035610244588183114203643768eed0a323bda458c4091e723b8425180d901c63d0434688b0918313fc3e6858d1b3e34843b2c8c1124a12ec389c0d90782363410544ff8e9e37946e8890d0e2623bc6e887131a4213fc9f08764900f4fc40a287a28ecb269c0a2876489ff1c4c6908dd10e9e007c00a858d18a2369c4c787150e221bfc36b84ff096e21240d588070992375c48d88f51b26234a403c409080e3eac79d8f8d1f763e6c7e08f1b025e06c44034da79ba2263c486874f0e2634846cf858d096e16c4425884d22121e54850813b1b06375c4d7899b125a10bc22a8da701a11c4e389855318a11c4e014874f135e269c4c7858b085e134425b85b1109642dc419851b0dba21243ce87129ba337446f880298a9a00a26f8ccc11bcf33b43fc4de18b62377640c88508ff3102420389af131e10bc3fc8f989ba334843a78dd12699375e2c88dd6911708ac4454dd18b5237446cf4dd9885e12926ebc99b11de12cc6cf89af1bab3634a624dd199da24b44cd8589096616c442590b71b9b23bca6289ae99a30f6c6684dc985ca504a6dfd15507cd36ee25985b4992f325c62a4db78b6243fc9f84db5a14223bc0a189689b5f154c0ee92db12d9369e33c84a49b470f748af4d9f92fa0d74a07897c9b3736348ae4d978eae0f44346879d19a20b4419a8385276d24de17382e1126d328600d8ca09b2716c487f81e29b1b1ed42d84d898766475a6c3c3d706ba1bb4a3b92cc9b07101c20685810a1935fe1e295649aa31d5c1e893508fff0d543ff4d4da2ba115407184b325a9352e01292409a8f1b7469ec3d50326499a686c6d70aa6343269cc0b921c533060af8553198132862d48ca092931024206854d0b4e2522698c3bf07c534b611582e51fd5349603781bc9a431d3c8fa4d159caa394c21f8e5a99ab007c00683b919a9344e16d8d0784fa33e60718db499db102c20385850992337e05d848a99ab02e4a6f817503f5334634682d286c70ebc1b1934a999f166c0f084d11a265312663c5850176080a660c407081a532a641c3af190532f62c2936698bb0bd41eb8c5c99631e549634ca98882396a650cc4d07ba35f264ac7ab03e9320e17a8355065118863ca862099030f3c9a84c7f88123edc000843f1fa5264687f85b691ff23fc4c180a1127d238e4c8814511c531ee426881508d931e64d3814511dd31d63a492da98df0f5c9c54c6b898216d2631c6dd18bf163c9914c53828a55b24add29b12b5225e22a84b5112d31460ee898e989f099c127901c962f0054006807c940f0f3c9404949832a14e2446c3cd1b9921f61f08f7890eb3e241f08f7690db168c430c57f0b9520fe1ec93a08f8b25bc2088972868f15741f641dd90da17b4006883f047a) (ReplayFast.packedGroup 6 0x15742a0862902f6427c496440b931e0bb44dd81dd0ca6155c00f8ced13361f140008dc30c0e1c6c2c785af1096223c99186dd03ca102c2919258803f007c486465385da26ec01480a31c2e263c303898f03ba151446785830872101c206870f0a1a04ec3fc82ed1376263c0ee87170ca616dc42787a511de01bc0de88db869e25a2467c01f131e0774051840911f6241c46786070e3610bc1a98f8a803f0bb44dd8029131e07740f6801f0a8a22c43e286070b661c3c38b884b109a332c329888f0f2a1fe485083a7027607dc6c180931c2636d435192510c991f1601480a31c2d007e0f6898f0146102400f800d080e05c44d988db12e6051478b8f190f8a10f42648f1a93670bb44dd80290146385c176898f03ba26ec30387170ca616dc42687951b3d1fe6051897c85db028c4be898f03ba15242a782ed0ff226cc2dc8ccb0e3a102400a800d080e01f443a8765089610f472a49b385da1d2499547f98afa1fe248dc5a10e7d19364ad89c08c0f193448d4487874e181a1f8c3f10092121a4cac5630ad617324b6c0d312d9260e0348116926f0f2c49b496f879a43ca4b6cf6f2791028e051895d8eba52da4a7c0b9054902962c78c6a8147029447f92e9014612bc47788c7121a253c9c2809b12a71ebc3c993ac814b23fc05184af014a26ec01484c91c2524f61d693f0926f0d5493348ff87664b4a471c3c916f9215600a800d00f1177e42a85df04c6099c12790148bbf177c128900c916b1d749ef48b18b1e162c4d945d7a9164312243c8b51f7e128c77743f1809222d424b84991de908ee069938e814702944dd80490bda0054006898f03ba028c3a492db0d5e23bc38e823b00fa01bc25b8409080e554447f8f5881470124471898f014a26ec25b80a2822351dc91740a38cbe025408880a51376028c1f885d70126121c86d8589129e24341d685af109a1e540fb45d7822202944dd80a30816101c24585810b1a16bc4268795129e24344d383ad27e24ba44774111931e077405185850766337c08885d71162231a2ebc0150bad22c605289bb09861d240ee8409080e22c438e9551241a24da088c0a3131e102c203952119be0ecc2c281dd014a26ec00a83ed23aa12dc204840711621a7c088491d876648ba051c0490146238a47fc2631d19238e3ae86ac8bb71d7490e43f187e231422ebd1d507d90fc61c4839107e21c6c1fb40a58ebe029462885bf0bb51706221844f1d25029662885d70b72132c2e0801b001a131406488e3095e155458b80a50bf623fa45ac04908123eac776849b1f65175e02485d718a117ee20484071af2325c86d45f598a2007c00685550a9e05c22e0c1e50b82436c62885b90bb701242ebc6af0e3a02022e0c3b307220fda1b4c75b0b99012602489bb18a215243ad83690812007c00a88ef131e26bc2e085a3125a06ac2fd45c1931e01244dd85c10afe079486d85cd009226ec2048015001a101c34d84cb00f2175a2e0c049137631442aa891d116a01244dd84c50b8219d448694f9080e102c2be848b287a197c04a85db0bea3144480897d11de269c49693f10f5242dc2a48dcc923b22d402489bb098a170434a929e9203153c62845fb830610bc79c45f5809226ec2fd85f5255e1a42471c0150046436c1c4839b1173009415248b5809226ec62885490a9e1fe2454d3e1081224044ca898311c610bc78c46779fc63fac12c8e688bbf401412a902a8a27166ca5a915c86d30124188c9bb0593155462841c985da22e2052cc511d8e16fc2dc8c890bbd012605281c900921e2c33c873b1c060b242c789450b6a24744b7884b0a2651d488480d329110b264a288b480931d7496d8048858f52d46bb4049805217ec2fa869105920f3c0e48e03009202942fd85ed058e0c4434a94810ced0c4600d800d019237f2163c2c9079e079c0e480a5003e003400d83b3243a4a1c34a836901963674a03855d0ac6160c85e8175058e0c421b4c3cf03ce17b40068df104fe0a9c6b8823c85930b24701873b0b1e00a433c893c8593380c39d858f059200a41b442cb87661d2495c42c98e920b2c47741c98e76163c70181c905921e2c3a488ef1c5e0b2e4868d93257a25a2164ce030e7619e416488a9123a0f641658e1a923b251467083c912390b2601485fb0bea1a44164893f8eba0c6a49ecdf30b690b2633c873b1c0602944a2893d009200a42fd85f5001a006c67083c9125a1a4469a80ed025204ac16480ce927b0294701873b0b1e19e467085b507920f1c289891d12a623d607694748597380c39d858f014a19e42d7884b0a26223c2d38df68393380c39d8679128a17d42fd80290d22072416580ed01a6380c39d8049014a19e449f93550bda00347bd893d11e924fe2c7891d12de174c22a92d4927b093c1318367202523d611e8f58839317d42fd80290d22380c39d8049014a19e420381c9077a0f347cd894519c21f143a48dae839302942fa85fb00521a4402481290256380c39d86790bda003400d88f51d2a08ec067893f1eb2157486681c9128a2574115893c839348040e492868f8b1f144b64e95928e25144b6854d03b923d60528029009204a49d48e030b5a16ac47a893e928f0d6c87648f58bea17ec0148691009204ac701873b0cf2102469a8fab059223d44a2c74b278d24fe2fd85ed001a101c00d823b019e)) (q (ReplayFast.packedGroup 6 0x36d600780050191105e20b82089b67343489892c49b5f0bd49944dad8b22364a688c00f000a34426d5c2f506ae0ca258bc5a3162d36a61df82db29b9367e1e082e31c0a43226c2c3d910e512ae2c984b9085e12aa6c1cde90f5135e66bb84bb261135ce26185b69ae3060c7fa4d6f85c63fba6afc3d901da083a6adc3d9199534d62bf933a9a3b1d442aa8c969a23168c4a480e904213416a3887b50d7134069c68116912f078444b4cf581ca0002677d0bd279e241a676c4e3033e14ea673c017002226a224ac72b092a125c3ee88930e6d338e3a5840a99331d2c64c4cdf86ca075264ac42f0a391d0e2d0875907a21d0a623c3a7192a121a282c509188e14123d3c1bd0f4e0f9a10ac5a30429336e3418ce08c6718cc3f54cd58b4a1cfa665c5a310e600041094cc1878232d6a088208995b557c8ae4c99878622ea64bc57f26b1324e0c183fa99231bcc0cd93d69913022401c8000990b42f463ec381040131b62f8835905ea17cc2f388da98d71bb463e4c6780ba44b262dc48d19463d62628c4d10b1614725c3c3970712009419286da962f15f426385cc938306340cb85f486331644a2485b0809f013c28c83188003000485f49bb800237d24d9c0012a2526be000953493530004a9149a7800236124cfc001237d266e00094d6931f00046de4987800243924bec0011ba525ce0008e0e92d30004a29495b8002507a4a4c001229124e600094228def000437b49338002376a496c0011b5124960008de2921b000486546f580021bd23e7c0010f9d241e0008c928ffb00043fe478780021e1a480c001190923ee0008b868eff00043bf48ef800231b2470c001264d236e0008d04919f000467748c780023402458c001276922a60009118913f00049df48878002446a438c001263121560008ce6902f00048fe47f98002460a300c0010c01008600080208f171694375873e8ecb047c6d6473b86b244da244c4fd038248a2183c00110ca00dc90f4261806e10920dfc1bf0eca09820dfcd411aaa06fc38b87651b5600941838c6704c6316a183c02504ca09bc6af41bf9a821d946aa802507120e5c0df870d064d06fe6aa87651a821fe438b80530e1a0e242b18571060e185401b9207085214240df80790fb24682183c00107121cbc18380250e620e6c2ba85630d3e1a94328864f054e12243c5850f0c021cec1f680192a111fe66aa87650e021fe2183c71705fe1c3418380330712158c2b887010ff2014c0df8133234201e40ba87d9240e14123fcc39707220d0a183c025060e357c6b9830919b51e2e5b1893928f237b2183ccf5060e0c2c671473b804a1cec6ad8c99052a36ca3b2c7651a391cee012878b0e7635ba3c5c291051e32b23b2c7651a82099c0128d108ecb1c646aa473b8526324239cc5570e2a143235cc4bb214504261e083a703ee1e5408491cc8c9b0d3c69c41f3828a07ca303c00107a609fc17a87e71dfe07ac1c3944b004253f4a3645fb80863294928923e8beb000405592088bdb000405988868b7b3cd472881af1e29050600081410045154600488708a531ae4a48449d9efe127472d82591ed91276139825b1c990216a2d8b0a80530d3417283ea800302144dd80290001102609d90a0880f4a6c85a915c85930d5c92c423f86960b0a051c2eb07d5012628b800d894248b2000c00d125a1fe44e0808513760124425888f00021d2c326835f0585012604289bb0ff227043a5800d126616ca00dc2e928250036000800d003626ec2a88c5080371fe400d800d0b5a374400080a3080e385c4e086051a1a0d344b4401b921a0b24006c01b001900561ea819306ae499a006c001001a252404289bb03260f540518e171382269c45887f90b660d7c425884d111e1e5499186dd24ce2492006c0010146102404289bb005225240068e17135e269c7d6800100522524458804909a23f2469d8d37093a48b2006c0011292379c04289bb0052028c70b898f0c0e1c6c38b8ccb0e1e14a42f68015001a1334854823f00f646a2294c085000248d48669357196a15741c590bd023a13321f8c0ed27510c4641788168593330400041c98b2a1cac26885af1096223c41987390e6e146c1ba8dc48037006c00040858592000200dc0290621000605181c900021e2c4dd400180020054006801b0ac615ac03c85fb131d006e6288001002a003400d80850af615f42df857f0a92263c03c88a909621d9200dcc510002005400d85b90b4603cc1f840858002436c0f28855120217ec2fa89870b7a021447041c98e7626ec6288529113e1cec4dd80010391227e25c898e8e77028c4be873b0002231c17588ef1a121f163f9881b18e11b7e1e182ec8ca7212c319c88f253518166389155090d148e90a884c881b03b41ec911688170e8c1a783e687fb0d648f742ed8d064bfa0eec3d92555007e9c391a3056e4bfa000c7f9131e0bb44dd81dd0ca6155c00f8ced13361f142888029009210241fe84070816227c4d4899f0822181c0008f991f463e6c381870f1f3e18cc3518fa71f4a18147d086b50dbd102e47782ed13761f1400f8ced1336163c2d7884b111e1034205895a881b0bb44dd801f19da266c3e2858f0b5e215c3fa83c319aa46b446d83e68817263c17689bb03ba194c2ab801f19da266c3e2858f0b5e212c44793230dba42dc204840d0816) (q (ReplayFast.packedGroup 6 0x358a3b5c2db0ed50c061d6830091b70f4c46d493987a624e26c5d5071b1526be1db89ae9ce3164c8774e5f813e4c123e7c3590f9d38961e390c29017154c4054e1f86ca4b7a6f4c35d213524961cd89248deb1d3c37a4dbf909642dca3d4d5585fa1b0a67ac2c30fd526f61e0801a93670f443a9915e92df470467a920a92a309fc6ab494fa58a3294686493b9b7e16ca2fbc227044617da484cde9109522ae3b0921c8f0702f43c1404b91562574025869592f20b7c4ab404b921225e4455822312de012c34a8df092232444005801300ee384a488c2230016004c110825704c609bc03b8e648d2b1a546aa490991560bac4618225044224d448883a7121124464d989290f7a24444de49358772253a488c2230442387c71283810696095c1318fe10bbe1a7c7f448ab82de24ec4cb82df115624d44d987bd122225441e98e1e9c4b38949e94e1f8446089416782cd0cf2387a71bc5d3056e4d6a4b6c96d27923bd415a8ee48bdf088c2f78e37201e09548284e37849e099c8104e138446088433b824f04ca39c2704c795109a1ae2700c3a70782164465083e9020638023dec223044a1ef2701c2e925b9012e1e6804a9bef0e9c7044de789763fba635c2dd01b6210a4d1c3c3134526ae1d587c093471d2caa6499785d60b9c49d494389ca4a8a464c4f322f122b634b82d0914b0d7ca2f47bd87b637da2fbd4bf06be0d0207ac795109a3162079c74f1091031e07a80f3018e0f7c2fb8e030702379a128c755109103d61ef83590bed03ce063854b01ea031c1ef85f706ca08842a5859f12120894972875b0b9e172c63b8e130abe513429b86dd0dd6265c86e8013003203cca2689a30f7a250c12847bd914a23243de88ac9287026c04e89429347088c16849978446088434d85de81eb065497280f492970cb438a83248dff1c2c37f832a925f43dc0dc40c7818e23ae3a88c6a818f031c497835311d524be063890904420f7c2fb92c506960e9c1118227135626f44d18595078613449678929129624bc1c0833f02f60fea497c3c30e560f7c2fb83a703be089c1108325027607d43d490b7111e1f8c10584a10e79031e48480c7259e24bc1ef85f706ca0e9c4d589bd125216544a5899702f60d941118227232e1ef44ab4997841242dc3f5931b07c60bac461494b8b2a088c11382210dba0d141a0817b0702082419287b702765162063c3df0bee088c11383591c060e0419f801d002606ac1ef85f71c060ed44a5890907be17dc70183b5001600644cb80c71c060ed400580191c6e033c7614997813602844618e37132d39362d093749c4b1fac85b888f1c4938de2d1800b003a0884263857d162e172438d854f0e1e54e26fac75b18ed37ce6fa8ecd1be63af41488ec09c5f0b6c1f14e258ba650c49ad4ded82f614724d9c223044a0f643d8498b8e9626f24b2c09b03e125863f9881b0d71237639a82c090cf088c1108ff310ce40ba0b7c3cb02dd0fbe2c890c882df05bc1f7800b002601f21f7d18f25a20fbc96d416f8eba4b441d983af02de4b6c4b28909028623aa0b7c00b003a4b6c0b7894b044608844b2822b1e4e3c9412c8e368f6303b416645fda4323f922f7c22304423892275cff7205a0a3c76b42539cf6094c802404b844a089c1d88fe100960e7a064c5f70192002c00e85fd09d615fc900931f02e913ae2fb85fd0192002c00e816f0bde13ac47545ef8ebe17bc005857b0a9e4ad42e78567098e17fe213850689d70074005816f0bde17fc36d898b0bde002c009806f00fa10a427545fd8bee1d7c06485ef0016004c00e85ff00f21ec42a786db02ea10a44c584eb0bfa230a3d8c5ef0016173c2628e13084e1ec44c545f78bee230c46e931f019225944758909028637b44d148dd8192002c00e92e50a9e05d465e899712ca032447585ef001610ac4d181471e2e10444c543e5a1560f922fbc5ef001603242fb854f085200740ba85ff0db603f40098079131613ac2fec06b11d513ae1108e531c6a469c72f84eb12c117de07e800b002601e43ad85fd0bee17bc2ff85cf098a384c4d987b111ba25ac17590f081eb168c009801922d2084c1ec80f482ef3e8c7cc80cb89463baa064c35f0196155472687490b9e38bc07e800b002600640bb830f098a03cc03d80c9021905de2aa8e2f01fa002c009817700f6076a065ce2f01fa004c00c8e4d0e9215542bf830f01e6173c111800b0442131403d8e690d42043406583b91fc139363ad8e4c9cd33d44a0c8f6d04a63d72726c22304423d947b9824f1f0d22261118227111105de005801d02ed38be98d88c282ef15ec2bf81769c3715ec99d4e178ea2368a709c5f7002644aa497c3c1078624ba6f6c8eb12122594a2d87ad0f4a37b4692898a9983165c0c18cc09c1f066c8e9437987560de2702c5a52909380e005801d044e088419383250dae05c26f3c223044e1bcc1a040c7818e3b0a6edcddb1bcd094611182211d7a3afc1288ec29bfb0f04a6940f985ba03e26fbc68d059d37d66f98f5f051e3e026f9c29505263d4a6f6c8eb12ca0d3c4bc4de7844608846f1cf551ed2093c7ba4ddb84460884a738f669ba7027c04e8abc9ba337447238f49036a3c426e8cdd11c7606cc7964dd1836206bc7464dcd85a623ec1664dc5822e4e342da4dc3896627ba512c0c5144936f616994291265) (ReplayFast.packedGroup 6 0x1ee43ba8be099130b8c9784c6d828a13ba627c59717c220ec3df81e112fa0ddc5be4be1880a10040c1851c97bf12bc2e74ae78b4e4bb2542c06906a206f2539c0db077e12ec2c691590d720dac99f884a947f16343f9881b0b6117f662785fc944b28844e0c2e1175926ee0628a32807709fc1c182fb054e438c01d8020936f26dc8408441212126de226844720e526be85b888f1c6d26a6052899ba1fe26aa4cbc2e11acd25f620184050fb925e61d1814312e74bec0f8496f88aa082c3db87bb102a1e4c3bb846f02261104253496b8bda484c0484969829e17b24adc5a312af1ef4109447b88f6541a4a4c3c70976336a49cc67521f124ce171915892530e944d1491b944a2f82488c03f28cd24361dc8200920f03b416847518ea2246a187c555061d24064808907147e052c54249078286051c5734901959a29cc0a28bde868f046c9e1400b80160d1a477c00b1dc123860058ebc91b7002c4b748d980163222467c00b1a21231e00589c09187002c6ad48b38016332a458c00b18d922a60058cee860f002c18346078016181a2f6c00b0bd917d600585f48003002c000489f801626ea444c00b135d221e005899a90e3002c4be4867801625ca3e7c00b12d11ef6005895a8f0f002c4a44719801624e237bc00b0ded1bf600589328deb002c486469580161bd233bc00b0f9d180600589068bef002c3c345ef80162402218c00b11c1094e00588da849f002c46742278016231a038c00b00e1089600588b08447002c45442218016227a0b8c00b110d05be00588708193002c477404b80161802010c02100170324005804b1bb5002e44482230442177c380800a8097002c3a4804b0d2a0a2c0b740c98016088c110871922d5031e0fd81fd070200762ae821280331a0c683401386a65492005c00b296e05ba005c2230442007400580130032095c1318fe88033088c1108ff9049e405a009c01304460884005801d0032031c46c817112d6094c037825704c63992063c01d0016004c98d8019044a08844598997122203249b690af076a19d4a9b4019844608841f08de2802700744bc82e505be012c2188956801725e4113801d0446088417582e5009610c406480c70016230c2658ead22d5002e00582250026006439683db130d10c63de8676844f1a5400ecddb003a0d64064401d9bb6007411382230026088400c853127d219dc49487bd01f610c4071895682e3002c009807d263601ea00ec5ef10ce17dc11385ef044608842ef800b003a168c37e92b102e226a443646fd936e25e22f7cde506b2032433b8f030bdd089e78482270bef17dc33b422781920d640648223044e08842ef832506560e0437e83409e1317bc4338f038e3a4132780c3a313453bde1e390c08bef0f5c2fb4ead8cee1c742e749a98016004c00c80c90e221c744d44e61876e1f62709c1c110b926de064936d018d17de8fa86ed1bca17da14dc0a1053632ca157c2af03f519de33b89b68ecb223c85b859d0eca08226a7c42f1ca9262e8bc85788f43168c26283688ecb4c346434677931625e2129c223044219dc7098252868f25a41a34763994a00fc285460f98721f0457f43478b06221c85d433b8e9628d219bc75b25750c8e19d8337073d0ae61108021050a1fe4929824c839704bc026876280870d1c109402f805e3f4402187a11cc1010e0178fd100863c447b1404380863dc402a802f1fa200d47c281cb1f95010e0178fd104b63e12017cd4f1ee2183c7e5871d1d5a39847e5925f1e861d94790812f00863e9c01782b91f2a06c41918f008ecb353c7b892731e4e3e1215ccfcb1d5a398415c8f63006a1d947da80570c76555403e47659d5a398415c8f63006a010c7d3843d1f821a6c3b28ef69d5b353c75642b99a9e0ae277bcf251ded353e7818d4f1e1239826a7cd4f1ac63d8c7ca82631f093c461338f849e133e541378f848f4309cc7c2460f9e123d8a15ccf091ee1010e7c28fcb0c1e3bdc3d080511e223d8c02182b91fa2072e13881ca8f431e84730460f8c1e3d8c788c2b904ce3f42307c6230086353c3d08e611e220154022860f1a953c4615c8fd104b63dc23d0c2b904e63f42307cfb50c823c9215ccf8505723ed43d08e6124de3c4215cc60f1dee0ae479a8fc08573183c15c4e9580863a5279ac69b1e4b128c7eb460f8c1e014402d8e611d5b3dc412c8f848c1f183c7b180431f963e146a78ead1ee2095c12c8f249e4f095c7ca4f259cc2072e0e58f949e2309647b8460f9f0a183c7e082651cc200dc3b2460f9e123dc47c282651cc21e84918860f1f693c261278f849e071c747e54f018e223f6a77ec6e705fa0d0a77ac00522593bbe045847522993bae262919298fb0844107855d18f911e6213842908f211cc2798578831304bc0d881889dcb00d49304ee183d221c41c34edf8e962a0276ec0f503c53b6e13f8cd09daf0aa476ac7df09193b361d391569d7f1a2489f4ebd8e9e154c88e835f0dda1a1434489690e4524e61ac89389d7331a497a4c6b897631aa5c3c72f170d19361d1864c99030ebc6404d8783ce433a3a9c7531b0d180e30191ce8c9711243254ceb8b2233aa756c02524e93a5601292649d2700949214e0f86be383a151c033054533b62d38cec99cf00246734c5d86b23172106c59d041924961c689249ac70094925466f8cde)))) (q (q (ReplayFast.packedGroup 6 0xd842e888bf00f226c464b890486c301e44d685d1102626fc2cb81790f420ffc20284010e861b7428d8835105a313c47684ef06c2052c4b348138ba20fd43d0881307ea1e840bc84010806329c472957e902724c4406d153117a1d0a2e8c7a102f20ffc20288f70ba2077c315882b101a22dc27784ed02f604ec0a586c52afe320c48c480d91ee165439581790ba2077c4be87b70c561ea445f87a107922df440688df28b64d1c4af480d8ba20f2447b85950e5605e40ef897d0f6e2df4315882b101a07b41fa87a107fe10142008451116e224c277806702f61b7409d88d706ce07422e8c8f70b2a1cac45f87a1102620c441b8205119a13142e8483791fa1e8420188f31246329c58b883901a6228c3bb8e709063204c2be88bf07ea1e840bc83ff080a22ac900933d0276258c48f88a711ce13bc46888371061258e3d088130afa480409d88f702f20ffc20281e10c5620ac277481391ee0fd440949238f42101420088f31bda55fa409c7a107fe100c4cc890b252e22ac049892b08de07843158812924309f43eb4903a692242a47bc079135922fe3af87a087eb1e843af898d095e1e8448191d9137e12bc48185cd0b4622fc1fa48e78f420ecc94848bf8e5617342d185890f42174445f9349119b23cc46681e111ed22fe39587a103be224c12883cb06ba4b3436e817b28ed0fd625787a100f2248c25c84b1117e264c99e890507ea239a46bc7a102f223340a5893711ad240e2be84b11331239e2e888e6917b19e436e88bc91cb05ec06986ca8c571014201872b0b2a1f8a0bcc17911ca25c42a788e502f218ac4bf8e1b12e1239631589a511ca26fa47bc18304a123962d092b4917b101420084030b2612949d1851a912710142008f248fcb16e42bf9201252e079439691531dde13d2315c7a10fca1d7c31585a311564ac4481462b8fca1d7c315934911e518ae3f2875f0c56224c9bd890291271d7c9a4462b895e0f24677862a8fcb1f9497387a08fcb1e840ef872b00f21f944d088e50b2a224c490957f02f60942449c5950792332c5be47e58ebe153c95885a31256173c25787e507923d0a187c75b061d071e09d81c687eb0f242ce81df0e56101420187dd0ab6336c44987b302f6078c4b183cb126e0d541d786dd07ea1d2464348b78e56165412840798a9201e2188c46f062213ba430d35b0936174a03cc0790f4305e44bd40798f42167c3a4886117be01e43a487e58b9e18ae26588c480f326cc3a488bd07fe100c07e862b194e327c069854300f20274237881d0f2e1ecc08993dd116e23b203cc0fd07fe100447e88cd00d601e2315c9bf0e5616643f2862b11e51f961ff84050806077c04e87e4917b167c3d087490b9615f44cc445788ae012a45bc8b700d6228c0a288bc916f23f40a289848f431d7c7e6462b879233ba128c40508023992031c54f00c505e612889990afa1e8431585490c5615540bc4859807a2162315c8b70eb618ac26285ce916f09442cf8df5133122be0df8578906f2044781462b87fe10047d68f9d0c4f10cc89685e7000a109a128c2510c56385c31587550c4e325c31585a10eaa4dcc313883680c3018489542518c5616843aa93730c4e09444578837a60e20da457c62b0c4e34d241bc915116e20dc79084bf19de23ca41bc915114e22bc2588f0884a318ac2d0875526e6189c128886d0dba4b249838989080a100420188b711ee228c2c981df0a3637ac41b48f788023c8447b82e3207922de45b8ead11f9262645f89891e422412315c62b0c4e3d143ad85cf095e132c77088ca9e8b189c1e19193095e132c7a188c4908b0d2c4224f4399de24aa770c931078233ba321c643065d18ae2d1862b0af6189c9b2462b8c4e3b847a1875b25ca18ac45b48c38772429c05683ed017e230a7a1cee10c4e1d6c972886d118a3c844854f35800a495203cce591f3a01e47d6462b8c4e21b42e788fd095e18aa770c9bf0786189c7708921130a3cd445e84bf19df03646774f35930a132c2588fb89dc326fc3958627080a100c79a8ee103c216743ee87b725ca51c44624ee191e63b8448f8f212636229a79ac92b137e1cac1ff8405080607842ce87e3105613bc09d862708ba0ffc42e927b1f39189e4758627137d24561df83c112293c9e16d83bf1e213c964be927c9dc323cc77088d09e4312fc3154f0387fe1004035845082f323b44d6817912553bd63ad8d108c4f153c313480fa4ba13ba313c5490c4e11743ad83ff08023edc77a8fa88c4f3c843a485550a9e189c4958f03118a132c68846279e421d242a785490aaa1cac22e83ff080a10042018627101e26344768f03135a25340358595214e114493d880d1a461f8a313c4af097e247c46f89851a22189c47e480f813e0ba4476898d00d60ffc200811908a2203c3c84f218aaa15244768179135901e601b805700f105e62cb8be102f253123d3c1470f4d3bd677a84249e230e9c1a791dd03c53c260718cee9e07242c4d2862711d93b8631389209d7b15fc1dc90a711b20fb2313c3ff080a051431393f29d5b12d431541a785ea069a662c2f506ae3312732c97d106a147271bc82d09dd378e49888ab121d376e3b094809ab715f43d04d118b4615fc2e6462b87fe100c31592be99df1004201859b224e082a3f2c7e508dd336e0f084050806156c3df82089997) (q (ReplayFast.packedGroup 6 0x1cac0ef922c80f312b44df80790e924ba445487b3003a23b40f192bd12cd22a600e836103be1014201872b0b1e156a03cc07912f5229e25b85b0895b1d2425648278e4219446aa804a8f7f1f3c390865128ca012a256c40108061bb49a68de5227e162433c892b0f3a25648ae80e3095901e61b0874b00f20d843df89ad0b160d8488e8679131a12dc4134801803a516c0a587ad105e2002311c55306ca343496286d70c461c8c2fb8db30d0a19bc652407980f226fa451c6ef0dca012a442c4c9025120f61ae918e902721dc85e480f877e32222bbc34f1bf912b689284ac83f307e40b4857711b2180402e8ae681831ef410740af815e030401045d187ba236a0ffc1ff26f20e0c1c080b3014e174229fccbd01761614a56814f0a7d031e06393a702b6053c43b4663896e16d22bbc5a709b6160c0f28211217a3214112839111090dd61dc92ea818f06549d093a7018e0e2c1c080e907da53ac2f6401d803a26b4485837510260d842c7872b0aee24ac40983610e56222c3a489028aef0ffc2d383cf107a139c50382130276269446c880f21fa453c69143758aee204c1b0858f0e5625ec476874b06ea198c128892b12ce0d2c0d3480187fe1014277457790021d242bb92db12f5200600e881306c215dc39589ad111624ac64f897a8aef204c1b0874b0b1e1cac485801d135a20041ba825112560d2c2bb48018e96163c09d815f134a0ffc20288010b65227e3ae910c907b169c1ff8401140e0f3ca0380890426227c01e8f9d0a563e62409c01d137e204c41e488b880a100c0f08591245920f64d689b312f5204e4d680798dd6169403c89b90802100c3a793730f1621244ac89150cf224ac2c680e3095a449410540f38dd603ca365c1950a9a057466f436d89c6067c0aa91fe82f31a243c5411b8b1a129a00ec90b02f20db400e807907fe10144628999137213042c5811b0276057c4d2956709dd046e03c89b90b1613041ff8403023616c4426881508de027c4a683b903f5046e03c89b90b1613041ff8403102500760bc801d02be2e1489093790a220d7c3f481d102361b2a3f4c18d032e17b2365c94d12ce048491c888a8ba3442c43b8787041d00760bc836d0ba200740ad814f112a24aa32dc87718f900764d2807913720ffc00e892b133225ec36580930166029c3c38d5f238625644df87bf0cb51b2e200840303fa07ec063855d070205ec85e80d309661b2a32dc83d0fd24a6a00ed4070166029c4958787003917461b681790b2e07841ff865b129a0ee405c81fb134a04ec0ad85d1101d196e1b683610b2e196c4258999106312cc2d8465b8b2e078420284030fc620c41ff8d271916196c6879507052a3512418c3ff016617462128d2686db05e403c85850ba2318499e80bb219a080465e94ad07060e044dc883106d914fe100838110ee083c64281910a7e1e1a44ad3a910ef178c072802086db162c09d83ff080a100449589a512f6236c27789bf0f7e20ac395836d10661b7428e817b06be0d0a418c58b027614441ff840103c226944078d271a5e34ec24481cd2aed17460bc83610b1620c449588c50802100c9d480d309761742418c361118a07842c5887706ee20c4449d263109521de2c5840508061f7442685b109862632435c2e907824a34a09483987b21bf41074831897616c2407c3ff080a100c407417982f223b2413c4010806129440f85b08c57178c1ea8583041e42f40ce85690bda25ac2f045e381d24e6a1bac40508060784916436d8b16101420094e311261dd41ba889482f305e44854251880a100c2d9862b10960dbc1b687e282f30d84128817911fe25ec4d2818302f6178c49591c30f7d178e2c586630bc51efe3a589be8cc70e8c1a7862b880a100c49d837506ee48b2128c36104a2242c31587490cc6487449546c98e924872331c62b06c209443a4897b0e9624ac6f289be8c570d8420084050b1614743ba884f0b65178e21c896684a31004202858b0a3a20ec3df81e104120ddc12845e182e2220a2ecc3c910761efc5be453f8ad225aa273c3b3079e22a20bcc17906c301e44dc417986c205e429f84e70a22209a29fc5950e56139c28885e307fe10142ec85e1080618ac4498251105613bc2768147035e48b439a86c910ee21ac331883100f210042ab853f211a3a8441bc037261d14fe29f8eb71d6a4294002930e8a7f015caa2853e906301e41ff84010aae41fc8368e9700ae4292413c0790aae34da0bcc361096605e200ec3cf003a48020bcc59507fe100c0bc881381263784237417982f216541ff8405080216c4425884d10ae20cc315882d0fea14741ba836d09de06c44bd880d8e960f9a0bcc59502f220342d78749243a242a406c59507fe1014200884b109a20cc416851d09de13b40bd813b028e1b140638c8311f105e60bc892a86c305e41b047a186b2499a2e8c5b1103e129a1fac43b1f6d0d8603c8405080226e44df892b0b160c442d9884b106614740bd91c286231d246f24179880a100c0f0859703062f8441d87750f7e08241bb882680f31e8403c88bf0ba20d840bc89b1120a204c3a183d1106105e61b085d1117e0fd43d081790802100c406890f1bc615fc94b92010766024c09d8311133a1f6446580d90d96060c94888f086230ffc2028403062120361fa880d0f4120c638593409027) (ReplayFast.packedGroup 6 0x1e443d2918718550f465188113182e30d45e283d115f24afc04e949887a32f1454b8a310eb21d2461a809b07a2310c61580db294233fc0e543d190da168c0f3872d07ba482c6be8e1911e2001c00b808f10ba13d40ba4113986a2a5c04d8a3107a21d0c5a3880f15f20b845e28e4d1886027425a80d900d2044a407ca3107a222ac4cc474394620f443ac8749079e0fdc1d882e717210f463ac8749186a026c518880f168e0f445e283cd0e86310c4558af9013a257e25a80d912bd22ae1fa809a8e871d0c4c98af887a30f443c6cc431b221eec3bb94a087a30f443a1878d15f1203e61a809b11562be4518809d0eb21de40668ec08ef30f3c3a494808eb328c43ac8c1705d61d6460b8779168e026c4078e4d18862a5c518835301b25182407cb47178a23ac2038c428ef32a5c5188759182e026c0f3877905d20b8c5c88bc51c9a230c6218af907860de433b8bf68ef328c43ac8c17186a026c3bc8af925e20f0c4758c428ef328c404d8a97186a1d6460b880f178a230c6c28b9111e2034c04f8bf7096a0d3c3bc480f901e208c621480f901e2be41df920b23863af45c8809f2826525c3f84759986a25ec3ac8c43013628c44ce83cd07ea2be404e898c933b2d1c2038bc48eb32d1c04d8a3107a21d643a18af913263934518899985c22f124c9c78d1c9a2f123c6c09d27ce035c3c6878f263a1e541b587c092f72a5c04d88ab12f62be24c6c7611bb60334767498980fe39aa4c3c72f227925be06c84b512dd26161e183c11691230e2bf88c2839701ac68c401d803a072a001c01d00051dc600e8770905300744144981803a472a3b6c01d0ed91d9e00e876692ff0a043de497d87820efc58c48f7877223da4bdc5a30ebe320495881731e46050c0a28bee9273191c1d8867504fe24e4a3486b092e30f640f38675076a09fc67d92511b2a37c4061824f1dfe36f24b3c06b2949258e03f8e588227174c947811292bf437c2e9495ba4f6453c42e409b813631024a6c3bf178d24de13f83b907b2079c67d8d952476093c1698dbd01e203bc49b8efe92473bec1db82f506b24c5ca178ce710ce03e637e9432813703e451889230136305c54b894d18860c444a68c4312b231345e2495985c629cc4a9c679189525364958bc509760f641e1874b12622e4413f8951186a02949e388570cf21fd487982d319c6016c0778bf72476261c49bc563111124c6174892892571d2c4a44923813603e460b8af91462247c6218c4d14622a5c48f8c432416034c4918b9107ba16a40f38bc5077e0b8c7888bf7076a35f40468fe692470ba425d8842923f0e9c48cc4bb120b0bac4d1409b81363102411d4a110464a6a04dc0f9280228c454b80f9120a026c2ed8af8813712ec4ae8b910136191c5fb895303c524166218a3101f22f144a48a31079e1d24a409349120903e607c8c4092170ba41ffc4bb125103e607c890b26720ffa48ac3b50696181a1ffcb4701f228c44858c43182e1d2c48a8b9112320e841d383a315f22fdc0f283fe923309fc1e083d329160bac9414915982e1d2c1e0859105d2504c487c7f3103616ca485cc17168e28c45e2810f81ae0b8c711410182123804080810f29e923f65a38c17178a310c3a5840681f3310407c88fd079a1a343ab874123ae02041c28335059d23f65a38a3111fa03e2481c2e7295d23f649f88fd0eba4bba47ecaf918862e441d7d495270903e651888fd10f203e45288a6b14be0f1416e8ceb18d635e45459409148503e647e8d8901ee21e4518890310f228c48eb83af121603e45638b9d097636b2485cab916b22da41f791c703c5241657c8bc518d62e42481caa9163231ac58648fd946223fc54b8b4715f22f146218d910f6e1e540f190b117ed23e606b83c500d20b8461047e587064fda3a1d2b7252e15fc0f2872d0b42454c3a1875923b2325c77787e526a615e247bc57f252a0fb401c88ec91e71d6c95848f1876e4a542bf8cfd02ce23b61ea895b011221ca473c4310075239634184b32585237e1d992c091b7088435848d985b6006246bc58f11a312cc466c45522ba038c34192d491970d9489748c58afe0c3a45fc54f1be922f62be84c5130122de1e183a525360b6c856488b8966200634189448d8309fc1ed868d0f3a43cca2086c10c8a10c4871476381c63be237cc3c105b6549c8ae44ad9966101687f8dba880703dc77c4401846e4a943b143ff84fe0f4c3f392491b2a37c4123843087eb1d8418d43618bda531a00ec403003a26fa03cc84b1b75007600e91c30e9e01e4424401d803a24aa03cc07908020fd2128c75d2905007603c801d06c21644256888b0b660ddc4268ff50f2a05ec128897b07fe23b40c181e3135a259c37c893687ff0d8403c888b080a154c69d425186c201e4445836f0b2216cc1bb885110220ffc200825122ae2634400806704e2114a400c01d06c201e4445840506de16442d9884d0f2a07d409d83771fea05ec12881b111da0d2ca3e440586c201e4445836f0b220ddc45b9157080a0b944a64405803a0d8403c888b06de16442d9884d0f2a07d409d89a51002259c416840507fe13b436293f111da0ed46d548b7803a0d8403c888b0b2216cc426879506de2694416840507fe13b4362880112ce07d409d8c8312f522a60bd8e04895b26fc201c3610b1e01e400e84050806))) (q (ReplayFast.packedGroup 6 0xe8c25e88cb1e0224ec42589af06960b0c5054b9d99222da68dd8e0e96b32d241e1858f15ce23948548a29144e232c42b8c990fea1b740448a50969323945104b0d899a3ee2573c8e5146a079447281a70cee2aa655489f0834f0d640d34ac7869a0f9a554c40714152a2e8aa8dba94e712cc4e74a5f893616d2528c9d3081628522a3c5471985290e2af92568a8f4c0c2a34a078462377c15649bf85ea0d224c9c993004126e61e18ce28e0b0bac1708bae8df7036c5d743298df61c1419449b7a296269a18fc71f063e1c9a189c025062526c61c682ac91a73aac32588d320d508ce11982a8935b138429d49a5936e381a4d0c5e70db526769dc866e9333136c3e788a3083e55c24c9c7f921d1028e1a980a2931b15840484967a3764a2487944e3802e138c95142c983360b2245ac19911690ffe05683fe929b560460f48e591ca560460f88e52b02253447248938b22224c2da494d879242a46bb90b71096029460548e5929a23949d58b4f14a625944b381e512f719dc594496792922c724b2c3c30b1e0e8c49c494da7562cda49cc34f1275067e2d383d9217a084c0cf86fc91fb2e844458bea91cb42a441493ab166e2cfc5a784c116520f0c2c783a305d64562465c4bd0b5d22f63468dc0916b063c01048ab896628aa44ec3c501c62392414d3cd10511e3e50283c501c61e3a414c15d249a4d5c05680210332203e2a68cde8f3f0f1c47247338e660cea0fcc3b90b06151448681f907d91e464118a7a86770cec510478f940a288c4728a1a8113153420193a7032a4f5c67691b300ba157c010808912191e3602e80208ef716443bd83ee8edb17dc3ce4759802200140ba474da28a2a123a0c24f0d591bd625a93148bab0d3c0a185d48d8319e468346bf8f2633ca316ce9305a116862fb874087ff02fc01043d18f3e000a163c6bf026e1392160c35924b1044e08992e905820b1c51843af87b209fc1dc8403008620e437e878727b642f2021c18b029e010a160c11305824b9c16083d11722044c5188c170b422d1c1ff8c430c5a0ebc57c462d87822e449b68bf728e242dc3f5834d18e50ffe5188c170b422d1c16083d1172239345e280d707fe2be48878c2a8b430f445c882c1022628c42d088c515f218b42aa875b178a173c6c284af1c4d1686160811307a22e4451887551c9a482c9a280d3186a12d442185a115f10ffe0898d1d0583044c9748c4107a22e445188c1705820ffc62142c194620f445c88113058238445a3886b0e924cda160c3d117222f1413e83bf14621f345a380d707de1eec3e993ff05810f461e881130aaa3df2316cc430b4615543ad8df510da30d457c92bf0c5a1ea22d0c5a1192d0f4608986c107620f4437a4745875607da37ac6c11882044c5188bc50dea310c63a89488deb21e4360cc41022628c460b874d04fe1bd45a386c118861d2c3a280a5186a254457c8e0102111d163a5884b07a6522a360cc411462044c60b874d0dea2d1c2c883c104fe3344069820b0f6e42dc3ca87eb10961b0457c83a7257e0fa461a87490cea19ac3ce8d430ca217da360c3db0e5a2d1c2c8827f146207944a883b9186a0e7c26091130d811bd625d858d189a310c3a583c30e8a30d4978915915f20e8c37a8bf68e9b31045188c1702262f143a68b4711fa16441f787b70f2a1d6457c83a72142367c09d87490eda2fdca2d88e118751db639688cb07ae4d3417a911d1b8e15b434489a68eb328c46208c17178a1d345a38759215230d23acc3ef216e212c2c884c10b611d365e28c41146224ac3e68c428e8b42a457c83a71346384462145a18b420f748e18e191c251d0e208846e82c7058c0ea45c79072159c0a791fa8a270f0c4a64403877253221b3c36711690fd61d983d186ce4602162c76d1051072e32886a8822728c404d811303960b14163c2eb182d0b1654b82e1178a393462184c507ea1d8445e8af9168e51c43db87950c8e24e45fb8b9102860eac4b241cb9462026c54b82c5058e305c7268c430786072c5a380d9080635da0e5c2c7182e28c404d8a97058a044c262857d0b460f641e887491a22171c57c854f0a261d0c6158c3b0f5a01ac0e581450f4a034c8b081b687a3026c54b82c502260b1c60b83d11c9a310c1e183e90fda1e54289c5a3098a1d6c45f8d1118764fcc57c43d1874e0e9457c90a917210b1e518809b152e0b140898e4d117a310c5a380d9080651c2162cbc5152e28c41628b4701ae144c04d934502250b165e282c502262a5c04d8a310b460b1c2628d1115f2036c1e887438f1e1e549f988bf18750b1e3ad809a858b2f1454b8a31182e0b1c5a380d7058a144e6218d9108071eec3c983d1839630aa162cc1707a22f1451882c7168e035c089845d013616b439991530cf21d3407b889d1a0e21a45c882c50cea3c121e8c09b058e2f145188b4701ae1d8420142c7813622f4089ca310226305c1758a971462044c60b87590e9230d404d83d1168e0f042898bc5058e310c2ce84b501b230840358c2a858f16849b7867901b2166c163451387a22d1c5188759186a026c3c683d70b42035c3a487450cf2144a1e8ca971462044c60b8c3507a22be495f809d0f5e1e4c4b38c2a87a30f441ec809b0b462a5c5188113182e1d643a48c35118634446c28213172223c425780d302f6027c5fb8115069e) (q (ReplayFast.packedGroup 6 0x12ec5ff866b19162d3c91087b70f2a078c5ce8a9a8cd755ac6544045a152008c3a58625008a2d3c61c84c105331644389408987820a62022c0230c4a1d2c61c84c10e92079c0448dcf0cd62bfc95f809d0f5e1e4c40c8d6f08e22f3432f8cfb008919ae2c684c10e9624dc4148bcd15360b8c2d8866b10a10226011874b0c4a163461c84c117fe0e8c044956b0c1d19be17583e281130f54044466b8f2601a46b3408980461d2c3128c390de616340fc80230e9618945ff808915360d3c2d384c1187e051c2d8884f0f4a24ba312c0230c071d248fa447f8c4a0cb41b2953308ed0a66171829885e711540718788853335ec1f74045849e0ab2011c0450532373c179802308fe2882241c1790cd6012a23fc0450046322407b862d1df10116022829919f611fc26d8dcf0dae151412786ef0e9e0a6423f80450046232c241852192022882241c54504fe169c1ec90bd033e120c70e447f804628840118299008a1e3c4b886751be209fc080925119f6373c127866f2882012c1c7864f0d5610a423f84750c06267429089e31805180e3c78045053233ec6e7824f0cde12ec451867524a202c413f90af020211741458603116a39dca80853c8f1f12ec14c80450b5a06fc2668d330fcd0ef60b283bc8ef705941da83bd8dae36aa022c8a5077a0a643bd80230e9e01143c781a713d90ef614c877b10c6011626d83b50dae15141de885b2ae21fdc07b8159008a264a431c77b097616b42a28b0c8ef7008c510877b0cea11743a780230516218c26186030e361c5c4ce93a5235201b419885251a29218e5d189491809180e7dc8fc70d3a1a947e48fc50c0621a44318cc900da258a3bdc4bb11961d3c01185b71096213485b879527562aa43bd862d0ba52aa65988aa3149a37ec597462d81b2036c58a42ad84fe0ed492882a71c3a1aa46da822f0c59008e01182ad0532373c179ccfb049e0bcc33a866f0d52193c02542f39b9e33ec12782f313b71abc356864f086104061da90d680470ab414c8cfb0e9e232c0808dcf049e008c33a89710cde4944aa7804b0126193c91984af0b6a21343ca950d13c9008e156829919f6373c12783b5119619dc17a8359284e07aca87802289070ed41178483248926762a6807e8ec71b543288728808b0bd4379835903520c9c29e804523a50ab608082ad27562aa451a42ad82020a6446580f30e9e0ab407b89db0ec6275a335c2830cd525ce211861f1b151bbe33a95710cde4944025847d0c9e1aaa1dec5a703ce151436b84db10b61604ab887f7037e14044ce86ee82030ef46448be50532040433a897324a1040608086b9109a1e54627497381263824a8643bd99122f9408083a712c2272c58e42ad9b9e0e9c1da86eb0e9e457c66a817907160e341de8685009608c436a82ad22960cb4049834b027625ca644c1a705312f9614c88cb192232245f2867504fe494467d8dcf049e0f4ca204be58d7256045f28a9e9913324414c88cb12e203cc6444c919196560455582991b9e232c35c884d102a0ed40798c8904fe0f6467d824f05a6067c70e822f0cbe21ec0498cbf15dd322657f89491591320e17a86f307a60d648cd4be5909642dc1f78aaa96d3516c3ca87ed13892c4e07194f48c6b516c608404f8c6a013a4e5c2e31bfd0ac61758f0085330a6451082990562259e25b8a268563232c14c82b10b2216d442590b7213e215c3fa884d0f2a259c1d189c5869a4f4a4b3c17b13ba0e9c85093d302762da41a581b103aa272a158c8cb053228544b3858d0b6a21343ca90a103c604ec5b48b13138a0d7c1584b698a8a15340c34b139626136c9dd4b13830e06545b491d092cf4eac4eb4299853215149d5873f1996240666d8c1e8e7f151426d85a50dd638143a78cd521aa14da14cc4bb11964eac66f854d0e7e0a6464485b7109a1e544a689451906324433c958105c616b4266867515565434850809302160aa4292890104fe438c1c082d321e6259ca7f8e630d4a278a480cb130286292a14cc54d19123f0c38b8901129a0a644a2494dab022d3a480cfc30e363e342a681731e3616dc4268795109642dc4a68f3b03625604529473f919615340b985ad037e1694375874f22be354c5f2873f1e460e041c684cd0d2e1a6c48082a705563f4c292847508fe3ea4290843f1f6d337e7dc8ccb18063f343528f7d1f8a099c7ad806d04b63964a7f8f6a9913322466dcd05166d332e1758f7c933314ec29b819921a51bbe22c82250a8a46dc2a286ef13312f6e6098bdb28b62b8a654cbff187e516c57f4c978b1e55e2648c9a31e020e9c56a4c018a4a0aa25e7cc0115b2516c5e74be582e63f0c5f28f228ef72ce46068baf09821dea645c4db0a8a4eea644ca8317b626445714c83967a04045744c4fa57e2cfa4a6c17b129a50ec5558b3714a64afc4b28b24929b25345a74c2981863b5a5f2c4c31201278e4f18be5087e32a25f2cfaf089a39524f1cf991f3e111c72949d197ca2bac0a58c289327264c0588020830f061c4f189d10286284a101c3b900420ffc0ad820298433a348098259204d2fbe35293a497c3038c9c34bdf896628a25acc2ab055200fc3fc4b498b2253ca465cd211195196632c808f08b52b9e34e91f4935f06a40d0802091cb48c44df48cb91ca28d457388e521522d245ac83c30b1e28a44f88a15144e) (ReplayFast.packedGroup 6 0x44341c1834302f6082415e87b70f2a32cc5754773936625745cc461d896655aa298c4b31b25139e2c88d4c84834eac1208b3f11aa163c6cd42bd897a0c62159d1bb0a56474a120c241012e008c46b84e70b1e325c66488d101ee325c2c785ad099a332c03f806f0b6238cc42886bf0c39090646b809721620ecc1f98749221a0e3464d94d101020f3c1e3858f0966332466585b110961f4466a853105661c2c38e802f0e6a45ac12082bc8a630ecca6890fb1be6501c24087730eb214c4895812d0d42278a66ac545056655d2665c8cd16790ace7dc82b3023a3bc2664c8cd161d326e1d980b9126a536ca034c9789822f7a46bd3ab012e25742c788d715562c3c63cc4b318f123462c788d114a532261e382ec87e70fcc5dc8c89012e1d7416c8f8699130fcc5dc809707e63224648c9b3187132263ae8c8929062e22644c407167d0fce25983f2989f036c9c744e787660f3c2d393fb09ce50548c68c4e98a731ac57f492f925e3b3a627c363042646440fd4c21a53628d2497c09f2a2d0cd62c6840485673df419a82b31ed50fce04b83f318421d741e593ab12ba4af4886892f153d30864d98bcd0eba16442da884b17cb0f2c1ae92cd070647ba5a8d29b169d0fce04b86f327560d741e5875d257a44341f98383068605eca8e8be4932319cc6c0492f8b6e21343ca8cb3125e26445a84bef8c82385211ac6d902da08d25f2ca53165226445554bd3962232cc5564b2f9ba6279c0508a02962716346dd4979874a2e22291c1b10a4504063fc8100901b0f0c406436180120d823c4c34f12f10c86259878886270c841894b0d8afe4cd2311c74f0c4518163a58604833f0e8c0cf4aa98046044a0bcc74f02f10d1e028834691630f4c458476b874a1daa24ac5990929105e1e0841694970f646de4607876a181a512c5971ba926061df83c307822c7a20ac3bf0786283204bc415012e235625b8c22915712ec4554661874e24ea301c4b3181510562598097812e1d2420a86030e9647d45e64603975a105604b93ab0cc21d2c3018415169d0bce2d28a5305e62a32400c34f074638ba3b2c58d0b6119869d58b37082b16446cd43d199662dea179c6eb05e5025e9d585111a421054400809714da2c742c883c10b6a215c3fa840b179a2e845dc816b192e25141e085910b6a212c85b820902fa53d4026884d0a2225545df82f506b21d941e88b5d085718c4395881503c2115406e867b0fba1adc370841310fe11b4330898087a305ac5df89550c621cac2c881e122964e7c215845501ba19ec25187dd0d6e0cc4209835320a5025e04b8b1d0b220f042da884b109a215c85b87950fea08244d88ac8812f29bc04b8a4a83130d3c1d18d60812f0f042c88a6911aa28e42da94f51096213442b90b70f2a1fd410490a12a1a121c097804d031200ac04b83d090032eb420ac4151002105469093ab16262d3a4d8c3a7214206c49e944159a4226c49d59077121216d2209c41508260b124d8d3ab1a4241dc2da884b111e4a6c59c49a198ba2e823cdc8570fea258a001c79b0005267655181e31641201640283e6932732cc0f18b60931b0b7c1f14983834e2ffa4b1c2df1a1124061df8900925f295c6598a3892030b6ca0948e7828a2f4a465c03302490db60198122844b169c1b688cb0166029c43b82250421232e2d3836d02ce196c11288771195226644c929a82cf0edc0b381fa919742f41c6898d190922d617182e916b9228e6e786d500952236083819f235d21a6a7c81f690c746b449d48299eaa328c7c4414184fe050230eca0b01c627c212bcbef04ad008e011861d296d0cd61988335066614f2136c26d1fe51fde4d087208f1f44c464d82a684b309cc12c902084cb09cc13290028f1316349704141848a1e240a0839e8f130bf412388e68e9b091444646118c225172389c55d22e51c161c981390ff1199e2d286668bfb00dc019850684ab17f47f6900b04aa411a377c6ef0a751beea3482aa84af3084804826f04ad096e7e28f6b04b63df2377d26d0a6d18960d98e348c3b1d74011407b84fe4fbc03d8035271117fe36985fe890736d49e1447f8b2236341f7425784ae39d21ffc2ab0c3a0a920fcc2450352474a080c02107fe0242022c5410e0614e2011c04500461d2431283b51b9e0cec0fc872d0b4a1bac8af84830cea42a41c5838d071e1cfc32882310daa36e44d8810108fd189602280230e92189419d85a526e6368c39f90a9142a282c51689f113ca1b1e6c1945a8c4b011401181f98e920cec2d293731b461bac5148bdf14160bcc4f8419f87562b82022c0450dde12ec2c781f9034e0114377819f17b242a45708625173a2a02312c4bb0b1e364a0cfc625008a067c83b8c0b09821bbc0fccb371b1a51c20cfc023008a302c26081f90d8e0ed4377858f15c202743828edf18a630442a286fb04fe067c11793e324891bee04e86fa8e0b0114570809d107e1bee5d694a1144a20943cb8de68ddf01143128c1e8d8f07e40228625181613045ec8c1f0b1e2b84ab589aa83f3189402284bb03f224dc41486ef0b1e302c3638bac8ddf12ec54186fb0b1a16c442887930d571c144c141f983f212ec2d38625008a307c2c78c1117b219ac8638a808cd7051c3a685b0808b008c3a58625097616340228713169d0116011874b0c4a01140d38aff0b1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21fe41e8c168dc31e5459b875d12ba4af464843798ca616ca1a0c72706860d043278e14812f0f146b8400b8016025c54642d58cee0e7430340978016025c43f8097117a002c370889f0046025c16a81f906f230e42c783c306a624ea44fc097117a025c16a889f03f31bcc1e981e5076e0d6445882f51b9e0b040fc88810096068438c940d285a008419382850625227e005889f0dc225e404b8c3911ea163c5f5834f137235843f587f3216e206c59f8a5f0ba5227e04b823d05a90de61d283a316c90b5600580970dc2227c1bc87490e960b5457843798dc20de4005889f13c2008c55a886b27562a9a44fc00b06f2008c37080cd012e227c3a4874b05aa28ac7018b8a913f0de400586e10a464eac01189ef272a2c221bcc00b012e0de443fc74905aa1b843d0c74b1871148e1d38591078216cc49d85231fe90de604b88f506f11b86005853d907a302a1bcc83d012e22f400586f30a7a2d046068af107820de47fa8bed0d7f05ec160453d98162bbc63888570fea101229aca5b139e4e4c520442d8a6a14ac38f43cd885a2e62027c5b10d7e2142005d3ab0016013c52941579dbe2a0a03cc16902ae1e82027c097117a002c54d804f001601e476f84b30b221d2404b83cd221a16c44268795061b298c6598a4680f3257476f404f809e002c03c8a9a82fb128c7db4079801612cc1e480970b2216d4437884b10ae1b743fa90b7287605ec89482c105862a048d6817c809f002c54d8097079a1d748868591009e298c25985b5109a542c523404f879a164413f8aea8017013c3a4809705aa002c02780791325002e0278749012e0b540058079061a013c29e86e1098233cc3c987f1183e0f04a1b46e18a7a027c173895e8a7b008c5cc8023085b1d2c5bc430d809e002c03c833a837b1d2494f404f809e22f404b404f8016013c18681bd21450c36027800b004621443c989f1098233cc587404f8b2236ec027800b0046025c4258857216e1fd449f830d28e22e644de8c1e861b28d451094e5047e20320dec4c11b8505f61a5880c82130f4c8bf404f8016013c08490a3098227c2084c04f0016008c0668097109a227c3ca8b372a321d74497404f8b2236ec04b800b004620f442588570fea013c5978a35183e042457f404fa16e008c0278107047e4f4a027d4711441002e04b817d0e920b54005817d00f2264c2c88830801705f418680791326215c3fa809700160f043a5823d17320e941a9957a8017025c25986f3109642dc2c881e1109e1e94884888f109a115460f872b079250ec46887dd02f62f641a8800b0cf2129439e842d0d6e14f4027854500de06f2005c6f307a6212c85b884f0f4a50ec2e988d1180605ec0698bd921ce4ec41698247048a0a1c1a8806f001606f60de8147182118c613f893482fb2c4c31888570fea05f418680970dc20e9445e8b4f0f330d4c40646e1961e08f60f283b904fe02e433b893507fe07ec01f823c8c6305f403c8b368bcb05a40abc1570303039c075802082fb0c3403c809702fa164437981811b7510ae012814083030f042c8884b10ae42dc3fa909f0416102c0bd80d3058226c48d785e482fb16446dd88bd183e212c28891291096223c9ad8c870c6242dca1d817d0302174c3958591109a078422a84b30fc61adc370887f0f322de44bb842a97a70e945cc49b187a607941dc827f0172245c4c383ff1b991e861e982d1276209140b8430d812e0c343a482d500f21e844c9cb370e962d3a4bdc99315c11e862c880970e920b544bd874b15fe20c4425884d216e1e5484f81e302f61e845ff497b812e16445708831109642dc42687950e920b540f18bd9183e2346641943a8f431bcc160430d812e01e43d0830d166e2c4c44fc8bd109a215c3ca87f517a62aac202c353090d0c362c88dbb117a215c3fa8405020e4f4c1a5830c880b212c4268795117a0dc41618359080a2b82303c3590c0d1e8604b8079117a1e84589884d166e2aac3ca81e32a1a024c1c3897a8f4316443798dbb07a6212c4268857216e44a43ca87f5183e0f0484f840b02f626c43d08ad6880b215c3fa884d0f2a212c85b89931362427a1e8c3a515390dc61e88ae2861b16442d9884b109a42dc161879515fe53e40fa8cb30362427c5bd4079812e0f3444f830d15560c3404b8079079a1d2430b8b2913662d3c2c78530861b025c03c87491366101457f83cd0c2e26cc5ff895d173223441b8835104560c32202c097079210141e686f306ba4b4c1c1834302f60af45744405812e0f3403c87490c2e2574379835d25a60e0c1a1817b28761edc3ca81e319662db203cc09700f22aac2c68647080a2ca203cc9b3012e01e457f86470b2226cc5f2cbff272e078a03cc5910eba2f9403c4c9183c632cc5814aeba91601e2202c40503c50fce094812b0062033a120c81b0fa9025e04b89b304822ee41208bcd012e09041f9874915d64d245644aeb8b1e025c120895d16ba2ecc65984bd2ad51dce6598b9884831dcc1208c91012d235e886838d2162326a3b9c0971366090454d8773012e09041f9874911ae42c44d98c9719962bfc6188bff097a2baa665c3b3243a2caca688cc985b252ba64bcb11079e48745c18617157a12f45b78aeb8b1a364a46bc9b30e92520c5a74773812e09041f98749078a1dcc468c59113660f2c379835d25a6) (ReplayFast.packedGroup 6 0xca2320c231065a021c000800b0c820edc17a835918ba31bc2a8805f232a5092320cc1706df162c2d9884d126a2b82118c231065b0004005836f0c821b4460b858b0b66212c884920b01a60cb2368c6d106de1904000911d0d1a1f12368c36f0c82002c60b46419b120002303c70b1f990dbe043800b0c0e305c2c5836e8c0f0cd400045f79bd21bb488e87530c821e7470a43358eae4a7a196c9530641092e39683db1dfe09fc1da8cd12602039c477816f1282263a118c7ff000107ce346840c810f00040f980870e5a181a043c1f30002002c19a8087065a242400083d70e5a0ed417a81e5073e0a04118835918ba31bc1928e150496219a118c0b907ae1cb41da82f503ca0e7c1409151046217dc1ac9267226e3854125864110ce382c3a3432d94622ea43cd86651665021e19a81f30016305c51080010b1616cc426882d10960bd41da87c506b221e41938325065a1b1409d808709e22b6a043c82d0f2a021c608432d8e5a0ed469f828107ae0bd40f391510f020cb436886d9134e17dc3448d6c8f0305b40ac87bd10ee1e0243cc72d076a34fc14083d705ea079c8a88231045e17dc3de8d6d11ca1e023e2cbad0ee7025c59b433583e60ed46a8800083e700043e281f3066a1dcc2c585b3109e1e9411e8a0f189a0ee44f6835128fe04ec0a383ed0b0628723b9c00b047a28c219ac3b923ad07ce3e28001001621e419a858b0b6621343ca81f30b1616cc4268795109642dc76d80d301da32e44ce4335866a1dca43cc87900011f16000800b0f8a25743e688b9130a281404b89ec930b1bb43a791ab195522e643c8ba911121f3459947c580021f144ae87cd0b1616cc4268795133a22e404b81e3157d1f16000800b0f89242650280970f9a27b245ccb21012e2e6a444c591121236ea332c0e30cc907ce4ef81e3141d021e0ef84d127e207cc0a2808690c71d3c9a647c5962621343ca88790ee72b740f18bd482830a1408440018282000426088fd0b6d0ae64c0840a83470e941d18b6e80030ae40d18141001600043b987c510c6162c2d9884b216e531451a8889169d218e5188b930b1a22244878862911303b431485e31abe15742b4819d12d62222431c9851b911f160008c430b1616cc42b87f5179a24045cc4773801605040d182b90002310c2c585b31096215c85b87f5298a1dcc50b87998052280a3b9c77313de2d3a3b9cbcd077e24042058b6e80031dcc2c585b31096215c85b87f5298a00043cc89f312c624dc506479983ca1e6c33b87988f3702e41dc93cd121a07ec2f1856302aa1fe469f479992c62c7a000c001047a28d2000c7730b1616cc42590b7298a215c3fa8001142e105420540018002102c1df8bcc800302e41dc85ad1656537c48681fb0aba00023b9ca310b1a16cc42b87f512c608f45e342b983462bfc0d1814100160ae4621858b0b6621343ca81a30ee510162c5840485730ae46218aff074e162c2d9884d0f2a07dc049884b216e531420282f5169e2f341da827f1172361a202c79b0b650ae615c8aff0b162f9215ccbf915f60cd40f141a38282273c431814113f21f143cc840518e2215c3fa83c31b920bd41db81e519321b7446889e906b20f5427c9137033a068c44589f511021c64193931728860ae4189440598e2215c3fa83c31b9231c442b87f5080a27623ccc14118e2215c3fa83c31b9205044fc87c50f3223444458b0f13de2d723cccc7110ae1fd408387988f8b27e40a0800b0f8a0f0c6e48b9092ff25fc27c49f990c6050400589f911a2294463888570fea258c4f88a0b14bf079c33b4a5185ea27e464c86dd11a2294411e8359273e222c58e84f9033a21dc49f4a5198e2215c3fa83c325fe19e44458353090e2b242068aaa93f328c444583530f8a121c57c823d1789218e0a08863139f029447ec8570fea028a431c14118e2215c3fa83c314a205041e1858f11fa0d4c43148fd828231c442b87f51372273c11e88fc939f31c442b87f5137225ee56a837186a618120a0c83d183e20f41b88141014a21443c984c119e62de21b8c371107a28821bcc9f91966277a1b7c5b3109a1e544bd414180160dc441e8c19139e002c1b783b903ca0f540a0803b84fe00ec4c386730862093c9b8414186f22eb201dc27f07aa0ee40f290e3054e37c40568141073e0b34078803a939f002c1b8883d18320dbc2d98a21109e1e944e781b787aa0d6417a914b076a079c8a8822724ce06740d1817b226e01a40db813b262e0c9436b8b87045e0ae469f49cf97b226a4570436f937a044a043c4ef06de021a231c82d0f2a13440a281f32766118c27749b18016044a49fc3d5217a273c107487f896622621b8c00b06e221fc4d8893f13df03b43148d5f139f15742f1862b033a17b44238123006607f249fc93f183e24fc4dec8d1166d26c649f8c1690ff0dc400588ff10fd00061ea85e3217a084c072800112f306740198b59025a1a8c44fc5571f990dc6005889f06e21b8641e8ae086e320f460c83710dc2316442689358f2a32cc5bc46e1895a2dd21b8c37101da0f640f3827f222e305c62c884d0f2a078c49a8bd886e31b8460b8c591096213485b87952a22238c1b846e1982e3164425884d0dc225de8948c1e926b33ec1da892f9b2a093a468c3c91ae1227e005883d10ff307c43f8c591096223c41e929b1759)) (q (ReplayFast.packedGroup 6 0x2a6453684cb05be3dec2588a86842b0d3453c40639532018c546821515010bce1c282851b39085653182f309a6274c10a8a4719661ebc3c98e5f150d134e17489d2842b15fc3ad82f313a6027c269855b2576085426a8a868ab7257c52944d39c9a274c2bf875b09a64aec10a8a8909ab01fc089912d00da353a269c09f14aa0f0437a42f3951a2a041798a62897f1d1c219446f8bba516a209d50722821ac2179c2f308c20f0c39592af148e23a452981df196602842ce87a90f5e1ecc85b888f103250ec2e9817b009a0cdc2af855d0af62a4c420845501ba134426a84d3152e152429d86dd0e7a19fc33d849b08250cde06992af14a6167452381df0e56132c19b8a9708aa156c26885170a2a2a4c39e854f0cf2126c841919905a111867268a9a82ab0edc67e8155060317b410042f38afe132c3ad85cd0b3e2a5c54384b1085e3eac633863f0ea50a6e93d8df280c72a640318a8d14da0a6c1798a591506528c4e642f38536298c4e982db04fa369454d429b951a2a0453687cd14c60efc16d875513a6294c543809f01ae12fc6eb82f30b2e044a031ca99099611bc2d18a8114c629b454683bf04fa0b6c3c08a9b0e561d6c97280631a222a1c2a48a93148e104454b81df053632cc64e83010b2a13443d4834b14f21f8c83384611f351e063aa932f01a2482c523867901a636c4659446f95322a045318a6d14a60b6c47580191535104e209846e860302841808c9c8ef31b647674753a2560cbca7d474798ce18fa399ca3d14fa052c538463f8c7e46ec1684467a0b63b6423390648db31b6404f809d146d1b664e180a1138d1b46049809d214e291a320c2df07d1187600580010652187461a8749057a16b46f28341227e2cfc5f5868d0c8242dc42587eb0b1616c430183c1009e0b7c5dc43718c3a000457782bd0f9a0ca43a482bd0002002c2d68c35068244fc3468b3f0c821edc3ca81e317d50dbe1b785b082cf470c2f1920b033a17b40b3887686530dc419446c985d254fa320d4c5174a2df2194c0010016187461a8c59109642dc194461d866a0af229ec53d159e051c576453d828605145f343718f9a0af21a0c74f06810ca659f94c518150c460698d96857b000461c82bd0e961d2418880012692302a15ec00118720ca4188800100160af41b88c3518b2215c3fa853d014628a229ec79b13de2e244808bb886e300040058c3511a22cfa15ec001057a316442b87f513722faa194c311000223fc605431186220004577837118710c46000853c857b002c0008c34809f0d3c1d183e28003000415e8311057a00040278749001612cc19445f7874a0efc71744a585b64ffc68343298652289499c8b1d077e162c2d888570fea28942d6834116520d3c1d1898c86532d1c2c893391b362f1215ec4b30002013c1ef800b057a1d2c621861d169e0ca41e6858b0b6221443c984a5179a0f7c4f78cf306751296027800107be002c15e874b188618745a78329079a0e942c585b110ae1fd41df82db06a60f8a194c74b065200ec5e643298e96310c2c585b110a21e4c2d683df094a0ca419d44a59886537c2f18557186244b4a1c42bd8002013c3a4800b057a379415e8749094a17dc555861d896628922fbc4b30b1616b45128d9306822ca2252cb4715f212cc2c885ad1b260d045fb42bd8e960f7c6218aff0b160af4252851f98f20f32252c74b15fe162c2528c3f0c3a4fca252c4b30b161d2c6c9832717fd0af63a58c4307be264c1e08183057a30c21b7c51f10950b6689f8c6f17de3172027c0010e92013c6f2800b0002013c1b78d8905b24ce488e8679166e162c22a84b309ce16c44259109094a10bc5d1436f809e00043a4800b0b5a0d041b744638966366a1a0c2f507ae1bb488e83590f3a1a1434487bf0aae0d0216cc7490dda44743ce867905b10dbe3a480870b1a1bb488e879d0cf20b64418884b109a42dc3ca899d16fa0f1455f81e317350b6659984e71751021e3a485f6809f002c000808706de118c3208c19079a0b64027833a85b30dbc2318641183e0dbc23189ef010e190400084b308aa0f340058c19175a0f1c13e868305b21f5c315c0d3127d18062f1862b01ca18042f08171070602cc2f687bd25f9190636480008a630f2460f4463801600041b788ff0c82305a1b7c0870002002c41e8c1906dd013e260804e86df0f3463c8ae086431304ab54087864200040438779183d0c860058001010e1de460b8c1908c60c8439984c10b62212c884803b29422eb201dc3d50772079c01d4321817224342ae8629175a0dbc884893f01a61a0c190446388c62b820dbc84f0f4a06da231c8310a622f64426846318220c9e36b8313876a079c1ea835905ea4c5ca21832722a2452c189822712fd021e0058001010e2574320c993183e060c1e482bd18050dbe4258830810f257460b400180021f34043800100160dbc99c8963178a162c2d9884b216e531458e436f8b1a2a2a118c3b51a7d021e00087cd010e08c407e89b10982162c2d8884b216e51ec59b432d8c5a03dc8a1423181fa002c08980010eae4cdc260858b0b6221443c98231163a0ca60348996846313042c58dbf0b61021e043800100160cb41188641182e0dbc1db8c170b1616cc42591090b520f74510920b279e115425980d301ca12a4433867903f635b406880b3133e) (q (ReplayFast.packedGroup 6 0x1e548508bbf028a29b217bc359103e0e9c36b860b109a1e540fb90a1012604ec195855905ee29b22acc3d5179a326436e873b1dca049a17bc0d3103e182c42687952142212c4198bcd17662f142c78605085e12dc0d8851d0ab2447a09bc2f702b204dc42d441f883e4fe240fc74b17991b2e16d919c882b0f5417a835727ed0e2e45b8aba82c31f340b04325833a0bda117c4c90d2a1d3c32886710d61058604d8161045e1d243a58241064a2062120c3b50cea132496b95850d620a0c3278690845f058404d838b045e0aec57f83a7077e0b7c365422f845e0aec120888b15dd09061d383bf04824a6a117c0bd076a19d4117438b82c2026c1c58415103e18743cd8a48903f42a457f48198c3a2a6a20ac38b02c22a6c20a8327187d10569f98795109a260c62c8c428717058404d838b0c3a222c546438b817a19d42648825025204b4074807c8423163c52383b70fb221fc546416181360f7c108874b079a0b6c1c58161188610542c58c39096616c4426879519660aec57f4415899230c425b8f7a82c315340b0438b8b1a1d2c54d83530bee1fcc40d8229882a16c2108c09b0452084415dd0cd26ae02cc053838a82c320640b082ba8d9716348ac8415896e30c215dc819032a01d40e94229813608441db87d90c3a08a430e88b71535084608382108453296c4458a648423084436f8b9884230b6c1df858d22ad03cea0a918c814b2bfc5cc93851469026e04d80f31742282c0528365042208a415d4325876a0d940f383d505ea34f48a59151044d0aee5648bcd05d60e9c4d184c3176502961b280a50e962f345058b5d0d2a0ba436a84bb2416034c1928843159102965058b5d014a1f345e640a585d20f0ca0987ed0fe61e5440d9385014a2b2491a8bb881e703cc15d8a1486431b9ca3242bb8f9a248408ac74b17fd03ce08a809b01e60d94108822907be0cec1df8a3513ca0e9c6a38c5f0483226c3fa8640822b026c07981150e960d941088aa90b1608a457f83a7048230e4190860e84830e9c17183b506ca0efc33a84bb01b61d94425884d10a2215c3e887950f261fd4a8690a1022e0f8c049813b196e009412e82bb04f634fa08ac09b01e60d941088aa9022a08a62d483650d2a1b54a0b8a06842305749ab8cfd017e02b42ae8787042251540e8411585c6162c1df89491d9a2bfa079c115142a04541df83df01e60cec5008c4b05b619e42c6920b144e034c25b919d048216c2079c09b01e6057467e855d218d03ce1df83df082a03cc089858b16a608a220ac41505b6280220ac3bf29ca0fa43f5888f1841045608a84150e961f345ff441587be46bc20a4115822a0b8c1df8c4b01e619e4089920b01a61b2c5c087d58eca207c25546cba33a1aae3ea881b0ec90c9691a952d26ad08a60839156822b026c1b282e307be24ac5e986ab079a09f447e8c390982027c49a815d0d960edc08990cd0b1615742d8884d10a21f2c3c98297022a08a40699541064924d61ef8c53079923f691a8c528d5724ac5e982e3077e1aac47e86cb0226162c8ab48fd820e272c3f687950c1d1aae91a8107082b25844e542ed8dae507204dc09b05da1d2c3e68a9a85db274c536895912922a6a04dc09b07be1f3419d87cd082a282c1768a3481371f341ef809b0e962f343b288510f2612ec06d86aa81371f3404d89211741026e2d681a7013623f462c476589761d92490c94917fd242626480bd0cea3b543c143dda3420db601c836c85130f044ba40d183ce1cb41ee80d11092482c14491c2819f04ac09184c9019d23be26480bb025123a626494d891cb3d649a78c5a919b0634a4348b987aa255a22bc48d2276107c22b4339870604e2144c289067121e67598ea890e3010421344e9800e13a242fc569042520c6099917c904b02d46ba4705902a0cda117c2a9055608bc1c682810f0e084c107856701d205343824819a74e493443b438b8f0e157c2ae821304220e2c074887710e204e2404d14f1f391ffea1a81d08f670d7c9fb47af869a34b23cbc63f22551e0607393b08eab0bec0a992fc8e2b132438a47538b3a233238ac3d50bc6083c38a81288e8f0f1c9b54743a34a48e409140c187aa030238ac19d0be91bee40483488deb33d41f342238446074a368c3d527ed196e13f8eb8820302e443b865b03220402361c15b03f90dce13f90e3054a0dcc091467f8aa64de40af87e903a919ee1a68f748bbb1534521421f80e600820a8d3570fd231720a6c15102c20082001c0030299087610e821f0fc1156e117802089a709f416d939c899f1a0c071892088c3164c9bb433788aa12c43a142fd8c9e10c437d42158b2611542588dd880c7018c54c835d10bd018e54c806309a62a0454682fd08c20f0c19b8214896b0d3451d421593a6294c46182eb148e0e9c95f87950fda0f8c16a8214866f0bf4230859d0786274c06c84b5150e0baca2b42fd9c9a2a6c22a859925ee291c9578a5303c2393454d83c30e561d6c26584d507a60b5453c855b0d0e093c11382fd28c62a4ca2d87a90f6642dc44787e32876174c26784d102f60cdc3618a971dfa1c54521455b85aa29e41e9827f05a6276c06986e705fa082ca3187b728e62a4a269c4d31519135632886730d61134e5408a9900c6134c536855b13a612d426a455b91d62a6a26ad4a1104a1e5c3688d6e89a7) (ReplayFast.packedGroup 6 0x55617f8405126a03b4309800b07b216b4386820f0c5215740aa805300be04ac168869b0aae096a386c359126a0bfc20288fd0e1a0e141c9892b288a357a386c2ff080a03b4386488b8016222a49ac6130652229c49a47798016044c2c583290ef124d630982ff080a191c626832903ce24d433b8a62926b0ca440c89d312622a02386c2ff080a0f6436a86cf049e0b4c14387188e031b543678925049e0772309c2ff080a184c34fc0ed0e29085e1c983851bbe2484a058ca5042d184e1ac86131f2e3e1c137807f1cc5184e17f840512e20bd41ac89350ca21c0434c869f0d4a1c341608613033a49a45258253283635542af930a926b069c1ac807f125f16b42ab8e8e92470bd41ec81e7076e248c440c8810e3109b6388832a84cb09b41328e6c84db41441368e8684b339e412c94b920a1228e2fa88a28c270e4c1c2861292570e4c1c294428c27184c6e5407780ee530496c462583621892490d44328891de645380cd0ef214d210bc713042d23f61ec81e704fe33ec1da892f0819236e06685350db23b1a453c4bb14e51266786908f09324252451c28521d1226e43381fa8f6b12ec4e94405a16216b420287b511361d2c1a08a9a91371ed414c8be1080a1f6e04d8a528f6b2a04202c1670532026c20287490fb60efc3a588a308721b5c3da83b511362df43db879506b20b6498b840915fd1ed604d829902ce10143ed83bf11362df485b87eb0f6a0f341a985f691471d2c1df85ad11362df43db879511460d0457f93f3187d228e1df889b0e9618743a48493027616b43b98341187d1dce5be87b90f4a1edc4168772913716b41a089928fb71f6c59b4773992613c636e85110b5a51fc278834b0d8a1c8e2ab8722880b10143b9488b8c3a2a5a43fc59122ba12dc6c641b7987e06dc57f485b80ea087a176c9f105da2c3a0b3d0b102cd1ffe2c784b711311ab635686af0fd3193c11042eda72a2aaa0b3c29901360bb460b8167168e22243a4874b05b2310a0b3c167186a0bb60b388a5001508a62038af082cf0a640b385910452457485b884b114e30aa114c16705320bb43ed874b0b2234848ae90b7109608a23edd15d216e212c2c8873d0b611c262038c3e85db0a64332816682d7101c54141678136059c5a3874923ea264a0b3c09b168e026c0b382ed027605ac59b858d0b6621343ca90a11555059e04d81670531182e3f5888f16a1059e59b860b0e120efc264816729d216341e8460b9cc2182a3abc4c902cd182e59b802313d653b43f9881b0c151c261df802313d62aac2c68ecc87a3455c76683d085332e84001c75725d2000a0a8c4c30b61013617a83b702ba4d5c3f487fe801b31740bd8ff4800701345d680030e920b6440f40038eae026c58e83b500060ef45e6872b078216440f0800d177d000e3ab809b163a1d3c0a88002809b026c58e8bad0782013440f89a102f61c245d9415186ca05e40a8878b0d0a228a026c09b009a2c745d68ac905322d72006c8a5178a13449c3800d25fd0a661e08591030b0b9476641518a9a1f6a026c04d0eae2eb40c28151103d06163ab809b163a2eb41e0815d076e0d947fa817b05ea1ffa001c0031789013604d8b1d14162eb425d829880070f044aa85910eae06b42d993871fea212c426817b009a0614419879505ea0d5c1eb834301ba216c2688bbf170a2b24850950d0056000a42dc6dd0a3610bc5d94757974242c43ab87b50fcb207c5d647b58b5a0d023abca6d01361d5c58e8bad0a462b223abc32921522c742c885b3175a215c3fa83c11b922d721a0c74f23ea0d02384c4b706311a263da876486c718b45024157a1fe4e1204dc15701360d8c5d0409b82ae026c5d645a98eae16a4424808109923194344875722b61c2446d42f789920bda3c8c7e5245d177e21790828ba3177c91c93a482af026c0ab8bd906ba055c04d918f17b1016e02d939a82af1f3420a8156892b127c6284211896e2b620b0c1df09a2072424a851a82af026c0ab816106c617445418edf0ba2084454145d1857a3984570416182ae026c0b0874919021742355c4bb01b634043b245d18136055c0b08c1f06761744089868301b612ec2c785b1109644242558c028ba30cec01183cd09f309f416e86ab26d105861b18161147a2a0c4e68791139a42a465d8a5882c30d8c2e884f906521bdc1ea835902c113e64a489de848312ec6274161a9fa4e6a0abc09b02c2216c3a48c8102ae16343a48c81057a132412083cd29f221fc1e3868309f21cf625b8c0289f31d240f385b11096213444787950e7a24f4aad81f50dba3044049813b07aa0d6489b86d71dc61c8427c8e950655216e04d83631912307a0dbc93d1731058604d885b02c20d8c19d416190b60584635874919022de40db876490ff1d246408c1e90b7216c6448a3490b725242e8c363183d046603584c3023105861b18a808137026c0b08ba085ef02ec65e85d1006604b204dc09b1c220bda412c74f0ef72424201c3bb01a104061ba8cab0806053c2b081008137058404d822f97d6000453c409b85ee08bc04d42f782c204540b086df17fd059e05e86751a061e0a0b0c16101360bdc20a877b104a059c1b88a38904b0af4536477b83da0dc453642f7882a0bda2acc77b129d0bde04d816105ee398456442f782c2026c0d3822f0992207c17b860b109a)))) (q (q (ReplayFast.packedGroup 6 0x2cda248c41f05fe003404d8b0e88b34ba403b441f85fe0034332800287fb215c3fa8dc8801b01dc4a7800c83bb1d3c9b9400d801a01dc026c15d076e079417a83d3110236aa00ac3570099003600a81dd161e077403b8abb26aa2de4a7c800d17320f042c8832b8b6624ec11f884a801b077403b935516f20f04006432582f631720eec01506562aac19581dd002a01dc4f89355166e0c945a783d185ca0f42192c3db0d1a16342d9884d0f2a32cc1928b3e87a3163c1e183d086570cac03b935515c20de61d2834086570eb41a0807726aa16442d9884d0f2a32cc42590b71822302c1958c1f06f2174a195c8bd06550de6069845886830b948d1432b80ee4d542c885b3109620cc0f08c1709a231740bd851d1fea0a741bb849f24590b263f58dc883bb077416486472b022de2186cd0515790be66828b7a85934ce49ca81dd0c8e094eac08d0515c508d637982c883bb00545559395002a2c3a0e5c4bb1125053617a93ed027205320a0c059285504e60f58140806b13ec195401580ee0bd40c9801506ae4fb486393a90ace03bc0a681d503a204e441c80350dfd06de62c84d123c902461bc8a1a80ef01dc17f82d5080901de2d6834100ee024430e82ff03ba10120b6d1ef0f520c3454640778b5a0d04048861d15360bfc2028091001601dcaa9861d0b66212c4478a5307923fd42488c8682b3093c17a83591162094c110892524d1024617f84050c8e02440ac8749039604320acc2ff080a05643a781ca809307842d9884b216e0f2497f88bb0ba60124a1d415981220bfc20280770b1a16cc4258a5305f22a6a09bc1591821024611a874900ee0bfc2028647012210e4249813b0396264c0fc81370e960f0461f87730a1904de17f840500ee191c21c849302761d240e5899303f2304460b85310ee5024617f8405046a1d240e582ff080a191c11a83fd0b2206dc36b825b079a0d64458816d042e107c19d8091026e00840758daf00a6033a20fc4c3020906de1fe82350e920bfc202841f09321d2c2868a25298a12bc3db879509e206da286c11318861324278c3db0d1a371c356449985fe101411a83fd083e16b432384990682060c2c8874904b60f346088145127a1ea43d688330f4a20bc27890d889330bfc2028647182d107e32388bd079a107c3a581b70f5242dc641909e883f1d2432388bd04b6373c2c88c11127a1e5442685b1095e0d6445881550de6088439086510e810ff603b82ff080a191c11a87491326072e1ed868d0f3a371c37482210d1e072c2d0423587fa08d429182ff080a107c24c84930a4612641e093871fea034c0bd943310ce0bd41ac932889334ce457f441f85fe10141fe82350932124c1e08c99270e3fd436e80d302f650cc20f886689330f0408383d305ea0d648f78353216508d611a85ad09320d0460f449987fa0f2417f840511763fd4248c6dd0d7d11662d9884d0f2a4e64aad8a210843024c442441f87a609144df43fd80ee16b41fe8341169d0ff62c78077046a2cdc58783c3074a0b948ab43258e9e371c26486ac85f30f4c17a83fc8583151489c4091850a039c22c80ab0121055e2fa848c824f409473f8275207d01de17f8405024e01dc3238c4d12e203c203bc359024e01dc17f8405189a055c323810d057a03b436b83d90581085e601874b18610776323810c82af049c03b82ff080a3134323833b079a163425d81050872096a082c1570b6101de09382ff080a191c03b810481e31874086407785fe1014093874900ee23d473084c901da16b41ac80f107b2085c16986870e4617bc11386510d6103c636a86cf049e1ab203bc1270e920bfc20281dd05fe101403b80f10dee049c03b80d3046a1f3408683cd0676163425d825b29f2210c6db82e91821096e57f874b15c108d617f864708090776640810482b31d2c61f410d9dbe2a6a03bc1270e920bfc20283d90c2e01dc082c61d1dbe313440c407786b20bfc2028923024e1d2417f840507b2185c905820f217a0cec2d382f5285e06740aa807712420434082838528361ff434d892e82ab22c436a86cf0e322494110824f24d1049e17f840514be0d640aa825b06520bfc20286d7024e03b4a96858d114e35ac29a81dd0ef21b643528ecb1d8209c4761412785fe101417c8d5f05ea0bfc202942f02aa0c94458825b05f210e4445858b06521b5c1ec81e702b200841428781059a1a1c19e87bf0d321a7489c81c50b6606fc093884d0212024c3ca83a103ee291a0acc23512560b34169833d02b10be60aa825b06520bfc2028647189a1b5c17a8439285e0334531807715020434453810705ca268c4ea415985f2093a09bc58109be056409b832b0a19096e1ac82ff080a096c0aa42c18582124212dc6d707b20bd4458832502da1bf485e856710720f643de828508b24ec41668687067a3554413822104a61a7420f416d8b0210840b6825b0a1a1374110417d82fa3f62195cca509fa0caa248c0ed05ea0c94a1788a300410b062c0842102da08d4495825b0a1a13746e6425b884205b4a0d849083bb0ca446d415585fe10141ec8155126a0774309800b01da0b348cc86790b1a31342d984990e020d6412d86dd058112662d6869b0d32155c24c47019096223c710881884b7184c17f840507b2055449a81dd0d16002c38080ed059a0cf439285ad0aad) (ReplayFast.packedGroup 6 0x13242308421001a2abc1a0c10706811086079800d154213242c68460847f03cc0068421047e41dc2d9884b109a42dc447879517b617f443085068bfb223c85b800d10c22c8211fc421095e08fc30985fc8ccb18a432ec7eb005118a685b888f10c1184e1e0859107460d3449d45fd81e60f445a78c71109a14363ca945b16850f460798a9d07a22ab211fc0f30a1a164423083c10b2200345578ad70b660e9400f893b047e212a230c5b3109a1e542d34421801a13242db884d0f2a108423085fd28b61d140498b730c0b08ac47245fd801a171e55884c911d2558a298ce0d0e8911861d185b710ae1fd44e285b710ae1fd442680f308c20e2a210c00d0b6e21343ca84c90a622b2c5b084212ab514c62db884d0f2a03cc28685310b4f3834a864531878216442db88570fea212c0068aaf15ae0e94480893b047f08fc14c450d801a2c0c1e88b2a8a0f2a8ca2d8b3088c31e540ef945b0e8a557458584f116890e2e0148a9c86ff00a41a6951f101a2c4214bc35f29aa0f4c466802081e7024447080f2832b47a488a409181e602441bf81130b4e065437991b88143154c0af85832362141c3699216812303cc048815f0aa60a5a048c38b0122028425d837f096627f2050c0a1272a4ba423080a101220e2c259837f001a284450d8499869a1812230c09106fe0e2c45540a1812212ec1bf838b012212cc4f04091a5d20284048838b0b160dfc24c837f001a2db41d58a01120a118224cc00d14062e2c5b7899b0b6902860488abd06fe2764974800d155e0ac45584091a5d2162c24c939303be0e2c1bf800d014216d442688570f2a1fd40488cb329c2556c2788a2a81434e4c5088a0f01424e44a864499a5d21264570893115fd12661bf849913cd0e2e1c584bb25d20e2c286800d17322db41588b788a1b4ba41c584bb071614342c5939315c20f0c00d87f3103616da286c58b27262bfa1c5c38b06fe2802278c3a90e560f0c494889110191266006837f0b1616d442b87f5093200a44ef4499941e125e172892887174ba41bf8a2106fe28d4079858106fe154c0c990c706be22dc2b3838b141511860068b7113522d821c5c1d90bfa054e41c815303a904461df811086ff03cc19cc55304770fc41af849883471f3c394411185b63b32079ce110672068c088837f01e60d9c11d84bb1262184a19cc0f3187d08ee5d38cbb16e5068e1c58a2d01e70e2c08881a304760dfc07940f9a756044a079c0f90976163c2d7884b111e431c0c983d527520d7c2ae80f31b3243ec1c1833918c60d0a07ccbdf01f10dfe088837da18e064c1af84970aba056c1bf81fc852f0d7ca55423b8222068c1c5823b052e0d9c02184bb0673163c44c8bac852f0d9c510823b8086163c00683c3235a08ec45a91568477010c2c78a0b14020b6c13e8683297a3bda07cc58f1132282a021d4ad0086062c07c878680870f6441c8213029e010c2b38338834708ec0d18c9f183d068e0d1838b0226162c45585af109621343e58531146a2e6461c83a9013e1154173822b052e0dec1be84608477068c1c588ab146a2e6461c93a905d2027c11d41a3871604440d18367183d068e2c694ad092e2f341df8a35001a068c5af9156892f431c0c985c6871704440e4c191218e178c1ea835f0aba4fdc1c182fb060106463148d5f01da15742b48191031617b44b586c300410616626809a822338440e48c9f030a04441c584970a1a163c278438b8716044451641c9830a04440e49395171914369ca8b7283930724088838b0a1907261c581c90225184e4a48b568393162c0c281110392125c278c3c30c25125e9ca8b8e8393162c0c28111071600345178a1307860d34330418595ea04461c581c9030a0444a2d8795109a31640898c9f02c31ae45104111892e163c04d83d90cba13c40c981110dba044c2c78c592202058232ec00d193e283c9ca8b6089e30034507939916c1125e00684970f2a21342788c9f0d72288a278c00d092e1e544268c59022506160e4838b09e206140a5834d188d06161e1858f0c2600344fb83c30b1e0612278c00d092e13c43ca87ed109a1ae43cc461389760bacaa544f1801a285c9ca8b6e892f516c50b938516dd07260e4838b15fe184c55d41c9871620fc08984f115c216341ec85b3032613444258833111e2bfc08886dd0e6e538c24b81c882230d6c08844f18716003427883a30cba276448c8abc8cbb00341c584f10c8f16342d9851390ae13ee3fa802889e32abc4ee8ad709f624c21c5ce1107e20f541c5835b0f2112661ea84f08717144c1f8838b0c8e3044863858901360eac32e8b57093212b45da465da18e1624341834d1ac112661af84c90cba0bec24c465da18e15a42ae81930bc622542fa8075237a122a323d0c70b12144c1f8838b001a2f045c78c1305b60efcaa58df7096e2742289c38b07e22b1457b8ab7116e4ba456d438b87e20e2c97493ab0136516c3ca884d18b21fb41d58c170a262b1a1c5d2e907e22b8457f838b1591184e4f28cbb159112a625984550b5e212c884883309524a84666453587e2026a298c00d17fd14369748a1c89f712ec4ee44f1832607649fb807505f6225224fc2fb10ed12661ea87b28927249432e44918d3a1e0222cc03d22cd107e382884c801b0bfc006809b083e116424881670006316442b87f51202)) (q (ReplayFast.packedGroup 6 0x432499c8bac85f3060418142ed830203cc04285208303060400691ad07160f045b682ed0fd62b1a176d0b705da06040799221161d0bb60c08085140106061bc818085930b941e083a52826560c31487ea843f0f0c49d4181810a168425d800d01e62ca42c685130b6902160428b790052021407987d9070a32f40a794ad01760034264811111d2060459b8bd9175a101c115821f183d0a363ec8385197a053ca5680bb03020a32042c0290fb20e1465e814f295a02ec630858501e602141e0828d01a606045a484af025a01cc98880fa851b43a40108073024502160798b0f01e600a43ec8385197a053ca5680bb001a132408888e901a606040428b290456087e3a78f64810b16340424111a1d2087c0924085969e134c58e40298592238404280290b1a044400686fe810b03cc04282ed01ee4ce4176802902220be414642ed851a00a41bf81d705930214014828d01a6307c1e4873d16910a36014830284a70f241e28bae83ef0a64a2d8ba682232b84014c11103ee094c2c8808501a60f0410590b70fd645bcac08029001a0d344fb411184a607dc2c8808501a60f0410590b70fd60442129c0f305da00a60fb808504a600a2088c3a70221094e2c880d30782082c85b87eb22de094c1a686d884a70f041d3859101a6082c85b87eb02230b941f44029871603cc0fb811100522c746d48b3e805303cc0148b091626215c3fa933904a500a6079828d00521fb43ca8cb3167d0a36006828d21fe0d02088c1f705920444186838b81e62c3a186c30d01e6238428687ed109a240462c8530861b0a6416d83bf074e03cc006858d22b212dc591411181e607dc08882c983ee075c079858d0592094c3f9881b0b6a12dc583425381e62c440068b03074e094a164c6470a0d06360c6875483ef021406986bf0b220f0410590b70fd607dc08383e90d1e0b6c55d41f78b22034c1e0820b216e1fac00681f7155e2af41d18253869a20320fbc5910782082c85b82c883af1d3c264868d0f3a1b8c356408581e6075c1298085061a07dc1c58a20861b277c1c58aa2810b094c0eb80852b021d3c77c80e32672282a042c30d04a603cc0eb85a111c2169c04286b88b4f00349ca8b028b4303cc4f8430d84a6075c18689e5071703648a1430d81e6075c4eb800d15421ae442b87f50715094e07981d7061a094c0fb82f994424e5417c43fd8f521e543148eba84a7277c1298aa2861b03cc0eb830d074e0ff42d095811401168658889e9097653c44d143fd861a0ff40eb800d0b2213c42d0866508c11686ac08a3489e3560450a446183be16d442688570f2a1fd485084f12a190ff6186939501e6075c4f8430d81e6075c1fe89d9061a2a721fec1d707fa21ac0eb89e487fb03cc4eb890b155907de582939513d9075e1fe81d703ee0dfe5d6823f180507de230837f03ed11860eb84610b4203cc83b8b790c0616d442687951966302a2d0c1d715c112b65d7823f180911860eb846116f2132407990770e7a16d442687950d31118600681d7159608442e343fd8606075e0eb88e103ed0adea7a9583056e25121e8cbb1080e3092114c22915850dfe66882870d1a154c0ee874f0ace15742d08651277a1aa21a0cb131649075e0eb834107a211841fe8b8916260e9c07988570fea0dfa1fec591095a308c2c883fd0cc511860068b6d0b22003436943d183ae184c1a0c0f3001a0f445948b0f0b1a0d0425b8b3c868316d442688570fea1e54a8690a103be32cc2788b40851b2c0c6598b2483af07dc47081f7051a0d0423085530b4e101c14c81d716b9169e5e6823f0df22e0a230c341051a2bfc2038ac8868303cc14683410223163408886df163904465888111163d0d060798a9d153e22dc556428d851a0d042c884c908c10fe625b9146868307dc14684c90aa60d042c8800d0b66215c3fa8b9d157200a456843418a2212fc2c8800d0b66215c3fa8305156600a45664305896e177a146c4c901e616341e885a70f2a21342da8c59096e2e7459d423f878a038c25b8b4883ef07dc60881f7047e003418185910b6621343ca828d15c108fe0fb83030b2216cc4268795001a2b84a2d8b612ab6024c00684c911d207dc5b083030b2216cc4268795047e0fe425b8bce860703cc59b428d8dd21bda033c06703b107de2fe861306821b645c683a716d107d6444829883af0e9c1e0859103c2003476686611fea16cc1a5817b109621343ca81f503ee04ec1818305051a075c3f092391ad11b0e42b87f5138919762898b128c272aec3618613216e1972309c6c307821644105915d0c2616d424d865d111e4d6c3478afe8c27144c36143fd87820ff2298cd211631141e0798530847f03cc006823f0c261c0428385910dff16cc42687950dfd141e59085070f2a21342a68c5916651c063098ae08dff1ba45b986f7a8b62d82374ccb329c2301c0a58bd08c2708fc2fe86130b22003436186d30db300345b646d38b6621343ca8cb317d51b0e0068ad48bfb03cc29885fd0d7d021642685130f2a021235fc0f3155514c60068b28847f003411f84c90b1a16cc42687950d7e14c457046bf95962d8434cce0d2ab510868ae8298847f08fc21085910992118434c884b216e457434746998b2216ca347c74f266e2b221a4c3d70691108621080f3155617f63238b0b0c42516a210c4210b22) (q (ReplayFast.packedGroup 6 0x2a3c4448a6e82cb20f40c5816506e205940fa8601043107d60b2860103e905960b2818a83e70074529418b803a088a0b2c01d00ee062c1178da703e6007414d8a8100160a6c54b858b02ca08cc14d881908c2298a0b2c29b146e29240b2849683e7007414d840d03e619e4540829b04660a6c4a28a9a83170074005829b0fb62a5c2c58a8114da062c2da823389662a320c5c8570fea062a111c29b14a5086600e800b05362a5c00e829b151a470c0bd920b01a6007414d858d09522a4a0fac01d03ea18ac00e829b0b1a08645348a8f14f6134c52d4219803a0a6c10c41f5803a0af40058375017232ac1dc855d03e90866536879f153507d600e87590b5a0f5410989792321075614d8a6c83a312cc53441658966290200ed2e90052038420a81d10b22007430185b5109600a4070933912ed03860e8837f003b038499c81d101c20754014875703a20a2c0b280e103aa1174014801d095e107200ec59129ea32842da884b109a42dc3ca909f2a1a4284015808304321e1400e915d12a9075699c817d0b2205942da81f5109642dc8ae884d0f2a428414c814b177d03860148223082a088c11981d101c205f625988d481c316440b294f50b6a034c42687952a1a024c09481650b2216d442b87f522de0d2c4268795214204eca868093109642dc84f817b29ea034c01481d50a9a12fc07092510d461a5c0be40e18b2205942da884d0f2a00a413f81ed06e632a41c080e08447074411982230eae00a2111c22302ca16442da884b109a42dc3ca90a10842052c3848bbe8467074411984af07a200a420ec581017a19d4484913b0ade202a1e8c1d1046605946d983d1069a12cc25b8bdc87a30e9c2c8823f921e4f4a119c5530b2205942da884b109a215c85b87950fea427c850884522dd088e25b84b307a107d62c881650b6a215c3fa916f1b660d340fa41d1805207441f88415166e074401483f10b1a05940c085b5109a215c3fa82330f2a54340498b3f167a088c5a192510cbe138a119cdb30447059499c83f1169e2ca41a6848681d3154c07441d18052074411186750f06132492783790c461492111c02903a205bc0b282230006163459b8181077e0b7caa5422383a200a40b7816511c2218c2c48181165231fc5a141d183a20bfc29a800302ca2cdc1d389810c1619020e8c02912120742074c12b025a039407480b50f0e088a0e8c1d104664ea4069823e84672cb458a87ff167107462c6823302ca0d7c9d481930b6621343ca90a10276074403a849f0da108ce0c085b51096223c5a88b1c83eb07d45f542298f0e1072070c58f0bad037625080e101ba1f8c3b885170d6e13620b2c02902ca215405c8cab0cb604b4091855d095e034c114823316920f241a0886309590f96375854d13321e2a11fcc1f175a1e7c6054233845200a40b2810106822cda114c02902ca040405c83b90fb2215409684af0246034c65594f50cb608a43a7855d269908a658e8b3f0f3e2d3a0c5c3a305be4c820b2c02902ca05bc99c92e9005a08a40c58abf047e2a8a114cac1154a2224572418b82ca4ce43a78ac905be3e1a0b7c6952416470c07480e50ce6062c3c3816f046508466d9897282cb13ec014802d02ca2aac57f8229113a2b220b2c4fb0b1a4ba40b28ae3157e084444c416589f614d4974819f15fe2b2494d82df069a0f92016c6750f060de43ab80bd0992493c89d802d02ca154caa144fb95fe00a42c692e9082a13ec577819f15c212cc1e1834d100913ee56a82d50051138e25e85af082231ea20ac6750f060de405e9250829b0d5c0a6440587820f8a1c5c59b19590de648488e886e30fc44f743418eba235a194c8a700c5094e1e08252802b31a400a430b87e21052184c1ad0c390c0e14c8b9e85170a2c01442f9835a01da15ec2ff0809059e17f816680070bfc00142b7835a0af214dc1ad0651000622e8000836f06b41b840f383d2138a042cb9d022500a697482b716f200a417c82b701e62cdc5108591098216d44288793013e0b9ca5d4029856e021401481b7068230440148085036e0d042a682f9056e003460184bd08223ee47ce8fcd0d46328c14d41b780520adc0db81dd182106de17c82b7001a2f6460b835f036e104460141b798b2213441684d1001a06dc2778309061620a217cc2b7010a302a15bc303010a2e24589830306f20adc00691ad0d860034ac089f6856f0adc1c5837906062e0400691ad0b2212f436185b4856f0e2c15b800d235a15341bc83c10b220c0c0428029001a0d045b182f916cd0ade1818b9100520c0c1bc838b03ba00348d6859107822e0425e85b51276212c1a59109056e0bb688e867904290ade00691ad0b2216d442582ed171e0adc1618b5685db16441768b9887170c0c0428b8886f303cc587830386060e2c1bc42f98822202417c438b874a12cc172958286f30c0c079800d0cba2ca210fc58f043d0c0e1818d21010a03cc59f82c918710d060af8cc3110600f42a3430d877e2c72181c379010a03cc59f8b4701e60034259858b0b6a215c27d8b2885f33fd449d817b246d007e1e083a5003d0bb639581e1118231620eec35f0cfd06062598b3e82c308ac594408583ba0604042816083bb0bb40c0808501e6212c85b82f9166e28842c890c90b4a07745d642f9810a044c42590b705f206041768a210b16) (ReplayFast.packedGroup 6 0x6e409b85530b1606ec0158511042e12fca1c41bb88c62eb20dcc1df0b161344a2d814b0f521eb43ca882f109a307c27785b10e56117a0dbc02b012e096c2c5851e822316c425e821681a300ac0688111030324245ec83cd02c3077426483792ac5044617f853481a30ce406840e98056154c04b825b0b16144407484af042e10bc2d88fad109a32c408840e98aa614440749163060a085a068c02b012e096c09b8c0b03be058410b40bd8286051c56d402b8056025c068807703020f0499c81b70992242444681b9298a1edc85b87950fd606ecab293f110d22fcc04980bc83772b2456a8801157506e69ff8218836f00ac0688097267206dc111418180ee06ec0eb8ae115022f646bf8bac81a3060401580970e9206e415e817d039207dc48483bb01a2294c58e8f27161d07de3a48097005606dc6f28a528393291c555877b036d034648480d0837706dc54041b98e92467c0eb830914a506063e68b3682fb026c594402b805613243a481d706be0f5c470911d10c61bb475f86850ace15742b4882702fa065c463848f04420934294417da4ce3bf436d82210c3e1c4a097c84b109a42dc3ca915d02f900ae99c88e10055011e023812e82fb07dc55f4047868a3bf41a1877f07060e4c18a82a6805700ac102858b02fa011a015d33911c200aa088d163225a0174091402b8e92025c088858b030216c4425884d10a244244198815105a20440154111813605bc17f8402812f044404b81bb057a072405d933d0b0a1324484810d079a08cc08a91ad103e0d3c16d85f705121fb43f78993105a1e9430087d9197a04dc1c0813b09a213bc0dc840f02f6217c2454233837604440e48097267a0af45ec8909079a0de46648bac8393044415b81bb0e924d2408641bb8222025c97481bb0e96207c0e4853f132621fc61841c9822206ec3a58c3925d2025c40f858b0392118c4c941bba5d204440dd84c9246a42a41bc8bd9079a08ac7ac81dd896e085a0ddc1dd25d2044410b81370392264c0f081ba843329b46898a628223044410c82f70992161405d80970a221d242d6911d10c61bb475f80bd0ad2459c2ab848b0d260884987871f0d7a00142a8824d0691044610c84c9017652b43ec8cbd07060e041c2814f02220d7c88e86ed0cd1086604b82190f9a0c24529822394da21fc543421983ba05f410c80970b16011e2d8884b109a214485b9109106620544168811008d04be34280df8ace209a023c02b22ba2ecc1768bb880572c745a18b3f124e2cf42688411066e115410a842f0a3a146c23684ed09de114401584a70cfa1a0409780470c121ad406f82c48433162c3a48c4b23862124905867902f61b74069817d06dd025e99c809681e302849bc4097812e03c43a4831b0a22043432d83cd097e085c21782e51ef1025e0788749063604341468749063603c40868217012e264c0f081bb03ba04da0ddcc0b02c3307c26884550b161cac3ee8821106a134410a842f0e6a538a078c0f102c21d2418d819185f22f620b0c0f1012e1d2418d8993183e060c47187b90f4a0d440dd806f180503c617c8115012e1d2418d834f07460be415b89930512242417283cc812f1d2418d81911b4e07d4078401f8432007c060816105f205ac594809715aa36245ec94c5216e1fac0eb8909053224045b6409783060be42918097053a2f6418882988433007c060816105f22ca44688bfe83a32b542918b2882c3030404d8da702d6030404d8415001a07d400f883d17b225ec5ff40c1803e05ac06081611b120bdc0eb87c50b160d3c1d1864d04662c720b0c0c1003e058476e8aab0c9a0cd45704161818205ac2d4801f01823b742c58ae1033e0d3c6d382331591030600f816b04324cf411181f503a205ac10c822303ea4cf400f89bd003e05ac10c822303ea254417f864d161e0de40b082e50181088e0b58219267a007c2c587d90742088c60f8bcd069e08ce1df893a844708640b5933d003e088c6448bac844705ac3ec83a1069e087a10cc01f1dba1b8400f8edd069e0e8c10f8afe83a3307c3268b4e803f20f400e807714f2007400f8a80817b1d3c88e88630dda3afc34291670f9e488c110401f803e05ac0eb80bd003a01dc4848a5314da1be4531401f803a007c54040c18f5e486c7f6401f817a007c00e83a31536294c0e8884b18b1007e00e80bd01822a6c5298a6d003e298a060c01d00ee24240b540bd82d6132405e82f7018207d607688ee817b05ac34f816b017a007403b8824817b007454d80bd02db007454040bd817a05b445b818b803a29b20b6c01d14c502f600e807702d6132405e8675185204a48b387fb10ee067410940c182d6162c00e90a9197a02ec54d8a63150229b4269860101a6334c46580c082d7062c0b2c16b11fe0a6c00e8a9b02d6059414d801d07962574969835d070605b20b5c16b03174ce400e829b03162a320eac0e329dd062e0b2801d111207520b5c16b003a0a6c54d416b803a0a6c540816b003a01dc0b2829b031629d41d181d10fd627120c5c01d0536002c0c58a9683a30b0c1a5821e8317059425983c90e5616440f0821882d700740b2829b0316007414d816502d6007414d816503ea05941298407003a059414d800b14d61cac2c881e103a208662da886f08aa212c3f190b70a2e427a0b5c16b14cd07d62038a688317))))) (q (q (q (ReplayFast.packedGroup 6 0xb8c58e40478e9e08241eb86ed223a218c75f817b008d04166908104821b000419a80c1182d041619a81050002007c60b41058f9a02ba068c0f71df20d8c0718b36815f4ce419a8a2100020cb2050c001215200a2005c0010016008c0144087896e2ecc8ae8b3c809b0f041864043a72a2db2016c001267a05aa000c0af037a010c097802d01a20004026899301360f640f3833b0e9202841da827f19f624dc6ca825b049e027404382ac814306f4057858d005a03440008077008636cc09b833b025e0f3404f80a1042d010e0de802d015e03440008077009a264c04d833b12e2010c08c40878cbe021a057d339005a01340578b290e920b62026c04d0976057a026c115021a06f401680d1009a041208ac02d022a057a082c2d5079901360af81bd005a043406880770b220414026825a82bf04340de80010675045623f8298821b00b408a810d02a31a241f7410d8002259c000810d00ee33140898623036e1344192859103c216c418c884b06ee42dc41987e3092a081a08ad339053104360168001142902be0168749233e026a052c0af0401028620f8150810f32fc6ee8764805b021c05081bd026e00b40868001067612ec2c6866a805b00b40de8087014204dc10b80a5000216b408a899307b2010c9d0802b099a0fe408941158002021c0de833b0eca212c85b922128e2307a052c001010e0cec261825b0b1a31fa050c115010e028408680a5056e085c000833b00d600b44a883cd0b060bfc03f822b015b000c72540a1814a00b40c083b902fa02b4647895104fe057c2a9858305fe02843c784dd09be142c17e820324b6514412a8249086106060438115079a154c000833b05fe1004481412f8f42302a08ac02d059602960168087000206041ef833b04b60294554812f00022aa42a9800100460f7c19d8217097e10bc175903c814b06043a5808700020f7c19d811501490606043800103022aa40dc833b04b606ec097c12f021906ee04380010676154c0dd8c0b022a26aa0ddc08700020cec0168aa9004619d410b84bb097e10bc3b2903d109a21443ca88110e8a5574049810b0276114420781948373524c01641198232096a0c0c087037a096c000833b02330f349c281158f2a21343b24089813e25ba016c087037a1f940c0802d05c606f40438089030100b60dd802d037a021c0008aa90302036c34187d5042d022608a8216805b06f404387e5037a021c1e681b9005a071c1df818105ba06f4043810d069e013c04487f10fde264c3c987a5021a085c261806b230e046408b817b0126034c63e402d810e06f401689930302036c0e3800106be229408993a918ce1d9410b884b109a10bc3e88d2b1a5e1daa016c1c703020ea401641c7837613e40c041bb837a021c60f41b98302021c0de83cd18d6096a0ccc35f044e1c9a0c0c08700020cec47f81b9033200042c689e50302364a0dcc087000231d419d41b7800228b20c0c4b70301066600089d2831f038c50541818002289a0bec583299d04be25d858b1b25021e043812e81130e8c1a7808882f30e8c1a6866e82cf10cc96485f30fed04be3a491f50002044c3a49339223a379433c812f02ce28144f6887f1431059e2c5862d097616c4425910902ce11fc2558ba282cf12ac596412f800205841d1834d025d058650589f110fe289a097c2eb025e2c741e084bb147e0f8a097c2eb01122cf408ac06d0d55044625d8bde81e70e8c1a68d30805b0d340444003a34a4a740fe4001837a0004001802d01e6002c03b8909079a058406840f3800600045ce802d982e1d2c6214001a67200b400181670e92000414c817d17ee002c3c589090cf22f646898b6c80033484016800302ce2a5c0008c17069e2f1461a8909172217dc3f587ed216e1e548ae81e3168e0bdc57c402d8006059c07982990e9205f45fb83c50f1619e45ec80e322ba139c3dd8beb0fa600b43658b6c81e7348407987cd00062d1c5e28115186a00b40884115a7fe139a079c0f30f9a000c60b873f166e2b845d686c7182103ce3e680030e9203cc3ec838122be2d1c5e2887f185503ce0b3872d01e630d45a38bc50b22118a088c4a5172103ce2a685a50dd605e43c5915f0222290c342838127ae14ec65580f304020cc427094d10bda012c03986511cd104468af83810b4a063c0cc85ed0402157c1f240e989a208542088e371041000e41e8002812f1ccc05e88e6805744b4949805d041d000e015800300ee025c068c11517b1025e2c5802b012e096c001810d03ba364a001c0d10ab200ac06882ff012e096c001874b0b1603a429a89930eae30e4088950d01260e1c2318677103d03a601580030e960f340748c39000600ac0978993042e132428884b710fe10bc40f84bf05ca40ea097c02b042e132406882ff0a2206e404d40e98056025c12d811119650346015809704b6000c1d3874b01a2154c097890901d230e44c982170782025c12d858b097a16c418c884d02f61e540e390a0825f00ac001874b17fe0f340db816118710346015858b012e000c3a58ca90f2a21340ee85b0800700ac10b8181025e132406889930a2221fc00181b9897e0fe20c0c12f00560602097c02b012e096c06889930b16302c0dc8db3022232cc1e68217097a16c416a812e82231e54426802b0b1604420dcc02b012e096c068899317b2) (ReplayFast.packedGroup 6 0x176c086403b80360be4024803b16510446024801b05f203460118bfe807700ec1e080d101c100ee00d804905f22ca401d811901c1043602481910035038600d804905f22852060c3c90016000419540498046006c15b800b018207d40248951000225941a780770b1a008c0008b990d9216ca060c0c10092006c09b858f07860432060c0490002006c2c8834f074608fa024c8ff00910286088801a809300ec00080c11806012460b84db0a8a12dc2db884b216e0284510947127762cda050c001180612dc2db80a11095012600d80c100460adc601800b12a22de417c81ad0002007c510806b0091030600d803b0b1e000460881470b66212c42787a501422a1451040a1911e42dc005802300360adc4a88b7900760be400080bb099207d459b85d326b6126c3024049a96601fc11582e71ccd00ee47f80c0803700ec08a80e10786028402480fd0002298c00d87f310361ed407080010b1e16d208ac0a111fe2a0201dc00b07a603842c780a1009203f4000827f12a200ec19485b51096522c08a895d149903860a680a1809203840b280a102d6002c0008029075e04561e1800b04fe0ee407e81e500020f4c08a8ce10cf243cc08d9441048a091c003887b07fe352a0b5c0010052002c1d7891d166d0596070800b000200a41d7813681c3028402480011a0a038209cc27f07a6261c127811a81c30004ac080e0823709fc1e9898721e6091c2158431054d03860f081610002008c0e584bb01b21ae41bb95151096038422a891d18190386884858b0fc6145408d404980160124000801d01c205ac0fa8a5281c30004024801d02d6038409c800b12a20b24531413980020124016816c81c30004024809b803a0532024c9d30016000401483af13e2058403b872b0b160004024400b907a002a043c62103c5002e07081390016021c04d800112ca2eb209cc00b027229b40b0c0010052007455441398016000400f813902c24ba451c89c9272a257452b4161810e176c09cc0e10002007c0b08139010e026c25d82b082c3002c5d6415f869a087a070c00b01c104e60058a0a825f213442b87950fea078c4dc8ae08017002c097800b0b1e00042d9412f8002194a07aca4728b62a4a048c19323e5019e00080908017008c00580870136000407a80fd00ce04e457f8edd155204ba09cc023056e000485490fd01262e6416e8240825f4e545cc40f58046002c043809b000203d476e93ab188503d60a880670046002c15b933d1469019e0058087013616340118c1f077e0432005c00b00462a6c043809b0046000400e8067074601dc4e587f3103635cc6184067800200740148aa90b16021c07a80c1025e0b840c9835b2752034c25d855300ce3712097c001003a01da07ac001003a00a4554858b010e026c011807715fe30fc25d8c7e812303d4a2d400b810e002c01180012152024454d400b810e026c011800102ca002c089858b115616d442b87f5025e0e8c4e58a34825f021c2ed80c18046307a043c087163a021c00080c1003a0af4594815f027204bc04380011556086c0f1415f8182000400e82bd010e2ca409c812f0b1e021c00080c102be00b459b415f8d06062209cc087018200040f9412f826e021e0af8139053216440008161025e04e456480c10272058414c8001004605d415c87eb0fe642dc40d80870b6d05d60168bac82c304e4000818b0181057e07081398002101c09c80010182007415e802315362ffc6c181e282730004203813902a3008c57f41398002101c09c410d8746043209cc0c1005a0f142c88001003a0af40118c1f153604e45ff414d80462a6a09cc3a3069e0752060c0c1163a00040b08949018204de0118b4e8223008c088412f87fa078a08cc3c901a1044685482b681c3008c5e640c18002030468280e0821b000449c40e1804605445e640d18002072a060c077141600042034077946a008e0008023001a01dc39680d107b63bfc06040d18046011e3a782d88047008c0c28001008e007c0118d2117ed011e011804700460cd45ec4047808e2ca2060c3b506ae04e40a682f5244e4fb42ad40a587060292026c00103a229e2023c00109e1008e3a78001008e03441a780230f3a181c7cb40238f9a03440118001008e013420587ed0f2a078c0608d2115f1034699c80d11a420432068c74f00020cd43e680d0818300043268aaa808f1f34023800101c200740b580c103ae1d3c17f8909022103863a78001267203dc77c80e10209045625d8dc2820b27c406d8b1c81c300043a7933901ee3be4057c0d9031d011e19a8001267202bc0708a8080470454000802302d6075c06082f7020a348402341158002008c0b5874f05fe24240eb80c105ee0074082811194a6086454b86790f15011e1a783a3000216344be893a80471f340118105000204440148047161e294c4f882e9069e0fac3f98b3d103635ca023c001005216440238a6310d6274a088c023020a0e8c00090a926722aa4026858b022227c459f8b1d098224ca088c0010536560447089d2808f0e8c1a7864d082e22a4089402385fe000402385a50dd6008c00580290b0a1d3c3c5915f070208b41f68759232205d409a90d30a81011e3a78001008e00a400085ad113d011e08281132152162c99c83a30002044402685b522b2212c42b90b70fea0f9c1a5804713e2)) (q (ReplayFast.packedGroup 6 0x140048007183615fc2f685e110ba3044019815b024a2a04069818323b6307c10687b90eea0312086c001183615fc2cf810d0b91043e0008ef5183504360008549183503e62a48c1681eb168c4398cdd116503a6000845d1836132c07a8b37255e03c45d680630d06000460d875b1a22300c570814501d103d600084d108aa11742ca872b183607843ee88352636018c0c180c5180503c6000931b183503863978731009503761d391dd27e503461c0923c8193000462240c58b26134464a40c389d60a441498ed081830074052c0012636026c5fd8afd014a2d2c00088e1267230f43638bc8814b1d3c0b784028137000498d80a50002026c98d8bfb15fa31140008c41187a134439581df0b2a11ba058c00117f624241bc87af1729026e000809b263602965fd8c3712122e541bc835f0f5d026e2a9931b047600045fd8b4b000230b4620809b085e2f241a684bf06be3e2a050c2df1ee9026e2cb915d08aa10bc25880e3224d006e0068113274e006c9d0409180022d2a044c59b1ab1021e0008b94810b11f493d407b90f201ec849844b20f901ee227907480ef01dc0008b7680ef000450f89ff05b62822033c00d0109016e0008c2c8087347c025400d801a4db401d400d801a010c9b080430aaa3bac0218d1d00ee15fc02d8067061e1d6c5868589142a2fac5ff8b6d16522f8c1e1808880ef010c006936100b6010c2aa835f069a3e3a02dc0430eb62c342b385550b9e1314078895b0a220d7c02d807680cf010c00685550772019c064407798163044601842f082241b2033c3d306be065c03d81d8808700045fd800d07ea010a02dc4330c76059a021c001001a010c00e8a3300020f0c1be8b4b009b488485b87eb02f1010e00087c9001b010c9b6800d1742010c9738043118a0134021936d001a2ca40878bd8809b010c9b6800d1429012600080c480870034014803b800226ea014c00117f5007e8b4821300370e046cc400d801a23140008bc9001a2314000801b001a007c1718029188a00ec5ca827d0086161406d8e250dba0f540c9835f01220d0c466805b0149010e000801b001a007c01482e3188a00ec5ca94a3186d00ee00085950e5642a48908c37187a1344a508da508aa20841bd87dc80533844006401f80020d9c60d401b801a231400cc001146500360068019163a155407b80af1de100660008bc9001b006400f800d0eb6155458685cf167a159c07b80db098a03c459f801b16850036006810f003d008e17183bf1af6357200fc01913e21d6c2aa8b0d0b9e289c2b380f7015e13140788a29145a006e4ad84111e0d0066000800d074628cc5a582e30b2e035c6cf8d5d0f761f4c3bb801b188a007c00c8b94803f0004a508747186e09ec6ab401b80021d2489f8679095630b2006d2e9001a006c854801d098a2de49998749175a32ec510401d8002306a00dc00d166e28845d6889718150036000801b0766003462287612521003646f800c8037000460d8d1d183d003600088a11889002e1c082128003000400d800d05aa002a00dc83d0052002c00d802311ea000400f8bf68037008c0008029003a006c026803b0046064201dc0010052008c00e8a78805300ec01480230002010c03340298092008c03b800b155200a40008a79045e234433a8b291be202c2014c00b000200a44a38077809200ec0118067123e2f62033c0231429012601180d08077008c00d8ad4805b1b149f240238002008c016858f007616cc000800b0b1e077c1d5884b109a1e54a2d955d029204fc02481e3003a294c00f88f5152d012644790b70e560f242e9943b26b6321c10e80dc807720f4016858f0002008c00e80a1007616ca016c0010046038404380010135008e41e8023005a012424c858f000216cc426879503c62a02024c02d0046028400d8ae0805b008c00081610092316442b87f500ce00b41e18178805b00b400080290092058462c884d0aa6008c03389a90f2a557409d87450126302c33a82a90fbe0652033c49914410126016804906be154c033834d05d640a2033c02d0046154c1af800b0002163c00d85b310960b0c551819302c6054a024c0230036067c000815f13bd008e011800101c201dc03380c11552044c02493ab1299030601180011dba2a6a033c0230002275451180671dba03e203bc02d01c2006c0cf800b00460004014816118b221343ca87452aba024c09d80770aa6183c33a82a90bf60652033c0230002275429189f28077006c0978a3c805b006c000803b0b1e16cc426879500ce078c07a80010076019c1d5802d02be000401d858f0b6621343ca863500cf006c01d806715e902c60f383d304fe0ec487c839f018602c417d86fd0e9a0082033c067003600042c785b3109e1e94426879501ea27940a38a8480cf000403383a302bd019e00080290036002c4a38ae08077008c070806701c200ec2c680c080cf05840338c3e81c3006c0a840c19552058400d80010b6621343ca81e32aba516c0c3939914b902861d1801b0002087c1a784b48077008c0008edd0075012600d802300022b8c511939516f500ee0338a94805b000400589470051006e00d80e105f2012401d802d014246bc0058023056e07d4088858f01822ca2070c03b005a043201dc1110076008c00d82b70016254402482f901c2242c5b6403b8076) (q (ReplayFast.packedGroup 6 0x5645f1810d215225c486881d11765056602d815903e608169678b3c82b3056459e81f3821a0f0c02641c9a8e22cf20acc10d0786016c2d18a87069e05545748159037b04341e1805b117e309c17580dc82b3308c04e82eb0411055647b805a821b289c06fc0df26fe016a06fc05b25ca016c06f810d02aa018c6ad8a4e82ab016c2a7875b09960f0c1a98c27167a4abc6888bb315d20b7c06e410d80462a1c06fd31b00b5035e08687a90fd62a1c1e081c926da2ba41d380d7144e4afc3a488b10aaa1d8c611815918ee05542fc86e701bd035e06b83e905d60b944fd410da16e488451340d7837e245406b81bf0fce0794574916f0fd606f401d9129049604320dec1bf0fce079457480d722de1fac06b827f07a63934a458c3081af06fc13f82311679028e95f8c228047008c051805a80470d4c615805b1a72008c86840a380462ba406b83c901461d241d383531856132c5be818305121edc40182df0f2a309c5d9857b0a9e09340de86cd0812142206bc3a706a6044c14482eb144d008e1a983c901ae044c5be8023216e1fac0bc8a2681af4bdc051c35317020e9417282891855008e51380a317c60f245be90b70fd631cc5c087bb0fa6060c0f2867708722ecc61382e301ae008c1fd836b11b9028e1e48b7d216e1fac05141cb884610a422c8c76837b157cab9400f886617cc2f8912d001e00444a1418f842e018a0a5c5bd0c4a07ca0a4c5690b9505161a9835102a104de09b814902c2052c0c741378396051409b415f8c9e1bc434582470c9103661ef823f040a0f7c07e804901ee03640de815f1dcd06f61e0827907be06f213cd28d009d09de2928f0a84e74bdc033426f8b26210212dc455071504e609c8151074e04da09cc3a3075604e212ad35d0221036e06c80db032d094e06882cc849b135412789da813302640c941f585ca021a0b2c1f502c905760ae819b101d092631f84368487448c89542419e7206bc78c41b982e613d4956417f81c224b209ec55100f9030e0618ed2826304c409e8ff104e2400209ec26b04c6413a098d02d20d2099c7fb411787a64be206ac3d30df5026603482eb01321fc43c98d6481330bac024802901e60262041c049005215dc04881170fe21e4c06a8082822f0124014834f0bee026604c819481ab12e402d409985d6012409e8028810701240148577012208ac03482eb069e4eb408b80830132034c06d80d5032a04c43e387f1027b028c02787490786467c064413180d200a413c82770c5e065407e81b928ea090c99c81130f86016c06485950ece10bc178813d02fe135c28e8131107508fe00e933901920f0c024804d005102f60248029003a0d7c175867a812f025c05e8aca846747ac2e5422fa0aa41742208e8c822b045408d83c7023104561e183bf022908b6327865101c1057e18182e302a105160a2815e813f027404f8aba84471cac0644221869a058210fc4fd1061087619883230a81085610a88d30c96170210dcb5503c1086679f81af1e3d085e78e8e59035e3cf210ac8d3042a112c21e8ea2842b3a64222906e841b15849014209874e1752103c41b1d05080e741903d088e411a0adc8cf0b4615fc4b4815b10ee32120fbd507180107d60fa8087161e1d6c17f81ad03ee153c2bd92b10a864b942e78567098a044c0c18f3d0aa214148d085fe83ef2aec17f81ad02e62e340a1945b0f521eb485b87a511d63c742a481f71706238c5bf41f786a234920facabb03ea07dc0438203107a2de2101c54f02860eac1a78f150e3a3c7c5c6880704062e0422784cb1e35080e1d58807140201ac5c041f783ea0bfc0d681730a9e021a0facabb02860bfc0d68f1d02e6021c2d188f283e716f472081b51e1d078666b8c55035e33da0eec16f01c60c0a0ecc3b7198d055e110815683af185430d86b083ab016c2088184839f073c7e781d51f91073e7e48f8304e6099c1388e5d1ec23e4c0e78ee483ab352438e8f831f26098c1378f611ac639720e8c633139500060008df88397000457940638002018a0e4c0011235071e0008b4c837b00049f541bb800229820dcc001136906de0008b5a832f000458d419580022f220c9c001186d06460008afc831f0004548418b8002303a0c4c001177906160008c3c83030004619417d800230520bac001188105be0008b2682db000459a416b800229fa0b3c001181105960008b6a82c700045f44161800229da0afc00117e1054e0008bf482a300045eb414d80022ff20a4c001148904fe0008a988273000456f413780022b4a097c001176d04960008bc2823700045d541198002307208ac001179504460008b96821b000461740f9800a0044078c2af1219025632f8673012a04e2074cdb50c1903160008c1b022203e400081191816306c08a8b370222300c26580f11502153c608810d105620cc06280e902f6470c60f41198002306c08a8d5b166d04366018c11021a13442088c6d15c10456601842f0002306c2cb81110aaa23ac5408c1f030617640008c1b0a3a13442a78c10822300049728c1a821f093c49282d2821b043c0008c1b017604342bf8111261e459c1b441118002306c2bf80bb091615a41b4410f8002306c2bf8c0b18224cb460f80e926fa305a086cc03021a043c0888a21182e001459b94c3225a12e427f41118002043c59b810d182e) (ReplayFast.packedGroup 6 0x1bcc39d407b808a0cc41ac91d324da0bd41ac86f3008a0cc439d8381044a474c29581a10142055c2c384c90eae01eca029434808b028402284c90b0e05ec35283590dae52720bdc0a1008a13242c3815786b21bcc160404581420bd42ae855f02ae08141ac86f30582011429b817b0b0e06a40ae8007016e0104183812c840b055c35883590de60b04240815c82af02842ae855f1b9e1bcc32785370a8215140d481a10b0e055c2fa82050259089678582770b0244c20bdc2c10aba157c29b854102ba1c3c8b2952a82bb0bf40ae8f9f04623eba0aec289049a3e62050c359053615fc85885850142059c858822502da34840fc811902361a0c146825a814305ec2c1858520ce15fc0ae806303f20d4c0508189025e0a34051905482f716140ae806305660d4c0bd42b395ce199a0bdc57f0b0a0a6c112815d00c60edc2ae855f038e0b9c3a480910b361bcc04e82b30a8205ec0d481a1196a17b49a1409d8aba157c04e42e79f1e0acc7cb85830b0a419c3528f8b1f1208cc7c8429b8afe00ea0c5c18b0146059a09cc0c9005204fc2ce834f0271036e16f8194808f0074690800105ce1d2475f8de52672011c05284330032044c07b80db05350b9e69080010f9a1d3c99c8047014a006407b80db1df1000699c800082730c5c8b74001808e05543e6801d008e00a40c8804705ce000409c819501220c34ab28174861b47d43a484188613418c82a823320b90c1681c904104963a1a17ecfab1f3608cc7dd42fb9d62092c84442eb8afa173410685cf22ce441402082b885cf04fc9a2806283e33a0c1259034837b411c81a82332079067e0778f788133026400e409581b20242021c4310085024e1e9827f27dd01a617582e716f1016e175801d05ce0bac5bc82eb05f60f5417081e704fe0254540806911862b845ec8351033e050c02d82fd0f8207c46058093098a06f424642fd91862b845ec8a8102861e8a02dc65f0cea302c3e092a900b502563f383b51b2a02546f842fb85d6270217cc0ef03923a7a17bc6a9013e5622179c0a31ca50bc643d8381222d094e456827f04a50bbe077811285db003408942e99d3608c475242c9a0f2421c1258eae8117022c16442e39f760a447cd410b9cb2042c764408f8af6136c976808f0af10b8696780bda5d202f216ece4105b3146472a42cb81de3a82164c47508b5054e0778152858f001421442c586d633e2161c3a30f4d0af67c98e5d03663d0215cc54f261d09ae715826b1c590ade2bf800d25c6044a158c107008e04541f487eb111e065494d80c8855f223c3e882ef0fc10ab60689116833319b40cc42a7871a51bc068429d9f8a3eb41198f9c853703bc7764299806e10942bd948c829315840a44293845600a2011c45300450a46226802280db01b4011428d8962008a145c44b00450a26224802284f3111c0114265888a008a126c4430045092e2208022846710fc0114231887a008a117c44f004507ce2cd81f282d70bd40b540f582d203d207cc3b901f1088613f82f2812f025c39941f7a4f607da0adc3b71135053e0a7815a814b0f7c05240f385be03ca10fd3a9127d07060e0821e842f03f40334215800a0d82104c0c51441081e29782c6840b18548ba420387921bd20f9c3c7099d075e1e9842a81c303844d341d38c2a21c2082c023040e450410140af815e041206ac1a901d6091406a41b785ca0b7c0db41d18dca26b20e5c59f046501ae0358022839312e4011413d80a604f205ac03f016a0db20c7c1d3031d0046004801100f905e60bc8022802f005c00880fa816b02d443d84e880f701ec01140ef885e008a04ac27f0ce602540778dcc834b0f648918243097e0cbc0d24097835a025a0dec5fb055105e611793831d12111482940138192007404381930786004a0b5c3591e15059601189a5226209920acc6d50d9e043a037c06f004505560a2822102d503b60eb842881bf20f407693a901bd04364f1802281bf4abc076871500c6043447e80df02aa0d4c0fa8f7482ab4abc00e410da55e0fc4076871500c605146af837107ba037c0c8949b0051037e1ec80ed217a15742b388f51abe4abc1f8837106b21c5419983dd00c6241c3d8853304fe0a143a183f302ca1ef4456869b01be04846f940df8046048c01e87392115035e10a8022815b422c01140a38822008a047c08f0f19008e41e8022813b1bbc393405b813a11c2011cc03004623ac02d40239862016c051820501be289c05181ad00462e041e1922111b242dc5d987eb18e605e41a580d717c5028e0118b8101be289c1e18a8706a631cc3f590b70392037c513802317020f0c543835318e61fb43ca806900fe016c9c28ae90afe028c87a80ac814723c402d402380462cf4051815515d1028e1d3805b00462cf42d1810d07860bac0ac8a8706a606f405183e282b3016c011820481471eac051402382b207445f183b50e9204341e1805b04122ecc1718d910f6e42dc3ca87eb00462ba486892bf07c6308c1a58675098a0d4c54385550ec655a41de81ca804707441048bb30b3a1d24086805b0afe09cc54388f92662008a0e8c10d03a22cf42ce81f321a2367c5d9820982b20b545f141f382b22f8c0df81e503e61f9c5d941f383a2101c59e41d1821a016c0e88c2303e62ba44618823176507ce0e88c23021a0f0c17592f083a3)))) (q (q (ReplayFast.packedGroup 6 0x25626584af099202ac02e809500c601bc00480b7017a02fc0238e4f05be014a05fd2bd06aa095a05ec00902c607740b78455078a166c105838b0f761a0c3bb814d094e00044d98152816f2574027c0090322018c0238115009e014a04ac4cb0156065202ec4cb0156065426592e9003a132c974805d012a02c670780c080bb0b7c03380ab099202e41dc8eb9042a07eca6f812307260e34140822901f6017408281cd067d025626584c9012902ae055811f0242094a055c49d0d421a6c87982d1023a034204cc4cb25d2026400e409b82ca46ec12c40998cb60b545ce809a812b0d946d98211006a1192041c2f5070e1a8431e822d01a2385477e89b680ef153404d801c80cf132c004405b80b608cc0658fa280b73f3c2518ef280a7046c08c81670ea605b201dd1bb021900d60ea8192805704840fd40098f9a20f402d800900c600ac00180130321002600e802b00b6002406f8019010e020c09f40098056021c0048019022a007402d803b005a31cc3f587d10fda01dc01a82550006064201ad3fd032900b6014834f027d002600e80090c0200ac0838115036e00d43a4802d05621fac1bc888f1ea6044494d8194806b00ac00e81b7001218040838191022a016c01a834b06b200a41f183790fda3d4c3ca81e300a500d6004802b06420f5401a84c90d5a1ac42f7867111f61cec2e84035805600740db80090992160419083d50ca2193c3f4804b08ae427405580b71b421ef4058803524ce4f44992952e8057016c004802b0032019c30080df064e018c00e8191022a00a4027c14321421e543f6804e80cf0c9c484402b80b603f40048c8b02260f5401580ef00fe01b472a405b8012154c11d805a805b06dc1f4401f8aae10a40564009803e0064033883d00124eac18581010181002600f8019107a00740c28067001204fc0c893f30f5a20bc04a81a7062600b40ba4095803e00640338009032204fc00580c9107a00740c293f30f2a1fb406f8195078e00a4027c0db009d007e07e883d003d019e00c8087107a000c0c883ad030a037c0ca827d00160324111801d05b600740c881df01be06541e383d5275616643418067027e4fcc06e87a906960aba033c30b0181002610f80e50bc602e41dc8cab06ea1574004401f807600a400e805b027e061400c834f028e007c0c8945b0f5a1e94a01401f8006007a02dc0bd0031007e01d8019003e02440c280290322002c064945b0f5242dc6c8823f0329007e00e8019042e024400c80d9027d006e00d83e102f5006e182801b10ea092c727401ba04a21f4820400d823604940c48197199e04ba005c00b001a006c1ef8985008d003600d80191a421f341ef80470226003404a813e8017002c00dc3350039002e3e68091010e0b9499c911d0d820652001c0030016006c730803a8037002c001801b003e42a417d405382c208ac0dd4051994a4a6411c82371e6a03d200fc0030bb6002c00c805b003601fc0368e4e803714fc033400b9ab6000e001801f04e6168c2bf801b029e21741f680b3014e1e1c005401f80060b9c10b801f0442006200fc003042e006406f82eb03fe0aec0638d171a36064c0148185032a05d426880f30fea09ba001c003003e00ec17185e30442018c028821f01ca0d1c0ad405180de393a00fc8f10007018c00f800300d603f402885db00b6393a001c0630bb6051400f805b1eea000c00f80fd07aa040c1a380310386083a00fc003003e02e404c82fa803f014c00180630032168c2bf8051048602fc01e8039003e0a3c3ad85cb086a1c74086428f9eea393c0da8f1284870064476800280a70c04029422181be0882029c00300a602e406f8099044306dc1754099816623b2029c01911ee0064028857f0006176c8d2943f16a6007c7258d8507b20884a548e530486043472a82311cae1a6c167833304c63942001c2a30132429c2bf805100060bf402983011c52392c1478a00860301bc03140538132429c151801f00a2393c42e9295070204cc0298f7704963df421a8f7885fb026415180510207018c2ed805b21e102662ed80630546006402d8ec1099a3dec081809885470a8c17182fb85f60baa151c5a30afe4a5442e8c850702039445980332625007e2bf85a3003d03d673e8e7f04663a12029d13509ee03d2028c05100a60a8c9e1885c80a3168c8b4821300a20e049e542fb81be06dc30093ab05f63d4c1bc82392472179c219855702090bee149808685ef160c8c5830082230444115814c85d7176c00e42e780ce0b8e1dc94df06ea32ac05c81010aba1e6c3ac949f00130f549d588b9001200cc0208b59025a1a842ab802b015909de13b8f9a85670acc81942c185f641ea0f8c1f120790ace740824b20750a6e3a485c3115d09de72b824b1f5509b672982891cb5096e71f824d1c71089678d8f1f045e38d2102c28b1f3d06b638e826c8353092c7a740bb898e32f405d82ea83434b248fb929321cd066e0cd823104ca3a720cdcea7051641ca0bdce631f52092c7db41579cba3ecc13c824b1f923f3c7d1854f2a5104de1718e56814302840d6875b026d028620981ad026e132c0d68187026e02842e281570a79028605082611cb1055ea83914103ee0bda050c1ad026e01ac265818680f73ea47e182311f6d01169bf803b008a066c37985dc808b011403d83d32376) (q (ReplayFast.packedGroup 6 0x519c358401d84623912009c83d003a004c0248009005201340484013805a0f041df9339002500b600481c68037066c1604017807a04b2009c009032d00062658001107a0072000c0010996021c009819504fa002404883c501c6166c264819308aa12bc0db81f30fae4ffc06440138026132c2648035002e132c2648001107a004c00d8b9d06be12fc0438045228200b4265903110ea03bc0be4045802e132c2648001107a004c00d835f010e0074172887508f6014c023401789961324000883d0026006c5ce835f097e021c1e98045002e013c00e82e500a21a74351878100a640dc0de82750e0603d403a829680a70984898927b02623d4c134829504d5014681c82610135013e3529141005a40e200bc04509961324000883d0026006c5ce835f097e021c1e9840f03160b941a6804f0d4a0c140ea801702c5013e26584c9000220f4009801b173a12fc043818b05ca013c820823320a1013e00d8b9d097e103c26584c9000220f4009835f010e062c17281bd07a61a743818781119a075442d818101de049a022c4cb0992000441e801300362e741af84bf010e011c022818b05ca40bc81286a5046640aa023c47b226249ec06140458996000441e801b06be021c811802d85ca007200dc4cb0002021c26584c901be4ce441e8013003a018c1d2801b0e92071c0648185012201bc1a982c304060d64014401b8996132406f883d0026006c00e83a500c612bc0c98035012200b4354865f08da20743fa835305ca1012016c4cb0992037c99c883d00260004111801d030a018c0c98091199e05d437980d5006a1a1c016835900de0b9401d92a700a100b626584c9107a006c00e87210e4e1c6432a802d1f11006e2648063107a132c00e84cb000201bc1a9801b253200ee04382e505263d4a00dc3d30002132c1ac801703ea39ea00bc64f0d36000408f928b05a605646ef401387a601140238045002e09241e9832102be043c2f48013031a014c248885a8027132c00d8191107a4ce400084c90025005e01d804f002e1a74345868700a7154c1af81a2809f1a6c00bc03b07a61e0402282d1048a005a01dc04500360f4c00084c902464f643cb803b019e00f408680478d360b44169824707260e141cc83210ca205fa01dc0450992006c000812327b21e5c1e987810d3600ea022c01b107a011c265933900021324022404781ce03ac08f8016808b0644009c01300c500ee01d80628037160c00d811d0bca07f200dc01b07a6045c16682d30d0e011c02284db024602cc05389af02e2205a023c58302424de40fe816900f9011606f84cb267216ac2c181e505ee048c1c4808b090a17b200dc58303ca4ce406f84c909960e141cd8285050e116c0228121023a02cc1f682f700f2091434d801b034216ac27a8501015901161c294cc803703544d7852d00c9005e1af8886801b363c002946706b2020a000c00d0036000435186730cda1db404c400180020d7c00d4001808a003400091bb0992005c34e86a5021a44c41548c49023a445a00bc01b001a005c6a18098802f011c022801b002e00344ae84cb2672013c928891100ee076a027c001001a02a414f81d6808f006c006827f055204746688098808b006c00b800d04fe257400084cb023e04841af807519a20e1c0228d63008e4944156925b0d3a01dc394404782420e1c006811f008a009413f801b00ea0a8408492f280370034000801b023e04847728045a91e0bc200dc4c900c600048dd801b00770434898801e8037132c4ae801b076a0554264806300de00ae728871d1cb1006e264800d04fe00048dd878f021a1a84871946b215e02a40eb4017801a09fc00091bb09920ee448b86310cb61e3c3508ee502190036000800d00aa363c429811f2376005c2b98ee500b60b5c7ab401789920004006956f0bce01546c78853023e46ec1af8075084e016c7c58f7904e23eba006c4cb099200044ae8067095e003434d86a51b1e555c0028123240a02e4023801706be011c8dd80530036073c7c584a31dd1005e0318053032a01bc16f8e4e801b132400b9131001a018c00fc06f1c96396c1338e4e801b005c4ae84cb09920004033800d04222294060401780760002006d1bb03ca02e41dc94df195607ec091855f0aba158c05a93c108d2023475c83ff043a007a000c001216200041d8801702420a9c96840018996003400080b10002003405584cb099212bc02780bd060500062658009002e0484000807300ea0d7c02286a3005501161da82ab01a2540c3fc402b93220ed402282a5055619b4015822724be0d12022c283044e47c2015c6a103310006265800d015613242578001012203240c987530329003600b8121023e02ac26584c9077200ac001885529be32ac019850f00c601f4005855f0aba015c07c8223068201142ab800c808b0114655400d9bde264400583870a72003458086970d3a1a6c29380d1063e1bc40704017812a0d0405584cb032a025405c84c900ba018c03784cb017e005c73782df02a235ac0fb818b1ce5005e04a80b90d6612bc26584c900ba018c04a8003016e02fc05c806f0156005c6b581f7006a39f205bc2df016e05b200bc0030992018c03784cb095e005c0b780b71c6102fe04a80030172017405582ff0246005e1dc80b909d2005c07840b785be059c22a82b50715) (ReplayFast.packedGroup 6 0xf47bd8007231e00ec01a815d1e361c5c92f802700f606b403b8016807b0064003918f007600d40ae80e70e2e497c013807b035a01dc1f080971e3208c478b40278062071200cc00701ae1c5c00d8179231e006405e800704ed006605a83e10189005e1f08096800f01c402e803b006a005c03280070032014c031826102950066011804700ce154421484250bd611cc4c54007802e008c0238067009201c402e803507aa084c070800708e601ca00bc01700aa006401a871701ba450200cc05507aa00641094017806a005404d80170e221c1ca949141007a0114027848f0ace35543f44017802e024c01d80bf01a600f401b8041004e530c07f89d281a7005401a80ec8127017401d8551006a54a400c4017806a005c00a80ec80e3079c01a805d007601c42a89529084a014c00c4071812600ec0f7856d071e15941ca80352afa0d0c38387030c8a034c038804f03c200a2069c005048a10a498784250bd21a4402986a6817f017401a80da803b00747a681a91c8d007600e826505163d2a058cf171e32092c71a40a1817e396a035c06b05e5009e01380a11ba206bc0da82651e8d028601380eb1ba206c4724824d1c89006602e8018804f03640138f3104ca3cca00cc0f510ca006401a8095866614947344019806a00ec07a80190a4a025401e8859085217ac2f385e922f20054413833d1311025601a803b01ea034c4328077012a018c83380a10449025600a809b008a025424785510161034e29281c109120edc0b540738af21aec1038720804f0364069822f1e5d006607a8865006a04b401e84290bd645e493d812b00320164013847700e600f407640f5886a057200ec01d1c8503ce09b822f040903c672d824d1ca903ae7468e8b049a3a42072c0e5061102d600080b50565039e0008f7b1ef208c47bb40e581ca08c4144905e81cb4164126905281c7429435740dd808a013a05ac0b504620a2c73f40b59cfa099481840658046011c0339277008213f423e847308f202d42f580dd026a019427240e18c2a00d40298422819f011c0338579019e23242f5842281bf01741774007808e019c2128423000e17ac2f488c908b602d206ec041026a211ca9940dba25a10cc2f382c681b3096c71d40c38186244a06ac2c905d20a2c132907081a709e41268e3a819f016c03384f30169032e72c8fc505223e7205cc0ef017102d605a8579009a008e1c4802281933cec79c82311e6d031e10d80628187001c32b4033995e00cc1ea819d102503062a8818e817f396413c8fac817b07241468a288177140c0ed40b99ef23d5c1318f8a8097012c1278492816f0054028400982ae002205ac29b001102ce05d800881630ae400440ab85320022047c08f001102a68828008814f052400440a58396002204fc1b90011026e106800881331d4400440959ab60022049c8eb0011024658b8008811b21b4004408baafe0022044cca70011021e95d8008810b150c0044083a562002203ed2cf001101e68b4800880ef217400440758b3e0022039c5bb0011019e2dc800880cb152c004405d8a92002202dc57b001101562d1800880a7131400440518b9e0022027c5cd001101362e580088093171400440478b7e0022022c57d001100ee2aa8008807318ec8dd832f05a100d62a78008805b1d7c0044025801215ac2b180230b9615d41ce85710535008e011802d0072009400485550a9e05cc2a484c5045a132c1309163030e33c4672823319d100960048039005a008c2aa854f02e600941cd80fd098a018c24182a519b200d429e4039801200e42aa84c500c601ac62b4039801200b401185550a9e05cc265818719b100d604f8c8c805b00240118025072e252c26580090aaa153ca23800923aa1524262822d24ee00d2011c0090ac608040118439010a08b4265802c806b44b4086402d80124db403f8d2918ae0a446a0402980520022011c0090a9e00242b183ed0b8a000415b87590a9244b40048563040202141f680390b8a000415b91910eb24754011810c80531314031402387220e5c383871d0685006600481bf0e92265200ac75b0011002e72c8fad04963e72004c00b107a0022009c6e72921002601480230322004c0648019018a088c00a813f06a6004c21c81850032005409f8009012200b40ba81f9032a1a0c8ae90b70fd6036c1628404805b002400980910032333c660819302760762014c013005200240488019018a00b40ca915d216e1fac079402d80460644009802900320314000823d010e0b941158f530fbe48e494c8237269e035c00292468047004c0118029006a04fc0a18019018a00240488001005a1d24024915d01120654069812b0252011c0188093008a00ea024d2150f6d011e0098019000204ac3be8128805b004c09f802900120244016801902724e043c440358026006406281ed00462e7405240238026006406280c900120244011808711b2065401a82e505ea0d5c9f688b1046a44440cf8174806b004c00c80c5027e0d641728d0a8047008c09f801300320ed406283a7001202441ac82d5032a45743db879527e2061436b8409262d008e1da80130032031406482f5074e0024048802d05aa036c0ca80e322ba1a0c3dd90b719f21f4c40887eb114a387c13d82bf07c605d496b825f04ba03bc01a8022802f00dc00b4045a5e6))) (q (ReplayFast.packedGroup 5 0x2e74002800105da014c074800f2ac21a6c3508a2900fa4384004401185c201a487082ac801b001400786a5014e1a6c350800100220d7c9748f7d16a6184415480d10c9e00340098042802f2e740079561001500465ce8005001e558400082ed00a603a4005400f973a0054007835f0e4e1ca496480bb0159003e1af8015000a014c394800f006e4c0a007cb9d22c60a72004c0ef02ee3b142358fb0800f000c0284005816e000e02e800f000a000c38e871b000e002402b80e2800f000c38e8007001f0014001871b0e3a00d40078011017e03c4132822f1f5d004600280030e3a00d438d800f0a4a546a007c8370d61002609b80f304d9001e0ae800580ba00ec01a8067008e008c003916300a644b4002800f03d607940f480c7288e0082003c00100061c7401d8007003204340f78064800f000401d807f000e000c385802f00021c7402e803b02260b74014824104f20862003c001006a000c38e8019012a0432001c00300a601740038113002e002402e95610076274c03f80ef039201b474f4007802e017400495610e2e000c003803b006a02cc3ab801d003600449459405035a298c3d78a78803b005c01d918f1501005e02e80092ac21c5c0018007231e00ec00b8027012204f400e402780ba001c0049561003205e48c7811306a601bc17c8208802f002438b8003000e005c04d80a8802f002400b8707007600c49308344802f017400495610e2e001c8c78017003b006c0624017800e0174004956102f200740d9870701aa0b64089400980ba001c00480d723324e92004c00700ba458c0ae40038012017400192c923320d12004c435000700240018007002e032200dc17900360f8405a40178056009c00b803b00c61c5c003887506a6416a015c05d005600d461d80a3186900ae01d80630306000c01580351686028c59f40278006009c015c0550edd009e01d8063231e009c0c18b36804f463c02e8c16802f0024003815c8013001c004802702190026000918f00ba044c02480030076018c00387070d36026403f82bd02f600bc39a80ef1f1621f460f4003800e017401d8035002e00040898027005604cc086869b001206ac0019165007e02e2004c10d0e0e0264017804902f6000401d8063006a001402f8059028200244b6873517822eec0358a0c805700ac01d800700c6005c0138001016206d406f8e548057001c00b8027021a3e247c5824b0055009e0008019807601fa00bc03b003201fc00c805d002e32bc02a8032802f006401d8063000e463c01a801701ca1c5c92f8027035a01dc01e80970a7a3e2c233887504623e3201ecf2d1e5208c479540178032) (q (ReplayFast.packedGroup 4 0x48dd80090022003c21686a90876186404e831d00fe39a2007c00f001a01540f38053000a000403c86370ed2190c8f39415011e14eca99818e8023003402a92892a92434a007c3890049002e001800d00aa002c02986a5009a029c02d9141001e005c05286390d42000434d800d00aa19440098010802f0034936926b00f10046002807f294e07c40218b52801f000c00280010226558403f82ca80170034000800b00060f3c01683f70712185c02a81e7000a0134053805b013e061c03f8e3c801700341e7802d07ee0e1402980010112022c0408005001e1a6c936833326c6479ca0a92050006002a007c00d079e00b41fb8389070a185c029800104a202240458005001e10d4008807f0219004600683cf005a0fdc1c480890116079c02980cf01861964354400f819a01540f3804d014e157c04f800f02163a0a007d1e70156069414e400d80060044006800f002e1a6c01c800a802f000c065401380ea000c34d80390ca2193ca53804a802300140299131001a018c00f8053000a1a948a081d3240a00d404280c0801f0004057800101ee000c778400d800a000403f40098be601840e84005800600140008b9d0226001400780530012481c0e9835f03b500269748f7d001a0014007869b0d422e7400082ed00a6005c0748011002e) (ReplayFast.packedGroup 2 0x54003800500a6018c03780010006003400a808c8003000c029800b001200048b186270195000602980010012044c0058003001a0154007805b002a0132007c011059500260058003001a0154029801501060024007801184c20a72007c00300160284004c015001a01540418087000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35902 : (runProg 6 (evenMask 217) (s35902,get4 s35902 0) p35902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h16 h20 h39 h44 h46 h62 h80 h88 h91 h100 h103 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3639,Z7552,(R u1 Z15 1)⟩,⟨(R Z721 u80 80),(R (R Z4811 u62 62) u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5710 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2521 113),(R Z6602 u44 44),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3854,Z7758,(R (R Z193 u84 84) u100 100)⟩,⟨(R u93 Z1076 93),(R (R Z5010 u62 62) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1967,Z6020,Z1967,Z1967⟩,⟨(R u39 Z2806 39),(R Z6821 u88 88),(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨Z356,Z4156,Z356,Z356⟩,⟨Z1309,Z5208,Z1309,Z1309⟩,⟨Z2180,Z6250,Z2180,Z2180⟩,⟨(R u124 Z3083 124),(R Z7100 u44 44),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z517,(R Z4553 u100 100),Z517,Z517⟩,⟨(R u93 Z1484 93),(R (R (R Z5471 u62 62) u100 100) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2360 109),Z6414,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3353,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3682,Z7622,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4857 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1756,(R Z5754 u100 100),Z1756,Z1756⟩,⟨(R u113 Z2557 113),Z6664,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z267,Z3976,Z267,Z267⟩,⟨Z1139,Z5060,Z1139,Z1139⟩,⟨(R u39 Z1993 39),Z6068,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u120 Z2878 120),(R Z6849 u44 44),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z392,Z4227,Z392,Z392⟩,⟨Z1350,Z5236,Z1350,Z1350⟩,⟨Z2217,(R (R Z6308 u16 16) u80 80),Z2217,Z2217⟩,⟨(R u124 Z3100 124),(R (R Z7200 u16 16) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u91 Z554 91),Z4651,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1500,(R (R Z5519 u62 62) u126 126),Z1500,Z1500⟩,⟨(R u109 Z2411 109),(R Z6458 u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3430,(R (R Z7448 u16 16) u80 80),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3737,(R Z7659 u88 88),(R u65 Z70 65)⟩,⟨Z936,Z4912,Z936,Z936⟩,⟨Z1822,(R (R Z5855 u62 62) u126 126),Z1822,Z1822⟩,⟨(R u113 Z2614 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z291,Z4028,Z291,Z291⟩,⟨Z1172,(R Z5105 u100 100),Z1172,Z1172⟩,⟨Z2045,(R Z6124 u88 88),Z2045,Z2045⟩,⟨(R u113 Z2934 113),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z466,Z4333,Z466,Z466⟩,⟨(R u91 Z1408 91),Z5284,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨Z2241,(R (R Z6328 u16 16) u80 80),Z2241,Z2241⟩,⟨Z3259,(R (R Z7303 u16 16) u80 80),Z3259,Z3259⟩⟩,⟨⟨Z595,(R (R Z4732 u62 62) u126 126),Z595,Z595⟩,⟨(R u29 Z1556 29),Z5571,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2473,Z6502,Z2473,Z2473⟩,⟨Z3496,(R (R Z7466 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3793,(R Z7705 u44 44),(R u65 Z129 65)⟩,⟨(R u20 Z999 20),Z4961,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1927,(R Z5982 u88 88),Z1927,Z1927⟩,⟨Z2753,(R (R Z6791 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨(R u39 Z318 39),(R Z4084 u100 100),(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R u20 Z1207 20),(R (R Z5146 u62 62) u126 126),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u109 Z2121 109),Z6190,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z3023 u27 27) u60 60),(R (R Z7053 u16 16) u80 80),(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩,⟨⟨Z499,Z4442,Z499,Z499⟩,⟨Z1451,Z5432,Z1451,Z1451⟩,⟨(R u109 Z2315 109),Z6362,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u120 Z3310 120),(R (R Z7407 u16 16) u80 80),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4759,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1624,(R Z5612 u100 100),Z1624,Z1624⟩,⟨(R u49 Z2500 49),Z6552,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3589,(R Z7489 u88 88),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R Z7570 u88 88),(R u65 Z21 65)⟩,⟨(R Z747 u16 16),Z4821,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5720,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2527 49),Z6610,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3866,Z7775,(R u65 Z221 65)⟩,⟨Z1091,(R Z5020 u100 100),Z1091,Z1091⟩,⟨Z1971,(R (R Z6042 u16 16) u80 80),Z1971,Z1971⟩,⟨(R u120 Z2818 120),Z6829,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z363,(R (R Z4182 u62 62) u126 126),Z363,Z363⟩,⟨Z1323,Z5213,Z1323,Z1323⟩,⟨Z2185,Z6270,Z2185,Z2185⟩,⟨(R u124 Z3087 124),Z7137,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z536 u27 27),(R Z4567 u100 100),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u93 Z1488 93),(R (R Z5479 u62 62) u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2382,(R Z6424 u44 44),Z2382,Z2382⟩,⟨Z3375,(R (R Z7434 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3706,(R (R Z7636 u44 44) u88 88),(R u1 Z39 1)⟩,⟨Z883,(R (R Z4874 u62 62) u126 126),Z883,Z883⟩,⟨(R Z1762 u100 100),(R Z5773 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2576 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z276,Z3984,Z276,Z276⟩,⟨(R Z1144 u88 88),Z5067,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u39 Z2001 39),Z6080,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z6856 u44 44),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z4246 u62 62) u126 126),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1356,(R (R Z5245 u62 62) u126 126),Z1356,Z1356⟩,⟨Z2223,(R (R Z6312 u16 16) u80 80),Z2223,Z2223⟩,⟨(R u124 Z3104 124),Z7238,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u91 Z558 91),Z4672,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u29 Z1505 29),Z5536,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2424 109),(R (R Z6466 u44 44) u88 88),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3451,(R (R Z7452 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3756,(R (R Z7668 u44 44) u88 88),(R u1 Z91 1)⟩,⟨Z981,Z4920,Z981,Z981⟩,⟨Z1830,Z5919,Z1830,Z1830⟩,⟨Z2626,Z6773,Z2626,Z2626⟩⟩,⟨⟨Z295,Z4046,Z295,Z295⟩,⟨Z1192,(R (R Z5113 u62 62) u126 126),Z1192,Z1192⟩,⟨(R u120 Z2072 120),Z6138,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R (R Z6939 u16 16) u44 44) u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z476,Z4348,Z476,Z476⟩,⟨(R u91 Z1412 91),Z5302,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u124 Z2274 124),(R (R Z6334 u16 16) u80 80),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3264,Z7345,Z3264,Z3264⟩⟩,⟨⟨Z605,Z4737,Z605,Z605⟩,⟨(R u29 Z1569 29),(R (R Z5579 u62 62) u126 126),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2483 u80 80),Z6512,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3527,(R (R (R Z7470 u16 16) u44 44) u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3811,Z7718,(R u20 Z158 20)⟩,⟨(R u20 Z1003 20),Z4970,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1940,Z5990,Z1940,Z1940⟩,⟨(R (R Z2760 u56 56) u62 62),Z6795,(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z331,(R (R Z4113 u62 62) u126 126),Z331,Z331⟩,⟨Z1215,(R (R (R Z5155 u62 62) u100 100) u126 126),Z1215,Z1215⟩,⟨Z2145,Z6200,Z2145,Z2145⟩,⟨(R u124 Z3030 124),(R (R Z7071 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z503,(R (R Z4464 u62 62) u126 126),Z503,Z503⟩,⟨(R u29 Z1468 29),Z5437,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2319 109),(R Z6375 u44 44),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3320,(R (R Z7412 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4769,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1630 u16 16),Z5620,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2507 113),(R Z6574 u44 44),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3613,Z7500,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3656,Z7578,(R u65 Z25 65)⟩,⟨(R Z772 u80 80),Z4829,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1723,(R (R Z5736 u62 62) u126 126),Z1723,Z1723⟩,⟨(R u113 Z2549 113),(R Z6630 u44 44),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z244,Z3881,Z7786,Z244⟩,⟨Z1108,Z5037,Z1108,Z1108⟩,⟨Z1975,Z6048,Z1975,Z1975⟩,⟨(R Z2839 u103 103),Z6833,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z372,Z4194,Z372,Z372⟩,⟨Z1336,Z5221,Z1336,Z1336⟩,⟨Z2189,(R (R Z6296 u16 16) u80 80),Z2189,Z2189⟩,⟨(R u124 Z3092 124),Z7180,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z543,Z4596,Z543,Z543⟩,⟨(R u93 Z1492 93),(R (R Z5497 u62 62) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2386 45),Z6434,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3394,(R (R Z7438 u16 16) u80 80),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3712,(R Z7643 u88 88),(R u65 Z62 65)⟩,⟨Z927,(R (R Z4892 u62 62) u126 126),Z927,Z927⟩,⟨Z1789,(R (R (R Z5788 u62 62) u100 100) u126 126),Z1789,Z1789⟩,⟨(R u49 Z2586 49),(R Z6736 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z283,Z3996,Z283,Z283⟩,⟨Z1148,Z5091,Z1148,Z1148⟩,⟨(R u39 Z2031 39),Z6090,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u120 (R Z2892 u88 88) 120),Z6862,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z429,Z4251,Z429,Z429⟩,⟨(R u91 Z1388 91),Z5261,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2232,(R (R Z6316 u16 16) u80 80),Z2232,Z2232⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7259,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z568,Z4691,Z568,Z568⟩,⟨(R u93 Z1528 93),(R Z5542 u100 100),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),(R Z6474 u88 88),(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,⟨Z3456,(R (R Z7456 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3761,(R Z7677 u88 88),(R u65 Z115 65)⟩,⟨(R u20 Z991 20),Z4931,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1840 u44 44),Z5960,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u124 (R u120 Z2665 120) 124),(R (R Z6782 u16 16) u80 80),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z299,Z4055,Z299,Z299⟩,⟨(R Z1197 u88 88),Z5121,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z2084 45),Z6152,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2982,Z6948,Z2982,Z2982⟩⟩,⟨⟨Z488,Z4366,Z488,Z488⟩,⟨(R u20 Z1427 20),Z5418,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2281,(R (R Z6344 u16 16) u80 80),Z2281,Z2281⟩,⟨(R u124 Z3296 124),(R (R Z7398 u16 16) u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4744,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1583 93),Z5599,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2487 u80 80),Z6536,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3536,(R (R Z7477 u16 16) u80 80),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z163,Z3823,Z7739,Z163⟩,⟨(R u20 Z1007 20),Z4980,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z1948 u46 46),Z5998,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u120 Z2772 120),Z6807,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z343,Z4119,Z343,Z343⟩,⟨(R u29 Z1260 29),Z5164,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R Z2159 u44 44) u46 46),Z6212,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u124 (R u91 Z3034 91) 124),(R (R (R Z7075 u16 16) u44 44) u80 80),(R u124 (R u91 Z3034 91) 124),(R u124 (R u91 Z3034 91) 124)⟩⟩,⟨⟨Z507,Z4527,Z507,Z507⟩,⟨(R u29 Z1473 29),Z5455,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2323 109),Z6386,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3327,(R (R Z7421 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4782 u62 62) u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5633,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2511 113),Z6580,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3617,(R Z7507 u88 88),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3675,(R Z7590 u44 44),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4849 u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1735,Z5742,Z1735,Z1735⟩,⟨(R u113 Z2553 113),Z6654,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z259,Z3885,(R Z7818 u44 44),Z259⟩,⟨Z1118,(R (R Z5049 u62 62) u126 126),Z1118,Z1118⟩,⟨(R u39 Z1984 39),(R Z6056 u88 88),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 Z2871 120),Z6842,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R Z379 u16 16),Z4203,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1345,Z5229,Z1345,Z1345⟩,⟨Z2209,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2209,Z2209⟩,⟨(R u124 Z3096 124),(R (R Z7193 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z547,(R (R Z4615 u62 62) u126 126),Z547,Z547⟩,⟨(R u93 Z1496 93),(R (R Z5508 u62 62) u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z6450 u88 88),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3410,(R (R Z7444 u16 16) u80 80),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3721,(R Z7651 u88 88),(R u65 Z66 65)⟩,⟨(R Z931 u84 84),Z4907,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1815 u100 100),(R (R Z5816 u62 62) u126 126),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2603 113),Z6755,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z287,(R Z4012 u100 100),Z287,Z287⟩,⟨Z1167,Z5096,Z1167,Z1167⟩,⟨(R u39 Z2037 39),Z6114,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u113 Z2921 113),Z6873,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z455,Z4318,Z455,Z455⟩,⟨(R u91 Z1402 91),Z5267,(R u91 Z1402 91),(R u91 Z1402 91)⟩,⟨Z2237,(R (R (R Z6322 u16 16) u44 44) u80 80),Z2237,Z2237⟩,⟨Z3234,(R (R Z7298 u16 16) u80 80),Z3234,Z3234⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z4703 u62 62) u126 126),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1534 93),(R (R Z5557 u62 62) u126 126),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2466,Z6494,Z2466,Z2466⟩,⟨Z3463,(R (R (R Z7461 u16 16) u44 44) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3765,Z7691,(R u65 Z125 65)⟩,⟨(R u20 Z995 20),Z4955,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u109 Z1906 109),Z5974,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2719 113),(R (R (R Z6786 u16 16) u44 44) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u39 Z309 39),Z4078,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u20 Z1202 20),(R Z5138 u100 100),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2107,(R (R Z6176 u16 16) u80 80),Z2107,Z2107⟩,⟨Z2992,Z6991,Z2992,Z2992⟩⟩,⟨⟨Z495,(R (R Z4415 u62 62) u126 126),Z495,Z495⟩,⟨(R u124 (R u91 Z1443 91) 124),Z5425,(R u124 (R u91 Z1443 91) 124),(R u124 (R u91 Z1443 91) 124)⟩,⟨(R u45 Z2306 45),(R Z6354 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3300,(R (R Z7403 u16 16) u80 80),Z3300,Z3300⟩⟩,⟨⟨(R Z616 u80 80),Z4753,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1593 93),(R (R Z5606 u62 62) u126 126),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2493 49),(R Z6544 u44 44),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3547,(R (R Z7485 u16 16) u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3847,Z7746,(R Z189 u100 100)⟩,⟨(R u20 Z1015 20),(R (R Z4989 u62 62) u126 126),(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1961,Z6008,Z1961,Z1961⟩,⟨Z2787,Z6817,Z2787,Z2787⟩⟩,⟨⟨(R Z351 u103 103),Z4139,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 Z1287 93),(R (R Z5181 u62 62) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2175,(R (R Z6236 u16 16) u80 80),Z2175,Z2175⟩,⟨(R u91 Z3044 91),(R (R Z7081 u16 16) u80 80),(R u91 Z3044 91),(R u91 Z3044 91)⟩⟩,⟨⟨Z511,(R (R Z4546 u62 62) u126 126),Z511,Z511⟩,⟨(R u29 Z1477 29),(R (R Z5462 u62 62) u126 126),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2328 109),(R Z6404 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3337,(R (R (R Z7425 u16 16) u80 80) u88 88),Z3337,Z3337⟩⟩,⟨⟨Z714,Z4802,Z714,Z714⟩,⟨(R (R Z1657 u80 80) u88 88),Z5642,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2515 113),Z6590,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3632,Z7521,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3642,Z7556,(R u1 Z18 1)⟩,⟨Z722,Z4812,Z722,Z722⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5715 u62 62) u100 100) u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2523 49),(R Z6604 u44 44),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3856,(R Z7769 u44 44),(R u1 Z195 1)⟩,⟨(R u93 Z1077 93),Z5011,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1968,Z6024,Z1968,Z1968⟩,⟨(R u39 Z2807 39),(R (R Z6822 u44 44) u88 88),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z357,Z4163,Z357,Z357⟩,⟨Z1310,Z5209,Z1310,Z1310⟩,⟨Z2182,Z6258,Z2182,Z2182⟩,⟨(R u124 Z3084 124),(R (R Z7111 u44 44) u88 88),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z519,(R Z4556 u100 100),Z519,Z519⟩,⟨(R u93 Z1485 93),(R Z5472 u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2362 109),Z6416,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3359,(R (R (R Z7430 u16 16) u80 80) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z35,Z3684,(R Z7633 u88 88),Z35⟩,⟨(R u113 (R u65 Z872 65) 113),Z4858,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1759 u100 100),(R (R (R Z5759 u62 62) u100 100) u126 126),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2558 113),Z6674,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z270,Z3979,Z270,Z270⟩,⟨Z1140,Z5062,Z1140,Z1140⟩,⟨(R u39 Z1996 39),Z6070,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u120 Z2880 120),Z6850,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4231,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1353,(R Z5237 u100 100),Z1353,Z1353⟩,⟨Z2219,(R (R Z6309 u16 16) u80 80),Z2219,Z2219⟩,⟨(R u124 Z3101 124),(R (R Z7201 u16 16) u80 80),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4666 u62 62) u126 126),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u29 Z1501 29),(R Z5532 u100 100),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2412 109),(R Z6460 u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3433,(R (R Z7449 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3738,(R (R Z7660 u44 44) u88 88),(R u65 Z71 65)⟩,⟨(R Z962 u27 27),Z4915,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z1824,(R (R Z5862 u62 62) u126 126),Z1824,Z1824⟩,⟨(R u113 Z2615 113),Z6769,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z292,(R (R Z4042 u62 62) u126 126),Z292,Z292⟩,⟨Z1173,Z5106,Z1173,Z1173⟩,⟨Z2048,Z6126,Z2048,Z2048⟩,⟨Z2942,(R (R Z6935 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z471,Z4334,Z471,Z471⟩,⟨(R u91 Z1409 91),(R (R Z5296 u62 62) u126 126),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨Z2269,(R (R Z6330 u16 16) u80 80),Z2269,Z2269⟩,⟨Z3260,(R (R Z7305 u16 16) u80 80),Z3260,Z3260⟩⟩,⟨⟨Z599,Z4733,Z599,Z599⟩,⟨(R u29 Z1557 29),Z5572,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2475,Z6504,Z2475,Z2475⟩,⟨Z3500,(R (R Z7467 u16 16) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3794,Z7706,(R u65 Z130 65)⟩,⟨(R u20 Z1000 20),(R (R Z4964 u62 62) u126 126),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1931,(R Z5984 u88 88),Z1931,Z1931⟩,⟨(R (R Z2755 u56 56) u62 62),(R (R Z6792 u16 16) u80 80),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨(R u39 Z320 39),Z4088,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1209,Z5147,Z1209,Z1209⟩,⟨(R u109 Z2122 109),Z6192,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3026 124),(R (R Z7068 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z500,Z4447,Z500,Z500⟩,⟨(R u124 Z1452 124),(R Z5433 u100 100),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2316 109),Z6366,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3317,(R (R Z7409 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4761,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1627 u16 16),(R (R (R Z5615 u62 62) u100 100) u126 126),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2502 49),Z6554,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3591,Z7490,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,(R (R Z7571 u44 44) u88 88),(R u65 Z22 65)⟩,⟨(R Z748 u16 16),(R (R Z4824 u62 62) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5723 u62 62) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2528 49),Z6614,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3868,(R Z7776 u44 44),(R u65 Z227 65)⟩,⟨Z1095,Z5023,Z1095,Z1095⟩,⟨Z1972,(R (R Z6043 u16 16) u80 80),Z1972,Z1972⟩,⟨(R u120 Z2820 120),Z6830,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z365,(R (R Z4183 u62 62) u126 126),Z365,Z365⟩,⟨Z1327,Z5215,Z1327,Z1327⟩,⟨Z2186,Z6278,Z2186,Z2186⟩,⟨(R u124 Z3088 124),(R Z7154 u44 44),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z539,(R (R (R Z4582 u62 62) u100 100) u126 126),Z539,Z539⟩,⟨(R u93 Z1489 93),Z5480,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2383 45),Z6426,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3378,(R (R Z7435 u16 16) u80 80),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3707,(R Z7637 u88 88),(R u1 Z40 1)⟩,⟨(R u20 Z894 20),Z4875,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1763,(R (R (R Z5777 u62 62) u100 100) u126 126),Z1763,Z1763⟩,⟨(R u49 Z2577 49),Z6720,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z277,Z3990,Z277,Z277⟩,⟨(R Z1145 u88 88),(R (R Z5071 u62 62) u126 126),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u39 Z2002 39),Z6082,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6857,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z4247 u62 62) u126 126),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1357,Z5246,Z1357,Z1357⟩,⟨Z2224,(R (R Z6313 u16 16) u80 80),Z2224,Z2224⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7239,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z560,(R (R Z4686 u62 62) u126 126),Z560,Z560⟩,⟨(R u29 Z1506 29),Z5537,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2433 u103 103),(R (R Z6468 u44 44) u88 88),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3452,(R (R Z7453 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3758,(R (R Z7669 u44 44) u88 88),(R u1 Z92 1)⟩,⟨(R u91 Z982 91),Z4923,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1831,Z5939,Z1831,Z1831⟩,⟨Z2628,(R (R Z6779 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z296,Z4047,Z296,Z296⟩,⟨Z1193,Z5116,Z1193,Z1193⟩,⟨(R u120 Z2076 120),(R Z6144 u44 44),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R Z2970 u60 60),(R (R Z6940 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z478,(R (R Z4362 u62 62) u126 126),Z478,Z478⟩,⟨Z1413,(R (R Z5305 u62 62) u126 126),Z1413,Z1413⟩,⟨Z2275,(R (R Z6336 u16 16) u80 80),Z2275,Z2275⟩,⟨Z3274,Z7353,Z3274,Z3274⟩⟩,⟨⟨Z606,Z4738,Z606,Z606⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5580,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R Z2484 u80 80),Z6518,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3528,(R (R (R Z7472 u16 16) u44 44) u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z159,Z3813,Z7733,Z159⟩,⟨(R u20 Z1004 20),Z4973,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1943,Z5992,Z1943,Z1943⟩,⟨(R u120 Z2763 120),Z6800,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z332,(R (R Z4114 u62 62) u126 126),Z332,Z332⟩,⟨(R u20 Z1218 20),(R Z5156 u100 100),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2156,Z6202,Z2156,Z2156⟩,⟨(R u124 Z3031 124),(R (R Z7072 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z504,(R Z4514 u100 100),Z504,Z504⟩,⟨(R u29 Z1470 29),Z5438,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2320 109),Z6378,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3323,(R (R (R Z7416 u16 16) u44 44) u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4770,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1631 u16 16),(R (R Z5623 u62 62) u126 126),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2508 113),(R Z6575 u44 44),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3614,(R Z7501 u88 88),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3671,Z7580,(R u65 Z26 65)⟩,⟨(R Z773 u80 80),Z4831,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1729,Z5737,Z1729,Z1729⟩,⟨(R u113 Z2550 113),(R Z6632 u44 44),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z247,Z3882,(R Z7797 u44 44),Z247⟩,⟨Z1111,(R (R Z5040 u62 62) u126 126),Z1111,Z1111⟩,⟨Z1976,Z6050,Z1976,Z1976⟩,⟨(R u120 Z2867 120),Z6839,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z375 u16 16),Z4196,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1341,Z5222,Z1341,Z1341⟩,⟨Z2203,(R (R Z6298 u16 16) u80 80),Z2203,Z2203⟩,⟨(R u124 Z3093 124),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u91 Z544 91),Z4599,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u93 Z1493 93),Z5498,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6436,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3395,(R (R Z7440 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3716,(R Z7644 u88 88),(R u65 Z63 65)⟩,⟨Z928,(R (R Z4896 u62 62) u126 126),Z928,Z928⟩,⟨(R (R Z1812 u100 100) u103 103),Z5802,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2587 49),Z6740,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z284,Z4006,Z284,Z284⟩,⟨Z1154,(R Z5092 u100 100),Z1154,Z1154⟩,⟨(R u39 Z2032 39),Z6102,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2893,(R Z6863 u44 44),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z434 65),Z4252,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1394 91),Z5262,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2233,(R (R Z6318 u16 16) u80 80),Z2233,Z2233⟩,⟨Z3211,Z7266,Z3211,Z3211⟩⟩,⟨⟨Z573,Z4692,Z573,Z573⟩,⟨(R u93 Z1529 93),(R (R (R Z5549 u62 62) u100 100) u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u46 46),(R Z6476 u88 88),(R (R (R Z2458 u16 16) u44 44) u46 46),(R (R (R Z2458 u16 16) u44 44) u46 46)⟩,⟨Z3458,(R (R Z7457 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3762,Z7688,(R u65 Z116 65)⟩,⟨(R u20 Z992 20),(R (R Z4935 u62 62) u126 126),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1842 u44 44),Z5964,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u49 Z2682 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z300,Z4056,Z300,Z300⟩,⟨(R Z1198 u88 88),Z5122,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u45 Z2089 45),Z6154,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u124 Z2986 124),(R Z6971 u88 88),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z489,Z4380,Z489,Z489⟩,⟨(R u20 Z1430 20),Z5420,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u124 Z2284 124),(R (R Z6346 u16 16) u80 80),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u124 Z3297 124),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4749 u62 62) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5601,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u49 Z2490 49),Z6538,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3540,(R (R Z7478 u16 16) u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z172,Z3830,Z7740,Z172⟩,⟨(R u20 Z1008 20),(R Z4981 u100 100),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1951,(R Z6002 u44 44),Z1951,Z1951⟩,⟨(R u120 Z2773 120),Z6808,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z348 u103 103),Z4123,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R Z1278 u27 27),Z5173,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2164,Z6218,Z2164,Z2164⟩,⟨(R u124 (R u91 Z3035 91) 124),(R (R Z7076 u16 16) u80 80),(R u124 (R u91 Z3035 91) 124),(R u124 (R u91 Z3035 91) 124)⟩⟩,⟨⟨Z508,Z4528,Z508,Z508⟩,⟨(R u29 Z1474 29),Z5457,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2324 109),Z6392,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3328,(R (R Z7422 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z4783,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R Z1654 u88 88),(R (R Z5636 u62 62) u126 126),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2512 113),Z6584,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3618,(R Z7511 u88 88),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3677,(R Z7605 u44 44),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4850,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1736,(R (R Z5745 u62 62) u126 126),Z1736,Z1736⟩,⟨(R u113 Z2554 113),Z6656,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z261,Z3886,Z261,Z261⟩,⟨Z1119,(R (R Z5056 u62 62) u126 126),Z1119,Z1119⟩,⟨(R u39 Z1987 39),Z6058,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u120 Z2872 120),Z6846,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z380,Z4204,Z380,Z380⟩,⟨Z1347,Z5230,Z1347,Z1347⟩,⟨(R Z2210 u44 44),(R (R (R Z6303 u16 16) u80 80) u88 88),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 Z3097 124),(R (R Z7194 u16 16) u80 80),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4616 u62 62) u126 126),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u93 Z1497 93),Z5510,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z6452 u88 88),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3417,(R (R Z7445 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3724,(R Z7652 u88 88),(R u65 Z67 65)⟩,⟨(R Z932 u84 84),Z4908,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1817 u103 103),(R (R Z5841 u62 62) u126 126),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2604 113),Z6756,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z288,Z4016,Z288,Z288⟩,⟨Z1169,(R (R Z5100 u62 62) u126 126),Z1169,Z1169⟩,⟨(R u39 Z2039 39),Z6118,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u113 Z2927 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z459,Z4326,Z459,Z459⟩,⟨(R u91 Z1403 91),(R Z5271 u100 100),(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨Z2238,(R (R (R Z6323 u16 16) u44 44) u80 80),Z2238,Z2238⟩,⟨Z3235,(R (R Z7299 u16 16) u80 80),Z3235,Z3235⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z4704 u62 62) u126 126),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R Z1552 u126 126),Z5558,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨Z2467,Z6496,Z2467,Z2467⟩,⟨Z3464,(R (R Z7462 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3767,Z7696,(R u65 Z126 65)⟩,⟨(R u20 Z996 20),Z4957,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1920 u103 103),Z5976,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2720 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u39 Z310 39),Z4080,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1203,Z5141,Z1203,Z1203⟩,⟨(R u109 Z2110 109),Z6180,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2997 u126 126),(R Z7009 u44 44),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z496,(R (R Z4416 u62 62) u126 126),Z496,Z496⟩,⟨(R u91 Z1445 91),Z5426,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R (R u45 Z2312 45) u46 46),(R Z6356 u88 88),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨(R u124 (R u120 Z3307 120) 124),(R (R (R Z7404 u16 16) u44 44) u80 80),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨(R Z617 u80 80),Z4754,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1594 93),Z5607,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2494 49),Z6546,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3551,(R (R Z7486 u16 16) u80 80),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3848,Z7747,(R (R Z190 u84 84) u100 100)⟩,⟨Z1042,Z5003,Z1042,Z1042⟩,⟨Z1962,Z6012,Z1962,Z1962⟩,⟨(R u39 Z2801 39),(R Z6818 u88 88),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R Z352 u103 103),Z4148,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 (R u91 Z1292 91) 93),Z5182,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2176,Z6238,Z2176,Z2176⟩,⟨(R u124 Z3079 124),(R Z7083 u88 88),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z512,(R (R Z4547 u62 62) u126 126),Z512,Z512⟩,⟨(R u29 Z1480 29),Z5463,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2356 109),Z6406,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3339,(R (R (R Z7426 u16 16) u80 80) u88 88),Z3339,Z3339⟩⟩,⟨⟨(R Z718 u80 80),(R Z4803 u100 100),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5645 u62 62) u126 126),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2516 113),Z6592,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3633,(R Z7524 u44 44),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3644,(R Z7567 u88 88),(R u65 Z19 65)⟩,⟨Z724,Z4815,Z724,Z724⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5716 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),Z6606,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3857,Z7770,(R u1 Z200 1)⟩,⟨(R u93 Z1082 93),(R Z5014 u100 100),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1969,Z6030,Z1969,Z1969⟩,⟨(R u120 Z2815 120),(R Z6823 u88 88),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z359,Z4167,Z359,Z359⟩,⟨Z1321,Z5211,Z1321,Z1321⟩,⟨Z2183,Z6262,Z2183,Z2183⟩,⟨(R u124 Z3085 124),(R Z7113 u88 88),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z525,(R Z4563 u100 100),Z525,Z525⟩,⟨(R u93 Z1486 93),Z5474,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2364 109),Z6418,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3372,(R (R (R Z7432 u16 16) u80 80) u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3688,(R Z7634 u88 88),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4863 u100 100),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1760 u100 100),(R Z5760 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2574,Z6676,Z2574,Z2574⟩⟩,⟨⟨Z273,Z3982,Z273,Z273⟩,⟨(R Z1142 u88 88),(R Z5063 u100 100),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u39 Z1998 39),(R Z6074 u44 44),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u120 Z2883 120),Z6854,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R Z401 u80 80),Z4232,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1354,Z5238,Z1354,Z1354⟩,⟨Z2220,(R (R Z6310 u16 16) u80 80),Z2220,Z2220⟩,⟨(R u124 Z3102 124),Z7202,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z556,(R (R Z4667 u62 62) u126 126),Z556,Z556⟩,⟨(R u29 Z1502 29),Z5533,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2420 109),(R Z6462 u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3434,(R (R Z7450 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z88,Z3739,(R Z7666 u88 88),Z88⟩,⟨(R u91 Z979 91),Z4916,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1825,(R (R Z5868 u62 62) u126 126),Z1825,Z1825⟩,⟨(R u113 Z2616 113),Z6770,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z293,(R (R Z4043 u62 62) u126 126),Z293,Z293⟩,⟨Z1187,Z5108,Z1187,Z1187⟩,⟨(R u120 Z2070 120),Z6130,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2946,(R (R Z6937 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z472,Z4336,Z472,Z472⟩,⟨(R u91 Z1410 91),Z5297,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u124 Z2271 124),(R (R Z6331 u16 16) u80 80),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3261,(R (R Z7306 u16 16) u80 80),Z3261,Z3261⟩⟩,⟨⟨Z600,Z4734,Z600,Z600⟩,⟨(R u29 Z1567 29),(R (R Z5575 u62 62) u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2478,(R Z6508 u44 44),Z2478,Z2478⟩,⟨Z3506,(R (R (R Z7468 u16 16) u44 44) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z139,Z3799,Z7711,Z139⟩,⟨(R u20 Z1001 20),Z4965,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1936,Z5986,Z1936,Z1936⟩,⟨(R Z2757 u56 56),Z6793,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z328,Z4095,Z328,Z328⟩,⟨(R u20 Z1212 20),(R Z5148 u100 100),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2133,Z6196,Z2133,Z2133⟩,⟨(R u124 Z3028 124),(R (R Z7069 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z501,(R (R Z4462 u62 62) u126 126),Z501,Z501⟩,⟨(R u124 Z1455 124),Z5434,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2317 109),Z6368,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3318,(R (R Z7410 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4766 u62 62) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1628,(R Z5616 u100 100),Z1628,Z1628⟩,⟨(R u49 Z2505 49),Z6570,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3594,(R Z7494 u44 44),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3652,(R Z7572 u88 88),(R u65 Z23 65)⟩,⟨Z750,Z4825,Z750,Z750⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5724,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2529 49),Z6616,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3875,(R Z7777 u44 44),(R u65 Z232 65)⟩,⟨Z1098,(R (R Z5027 u62 62) u126 126),Z1098,Z1098⟩,⟨Z1973,(R (R Z6044 u16 16) u80 80),Z1973,Z1973⟩,⟨(R u120 Z2822 120),Z6831,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z366,(R (R Z4184 u62 62) u126 126),Z366,Z366⟩,⟨Z1328,Z5216,Z1328,Z1328⟩,⟨Z2187,(R (R Z6294 u16 16) u80 80),Z2187,Z2187⟩,⟨(R u124 Z3089 124),(R Z7157 u44 44),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u91 Z541 91),(R (R (R Z4583 u62 62) u100 100) u126 126),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u93 Z1490 93),(R (R Z5492 u62 62) u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6428,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3392,(R (R Z7436 u16 16) u80 80),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3708,(R Z7638 u88 88),(R u1 Z42 1)⟩,⟨Z908,(R (R Z4887 u62 62) u126 126),Z908,Z908⟩,⟨Z1765,(R (R (R Z5781 u62 62) u100 100) u126 126),Z1765,Z1765⟩,⟨(R u49 Z2578 49),Z6725,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z281,Z3994,Z281,Z281⟩,⟨Z1146,Z5072,Z1146,Z1146⟩,⟨(R u39 Z2003 39),Z6084,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u120 (R Z2890 u88 88) 120),Z6860,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z4248 u62 62) u126 126),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1358,(R Z5258 u100 100),Z1358,Z1358⟩,⟨Z2229,(R (R Z6314 u16 16) u80 80),Z2229,Z2229⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7240,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z565,(R (R Z4687 u62 62) u126 126),Z565,Z565⟩,⟨(R u29 Z1508 29),(R (R Z5540 u62 62) u126 126),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2435,(R Z6470 u88 88),Z2435,Z2435⟩,⟨Z3454,(R (R (R Z7454 u16 16) u44 44) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3759,(R (R Z7672 u44 44) u88 88),(R u1 Z99 1)⟩,⟨(R Z985 u84 84),Z4926,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1834,Z5954,Z1834,Z1834⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z6780 u16 16) u80 80),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z297,Z4051,Z297,Z297⟩,⟨(R Z1195 u88 88),(R Z5117 u100 100),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R Z2078 u100 100) u103 103),Z6146,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u124 Z2975 124),(R (R Z6941 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z483,(R (R Z4363 u62 62) u126 126),Z483,Z483⟩,⟨(R u20 Z1424 20),Z5306,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u124 Z2278 124),(R (R Z6340 u16 16) u80 80),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R (R Z3288 u56 56) u62 62),Z7354,(R (R Z3288 u56 56) u62 62),(R (R Z3288 u56 56) u62 62)⟩⟩,⟨⟨Z607,Z4740,Z607,Z607⟩,⟨(R u93 Z1581 93),(R (R Z5586 u62 62) u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2485 u80 80),Z6524,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3531,(R (R (R Z7473 u16 16) u44 44) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3816,(R Z7734 u44 44),(R u20 Z160 20)⟩,⟨(R u20 Z1005 20),(R (R Z4977 u62 62) u126 126),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1945 u46 46),Z5994,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u120 Z2764 120),Z6805,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z334,(R (R Z4115 u62 62) u126 126),Z334,Z334⟩,⟨(R Z1225 u56 56),Z5158,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z6208 u44 44),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u124 (R u91 Z3032 91) 124),(R (R Z7073 u16 16) u80 80),(R u124 (R u91 Z3032 91) 124),(R u124 (R u91 Z3032 91) 124)⟩⟩,⟨⟨Z505,(R Z4516 u100 100),Z505,Z505⟩,⟨(R u29 Z1471 29),(R (R Z5441 u62 62) u126 126),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2321 109),Z6382,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3325,(R (R Z7417 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z671,Z4773,Z671,Z671⟩,⟨(R Z1632 u16 16),Z5624,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 Z2509 113),(R Z6576 u44 44),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3615,(R (R Z7505 u44 44) u88 88),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3672,Z7582,(R u65 Z27 65)⟩,⟨(R Z774 u80 80),(R (R Z4836 u62 62) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1730,Z5738,Z1730,Z1730⟩,⟨(R u113 Z2551 113),(R Z6638 u44 44),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z255,Z3883,(R Z7802 u44 44),Z255⟩,⟨Z1114,Z5041,Z1114,Z1114⟩,⟨(R u39 Z1978 39),Z6052,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u120 Z2868 120),Z6840,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R Z377 u16 16),Z4199,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1342,Z5224,Z1342,Z1342⟩,⟨Z2204,(R (R Z6300 u16 16) u80 80),Z2204,Z2204⟩,⟨(R u124 Z3094 124),(R (R Z7191 u16 16) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z545,Z4600,Z545,Z545⟩,⟨(R u93 Z1494 93),(R (R Z5501 u62 62) u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2394 45),Z6438,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3397,(R (R Z7442 u16 16) u80 80),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3718,(R (R Z7645 u44 44) u88 88),(R u65 Z64 65)⟩,⟨Z929,(R (R Z4903 u62 62) u126 126),Z929,Z929⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5805 u62 62) u126 126),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2589 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z285,Z4008,Z285,Z285⟩,⟨Z1155,Z5093,Z1155,Z1155⟩,⟨(R u39 Z2034 39),Z6106,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u49 Z2895 49),(R Z6864 u44 44),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4314,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1395 91),Z5263,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2235,(R (R Z6320 u16 16) u80 80),Z2235,Z2235⟩,⟨Z3216,(R (R Z7296 u16 16) u80 80),Z3216,Z3216⟩⟩,⟨⟨Z579,(R (R Z4701 u62 62) u126 126),Z579,Z579⟩,⟨(R u93 Z1531 93),Z5552,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2459 u16 16) u46 46),(R Z6478 u88 88),(R (R Z2459 u16 16) u46 46),(R (R Z2459 u16 16) u46 46)⟩,⟨Z3460,(R (R Z7459 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,Z7689,(R u65 Z117 65)⟩,⟨(R u20 Z993 20),Z4936,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z5970 u16 16) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2708 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u39 Z307 39),Z4065,(R u39 Z307 39),(R u39 Z307 39)⟩,⟨(R Z1199 u88 88),(R (R Z5125 u62 62) u126 126),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u45 Z2090 45),Z6156,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u124 Z2987 124),(R (R Z6975 u44 44) u88 88),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z491,(R (R Z4413 u62 62) u126 126),Z491,Z491⟩,⟨(R u91 Z1440 91),Z5422,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u124 Z2287 124),(R (R Z6348 u16 16) u80 80),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u120 Z3298 120),(R (R Z7400 u16 16) u80 80),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R Z614 u80 80),Z4750,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 (R u91 Z1591 91) 93),Z5602,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u49 Z2491 49),Z6540,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3542,(R (R Z7482 u16 16) u80 80),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z178,Z3843,(R Z7741 u44 44),Z178⟩,⟨(R u20 Z1009 20),Z4982,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1954,(R Z6004 u44 44),Z1954,Z1954⟩,⟨(R u120 Z2776 120),Z6810,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z349 u103 103),Z4124,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 (R u91 Z1281 91) 93),(R (R Z5176 u62 62) u126 126),(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2166,Z6224,Z2166,Z2166⟩,⟨(R u91 Z3038 91),(R (R Z7078 u16 16) u80 80),(R u91 Z3038 91),(R u91 Z3038 91)⟩⟩,⟨⟨Z509,Z4532,Z509,Z509⟩,⟨(R u29 Z1475 29),Z5458,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2325 109),Z6394,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3333,(R (R (R Z7423 u16 16) u80 80) u88 88),Z3333,Z3333⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4799,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R Z1655 u80 80),Z5638,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2513 113),Z6586,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3619,Z7516,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3679,(R Z7612 u44 44),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4852,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1737,Z5746,Z1737,Z1737⟩,⟨(R u113 Z2555 113),Z6658,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z262,Z3888,Z262,Z262⟩,⟨Z1121,Z5058,Z1121,Z1121⟩,⟨(R u39 Z1989 39),Z6062,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u120 Z2874 120),Z6847,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z383,Z4212,Z383,Z383⟩,⟨Z1348,(R (R Z5233 u62 62) u126 126),Z1348,Z1348⟩,⟨(R Z2211 u44 44),(R (R (R Z6304 u16 16) u80 80) u88 88),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 Z3098 124),(R (R (R Z7195 u16 16) u44 44) u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u91 Z550 91),Z4619,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u93 Z1498 93),Z5515,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2398 45),(R Z6454 u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3422,(R (R (R Z7446 u16 16) u44 44) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3733,(R (R Z7653 u44 44) u88 88),(R u65 Z68 65)⟩,⟨(R Z933 u84 84),Z4910,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1819,(R (R Z5845 u62 62) u126 126),Z1819,Z1819⟩,⟨(R u113 Z2605 113),(R Z6757 u44 44),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z289,Z4023,Z289,Z289⟩,⟨Z1170,Z5101,Z1170,Z1170⟩,⟨Z2041,Z6120,Z2041,Z2041⟩,⟨(R u113 Z2928 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z462,Z4328,Z462,Z462⟩,⟨(R u91 Z1406 91),(R (R (R Z5275 u62 62) u100 100) u126 126),(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨Z2239,(R (R (R Z6324 u16 16) u44 44) u80 80),Z2239,Z2239⟩,⟨Z3237,(R (R (R Z7300 u16 16) u44 44) u80 80),Z3237,Z3237⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R Z4730 u62 62) u126 126),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1553,Z5567,Z1553,Z1553⟩,⟨Z2469,Z6498,Z2469,Z2469⟩,⟨Z3465,(R (R Z7463 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3773,Z7697,(R u65 Z127 65)⟩,⟨(R u20 Z997 20),Z4959,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1924,Z5978,Z1924,Z1924⟩,⟨Z2731,(R (R Z6789 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R u39 Z315 39),(R Z4082 u100 100),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1204,Z5142,Z1204,Z1204⟩,⟨(R u109 Z2115 109),Z6182,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2999,(R Z7016 u44 44),Z2999,Z2999⟩⟩,⟨⟨Z497,Z4428,Z497,Z497⟩,⟨(R u124 (R u91 Z1446 91) 124),(R (R Z5429 u62 62) u126 126),(R u124 (R u91 Z1446 91) 124),(R u124 (R u91 Z1446 91) 124)⟩,⟨(R u109 Z2313 109),Z6358,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 (R u120 Z3308 120) 124),(R (R Z7405 u16 16) u80 80),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨Z618,Z4755,Z618,Z618⟩,⟨(R u93 Z1595 93),(R Z5608 u100 100),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2496 49),Z6548,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3553,(R (R Z7487 u16 16) u80 80),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3850,(R Z7748 u44 44),(R (R Z191 u84 84) u100 100)⟩,⟨(R u29 Z1044 29),Z5005,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1963,Z6014,Z1963,Z1963⟩,⟨(R u39 Z2803 39),(R Z6819 u88 88),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z353,(R Z4151 u100 100),Z353,Z353⟩,⟨(R u93 (R u91 Z1293 91) 93),(R (R Z5185 u62 62) u126 126),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2177,Z6242,Z2177,Z2177⟩,⟨(R u124 Z3080 124),(R Z7088 u44 44),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z513,(R (R Z4548 u62 62) u126 126),Z513,Z513⟩,⟨(R u29 Z1481 29),(R Z5464 u100 100),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2357 109),Z6410,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3351,(R (R (R (R Z7427 u16 16) u44 44) u80 80) u88 88),Z3351,Z3351⟩⟩,⟨⟨(R Z719 u80 80),Z4804,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1659,Z5646,Z1659,Z1659⟩,⟨(R u113 Z2517 113),Z6596,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3635,(R Z7546 u44 44),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3647,(R Z7568 u88 88),(R u65 Z20 65)⟩,⟨(R Z746 u16 16),(R Z4816 u100 100),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5718,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2525 49),Z6608,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3861,Z7774,(R u1 Z201 1)⟩,⟨(R u93 Z1083 93),(R (R (R Z5019 u62 62) u100 100) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1970,Z6034,Z1970,Z1970⟩,⟨(R u120 Z2817 120),(R Z6828 u88 88),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z360,Z4168,Z360,Z360⟩,⟨Z1322,(R Z5212 u100 100),Z1322,Z1322⟩,⟨Z2184,(R Z6268 u44 44),Z2184,Z2184⟩,⟨(R u124 Z3086 124),(R Z7130 u44 44),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R Z533 u27 27),(R Z4564 u100 100),(R Z533 u27 27),(R Z533 u27 27)⟩,⟨(R u93 Z1487 93),Z5475,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2381 u126 126),Z6420,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3373,(R (R (R Z7433 u16 16) u80 80) u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3699,(R Z7635 u88 88),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4866 u62 62) u100 100) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1761 u100 100),(R (R (R Z5772 u62 62) u100 100) u126 126),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2575,Z6690,Z2575,Z2575⟩⟩,⟨⟨Z275,Z3983,Z275,Z275⟩,⟨(R Z1143 u88 88),Z5064,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u39 Z1999 39),Z6078,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u120 Z2887 120),Z6855,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4245 u62 62) u126 126),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1355,Z5242,Z1355,Z1355⟩,⟨Z2222,(R (R Z6311 u16 16) u80 80),Z2222,Z2222⟩,⟨(R u124 Z3103 124),(R Z7203 u88 88),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4668 u62 62) u126 126),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u29 Z1503 29),Z5535,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2421 109),(R Z6464 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3437,(R (R Z7451 u16 16) u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3741,(R (R Z7667 u44 44) u88 88),(R u1 Z90 1)⟩,⟨(R u91 Z980 91),(R (R Z4919 u62 62) u126 126),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1828,Z5875,Z1828,Z1828⟩,⟨(R u113 Z2617 113),Z6771,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z294,(R (R Z4044 u62 62) u126 126),Z294,Z294⟩,⟨Z1190,Z5109,Z1190,Z1190⟩,⟨Z2071,Z6136,Z2071,Z2071⟩,⟨(R (R Z2967 u60 60) u62 62),(R (R Z6938 u16 16) u80 80),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨Z475,Z4344,Z475,Z475⟩,⟨(R u91 Z1411 91),(R (R Z5301 u62 62) u126 126),(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨Z2272,(R (R Z6332 u16 16) u80 80),Z2272,Z2272⟩,⟨Z3263,Z7344,Z3263,Z3263⟩⟩,⟨⟨Z601,Z4736,Z601,Z601⟩,⟨(R u29 Z1568 29),Z5576,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2482,Z6510,Z2482,Z2482⟩,⟨Z3512,(R (R (R Z7469 u16 16) u44 44) u80 80),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z141,Z3810,(R Z7712 u44 44),Z141⟩,⟨(R u20 Z1002 20),Z4968,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1937,Z5988,Z1937,Z1937⟩,⟨(R (R Z2758 u56 56) u62 62),(R Z6794 u88 88),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨Z329,Z4099,Z329,Z329⟩,⟨(R u20 Z1213 20),(R Z5150 u100 100),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2136,Z6198,Z2136,Z2136⟩,⟨(R u124 (R u91 Z3029 91) 124),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u124 (R u91 Z3029 91) 124),(R u124 (R u91 Z3029 91) 124)⟩⟩,⟨⟨Z502,(R (R Z4463 u62 62) u126 126),Z502,Z502⟩,⟨(R u124 Z1458 124),Z5436,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2318 109),(R Z6374 u44 44),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3319,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4767,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1629 u16 16),Z5618,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2506 113),Z6572,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3595,Z7495,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3654,(R Z7577 u88 88),(R u65 Z24 65)⟩,⟨(R Z771 u80 80),Z4827,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1712,Z5733,Z1712,Z1712⟩,⟨(R u49 Z2530 49),Z6622,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3880,(R Z7781 u44 44),(R u65 Z233 65)⟩,⟨Z1107,Z5028,Z1107,Z1107⟩,⟨Z1974,Z6046,Z1974,Z1974⟩,⟨Z2828,(R Z6832 u44 44),Z2828,Z2828⟩⟩,⟨⟨Z369,Z4187,Z369,Z369⟩,⟨Z1335,(R (R Z5220 u62 62) u126 126),Z1335,Z1335⟩,⟨Z2188,(R (R Z6295 u16 16) u80 80),Z2188,Z2188⟩,⟨(R u124 Z3090 124),(R (R Z7173 u16 16) u80 80),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z542,(R (R (R Z4584 u62 62) u100 100) u126 126),Z542,Z542⟩,⟨(R u93 Z1491 93),Z5493,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2385 45),Z6430,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3393,(R (R (R Z7437 u16 16) u44 44) u80 80),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3710,(R Z7642 u88 88),(R u1 Z44 1)⟩,⟨Z926,Z4888,Z926,Z926⟩,⟨(R u39 Z1770 39),(R Z5782 u100 100),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2579 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z282,Z3995,Z282,Z282⟩,⟨(R Z1147 u88 88),Z5089,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2030,Z6086,Z2030,Z2030⟩,⟨(R u120 (R Z2891 u88 88) 120),Z6861,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4250,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1359,Z5259,Z1359,Z1359⟩,⟨Z2231,(R (R Z6315 u16 16) u80 80),Z2231,Z2231⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7257,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z567,(R (R Z4688 u62 62) u126 126),Z567,Z567⟩,⟨(R u93 Z1527 93),Z5541,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2456 u44 44) u46 46),(R Z6472 u88 88),(R (R Z2456 u44 44) u46 46),(R (R Z2456 u44 44) u46 46)⟩,⟨Z3455,(R (R Z7455 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3760,(R Z7673 u88 88),(R u1 Z103 1)⟩,⟨(R u20 Z990 20),(R Z4927 u100 100),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1837,Z5956,Z1837,Z1837⟩,⟨(R u124 (R u120 Z2659 120) 124),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z298,Z4052,Z298,Z298⟩,⟨(R Z1196 u88 88),Z5118,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2083,Z6148,Z2083,Z2083⟩,⟨(R u124 Z2976 124),(R (R Z6945 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z486,(R (R Z4364 u62 62) u126 126),Z486,Z486⟩,⟨Z1425,(R (R Z5312 u62 62) u126 126),Z1425,Z1425⟩,⟨(R u124 Z2280 124),(R (R Z6342 u16 16) u80 80),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 (R u120 Z3295 120) 124),Z7362,(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨Z611,Z4742,Z611,Z611⟩,⟨(R u93 Z1582 93),(R Z5598 u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2486 u80 80),Z6534,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3533,(R (R Z7475 u16 16) u80 80),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3817,Z7735,(R u20 Z161 20)⟩,⟨(R u20 Z1006 20),Z4978,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1946 u46 46),Z5996,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2770,(R Z6806 u88 88),Z2770,Z2770⟩⟩,⟨⟨Z340,(R (R Z4116 u62 62) u126 126),Z340,Z340⟩,⟨Z1254,(R (R Z5163 u62 62) u126 126),Z1254,Z1254⟩,⟨(R (R Z2158 u44 44) u46 46),Z6210,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R u124 Z3033 124),(R (R Z7074 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z506,Z4520,Z506,Z506⟩,⟨(R u29 Z1472 29),Z5442,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2322 109),Z6384,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3326,(R (R Z7419 u16 16) u80 80),Z3326,Z3326⟩⟩,⟨⟨Z688,Z4775,Z688,Z688⟩,⟨Z1645,Z5632,Z1645,Z1645⟩,⟨(R u113 Z2510 113),Z6578,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3616,(R Z7506 u88 88),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3674,Z7587,(R u65 Z28 65)⟩,⟨Z776,Z4837,Z776,Z776⟩,⟨Z1734,(R (R Z5741 u62 62) u126 126),Z1734,Z1734⟩,⟨(R u113 Z2552 113),(R Z6644 u44 44),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z256,Z3884,Z7807,Z256⟩,⟨Z1116,(R (R Z5045 u62 62) u126 126),Z1116,Z1116⟩,⟨(R u39 Z1983 39),(R Z6054 u88 88),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 Z2869 120),(R Z6841 u44 44),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z378 u16 16),Z4200,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1344,(R Z5225 u100 100),Z1344,Z1344⟩,⟨Z2205,(R (R (R Z6301 u16 16) u80 80) u88 88),Z2205,Z2205⟩,⟨(R u124 Z3095 124),(R (R Z7192 u16 16) u80 80),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4614 u62 62) u126 126),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u93 Z1495 93),Z5502,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2395 45),Z6440,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3399,(R (R Z7443 u16 16) u80 80),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3719,(R Z7646 u88 88),(R u65 Z65 65)⟩,⟨(R Z930 u84 84),Z4906,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5809 u62 62) u126 126),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2602 113),Z6750,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z286,(R Z4011 u100 100),Z286,Z286⟩,⟨Z1158,Z5095,Z1158,Z1158⟩,⟨(R u39 Z2035 39),(R (R Z6110 u16 16) u80 80),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u49 Z2907 49),(R Z6865 u44 44),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4316,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1400 91),(R (R Z5266 u62 62) u126 126),(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨Z2236,(R (R (R Z6321 u16 16) u44 44) u80 80),Z2236,Z2236⟩,⟨Z3232,(R (R Z7297 u16 16) u80 80),Z3232,Z3232⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z4702 u62 62) u126 126),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u93 Z1532 93),Z5554,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u46 46),(R Z6480 u88 88),(R (R (R Z2461 u16 16) u44 44) u46 46),(R (R (R Z2461 u16 16) u44 44) u46 46)⟩,⟨Z3462,(R (R Z7460 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3764,(R Z7690 u44 44),(R u65 Z118 65)⟩,⟨(R u20 Z994 20),Z4952,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u109 Z1905 109),(R (R Z5972 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2713 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z308,Z4071,Z308,Z308⟩,⟨Z1200,Z5126,Z1200,Z1200⟩,⟨(R u45 Z2096 45),(R (R Z6174 u16 16) u80 80),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u124 Z2988 124),Z6987,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z492,(R (R Z4414 u62 62) u126 126),Z492,Z492⟩,⟨(R u91 Z1442 91),Z5424,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R Z2290 u100 100),Z6350,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R u120 Z3299 120),(R (R Z7402 u16 16) u80 80),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z615,Z4751,Z615,Z615⟩,⟨(R u93 (R u91 Z1592 91) 93),Z5603,(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨(R u49 Z2492 49),(R Z6542 u44 44),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3543,(R (R Z7484 u16 16) u80 80),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3845,Z7742,(R Z188 u84 84)⟩,⟨(R u20 Z1010 20),Z4986,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1957,Z6006,Z1957,Z1957⟩,⟨(R Z2785 u126 126),Z6812,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z350 u103 103),Z4135,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u93 Z1286 93),Z5177,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2171,(R (R Z6234 u16 16) u80 80),Z2171,Z2171⟩,⟨(R u91 Z3043 91),(R (R Z7080 u16 16) u80 80),(R u91 Z3043 91),(R u91 Z3043 91)⟩⟩,⟨⟨Z510,(R (R Z4545 u62 62) u126 126),Z510,Z510⟩,⟨(R u29 Z1476 29),Z5459,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2326 109),(R Z6402 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3335,(R (R (R Z7424 u16 16) u80 80) u88 88),Z3335,Z3335⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4800,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5641 u62 62) u126 126),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2514 113),Z6588,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3620,Z7517,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3680,(R Z7614 u44 44),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4854,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1755,(R (R Z5752 u62 62) u126 126),Z1755,Z1755⟩,⟨(R u113 Z2556 113),Z6660,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z263,Z3970,Z263,Z263⟩,⟨Z1138,Z5059,Z1138,Z1138⟩,⟨(R u39 Z1990 39),Z6066,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u120 Z2877 120),Z6848,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z386,(R Z4215 u100 100),Z386,Z386⟩,⟨Z1349,Z5234,Z1349,Z1349⟩,⟨(R Z2212 u44 44),(R (R Z6306 u16 16) u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z3099 124),(R (R Z7196 u16 16) u80 80),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z551,Z4620,Z551,Z551⟩,⟨(R u93 Z1499 93),Z5516,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2409 109),(R Z6456 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3427,(R (R Z7447 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3735,(R Z7654 u88 88),(R u65 Z69 65)⟩,⟨Z934,(R Z4911 u100 100),Z934,Z934⟩,⟨Z1821,(R (R Z5852 u62 62) u126 126),Z1821,Z1821⟩,⟨(R u113 Z2613 113),Z6758,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z290,Z4027,Z290,Z290⟩,⟨Z1171,Z5104,Z1171,Z1171⟩,⟨Z2043,(R Z6122 u88 88),Z2043,Z2043⟩,⟨(R u113 Z2933 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z465,(R Z4332 u100 100),Z465,Z465⟩,⟨(R u91 Z1407 91),(R (R Z5283 u62 62) u126 126),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨Z2240,(R (R Z6326 u16 16) u80 80),Z2240,Z2240⟩,⟨Z3258,(R (R Z7301 u16 16) u80 80),Z3258,Z3258⟩⟩,⟨⟨Z593,(R (R Z4731 u62 62) u126 126),Z593,Z593⟩,⟨(R u29 Z1555 29),(R (R Z5570 u62 62) u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2472,Z6500,Z2472,Z2472⟩,⟨Z3467,(R (R Z7464 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3774,Z7699,(R u65 Z128 65)⟩,⟨(R u20 Z998 20),Z4960,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1925,Z5980,Z1925,Z1925⟩,⟨Z2734,(R (R Z6790 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u39 Z316 39),(R Z4083 u100 100),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R u20 Z1206 20),Z5143,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u109 Z2116 109),Z6184,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z3020 u60 60),(R Z7017 u44 44),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z498,(R Z4431 u100 100),Z498,Z498⟩,⟨(R u124 (R u91 Z1449 91) 124),Z5430,(R u124 (R u91 Z1449 91) 124),(R u124 (R u91 Z1449 91) 124)⟩,⟨(R u109 Z2314 109),Z6360,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3309 124),(R (R Z7406 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4757,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1606,(R Z5610 u100 100),Z1606,Z1606⟩,⟨(R u49 Z2499 49),Z6550,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3566,(R (R Z7488 u16 16) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z3852,(R Z7750 u44 44),(R (R Z192 u84 84) u100 100)⟩,⟨(R u93 Z1070 93),Z5007,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1965,Z6016,Z1965,Z1965⟩,⟨(R u39 Z2804 39),(R Z6820 u88 88),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z354,(R Z4152 u100 100),Z354,Z354⟩,⟨Z1307,(R (R Z5192 u62 62) u126 126),Z1307,Z1307⟩,⟨Z2178,(R Z6246 u88 88),Z2178,Z2178⟩,⟨(R u124 Z3081 124),(R Z7095 u88 88),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z516,Z4551,Z516,Z516⟩,⟨(R u29 Z1483 29),(R Z5467 u100 100),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2359 109),Z6412,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3352,(R (R (R Z7428 u16 16) u80 80) u88 88),Z3352,Z3352⟩⟩,⟨⟨(R Z720 u80 80),Z4808,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5652 u62 62) u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2519 113),Z6600,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3637,(R Z7548 u44 44),Z3637,Z3637⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35902 ok35902)
