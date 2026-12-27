import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s22180 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 1008913531800387648) (lf 548875) (lf 548875)) (node (lf 855780147877691534) (lf 7379562416274619760686) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102762974726246480931749908) (lf 127553281785876) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 139104597410012)) (node (node (lf 3020005381) (lf 1008923970718318659) (lf 3020005381) (lf 3020005381)) (node (lf 16711688361) (lf 1008905279020580916) (lf 16711688361) (lf 16711688361)) (node (lf 8523604055) (lf 1933420) (lf 8523604055) (lf 8523604055)) (lf 3359035)) (node (node (lf 100615985488007) (lf 864777995108745246) (lf 100615985488007) (lf 100615985488007)) (node (lf 21475369020) (lf 1116998268757852224) (lf 21475369020) (lf 21475369020)) (lf 1908841) (lf 3416479)) (node (node (lf 96218610196615) (lf 8264925065921484406828) (lf 96218610196615) (lf 96218610196615)) (node (lf 15772262603) (lf 1135030259721961550) (lf 15772262603) (lf 15772262603)) (lf 202317522370640) (lf 94568939421740))) (node (node (node (lf 2483101701) (lf 1117002671837872200) (lf 2483101701) (lf 2483101701)) (node (lf 1482805) (lf 9150503890549486485550) (lf 1482805) (lf 1482805)) (node (lf 1108003719927611542) (lf 130851816718356) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1148553160883421374)) (node (node (lf 43432789794823) (lf 1144037463741677664) (lf 43432789794823) (lf 43432789794823)) (node (lf 1564851) (lf 7379562420672666271798) (lf 1564851) (lf 1564851)) (node (lf 106994141370981130044981282) (lf 129755660517446) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162439)) (node (node (lf 156136825651212) (lf 9298077834343338311710) (lf 156136825651212) (lf 156136825651212)) (node (lf 918844288368394372) (lf 9372081002112122585152) (lf 918844288368394372) (lf 918844288368394372)) (lf 13355938164705535279146) (lf 878297595452440606)) (node (node (lf 128104447402149) (lf 7379562415175108132908) (lf 128104447402149) (lf 128104447402149)) (node (lf 130306155323589) (lf 9371954913417183887446) (lf 130306155323589) (lf 130306155323589)) (lf 139104933028083) (lf 1008901980485607470))) (node (node (node (lf 2617319431) (lf 1144026463994478659) (lf 2617319431) (lf 2617319431)) (node (lf 16443154597) (lf 9298122879135705120814) (lf 16443154597) (lf 16443154597)) (node (lf 778333) (lf 8781695096670051434518) (lf 778333) (lf 778333)) (lf 3375389)) (node (node (lf 1155209) (lf 8264916051025648255006) (lf 1155209) (lf 1155209)) (node (lf 12953559213) (lf 1008906378532208694) (lf 12953559213) (lf 12953559213)) (lf 1876069) (lf 3440987)) (node (node (lf 1335331) (lf 9150593953745941037086) (lf 1335331) (lf 1335331)) (node (lf 4899528773) (lf 9298167929425630068808) (lf 4899528773) (lf 4899528773)) (lf 139104127639725) (lf 86867056287774)) (node (node (lf 15772016811) (lf 8265060173910305767468) (lf 15772016811) (lf 15772016811)) (node (lf 100949364644900102929465414) (lf 7305793433487435923464) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 66528440148023) (lf 1008905283517022260))) (node (node (node (lf 4899282953) (lf 139651063988302) (lf 4899282953) (lf 4899282953)) (node (lf 16577454263) (lf 7379562419573154644020) (lf 16577454263) (lf 16577454263)) (node (lf 6241820749) (lf 9076734924254977064998) (lf 6241820749) (lf 6241820749)) (lf 3391789)) (node (node (lf 5704687637) (lf 7527082316872943042590) (lf 5704687637) (lf 5704687637)) (node (lf 8523341855) (lf 900825484228100160) (lf 8523341855) (lf 8523341855)) (lf 15369543845) (lf 3375473)) (node (node (lf 99517413499013) (lf 7896071247040891846696) (lf 99517413499013) (lf 99517413499013)) (node (lf 5436416009) (lf 9371909871923351961676) (lf 5436416009) (lf 5436416009)) (lf 7449731119) (lf 819747502097350696)) (node (node (lf 8707709974640019669132) (lf 9298167914032467279916) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027432137) (lf 114358605185036) (lf 14027432137) (lf 14027432137)) (lf 140204310323383) (lf 1116992774085738550)))) (node (node (node (node (lf 1204357) (lf 1144019866924638272) (lf 1204357) (lf 1204357)) (node (lf 1071961176664227982) (lf 8265006131814288850990) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426781003847) (lf 135249863294996) (lf 65426781003847) (lf 65426781003847)) (lf 1139544861982818492)) (node (node (lf 11610988683) (lf 1135024762163740739) (lf 11610988683) (lf 11610988683)) (node (lf 136352328237224) (lf 963869282075836468) (lf 136352328237224) (lf 136352328237224)) (node (lf 8523603999) (lf 7674737355146901635140) (lf 8523603999) (lf 8523603999)) (lf 3375425)) (node (node (lf 819742003734659206) (lf 9298023791147809767454) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 581699) (lf 1008911876090396736) (lf 581699) (lf 581699)) (lf 108807751456828358694338600) (lf 3539325)) (node (node (lf 8486322024707362447522) (lf 810742496161595436) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1679437) (lf 1008923970718318676) (lf 1679437) (lf 1679437)) (lf 16577896691) (lf 1008900880973979692))) (node (node (node (lf 4630683653) (lf 112155421147203) (lf 4630683653) (lf 4630683653)) (node (lf 11363464594523139899412) (lf 963865983540903982) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 712789) (lf 114359276273686) (lf 712789) (lf 712789)) (lf 3293443)) (node (node (lf 10671480971) (lf 1144052856904466556) (lf 10671480971) (lf 10671480971)) (node (lf 1548349) (lf 7896071254737473241142) (lf 1548349) (lf 1548349)) (node (lf 1876163) (lf 129757942218856) (lf 1876163) (lf 1876163)) (lf 3457357)) (node (node (lf 1288081172555022350) (lf 1008893184392675358) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1630279) (lf 9371864833728054919240) (lf 1630279) (lf 1630279)) (lf 16040943787) (lf 819744752982736926)) (node (node (lf 11342749833) (lf 7896071249239915102252) (lf 11342749833) (lf 11342749833)) (node (lf 130305886822541) (lf 9372063005305799114848) (lf 130305886822541) (lf 130305886822541)) (lf 139104933028021) (lf 1144021519413788718))) (node (node (node (lf 4764917767) (lf 13086916686) (lf 4764917767) (lf 4764917767)) (node (lf 65424633258023) (lf 9371954891426951331886) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827037) (lf 91270471270436) (lf 1827037) (lf 1827037)) (lf 3490077)) (node (node (lf 1543675923) (lf 7084333437505344225310) (lf 1543675923) (lf 1543675923)) (node (lf 16980091053) (lf 1116992771199762486) (lf 16980091053) (lf 16980091053)) (lf 7852564549) (lf 3318163)) (node (node (lf 417827) (lf 9372062969021915398174) (lf 417827) (lf 417827)) (node (lf 57729796874311) (lf 963882476215320652) (lf 57729796874311) (lf 57729796874311)) (lf 130307497500845) (lf 1008893184392585246)) (node (node (lf 24741897609229) (lf 1116987273641574444) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 107761266884616) (lf 1712209) (lf 1712209)) (lf 113038991888536552793096246) (lf 1135006073083625524))) (node (node (node (lf 11342520453) (lf 123156241842260) (lf 11342520453) (lf 11342520453)) (node (lf 135801968418967) (lf 8265006135112823734324) (lf 135801968418967) (lf 135801968418967)) (node (lf 761933) (lf 127556503011396) (lf 761933) (lf 761933)) (lf 3457327)) (node (node (lf 10000416900) (lf 8264952079822667284510) (lf 10000416900) (lf 10000416900)) (node (lf 12819292335) (lf 9298059838636526469184) (lf 12819292335) (lf 12819292335)) (lf 7986798631) (lf 3178869)) (node (node (lf 6641602578041397330052) (lf 918826688598081576) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 110514274869385) (lf 9372062994310682837068) (lf 110514274869385) (lf 110514274869385)) (lf 139654017663206) (lf 92369916166184)) (node (node (lf 61026049810471) (lf 810743596075876398) (lf 61026049810471) (lf 61026049810471)) (node (lf 1728595) (lf 8707745986390446866446) (lf 1728595) (lf 1728595)) (lf 9150697582724241866934) (lf 1144021519950659638)))) (node (node (node (node (lf 1204359) (lf 109962102161480) (lf 1204359) (lf 1204359)) (node (lf 3691405331) (lf 900815588220796974) (lf 3691405331) (lf 3691405331)) (node (lf 118211661586583) (lf 8560172037099036901396) (lf 118211661586583) (lf 118211661586583)) (lf 1720444884563509310)) (node (node (lf 13758734477) (lf 1144031966183538774) (lf 13758734477) (lf 13758734477)) (node (lf 499755) (lf 8265105214304626065460) (lf 499755) (lf 499755)) (node (lf 17114587351) (lf 108864805060676) (lf 17114587351) (lf 17114587351)) (lf 3506497)) (node (node (lf 963870386419851398) (lf 8265042151815214858270) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1630403) (lf 8265105220901695832128) (lf 1630403) (lf 1630403)) (lf 136904835670185) (lf 3441023)) (node (node (lf 1384489) (lf 9297969755648862617644) (lf 1384489) (lf 1384489)) (node (lf 59928551661581) (lf 1117015860944044116) (lf 59928551661581) (lf 59928551661581)) (lf 2007157) (lf 810743601377476654))) (node (node (node (lf 11074084997) (lf 112163272949836) (lf 11074084997) (lf 11074084997)) (node (lf 12148170917) (lf 1144009971320078382) (lf 12148170917) (lf 12148170917)) (node (lf 991319) (lf 7674728322658879438870) (lf 991319) (lf 991319)) (lf 3178761)) (node (node (lf 11745353871) (lf 7895963155152276619294) (lf 11745353871) (lf 11745353871)) (node (lf 8389140541) (lf 8265042165009354391606) (lf 8389140541) (lf 8389140541)) (lf 1892547) (lf 3457359)) (node (node (lf 10671546511) (lf 1008893184392724510) (lf 10671546511) (lf 10671546511)) (node (lf 127008023060679) (lf 1144024264971239496) (lf 127008023060679) (lf 127008023060679)) (lf 68726792478765) (lf 900809546275553310)) (node (node (lf 1044928033423917192) (lf 9371810775139363586092) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8707854109071898132620) (lf 90169080578056) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 9298276040563618513076) (lf 900827139937992756))) (node (node (node (lf 13355786375) (lf 123151745400899) (lf 13355786375) (lf 13355786375)) (node (lf 11437512784544503578646) (lf 7084369478396991160372) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1827019) (lf 1343524) (lf 1827019) (lf 1827019)) (lf 3440927)) (node (node (lf 14161207443) (lf 783713202218582046) (lf 14161207443) (lf 14161207443)) (node (lf 4362592303) (lf 9371909859828724056118) (lf 4362592303) (lf 4362592303)) (lf 16443580645) (lf 3514795)) (node (node (lf 1466531) (lf 9297933724652820332584) (lf 1466531) (lf 1466531)) (node (lf 57729259986953) (lf 1144026463994495052) (lf 57729259986953) (lf 57729259986953)) (lf 1067481769849749676) (lf 1116999920575774750)) (node (node (lf 11068532865973856059404) (lf 1116987273641623596) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 5436465225) (lf 8560226073697495678984) (lf 5436465225) (lf 5436465225)) (lf 140204444672215) (lf 900827140072210486))) (node (node (node (lf 1006739467) (lf 136347495596099) (lf 1006739467) (lf 1006739467)) (node (lf 12282405033) (lf 900818886755680308) (lf 12282405033) (lf 12282405033)) (node (lf 16980353229) (lf 127556637229126) (lf 16980353229) (lf 16980353229)) (lf 3424565)) (node (node (lf 1237015) (lf 7084369466302363254814) (lf 1237015) (lf 1237015)) (node (lf 17114325167) (lf 7896125303430559924288) (lf 17114325167) (lf 17114325167)) (lf 15638257863) (lf 3309941)) (node (node (lf 8412526040113556504708) (lf 1008898681950814248) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128107132035209) (lf 136347495596110) (lf 128107132035209) (lf 128107132035209)) (lf 139654017630382) (lf 1116985077504344104)) (node (node (lf 11142328842320922066958) (lf 7527091332868290822190) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 5704933445) (lf 7305586274501646270484) (lf 5704933445) (lf 5704933445)) (lf 16712130805) (lf 105558351306816)))) (node (node (node (node (lf 1597579) (lf 109964249694280) (lf 1597579) (lf 1597579)) (node (lf 16308936883) (lf 9371846805035894243374) (lf 16308936883) (lf 16308936883)) (node (lf 135804116066455) (lf 8560226080294565445652) (lf 135804116066455) (lf 135804116066455)) (lf 140204243271902)) (node (node (lf 25840603750411) (lf 1135030262339436640) (lf 25840603750411) (lf 25840603750411)) (node (lf 1414164371881738282) (lf 9298167918430513791028) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1585320401457348688) (lf 129755526299716) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3195205)) (node (node (lf 172041) (lf 918821190637289502) (lf 172041) (lf 172041)) (node (lf 97926681115941660810297348) (lf 9150593972437638709312) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 9150634525732254580904) (lf 136350381572163)) (node (node (lf 57727112224777) (lf 8264961094718503436332) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939107644646129676) (lf 1144050653250650196) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 66528305913909) (lf 900815593925050414))) (node (node (node (lf 11074183301) (lf 1008918479804039244) (lf 11074183301) (lf 11074183301)) (node (lf 12685058213) (lf 1135002771931168814) (lf 12685058213) (lf 12685058213)) (node (lf 991317) (lf 8781541974282720559126) (lf 991317) (lf 991317)) (lf 3244301)) (node (node (lf 9597722761) (lf 7084324430306089467934) (lf 9597722761) (lf 9597722761)) (node (lf 499757) (lf 9150503894947532996662) (lf 499757) (lf 499757)) (lf 1925283) (lf 3539285)) (node (node (lf 1581215) (lf 8265105202209998159902) (lf 1581215) (lf 1581215)) (node (lf 1035937878814244998) (lf 1135017065582329928) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 7315497005) (lf 918841536971112478)) (node (node (lf 11745468587) (lf 8265042159511796252716) (lf 11745468587) (lf 11745468587)) (node (lf 61028331806791) (lf 114358336749576) (lf 61028331806791) (lf 61028331806791)) (lf 1135043461982748852) (lf 107214463991860))) (node (node (node (lf 11208417415) (lf 138549404860494) (lf 11208417415) (lf 11208417415)) (node (lf 12282388631) (lf 7896026217641687826484) (lf 12282388631) (lf 12282388631)) (node (lf 6510321749) (lf 114360350015526) (lf 6510321749) (lf 6510321749)) (lf 3309863)) (node (node (lf 3556941843) (lf 9371729702649489375262) (lf 3556941843) (lf 3556941843)) (node (lf 4228309023) (lf 9298276005921082507318) (lf 4228309023) (lf 4228309023)) (lf 15906676933) (lf 3309923)) (node (node (lf 55528357437477) (lf 7527091329569755938856) (lf 55528357437477) (lf 55528357437477)) (node (lf 7047028805) (lf 1135019264605585484) (lf 7047028805) (lf 7047028805)) (lf 7449960495) (lf 1144003926154002462)) (node (node (lf 846771849111306380) (lf 9150548925446248644652) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6510223437) (lf 8559964867118130970636) (lf 6510223437) (lf 6510223437)) (lf 136905775308983) (lf 963877534855512118))) (node (node (node (lf 11476787339) (lf 138551552344148) (lf 11476787339) (lf 11476787339)) (node (lf 16711606441) (lf 918833285667848244) (lf 16711606441) (lf 16711606441)) (node (lf 6510338127) (lf 1704016) (lf 6510338127) (lf 6510338127)) (lf 3359031)) (node (node (lf 47832447049751) (lf 8264961087021922041886) (lf 47832447049751) (lf 47832447049751)) (node (lf 175926223028284) (lf 9371864829330008408128) (lf 175926223028284) (lf 175926223028284)) (lf 16040911015) (lf 3187075)) (node (node (lf 56628540203047) (lf 9371909852132142661672) (lf 56628540203047) (lf 56628540203047)) (node (lf 1044945627757707400) (lf 1117010363385823310) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 7315726417) (lf 819749694678155308)) (node (node (lf 131403384971431) (lf 8264961095818015064110) (lf 131403384971431) (lf 131403384971431)) (node (lf 7852433477) (lf 8707610881700160389140) (lf 7852433477) (lf 7852433477)) (lf 2072701) (lf 963875879145463872))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1116998271643877440) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1071961176664260774) (lf 864786791201767470) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1761367) (lf 129752305074196) (lf 1761367) (lf 1761367)) (lf 139104597409980)) (node (node (lf 5167489029) (lf 1008923977362178134) (lf 5167489029) (lf 5167489029)) (node (lf 105565331554472) (lf 1116991671688085556) (lf 105565331554472) (lf 105565331554472)) (node (lf 6376054815) (lf 1949806) (lf 6376054815) (lf 6376054815)) (lf 3391803)) (node (node (lf 118208171532423) (lf 864777995511398430) (lf 118208171532423) (lf 118208171532423)) (node (lf 1581247) (lf 1135012667535769664) (lf 1581247) (lf 1581247)) (lf 8121032777) (lf 3441021)) (node (node (lf 100617059360903) (lf 6715425585324827770924) (lf 100617059360903) (lf 100617059360903)) (node (lf 13758980235) (lf 1144037459110920270) (lf 13758980235) (lf 13758980235)) (lf 202317522337872) (lf 107213927120940))) (node (node (node (lf 1409392645) (lf 1135017070347386952) (lf 1409392645) (lf 1409392645)) (node (lf 64324987412517) (lf 9298077843139431333934) (lf 64324987412517) (lf 64324987412517)) (node (lf 1108007568553853078) (lf 134150351650836) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3162371)) (node (node (lf 43433863536647) (lf 1135043456478969976) (lf 43433863536647) (lf 43433863536647)) (node (lf 1564843) (lf 7527136373262611120182) (lf 1564843) (lf 1564843)) (node (lf 1892581) (lf 127557308317776) (lf 1892581) (lf 1892581)) (lf 3211591)) (node (node (lf 1279072875734794252) (lf 9371864810638310735902) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 8412634141899923931268) (lf 918844280381472840) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040960235) (lf 810737553727979550)) (node (node (lf 11342766217) (lf 7527136367765052981292) (lf 11342766217) (lf 11342766217)) (node (lf 130306155323533) (lf 9372062999808240975958) (lf 130306155323533) (lf 130306155323533)) (lf 136905641320629) (lf 1008913530592428078))) (node (node (node (lf 4764803079) (lf 1144026468625399884) (lf 4764803079) (lf 4764803079)) (node (lf 16443154581) (lf 9371909855430677545006) (lf 16443154581) (lf 16443154581)) (node (lf 761931) (lf 127553416003606) (lf 761931) (lf 761931)) (lf 3391773)) (node (node (lf 1712269) (lf 9150359766565317345310) (lf 1712269) (lf 1712269)) (node (lf 16980123837) (lf 1116992771199713334) (lf 16980123837) (lf 16980123837)) (lf 7047258181) (lf 3473755)) (node (node (lf 303139) (lf 9298167906335885885470) (lf 303139) (lf 303139)) (node (lf 57729259987013) (lf 9371954905720602493000) (lf 57729259987013) (lf 57729259987013)) (lf 130307900154029) (lf 107212987596830)) (node (node (lf 15771984011) (lf 9371864818334892130348) (lf 15771984011) (lf 15771984011)) (node (lf 100948774286038799349235726) (lf 8560172030501967134728) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 69826975260759) (lf 1008905279020490804))) (node (node (node (lf 9740205152082650513412) (lf 117658683621460) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12282290327) (lf 864790089736650804) (lf 12282290327) (lf 12282290327)) (node (lf 8389369941) (lf 129753513033766) (lf 8389369941) (lf 8389369941)) (lf 3457325)) (node (node (lf 3556941829) (lf 810734799580200990) (lf 3556941829) (lf 3556941829)) (node (lf 12953575607) (lf 7896107289032050409536) (lf 12953575607) (lf 12953575607)) (lf 1892455) (lf 3408241)) (node (node (lf 125906229502117) (lf 8265006128515753967656) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874249) (lf 9150593979034708475980) (lf 57729796874249) (lf 57729796874249)) (lf 69826438094895) (lf 864783498371137576)) (node (node (lf 1062952877763625100) (lf 9371954890327439704108) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15101206733) (lf 81373390077966) (lf 15101206733) (lf 15101206733)) (lf 140204310192311) (lf 1135007172595253302)))) (node (node (node (node (lf 1335429) (lf 1144021520621748288) (lf 1335429) (lf 1335429)) (node (lf 8781505959233624260750) (lf 9298023799943902789678) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426780905495) (lf 1212436) (lf 65426780905495) (lf 65426780905495)) (lf 2089087)) (node (node (lf 13758472331) (lf 1135024766928781398) (lf 13758472331) (lf 13758472331)) (node (lf 136352328220840) (lf 1008905279020630068) (lf 136352328220840) (lf 136352328220840)) (node (lf 15101321431) (lf 8560181070686570725444) (lf 15101321431) (lf 15101321431)) (lf 3408193)) (node (node (lf 963857191810515078) (lf 7527172388865490616350) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 614467) (lf 1116998268757901376) (lf 614467) (lf 614467)) (lf 136904835915977) (lf 3359103)) (node (node (lf 8486285992611741450374) (lf 7896017206044386557996) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59928820162629) (lf 1117010363385823316) (lf 59928820162629) (lf 59928820162629)) (lf 16443662547) (lf 1008913530458210348))) (node (node (node (lf 4630814725) (lf 112163272900684) (lf 4630814725) (lf 4630814725)) (node (lf 11363716799950764785700) (lf 1008901980485697582) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 8120967255) (lf 130851950936086) (lf 8120967255) (lf 8120967255)) (lf 3482023)) (node (node (lf 11745222795) (lf 7084306415907579953182) (lf 11745222795) (lf 11745222795)) (node (lf 4362575925) (lf 8265006136212335362102) (lf 4362575925) (lf 4362575925)) (node (lf 1876131) (lf 130857453863016) (lf 1876131) (lf 1876131)) (lf 3490125)) (node (node (lf 1288081174635470870) (lf 1116979577060179998) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 98530627489893313900199942) (lf 109956800561224) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1071986469458493610) (lf 819741998096760862)) (node (node (lf 15637749925) (lf 8265006130714777223212) (lf 15637749925) (lf 15637749925)) (node (lf 8707854109071898132676) (lf 9372081019704308629600) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 136905641205941) (lf 819754099167117364))) (node (node (node (lf 4765048839) (lf 117658683621454) (lf 4765048839) (lf 4765048839)) (node (lf 65424633159703) (lf 9298276001523035996206) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810643) (lf 127554355527716) (lf 1810643) (lf 1810643)) (lf 3522845)) (node (node (lf 10134659219) (lf 7379481342685233922078) (lf 10134659219) (lf 10134659219)) (node (lf 1135012671898681516) (lf 1144014369366638646) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 7852564517) (lf 3375457)) (node (node (lf 1351843) (lf 9372080983420424912926) (lf 1351843) (lf 1351843)) (node (lf 44535120453641) (lf 1008918473160114252) (lf 44535120453641) (lf 44535120453641)) (lf 139104127393965) (lf 1008913529518686238)) (node (node (lf 59926403915789) (lf 1135001672419491884) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750412365) (lf 7674737322161552801800) (lf 53331750412365) (lf 53331750412365)) (lf 140204444672243) (lf 1144013272338382900))) (node (node (node (lf 13490004101) (lf 123151745450051) (lf 13490004101) (lf 13490004101)) (node (lf 135801968320663) (lf 9150449850652492824628) (lf 135801968320663) (lf 135801968320663)) (node (lf 1024093) (lf 129755526299716) (lf 1024093) (lf 1024093)) (lf 3506479)) (node (node (lf 12080816274) (lf 9150395795362336374814) (lf 12080816274) (lf 12080816274)) (node (lf 12819292319) (lf 9371846814931498893376) (lf 12819292319) (lf 12819292319)) (lf 6912794663) (lf 3195253)) (node (node (lf 8412526040113757855906) (lf 7896125290236420390952) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 128107132035271) (lf 9372081008709192351820) (lf 128107132035271) (lf 128107132035271)) (lf 1144045712696983726) (lf 963862690173468712)) (node (node (lf 61026049777679) (lf 7896017207143898185774) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309215443) (lf 130851414065166) (lf 16309215443) (lf 16309215443)) (lf 9372058511608756486326) (lf 900825483422728227)))) (node (node (node (node (lf 1335431) (lf 109956397858883) (lf 1335431) (lf 1335431)) (node (lf 7717969971) (lf 900815588623450158) (lf 7717969971) (lf 7717969971)) (node (lf 135804653068487) (lf 7674737328758622568468) (lf 135804653068487) (lf 135804653068487)) (lf 1720444884026638398)) (node (node (lf 112711552835717) (lf 1117015863829921888) (lf 112711552835717) (lf 112711552835717)) (node (lf 516147) (lf 9150548929844295155764) (lf 516147) (lf 516147)) (node (lf 14967038111) (lf 8560226106682844512324) (lf 14967038111) (lf 14967038111)) (lf 3522881)) (node (node (lf 1543675913) (lf 9150485867354883948574) (lf 1543675913) (lf 1543675913)) (node (lf 1663171) (lf 9150548936441364922432) (lf 1663171) (lf 1663171)) (lf 1117020816129425608) (lf 3473791)) (node (node (lf 22542605918217) (lf 7084369473998944649260) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939109294114947140) (lf 1135030259721961556) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 68727329415221) (lf 878300895061114926))) (node (node (node (lf 13221568645) (lf 963882483530252364) (lf 13221568645) (lf 13221568645)) (node (lf 12148170901) (lf 963865983540953134) (lf 12148170901) (lf 12148170901)) (node (lf 6510256201) (lf 8560172038198548529174) (lf 6510256201) (lf 6510256201)) (lf 3293449)) (node (node (lf 96217938911371) (lf 8264898036627138740254) (lf 96217938911371) (lf 96217938911371)) (node (lf 4094074925) (lf 9371846809433940754486) (lf 4094074925) (lf 4094074925)) (lf 1892515) (lf 3539279)) (node (node (lf 12819095703) (lf 1116979577060229150) (lf 12819095703) (lf 12819095703)) (node (lf 127008023044231) (lf 963880277192114248) (lf 127008023044231) (lf 127008023044231)) (lf 8389501029) (lf 900806791725080606)) (node (node (lf 1400875) (lf 7527172396562072010796) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 91268592222216) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1135043461982863540) (lf 98966985883700))) (node (node (node (lf 10134610055) (lf 123158389325902) (lf 10134610055) (lf 10134610055)) (node (lf 11437512780695877238806) (lf 7379517383576880857140) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1728715) (lf 114360215797796) (lf 1728715) (lf 1728715)) (lf 3473695)) (node (node (lf 945853788350218387) (lf 8264925058224903012382) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 4362592287) (lf 9150593966940080570422) (lf 4362592287) (lf 4362592287)) (lf 15638241477) (lf 3539297)) (node (node (lf 1351717) (lf 6715398561528040243240) (lf 1351717) (lf 1351717)) (node (lf 5436416069) (lf 963882476215369804) (lf 5436416069) (lf 5436416069)) (lf 1135037413930401964) (lf 1134996726899245086)) (node (node (lf 11068532865973856010252) (lf 1135001672419541036) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 6510223439) (lf 114358336749576) (lf 6510223439) (lf 6510223439)) (lf 140204444672183) (lf 100066497560630))) (node (node (node (lf 2885787659) (lf 136352529055828) (lf 2885787659) (lf 2885787659)) (node (lf 16711606453) (lf 8265042163909842763828) (lf 16711606453) (lf 16711606453)) (node (lf 138553499295948) (lf 1622086) (lf 138553499295948) (lf 138553499295948)) (lf 3473717)) (node (node (lf 3691241495) (lf 7379517371482252951582) (lf 3691241495) (lf 3691241495)) (node (lf 17114325151) (lf 8265060184905422045248) (lf 17114325151) (lf 17114325151)) (lf 15638257831) (lf 3252619)) (node (node (lf 1368103) (lf 1134999473396236328) (lf 1368103) (lf 1368103)) (node (lf 1044949476249747652) (lf 138546787287118) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 7449976937) (lf 1144006675268616232)) (node (node (lf 11142328850567594852366) (lf 819750794927980590) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7852433491) (lf 7674521155976508391444) (lf 7852433491) (lf 7852433491)) (lf 16712130793) (lf 105564055699520)))) (node (node (node (node (lf 1335443) (lf 963880284506996808) (lf 1335443) (lf 1335443)) (node (lf 12282388627) (lf 918829986730311726) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568553951430) (lf 9002947938064399990804) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 140204243271870)) (node (node (lf 43432789794827) (lf 1135030259721961539) (lf 43432789794827) (lf 43432789794827)) (node (lf 1564861) (lf 9371954894725486215220) (lf 1564861) (lf 1564861)) (node (lf 15101321425) (lf 8560226107782356140102) (lf 15101321425) (lf 15101321425)) (lf 3227973)) (node (node (lf 153933104447496) (lf 918821191039942686) (lf 153933104447496) (lf 153933104447496)) (node (lf 112713432342661) (lf 9298167925027583557696) (lf 112713432342661) (lf 112713432342661)) (lf 1117020816129196200) (lf 756694358199435294)) (node (node (lf 1333122667058069512) (lf 9150404810258172526636) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 130305886871749) (lf 1144052852273938516) (lf 130305886871749) (lf 130305886871749)) (lf 68727329300533) (lf 107214061289518))) (node (node (node (lf 13221666949) (lf 1117004870861127756) (lf 13221666949) (lf 13221666949)) (node (lf 12685058197) (lf 1144009971320127534) (lf 12685058197) (lf 12685058197)) (node (lf 794697) (lf 108861718052886) (lf 794697) (lf 794697)) (lf 3244303)) (node (node (lf 1171597) (lf 7379472335485979164702) (lf 1171597) (lf 1171597)) (node (lf 8389107757) (lf 9298077847537477845046) (lf 8389107757) (lf 8389107757)) (lf 1990851) (lf 3424599)) (node (node (lf 1843359) (lf 9150548917749667250206) (lf 1843359) (lf 1843359)) (node (lf 1035945575395639430) (lf 1144024264971288648) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 68726792429613) (lf 86866653634590)) (node (node (lf 11611234443) (lf 9298059827641410191404) (lf 11611234443) (lf 11611234443)) (node (lf 44535523106831) (lf 127552476479496) (lf 44535523106831) (lf 44535523106831)) (lf 2023543) (lf 963869287243235380))) (node (node (node (lf 13355901063) (lf 138546787237955) (lf 13355901063) (lf 13355901063)) (node (lf 16577388723) (lf 8264961099116549947444) (lf 16577388723) (lf 16577388723)) (node (lf 6510321741) (lf 127554489745446) (lf 6510321741) (lf 6510321741)) (lf 3457321)) (node (node (lf 172037) (lf 6715425577628246376478) (lf 172037) (lf 172037)) (node (lf 8523341879) (lf 9372062982216054931510) (lf 8523341879) (lf 8523341879)) (lf 15906676901) (lf 3211625)) (node (node (lf 99517413531813) (lf 8264961092519480180776) (lf 99517413531813) (lf 99517413531813)) (node (lf 4899512329) (lf 1144026463994544204) (lf 4899512329) (lf 4899512329)) (lf 7449927727) (lf 1144001175226966046)) (node (node (lf 1062952877763674276) (lf 9298122878036193493036) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 6510223433) (lf 114358605185036) (lf 6510223433) (lf 6510223433)) (lf 140204310421719) (lf 1008906383028650038))) (node (node (node (lf 909820592747806859) (lf 139648916504660) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 12953493673) (lf 8265060178308352278580) (lf 12953493673) (lf 12953493673)) (node (lf 8523620447) (lf 129757942218856) (lf 8523620447) (lf 8523620447)) (lf 3408183)) (node (node (lf 100615985488019) (lf 9297978755151535980574) (lf 100615985488019) (lf 100615985488019)) (node (lf 175926223028284) (lf 105558754050112) (lf 175926223028284) (lf 175926223028284)) (lf 16577781959) (lf 3219847)) (node (node (lf 56628003266567) (lf 9150593959243499175976) (lf 56628003266567) (lf 56628003266567)) (node (lf 1044949476249747592) (lf 1135024762163740750) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 1657385143260479568) (lf 900814488306286627)) (node (node (lf 131403384971407) (lf 9150404811357684154414) (lf 131403384971407) (lf 131403384971407)) (node (lf 5704818709) (lf 107762072190996) (lf 5704818709) (lf 5704818709)) (lf 1711436585662906428) (lf 963877535526600768))))) (node (node (node (node (node (lf 1106053) (lf 1135012670153392192) (lf 1106053) (lf 1106053)) (node (lf 1071952929991475342) (lf 864786791604420654) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 7986667591) (lf 130851816718356) (lf 7986667591) (lf 7986667591)) (lf 139104597278908)) (node (node (lf 5167751181) (lf 1117010366271782998) (lf 5167751181) (lf 5167751181)) (node (lf 136352328237236) (lf 1135006070466002996) (lf 136352328237236) (lf 136352328237236)) (node (lf 8523604047) (lf 1998964) (lf 8523604047) (lf 8523604047)) (lf 3522875)) (node (node (lf 118209782210711) (lf 7896071241543333707806) (lf 118209782210711) (lf 118209782210711)) (node (lf 1581245) (lf 1144019866924728384) (lf 1581245) (lf 1581245)) (lf 8121032745) (lf 3473789)) (node (node (lf 127005875364007) (lf 7084360466799689891884) (lf 127005875364007) (lf 127005875364007)) (node (lf 15772246155) (lf 1135043453861691470) (lf 15772246155) (lf 15772246155)) (lf 7986913395) (lf 963864889196724268))) (node (node (node (lf 4630618117) (lf 1144024264971190339) (lf 4630618117) (lf 4630618117)) (node (lf 64324987412501) (lf 9371864819434403758126) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510272597) (lf 90170020102166) (lf 6510272597) (lf 6510272597)) (lf 3187075)) (node (node (lf 43433863667727) (lf 1144050655733727352) (lf 43433863667727) (lf 43433863667727)) (node (lf 1466539) (lf 864791189248278582) (lf 1466539) (lf 1466539)) (node (lf 1925349) (lf 129756331606096) (lf 1925349) (lf 1925349)) (lf 3342663)) (node (node (lf 1302559) (lf 86867056377886) (lf 1302559) (lf 1302559)) (node (lf 1026930679425286276) (lf 8265060189303468556360) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 15906726091) (lf 810734798842003486)) (node (node (lf 15637749927) (lf 864785691690139692) (lf 15637749927) (lf 15637749927)) (node (lf 130306960629957) (lf 9372081014206750490710) (lf 130306960629957) (lf 130306960629957)) (lf 139104664576181) (lf 1116988376039227438))) (node (node (node (lf 1543626759) (lf 10939433038) (lf 1543626759) (lf 1543626759)) (node (lf 9002857884217955877012) (lf 9150593962542034059310) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778315) (lf 129752439291926) (lf 778315) (lf 778315)) (lf 3440925)) (node (node (lf 1712265) (lf 9297933719155262193694) (lf 1712265) (lf 1712265)) (node (lf 12685058221) (lf 1144014369366589494) (lf 12685058221) (lf 12685058221)) (lf 7047258149) (lf 3490139)) (node (node (lf 319523) (lf 9371954882630858309662) (lf 319523) (lf 319523)) (node (lf 40136939708425) (lf 9372081006510169096264) (lf 40136939708425) (lf 40136939708425)) (lf 139104127590605) (lf 963859941058854942)) (node (node (lf 8633859947400709554314) (lf 963864884029276204) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100949364644900102929465358) (lf 8707745983091911983112) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 69826975162455) (lf 1008913530995081268))) (node (node (node (lf 11342520455) (lf 117653516222531) (lf 11342520455) (lf 11342520455)) (node (lf 16577388711) (lf 864790090139303988) (lf 16577388711) (lf 16577388711)) (node (lf 761941) (lf 108864805060676) (lf 761941) (lf 761941)) (lf 3506477)) (node (node (lf 5704687637) (lf 810734799982854174) (lf 5704687637) (lf 5704687637)) (node (lf 12953575599) (lf 8265042170506912530496) (lf 12953575599) (lf 12953575599)) (lf 7047274567) (lf 3457393)) (node (node (lf 125905692565637) (lf 900812290088566824) (lf 125905692565637) (lf 125905692565637)) (node (lf 7047028745) (lf 9298167931624653324364) (lf 7047028745) (lf 7047028745)) (lf 140203773485231) (lf 900812295390167080)) (node (node (lf 1433647) (lf 9372080991117006307372) (lf 1433647) (lf 1433647)) (node (lf 15101206729) (lf 82472901722126) (lf 15101206729) (lf 15101206729)) (lf 9372063017957968363734) (lf 1135014320695902262)))) (node (node (node (node (lf 1597573) (lf 918844280247222339) (lf 1597573) (lf 1597573)) (node (lf 1466419) (lf 9371810776238875213870) (lf 1466419) (lf 1466419)) (node (lf 103367511432038389123694614) (lf 7305793440084505690132) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 1720444884563640414)) (node (node (lf 11610988677) (lf 1144031964036055126) (lf 11610988677) (lf 11610988677)) (node (lf 516157) (lf 1135006070466052148) (lf 516157) (lf 516157)) (node (lf 17114603743) (lf 8707755023276515573828) (lf 17114603743) (lf 17114603743)) (lf 3440961)) (node (node (lf 963870386419851410) (lf 900806792127774750) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 680003) (lf 1135012667535818816) (lf 680003) (lf 680003)) (lf 136904835899593) (lf 3383707)) (node (node (lf 8486322021408760414342) (lf 8264952087519248678956) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535388872717) (lf 1135024762163740756) (lf 44535388872717) (lf 44535388872717)) (lf 16577880243) (lf 1116987276527599660))) (node (node (node (lf 9463472261) (lf 112161125466188) (lf 9463472261) (lf 9463472261)) (node (lf 11363716799950764785684) (lf 1116988373153202222) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 794711) (lf 1228822) (lf 794711) (lf 794711)) (lf 3514795)) (node (node (lf 10671480967) (lf 7527028273677414498334) (lf 10671480967) (lf 10671480967)) (node (lf 4362575917) (lf 9298023804341949300790) (lf 4362575917) (lf 4362575917)) (node (lf 1925351) (lf 130857722298476) (lf 1925351) (lf 1925351)) (lf 3539277)) (node (node (lf 1288081174635470862) (lf 1144001175227056158) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 98531217785703672605851654) (lf 1008916274136858696) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1941613) (lf 864777994370547742)) (node (node (lf 128104447385737) (lf 9150449846254446313516) (lf 128104447385737) (lf 128104447385737)) (node (lf 8117504253868195217548) (lf 81372987424776) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 139104664461493) (lf 864790095440904244))) (node (node (node (lf 10134560903) (lf 117653516173379) (lf 10134560903) (lf 10134560903)) (node (lf 11437260579116744491030) (lf 9372062977818008420398) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1810635) (lf 129753378816036) (lf 1810635) (lf 1810635)) (lf 3359007)) (node (node (lf 14161191059) (lf 7527055295275178770462) (lf 14161191059) (lf 14161191059)) (node (lf 1564735) (lf 8265105215404137693238) (lf 1564735) (lf 1564735)) (lf 6778560549) (lf 3408225)) (node (node (lf 1368227) (lf 7527046293573482151976) (lf 1368227) (lf 1368227)) (node (lf 7047028807) (lf 1117004865827618892) (lf 7047028807) (lf 7047028807)) (lf 1135037413930598604) (lf 1116982328389730334)) (node (node (lf 11068532865973856059428) (lf 963864884029325356) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 5436465229) (lf 8560181037701221892104) (lf 5436465229) (lf 5436465229)) (lf 136905775538391) (lf 1144021519816441908))) (node (node (node (lf 13490266249) (lf 123158389325908) (lf 13490266249) (lf 13490266249)) (node (lf 9076653868811560468630) (lf 9298023803242437673012) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305037) (lf 1605700) (lf 15101305037) (lf 15101305037)) (lf 3375413)) (node (node (lf 98966046916740) (lf 9297969747952281223198) (lf 98966046916740) (lf 98966046916740)) (node (lf 17114325175) (lf 918839882334961728) (lf 17114325175) (lf 17114325175)) (lf 16040927463) (lf 3228021)) (node (node (lf 8412490009117514285188) (lf 8265060171711282511912) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128106595147913) (lf 117653516222542) (lf 128106595147913) (lf 128106595147913)) (lf 131407344877742) (lf 1008898686447255592)) (node (node (lf 11142112669538808283150) (lf 8264952088618760306734) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14430134419) (lf 6051207677487115059220) (lf 14430134419) (lf 14430134419)) (lf 2039929) (lf 900825483422752832)))) (node (node (node (node (lf 1597575) (lf 109964249645128) (lf 1597575) (lf 1597575)) (node (lf 12282405043) (lf 8265042160611307880494) (lf 12282405043) (lf 12282405043)) (node (lf 122609976533143) (lf 8560181044298291658772) (lf 122609976533143) (lf 122609976533143)) (lf 14093884494345342271550)) (node (node (lf 918828891447050372) (lf 1117015860944044099) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 516139) (lf 9298122882434240004148) (lf 516139) (lf 516139)) (node (lf 17114587295) (lf 114362363281476) (lf 17114587295) (lf 17114587295)) (lf 3547567)) (node (node (lf 188437) (lf 9298059819944828796958) (lf 188437) (lf 188437)) (node (lf 1728707) (lf 9298122889031309770816) (lf 1728707) (lf 1728707)) (lf 1117020816129425576) (lf 3506559)) (node (node (lf 57727112241189) (lf 819749695416352812) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344237589254090412032012) (lf 1144037459110920276) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 68727597867093) (lf 819750800632234030))) (node (node (node (lf 11074117765) (lf 1008918477656555596) (lf 11074117765) (lf 11074117765)) (node (lf 16443154611) (lf 1008901980485746734) (lf 16443154611) (lf 16443154611)) (node (lf 794709) (lf 7674737329858134196246) (lf 794709) (lf 794709)) (lf 3326217)) (node (node (lf 96217938911367) (lf 9297915704756752678942) (lf 96217938911367) (lf 96217938911367)) (node (lf 499765) (lf 918834384776822838) (lf 499765) (lf 499765)) (lf 1990891) (lf 3178833)) (node (node (lf 12819095695) (lf 1134993975838146590) (lf 12819095695) (lf 12819095695)) (node (lf 1035945575462789314) (lf 1008916274136907848) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 8389501005) (lf 900827138461597726)) (node (node (lf 3154485291) (lf 900814488709169196) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898083468) (lf 107761266884616) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1117027414004498612) (lf 98966985932852))) (node (node (node (lf 11208351879) (lf 136347495546947) (lf 11208351879) (lf 11208351879)) (node (lf 11437512784544503480342) (lf 819754093462863924) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122060556353738) (lf 129753378816036) (lf 122060556353738) (lf 122060556353738)) (lf 3490079)) (node (node (lf 1220629) (lf 9150368773764572102686) (lf 1220629) (lf 1220629)) (node (lf 8523358271) (lf 9298167919530025418806) (lf 8523358271) (lf 8523358271)) (lf 15638241445) (lf 3162467)) (node (node (lf 29140078370853) (lf 8264925063722461151272) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729796874309) (lf 1008918473160163404) (lf 57729796874309) (lf 57729796874309)) (lf 1135037413527748780) (lf 1134993975838007326)) (node (node (lf 130303739125925) (lf 1144008871808499756) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750395977) (lf 127552476479496) (lf 53331750395977) (lf 53331750395977)) (lf 136905775440087) (lf 100061195821110))) (node (node (node (lf 9597722763) (lf 138549404860500) (lf 9597722763) (lf 9597722763)) (node (lf 12953510057) (lf 9298059832039456702516) (lf 12953510057) (lf 12953510057)) (node (lf 1826911) (lf 127557308317776) (lf 1826911) (lf 1826911)) (lf 3506485)) (node (node (lf 5838725143) (lf 7527091324072197799966) (lf 5838725143) (lf 5838725143)) (node (lf 1581121) (lf 9150503900445091135552) (lf 1581121) (lf 1581121)) (lf 16577847527) (lf 3277175)) (node (node (lf 30239724216359) (lf 1008898681950863400) (lf 30239724216359) (lf 30239724216359)) (node (lf 936859236700815496) (lf 139646433132622) (lf 936859236700815496) (lf 936859236700815496)) (lf 7449976913) (lf 810742501865848876)) (node (node (lf 11142328850567594819598) (lf 819750795330633774) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5704933397) (lf 90169885884436) (lf 5704933397) (lf 5704933397)) (lf 16712114409) (lf 105558753960000)))) (node (node (node (node (lf 1597587) (lf 1008916274136809507) (lf 1597587) (lf 1597587)) (node (lf 16308953267) (lf 918829987132964910) (lf 16308953267) (lf 16308953267)) (node (lf 999917328870719638) (lf 114359142055956) (lf 999917328870719638) (lf 999917328870719638)) (lf 140204243140798)) (node (node (lf 43433863536651) (lf 1135030264486920288) (lf 43433863536651) (lf 43433863536651)) (node (lf 1548467) (lf 9298276004821570879540) (lf 1548467) (lf 1548467)) (node (lf 15101305041) (lf 114362497499206) (lf 15101305041) (lf 15101305041)) (lf 3260741)) (node (node (lf 156134677839884) (lf 8265060166213724373022) (lf 156134677839884) (lf 156134677839884)) (node (lf 125907840311429) (lf 9371954901322555981888) (lf 125907840311429) (lf 125907840311429)) (lf 1117020815994978472) (lf 774708756708950046)) (node (node (lf 11342766245) (lf 9297978762848117375020) (lf 11342766245) (lf 11342766245)) (node (lf 112713566560397) (lf 9150593984532266614870) (lf 112713566560397) (lf 112713566560397)) (lf 68727329169461) (lf 963865988708352046))) (node (node (node (lf 13221798021) (lf 1135019264605519939) (lf 13221798021) (lf 13221798021)) (node (lf 16443220149) (lf 8265105211006091182126) (lf 16443220149) (lf 16443220149)) (node (lf 991329) (lf 8560226081394077073430) (lf 991329) (lf 991329)) (lf 3375385)) (node (node (lf 1171593) (lf 774706002963824670) (lf 1171593) (lf 1171593)) (node (lf 1024061) (lf 9371864823832450269238) (lf 1024061) (lf 1024061)) (lf 1990819) (lf 3359067)) (node (node (lf 1843393) (lf 9298122870339612098590) (lf 1843393) (lf 1843393)) (node (lf 1646665) (lf 8265105225299742343240) (lf 1646665) (lf 1646665)) (lf 68726792233005) (lf 107212987547678)) (node (node (lf 15772000427) (lf 9371846803936382615596) (lf 15772000427) (lf 15772000427)) (node (lf 61028331806735) (lf 129751499767816) (lf 61028331806735) (lf 61028331806735)) (lf 69827109511255) (lf 963877534721294388))) (node (node (node (lf 13356032135) (lf 138551552344142) (lf 13356032135) (lf 13356032135)) (node (lf 12819292327) (lf 9150404814656219037748) (lf 12819292327) (lf 12819292327)) (node (lf 8389402717) (lf 129753513033766) (lf 8389402717) (lf 8389402717)) (lf 3162411)) (node (node (lf 434197) (lf 7084360459103108497438) (lf 434197) (lf 434197)) (node (lf 4228243487) (lf 7527172407557188288576) (lf 4228243487) (lf 4228243487)) (lf 16443547845) (lf 3457387)) (node (node (lf 95119098552453) (lf 864783492666884136) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729259970569) (lf 8265105227498765598796) (lf 57729259970569) (lf 57729259970569)) (lf 8523735119) (lf 1144021518340046878)) (node (node (lf 1062944631225090188) (lf 9371909854331165917228) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12396644407632502292552) (lf 1146892) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 140204310421687) (lf 1008906378532118582))) (node (node (node (lf 1155085) (lf 139646433132611) (lf 1155085) (lf 1155085)) (node (lf 16711688373) (lf 98961684283444) (lf 16711688373) (lf 16711688373)) (node (lf 6510338079) (lf 130857453863016) (lf 6510338079) (lf 6510338079)) (lf 3424567)) (node (node (lf 118208171532435) (lf 7379562407478526738462) (lf 118208171532435) (lf 118208171532435)) (node (lf 175926223028284) (lf 963875879145553984) (lf 175926223028284) (lf 175926223028284)) (lf 16577781927) (lf 3375485)) (node (node (lf 88859811120682653817520134) (lf 9298167911833444024360) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1044949476249731208) (lf 1144031961552699470) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 202317522370664) (lf 900827139401121836)) (node (node (lf 105015105872015) (lf 9297978763947629002798) (lf 105015105872015) (lf 105015105872015)) (node (lf 7852433429) (lf 108861583835156) (lf 7852433429) (lf 7852433429)) (lf 1711436585126035516) (lf 1008911880586788928))))) (node (node (node (node (node (lf 1138821) (lf 1135012667535679552) (lf 1138821) (lf 1138821)) (node (lf 1071961176664260750) (lf 7896071250339426730030) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5839052823) (lf 134150351650836) (lf 5839052823) (lf 5839052823)) (lf 139104060407996)) (node (node (lf 9887797121270128132100) (lf 1135024764781297750) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 136351657132200) (lf 1144013269854961716) (lf 136351657132200) (lf 136351657132200)) (node (lf 6375989279) (lf 2015350) (lf 6375989279) (lf 6375989279)) (lf 3350935)) (node (node (lf 118209782145159) (lf 8265006123018195828766) (lf 118209782145159) (lf 118209782145159)) (node (lf 565315) (lf 963875879145603136) (lf 565315) (lf 565315)) (lf 7047028777) (lf 3506557)) (node (node (lf 6715398561535624495238) (lf 7379508371979579588652) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1053954476615417994) (lf 1144050653250650190) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 7852679219) (lf 1008900885470511148))) (node (node (node (lf 2483200005) (lf 1144024269602144328) (lf 2483200005) (lf 2483200005)) (node (lf 64324987297813) (lf 95663149400110) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120885333) (lf 91269531746326) (lf 8120885333) (lf 8120885333)) (lf 3227907)) (node (node (lf 9961593105863866925062) (lf 1144052854756982908) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 104466222563498) (lf 864791189650931766) (lf 104466222563498) (lf 104466222563498)) (node (lf 1990885) (lf 130855843250256) (lf 1990885) (lf 1990885)) (lf 3391821)) (node (node (lf 1288063580368977934) (lf 963857187447881758) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1026932878448541828) (lf 9298077857433082495048) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 16040943819) (lf 878300893987373086)) (node (node (lf 128104447402121) (lf 864785692092792876) (lf 128104447402121) (lf 128104447402121)) (node (lf 121509793800333) (lf 9298276029010826690656) (lf 121509793800333) (lf 121509793800333)) (lf 139104933028069) (lf 1135014320159031342))) (node (node (node (lf 4764852231) (lf 5637783619) (lf 4764852231) (lf 4764852231)) (node (lf 1499191) (lf 9298167915131978907694) (lf 1499191) (lf 1499191)) (node (lf 1558297154291384394) (lf 130851950936086) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3473693)) (node (node (lf 114358739894408) (lf 6715398556030482104350) (lf 114358739894408) (lf 114358739894408)) (node (lf 16980091061) (lf 1008906378532257846) (lf 16980091061) (lf 16980091061)) (lf 7852630117) (lf 3539291)) (node (node (lf 352291) (lf 9298275992726942973982) (lf 352291) (lf 352291)) (node (lf 5436416071) (lf 112155823816780) (lf 5436416071) (lf 5436416071)) (lf 139104127590573) (lf 963877533244899358)) (node (node (lf 1417261) (lf 1008900880974069804) (lf 1417261) (lf 1417261)) (node (lf 100949364644899552838074382) (lf 8781532959386884407304) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 69826975031351) (lf 1116991674574110772))) (node (node (node (lf 13490004103) (lf 117660831105108) (lf 13490004103) (lf 13490004103)) (node (lf 16577388695) (lf 7896071253637961613364) (lf 16577388695) (lf 16577388695)) (node (lf 8389369933) (lf 114362363281476) (lf 8389369933) (lf 8389369933)) (lf 3359023)) (node (node (lf 98966046916740) (lf 7896017198347805163550) (lf 98966046916740) (lf 98966046916740)) (node (lf 17114341567) (lf 9150485886046581620800) (lf 17114341567) (lf 17114341567)) (lf 7986798663) (lf 3482023)) (node (node (lf 125906229436549) (lf 8265042157312772997160) (lf 125906229436549) (lf 125906229436549)) (node (lf 128106595147973) (lf 9371954907919625748556) (lf 128106595147973) (lf 128106595147973)) (lf 140203773452463) (lf 92369916117032)) (node (node (lf 25841409253391) (lf 7379508373079091216430) (lf 25841409253391) (lf 25841409253391)) (node (lf 123159329734856) (lf 1163278) (lf 123159329734856) (lf 123159329734856)) (lf 9372063017957968363702) (lf 1144014371850010678)))) (node (node (node (node (lf 1138823) (lf 918844288233209928) (lf 1138823) (lf 1138823)) (node (lf 3691421747) (lf 7527172397661583638574) (lf 3691421747) (lf 3691421747)) (node (lf 135804116164807) (lf 7674728321559367811092) (lf 135804116164807) (lf 135804116164807)) (lf 1720444884563640382)) (node (node (lf 13758472325) (lf 1144031961552699459) (lf 13758472325) (lf 13758472325)) (node (lf 499763) (lf 1144013269855010868) (lf 499763) (lf 499763)) (node (lf 15101321375) (lf 8781541999571487998020) (lf 15101321375) (lf 15101321375)) (lf 3473729)) (node (node (lf 963870385950048390) (lf 900806792530427934) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1614019) (lf 1144019866924777536) (lf 1614019) (lf 1614019)) (lf 128108474212521) (lf 3408255)) (node (node (lf 8486322024707295297670) (lf 9150395803058917769260) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928820162573) (lf 1144031961552699476) (lf 59928820162573) (lf 59928820162573)) (lf 1108019665060905138) (lf 1144008874291871788))) (node (node (node (lf 10000343173) (lf 112155823800387) (lf 10000343173) (lf 10000343173)) (node (lf 11363716799950764670996) (lf 1135002771931119662) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 712777) (lf 7305793441184017317910) (lf 712777) (lf 712777)) (lf 3547567)) (node (node (lf 11745222791) (lf 756691604454309918) (lf 11745222791) (lf 11745222791)) (node (lf 532541) (lf 900819986669961270) (lf 532541) (lf 532541)) (node (lf 1990887) (lf 135255768875116) (lf 1990887) (lf 1990887)) (lf 3359055)) (node (node (lf 10551960982613777367054) (lf 963857187447930910) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 98531217821732469624815622) (lf 1135017065582280776) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 8389501035) (lf 878307491057238046)) (node (node (lf 15637749897) (lf 9298023798844391161900) (lf 15637749897) (lf 15637749897)) (node (lf 8707800064226900869260) (lf 7674512142180183867400) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1135043461982863588) (lf 900818892459933748))) (node (node (node (lf 11208302727) (lf 117660831105102) (lf 11208302727) (lf 11208302727)) (node (lf 11437512784544503578662) (lf 9372080992216517935150) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1827027) (lf 130852890460196) (lf 1827027) (lf 1827027)) (lf 3408159)) (node (node (lf 12013723795) (lf 783713201815928862) (lf 12013723795) (lf 12013723795)) (node (lf 4362592311) (lf 9150548930943806783542) (lf 4362592311) (lf 4362592311)) (lf 15906709733) (lf 3490145)) (node (node (lf 1400995) (lf 8264916056523206393896) (lf 1400995) (lf 1400995)) (node (lf 4899528713) (lf 1135019264605536332) (lf 4899528713) (lf 4899528713)) (lf 1135037413930598572) (lf 1116979577060089886)) (node (node (lf 11068532857727317475340) (lf 1008900880974118956) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 53331750412361) (lf 108860778528776) (lf 53331750412361) (lf 53331750412361)) (lf 140204444672231) (lf 900819991971561526))) (node (node (node (lf 900812293645844612) (lf 136350381572180) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12953510069) (lf 7527172400960118521908) (lf 12953510069) (lf 12953510069)) (node (lf 16980386013) (lf 114362497499206) (lf 16980386013) (lf 16980386013)) (lf 3391797)) (node (node (lf 12080816260) (lf 9371756724247253647390) (lf 12080816260) (lf 12080816260)) (node (lf 12819226783) (lf 918839882737614912) (lf 12819226783) (lf 12819226783)) (lf 16577798375) (lf 3277173)) (node (node (lf 8412526037914533249156) (lf 9298077839840896450600) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128106595131529) (lf 123151745450062) (lf 128106595131529) (lf 128106595131529)) (lf 139654017663150) (lf 1008913530189774888)) (node (node (lf 11142328850567594852390) (lf 7084369475098456277038) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1089988771729391762) (lf 82473304375316) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 8121147509) (lf 900827140743299136)))) (node (node (node (node (lf 1204363) (lf 109962102210632) (lf 1204363) (lf 1204363)) (node (lf 12148170899) (lf 9298059828740921819182) (lf 12148170899) (lf 12148170899)) (node (lf 135804653068439) (lf 108861583835156) (lf 135804653068439) (lf 135804653068439)) (lf 140204310388927)) (node (node (lf 1171471) (lf 1117015865977405536) (lf 1171471) (lf 1171471)) (node (lf 417835) (lf 9150593965840568942644) (lf 417835) (lf 417835)) (node (lf 1843297) (lf 127556503011396) (lf 1843297) (lf 1843297)) (lf 3178821)) (node (node (lf 188425) (lf 9371846796239801221150) (lf 188425) (lf 188425)) (node (lf 97926681079912863791333380) (lf 9371909865326282195008) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1049465172316979368) (lf 3539327)) (node (node (lf 57727112241161) (lf 7896026213243641315372) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344827939109294114947084) (lf 1135043453861691476) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 68727597867061) (lf 900815587817930787))) (node (node (node (lf 13221601413) (lf 1008918473160097859) (lf 13221601413) (lf 13221601413)) (node (lf 134702322573477) (lf 1116988373153251374) (lf 134702322573477) (lf 134702322573477)) (node (lf 696393) (lf 8560181045397803286550) (lf 696393) (lf 696393)) (lf 3178765)) (node (node (lf 783713206178758790) (lf 6641602572536254922782) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8389107765) (lf 8265060179407863906358) (lf 8389107765) (lf 8389107765)) (lf 1925315) (lf 3244369)) (node (node (lf 999903581552427150) (lf 1144001175227105310) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 963880284776317062) (lf 1117002666804412488) (lf 963880284776317062) (lf 963880284776317062)) (lf 8389500973) (lf 918821190502998046)) (node (node (lf 90068884478223274941366282) (lf 900814489111822380) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535523139599) (lf 108860778528776) (lf 44535523139599) (lf 44535523139599)) (lf 1135041812513980596) (lf 98961684193332))) (node (node (node (lf 13355835527) (lf 136352529055822) (lf 13355835527) (lf 13355835527)) (node (lf 12282388647) (lf 819754093865517108) (lf 12282388647) (lf 12282388647)) (node (lf 1810525) (lf 130852890460196) (lf 1810525) (lf 1810525)) (lf 3522847)) (node (node (lf 172051) (lf 9297942726354516951070) (lf 172051) (lf 172051)) (node (lf 4228309039) (lf 9371954895824997842998) (lf 4228309039) (lf 4228309039)) (lf 16443613413) (lf 3260771)) (node (node (lf 24741763391493) (lf 8264952085320225423400) (lf 24741763391493) (lf 24741763391493)) (node (lf 44535120437257) (lf 1117004865827668044) (lf 44535120437257) (lf 44535120437257)) (lf 1957999) (lf 1135014319085289502)) (node (node (lf 130304812884133) (lf 8265105209906579554348) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436448841) (lf 129751499767816) (lf 5436448841) (lf 5436448841)) (lf 136905775440055) (lf 963870386754863158))) (node (node (node (lf 13624254603) (lf 138546787287107) (lf 13624254603) (lf 13624254603)) (node (lf 16711688375) (lf 9371846808334429126708) (lf 16711688375) (lf 16711688375)) (node (lf 6510338135) (lf 129756331606096) (lf 6510338135) (lf 6510338135)) (lf 3522869)) (node (node (lf 5838921751) (lf 819741999237611550) (lf 5838921751) (lf 5838921751)) (node (lf 175926223028284) (lf 9298077853035035983936) (lf 175926223028284) (lf 175926223028284)) (lf 16040911047) (lf 3449251)) (node (node (lf 30239724199943) (lf 8265105207707556298792) (lf 30239724199943) (lf 30239724199943)) (node (lf 8560226109437932765320) (lf 1008923970718318670) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7449944145) (lf 819749701120606252)) (node (node (lf 96218744414351) (lf 7896026214343152943150) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135158341) (lf 91269397528596) (lf 64327135158341) (lf 64327135158341)) (lf 136905708437736) (lf 107215269298240)))) (node (node (node (node (lf 7158066364012550996100) (lf 1008916280780783688) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8929043885775664726162) (lf 8265060175009817395246) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1108007568553951382) (lf 129752305074196) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 140203706269886)) (node (node (lf 25840603750407) (lf 1144037459110920259) (lf 25840603750407) (lf 25840603750407)) (node (lf 1548459) (lf 9372080995515052818484) (lf 1548459) (lf 1548459)) (node (lf 123709958095056) (lf 127556637229126) (lf 123709958095056) (lf 123709958095056)) (lf 3293509)) (node (node (lf 156136825651220) (lf 9150503881753393463326) (lf 156136825651220) (lf 156136825651220)) (node (lf 1026932878649893058) (lf 9298276011418640646208) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 7449976939) (lf 774706001822973982)) (node (node (lf 92919941079177) (lf 9371765739143089799212) (lf 92919941079177) (lf 92919941079177)) (node (lf 130305886871693) (lf 9298167937122211463254) (lf 130305886871693) (lf 130305886871693)) (lf 112434528969722038816768052) (lf 1008901984982138926))) (node (node (node (lf 7231862348606289805445) (lf 1135019269370642508) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12148056213) (lf 9150548926545760272430) (lf 12148056213) (lf 12148056213)) (node (lf 991305) (lf 114359276273686) (lf 991305) (lf 991305)) (lf 3424537)) (node (node (lf 1712271) (lf 7895981169550786134046) (lf 1712271) (lf 1712271)) (node (lf 12953559221) (lf 963870381587415094) (lf 12953559221) (lf 12953559221)) (lf 8929278100447367282850) (lf 3391835)) (node (node (lf 15033958558) (lf 9371909846634584522782) (lf 15033958558) (lf 15033958558)) (node (lf 44535120453701) (lf 9150593976835685220424) (lf 44535120453701) (lf 44535120453701)) (lf 139104127639757) (lf 89620801552414)) (node (node (lf 11745452171) (lf 918828887218683948) (lf 11745452171) (lf 11745452171)) (node (lf 61028197523471) (lf 1114120) (lf 61028197523471) (lf 61028197523471)) (lf 69827109511223) (lf 1008905279020367907))) (node (node (node (lf 1122313) (lf 139646433083459) (lf 1122313) (lf 1122313)) (node (lf 12819292311) (lf 9371765743541136310324) (lf 12819292311) (lf 12819292311)) (node (lf 794717) (lf 1359910) (lf 794717) (lf 794717)) (lf 3375405)) (node (node (lf 696341) (lf 7379508364282998194206) (lf 696341) (lf 696341)) (node (lf 8523341871) (lf 900825483825446976) (lf 8523341871) (lf 8523341871)) (lf 16443547813) (lf 3285391)) (node (node (lf 125905692598437) (lf 864783493069537320) (lf 125905692598437) (lf 125905692598437)) (node (lf 7047094345) (lf 9150548943038434689100) (lf 7047094345) (lf 7047094345)) (lf 8523735087) (lf 783718705078321192)) (node (node (lf 1062952877763674252) (lf 9150593961442522431532) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 123709085556937) (lf 108861046964236) (lf 123709085556937) (lf 123709085556937)) (lf 140204310323415) (lf 1008913531129298998))) (node (node (node (lf 3020005387) (lf 139651063988308) (lf 3020005387) (lf 3020005387)) (node (lf 16711590057) (lf 963869282075787316) (lf 16711590057) (lf 16711590057)) (node (lf 6376054863) (lf 1900648) (lf 6376054863) (lf 6376054863)) (lf 3506487)) (node (node (lf 118209782145171) (lf 7527136360068471586846) (lf 118209782145171) (lf 118209782145171)) (node (lf 21475369022) (lf 1008911876090347584) (lf 21475369022) (lf 21475369022)) (lf 15503777959) (lf 3391869)) (node (node (lf 100617059377319) (lf 9371954888128416448552) (lf 100617059377319) (lf 100617059377319)) (node (lf 5302231115) (lf 1117015860944044110) (lf 5302231115) (lf 5302231115)) (lf 1657385143260479568) (lf 918841537910636588)) (node (node (lf 131403384938639) (lf 9371765740242601426990) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135043605) (lf 114359142055956) (lf 64327135043605) (lf 64327135043605)) (lf 14020088509751603462204) (lf 1008911876090257472))))))
set_option maxRecDepth 524288 in
private def p22180 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1af635e84468d071b1422346278d7e111a14cc6830531000e31380028c47188c00146298c52000a0bec04b02f935d61a78d989a1f0c446874d5b809635d26abc4871aad34de1878d369a7f0c3c69f4d3d89e634f20e2c14f0389062e0a6818a831305340c4438786260e1a0b8c14b02e105be0a5816e82d7052c0b5416d829605b20c3c14d030d0c861878320864f0c3c193421f82a2087a1f7c31507dd05a60a5816899a70af46694323861e0c8a18fc30f063d348e02c8d229a77016469d4d3385da356a689c05d1a2516e61878d3280530d6401441e3834616e20eec1dd053e078a6dcc0511a6136de27b8d309b3f148c2a64cdd89b2367a36dc2e919b9142602781a31b11130e12b82a6805300a428486db0985348e0a6826b1a45364e0a6826509fa06226c4c14d1b25130e18384c31b1136d632e82f6880f0c242034d9d89fa09942c44319860e0c620c7c059029a09ac0c745b9829a16e2203c407065d1b063518d308d77111c35d86f70d8116e613185b89b2713f46c9403b8076032a319c6c90c66018a68ac05d1a29104e2098d9c9a8b11ec6a24db39b4e145a6d8c02f00dd1a063868681053136562788d949b5f0b141224dad896a15b219cc31109e20db419c4dab829a16e26d4c5d908410c9618783249b4f12942b64da589de14526cbc36f1b2d368e133810e9b3f0c3c01b8d9e9b430a2c14482eb046708ec11982a69b3f0ea419143a7874e0e7422a4d9589a636526cec40f08a9366e2e584be9b33010c273418d829a06326cbc4d30a3136561b385129b2709940c64d918a4615b26c7c4ed0ad93636321864e9b170704153417d828a13ac0be4d3b89e634ea273c30909ce101419746a3800a004407446998d321a8a264c4510755108e18384c907f20c62210c421089e108a692c05d1a4936261fd831899a30c3c6684d87809a01ba31dc6f30c75361600480050211360e002810a8b1316242f885e8866b0c4419a4d0f80ae0ce24c8ccc1025516e602e8d0e8b6716cc53682bb130916ce15882ab055a2642088c2ed0c3904360888011021915562dc84a70b65154e2aa84a50aa5360638286638dce198a130c1b503e5096e130825b054d35fe5a480f51231333666681f29afb15746414d69853235a437e418f89fa063a6bdc2e51a3135e6187846d064d1a1638b82990d2a1a1237dc2510e2219f637b867c8dd71a8c37d86ea9aef053c0dd801e9aeb13ac196c309065935ce184804b065d1bbe36f86ee9ae3085415346b5829a13e425f46a19ac61ad2318c0630d421be43184d6f837208026b6c4ed0a2935ae14c86891ad31c343404d6785a20bea6b2c2af05f50c5e18383169ac71be43504d61860e130c1aa83169abf15b40dc82a68a13130c1ac85088197032c0744d5d892a0bcc30f4d5b8922178c30e4d5985b203cc0954d5785ba02940964d3985a234e26aac2bb0a7a17f26a9c49905fa354636786d10d21353e233853519953536173861e9a9711c43034d498aba329a077c6050c0e162426b84be81d703ac00480ee8353052c01884df048206a40b7433b80b60cea6a3c5cb0c3a113c2c74d458932184c6a1ccbf0d9518fe37b863e86770c4420c84fb0675350617886209a7f134c18f4d3d89aa068428b4d3b829a098c0d2818c843b08741534d3985620bf269bc4d9074a0c9a69ac1b903b134ce270803d06451a7e364869e86d70dac684c4f11a611936684864c866f0c4419b4d3186220ce2697c4f709fe080a692c3111a4934b623e8487138d346e68d864c9a57155c10343c38786333e31586528d63333c3584d298a4615a2693c18f09f213f43104d2589fe0ce2691c4fd031934860a6818e9a3f033c0844d1d8196042268dc70d0d9534660dc82069a2f0c4419d4d0b9a16126268ac31109fe0cea689c14d09fe063a357c46d07be0eb231cc6f30c7119de38686ae8c5f18bc33b4d11858e181a34cc6fb0d31343e27f818c9a1b190c366462b8c561ac2330c7010cc1342e37f86cc9a131c3437e43b388e20eca683c2c119d93416288837c9a0719c437b86448db71a6437d86da98fb141463e4d018b2e0adc2fd4cff8a46153a67ec70b0b011c0e33886f70e0514760dc82028a37146c251851c99f712bc25a856899f3128c252856899ef0c043834cf580fa14b46764cf38b061c2e385870d0dc11b9631586e499bf0ae466f4cf1997e1bf2306c4850aba1832674c2b519d1082e13682a5041533be0a78151054d33b60dc81de99d7157465d4ce988d6165c2fd465d8d16190e38086428c4b335c17c43a3858a06e40ad8ce70746076a0dbc6250cba06da673c15b19cb0b140ec466f8e0219ba671c313062a1152670c23119b5337e23585370bf9337610a8cdb83720b141534cd988d6047a66bc6ff0d153356107825099a711ac2fd4cd189ba0c922b8c649051915be2b784ad0ae11a4e31786928dab189436a84a0999b33343094ccf8dce1c4a666c7130cd31b9c33446678e1a199a665c5810bfa1b8c37fc7010dfd33263448cc78e1a1932662c4870aba0b843098cc3825a330638a86558da2195265fc70d0e1532f616281da99770b542428cb98c2624ae17e86498e161c34344462d88f211f449543018c5a192217fc3d308f21262146c301051a0bfa65bc45f055e047a65ac47d05a604aa659c2cf05fd32c61e983d91699) (ReplayFast.packedGroup 6 0x5d462f4edb86fa0dcc0288d169db3013c0c34ce183720b1467081d89daf0a5c0f74ed580f20712769ceaf1d3e3572768c16103b93b3e0ed8ecd84620a9a377c49505e61882361c59f0dde1b0a765c567097d3b262ee84be9d8f0b4c0964ec58aca14aa761c2eb054d3b0607c84830255393629a8e4c8d0f06e465e46658d0e199275fc1b903b5360615e8d809d030ac47404e75857239d2318c34f0c6138b616f8e2c9bfb0ad46fe41b7828e06da75ec2b91d05184624486109be30b6c6f84e09858e38226cdc2bd1b3537160158dc49c63118c71843b5807a0ed26ecc1ad1bb1350e7178d4305fd3aee22d83d909313a0e2348e829d7316e466e81d88c230b843084eb788c6037c15e811e9be312046f84111891a0442124ccbf0c1e09243404eb585460a6c0ed4eb3890603d40954eb188fa12646a286cb0aae331c6bd8097025905fe174817e9d5f1254179861c9d5b0dfc23084469c1316a430140758406081c03a8e089bf30ac46fc4d9b88d6048236cc54b1a950e962e78d9a87370bcc36c425587360e9422a425384aa0a4c12943c3890e0f0c0944eab887e10f42188b3c9d53148c27b85689d4f00146984ea580a602da751c0910a990ea626c803707520c9a685cd0b0bf93a862f1826c9b4b17cc6d24e9f89ea15b2031c19300c53a76244812c9d3711ac15e85fc9b83332417d405d80ba370274cc46b0bf93a5e331868e9d2b192c38485fc9bdb12246f68cc11ab13a4e04b80c69d23174420d4d8f8a46363a0d0c1a10a2935d62d08604942b354417f4a13942a10d45094631808618c46ba4e8f89da15a21d0c4d907413a3629186b49d1703141b943a187420c7a744c16103b13a1e16982fa9d0b185412481ee9d0702140904e758796116c04281211bc639d2740c45d1c4539fe167824d05f619f43464e7d829e05341004e7b88be37f273cc0fd0206007a73bc47b08be189a1d5c30f06260eaa73ac45b072d39ce2d285ad097d39c625784a30b6939be1be837509e2345a736cd0d0931074e2298451083d073e0e98291039d0d5e1ab835517a90d8e64a8bc906c6325a735c2f11cd31744104c4910c39081610482a30409399e2dd861c9ccb1234731c2f10c3d398632486109cbf13f40c44e5d87da034a72dc2c30c0d3966225841e9caf05d40f741f3836a02940f94e558abe394e17084890c2539462828c7e9c9f0acc0aa822e9c9b119c2fe4d2b812e34aa725c66b03e5392602c81869c8f136c0b54e458ba61872335c6550cd5390e0ba81ec9c83157c307422b841e08aa71fc1b50dfa1c1433386630dca07bc0e681950af938f60da81d09c7732fc7074d5588ce3552381c59d0e050e5e1bf83969c7316a43024e378c5212822dec4810b7938d616a86109c1f12147074e338e1237d2718c2b70b3a17ea709c46f0592123417686070c3a187c2a08e129c5702347154e2f890e0b847074e2d8abe184a715c089003d38a622883b09c4f06e405b4e2589b20c9235cc6250bf518be116862f0d7137b62448dec9c470be4710ccd70bf9387e22983b09c3b0b2470dc46f0c0937866f083929c330dfc1c9470b8e1615ea381c2b70e0617ea70bc67d0ca1385627c81889c2713d40774c5b8326316a708c183015e0802707c55d0c2516f62de8610825f121c052812e9c1b076426d816e8b071b942c14e0b82ea093a1e2c37f0789382602a801e9c0f02440ef4e0580b6347267eccfd0c25380e66783c48dcf13d43734d818a6e337c6c081cc9c0313ec19a46b18d620f026ffc5630c2537f606e811e8e071c0c1164dfb8c261ac41e24df988c616542fd4445888a0e5a6fbc4851bd937d62ca8cd29be71a0c38a4df18b8e18426f7c0f704a137b616d85bf0c2137ae05882069bd333e46f3c4ed0a2d379627981889bc71aa43234de18d0e1c1a26fc4df02d5377e1c384549bbb1c1435483969bb707640de854c807300e40b4417f82fe08026ecc4d51b9700c40b641ff80aa07fa6d6c48d0c39356e02b8db6880f01542034699895e36b232cc6991ab513862708dca8c67196419e86329baf0164131818c9bab00dc1904dd389ba0c9a6e8c4e1007a0c9a6e7c5290389373625a84a50b69372e01e83249b930e5c35486be9b8f016c6844dc5899a0c5a295c3810a55370e26983249b8313fc0c54dbf8c4618dc0434dbd89be05ba6ddc449083d36661628cec9ac302441d746c7809e01ba226c4e102dd0ed6270816c8673014419c43af875e11341da41ff83fe13e4690440783fe1b1a024c049080d1b162d084be8d3b049409f45c98b0a108c2e486c50d39349e32581208e1b070425f4701895a153237cc497027d1bde27686f5899e1452379c2ed054d1b9e67d85ea8dbf11bc30046cf89b20c9a31dc4f71a2d029e01286ce8007029c31d80028dbb014419b46d9892a04da36bc38300f5082e174820a8da31a2417d46cf871a3582364c4d906451b1e27c818a8d2b0534693432f86120cba195c3090655195e34a86568c971a5432546838da21a0a355c6d10d9d1a1e36886aa8c6b1a1c31a46298d9218a2290c6e70a411aa637386a88cb71b9c32d46718dee19c2313c7010c4d0a6638082988d4f1c0435346bd8e1a1af233cc70d0cf11b1636f86f48d6f1bcc35b46238df2188a290c6dd0a41128636c84a08d871b5c25044478d8e111a35fc6c3088d)) (q (ReplayFast.packedGroup 6 0x3f5c54c4ff58b2e3fd2134c269054d40062bc8c788b1b0bcc7938e69021d09a6134858c9fff054400d8013021609b27fec5470b4e180a788ccef1e213fee2488e628b1b033c2c64ff9951610a4548458d8b1a087a128c2d904a107ee07981fa832f065c62f4f7985b63de27fbc5911f313fd62ca8a8a9c8f137c72386029fe70b6c24480f31ecb3d940954ff1841e3e627f7c1eb18bd3fb67188b6e9fd70ac42fe4fe997760d345db4fe79e3e16fc791c6510cfa3c8a7f2c2d905c22b5a791c20f1e453d661708f590b793f8e337822c8cc32a5c6f68a5a8447198414c822303993bd677a8b650a72278277ac5351de91b6616486d89fc33ba46fe4d75859235d27efc2c9054d3f767d38a349fb7076429184db0a993e6615a8f991f4d3f666c68dfc9faf16645c94fd58a5a07727e9cd031bf93f460a9820d1f9f0ad406e8fcd9c2e37f27e5c15f0a9207727e4ccf50d153f1e14e81de9f8b3e543014fc385aa3ee27c5c2e11f1532e616a8cb88df70b6c7bc85c701ee1bea73fc20f1cfd3f0617784b3097215a47be4fbf998e32fc6954fbd855605e27bcc4811ef107a610781e8856f0adc7264fbb9f4e33dc7184fb99b6a37f2799cfb51e6629227ccc0e51f313ede0ae809303b93ed62af855d14553ebe07b8fae9f671c3c3218dfc83d316fc0f44fb1859e0b5456b4f5788e215142d386009e2f0bb478b46c588e2352c302853f0a8a1b12784c2eb1ead3a0e71e8f091d0507ee16c8679198e09340938173012e080203cc1fb00f13eae7d58fa89f5f0b6c2e386fb1be107d610d82a6806b06e467681db006a13540b741f183ea0a540f84fad89aa07727d5c64b0e1233a27d4c46b1bf93e9e15a846501ca047a381c46b01ca1c0a7d2c68b1e3533d615e846b0c861bfc67a4d2b85c234aa7d1c6411bf93b0616c8ec099eb366c67a85fc9f430bec2c88f5c9f3f0b6c707444d807a113270bc6450ce208a2128c0f90906094470b812a9f3b19c43284f9b83661a027cccd0304593e5e38383011bf93cfe23582bd1e7e366a7cac1df03b600d46de4f9385aa383a765c5651d953e4624482e102553a761708e9c9f1f22842ae88529f1b00cc1d74f8b85f6332478f4f8986620dea7c3c3bb18e53e1607b80f312713e0e2ab8097040912d625a84ad0bd13e0626b854e9eff398c30d849109fa17a27bec14f029a080a7bdce170499330e72982e10912330a7bcc5c70c293dde2678515095a153a080c10101f6007a7bacf6f1ee701641004f718aba271a7b7c207040213e40c64dcf858e38e203cc0791b9d3db621c8b889e2311c46a5853f1e213dae0ba8bf69bdf17046f74f6987da115241cc2ad05f920d641a8839003d39161768e449d8708547614f67836a3d4a2ffc4670a6a17fa7b2c6510c7e046a7b1c7150c293d6638a86551d65074678481d09c6f3d642fe424985be199c124417985aa0bf20bbc17902ee38da0f4c2d7197e19e40f486809ec3383c4e34f5f892604da7aeccd719a537161c58dc49eb7037c7194f598882184a7abc493020a04da7aac2d705be2b5a7a9c5611c953d4665f860e9e9b0c0438a4f3f8c963cfa62dc2dd05be2512625c4651e992ec65d88c4b18b62eea5d8cbb1032e06646244dfb890a37ea7a7c465055e3d3606f811e9e7b0a9411b81da9e233abc6ae849509ea3c42307c2d70c1d2ece5df8c5f03263142118c2c504623cf25d8cbb1032a2eca6e8c3271ba200dc0ec4f4b89f215aa7a4c2c50b5a151c3014cd9857a33622d1c3eb0b9a168c2c7499185c212244c88e529e8f148c7674e3b85b638ea794c2e11e513c2e15e8f0a9e8b2efc7a1cc0b022630b27a0ccc71e3d3c3615e846b1e193cfe38485fe9e7b0754153404d809a042279dc2a503b13ce628a8d6d09de186a719c2bd19b2192c7194f378caa1c543084f3589060b846f880f913213cce2b08b829e6319e43204f2f8e0e0c0475b4f2d809a043a794c1b90402147404b85571e523a72795ce151cbe186a027c04f03193ca66608e529ddf0bc47774f278ba63aba792cbbf1db2317a791c0f304a13c86078826c9e3f12246ac438f88ce0e3c2fe4f1d9cbe344c0c3805908413c6e16782fa9d9303547644055892a0bcc02a4f19856217ea78bc5e30c41390670789288c1f16fc72041e983d2183a78ac15b03b93c4e2b38d409ddf159c2b28eee9e23338c0774ef980fa078202ac0551df21bba6ffc4851bfd3c3e0a88ef09a57394c6958e9c9e1b17f467b8d9a9e171bfc321846b1b3617f403e852d1b3138a62248e28849f06f41534249849207ba0f4c29703d2093a10bc21719b502d623582bd1e16047a059c0b501653c2e67b8cd29e13198c3234f07812e0e6a782c47308a93c0e2148b909e03121c6ac4eff85a63bf66e08eb29df7332409646958a46076a02ac18f0d2a01541cd4da78946369a77cc1ff0d2a016409b470d854a0a7c38640b38166007a77bcacd01ea23e22c7c2190b1d1e2e3c3878b097d3bd629b89c09de708642d18d469de3085c00f45838b061a3a777c2c519b633bc10c84be9c97355c16e8e4a9d93164412245e18bc23b221c0c2031dd6081a0e2c38107060712776c03706f91c36677870d054d3b961688ee49dd701540c64ee98cba0a32773ce1704a53b9616789f89dc708641534ecf858a3b3a770c0590d293b7e6e08d589dbb) (q (ReplayFast.packedGroup 6 0x3403783510716130c29e478b86a60d045e5453d97a60c4429e833f179d14f61878bc889870d441c583bf86b6130a1a8c351077e21b2239ccd319b110ce6aa8ebc877f10ec1c54299828e052414c4351871610cc8438fbb079217e425b84b10952007400a800d097600643e280c306a220d4239885306fe0e8c296853d0f1636643d18ce3077e0ffe3208eb6877f331c65f8d571bfe1d2c24a88a0874711ac6f08e9a86a3031405f80c307920e2c2fc84b7096212a418884bb061e214c1ff83a30f16153c29b8cdf178a32345f4870506a20efc3f7c6e50af50e8e42984b1096e0f241c58311061e0e8c0ad8f150f4615b474c852d0ac2323c371857b06a22f1a1ffc4a909620cf418785170ede141c64b438b87fe0e3c43687ef057a007400a800d00320e2c1f088351e5e39321c5c3ff071e21b406f838b003a00340748c1c871f1fbc1c78eed057a421c41888570d1604f409d87f71d0e1d0a41dcf2f1d35207e18883151d210ffe1c5846b1076207c1ff87ef061e1b3432186ff1b363a6c03e852d21170f841d7481f9dda207c36688578c861bfc6cd83911d3520ee24c8479107610f442b483b88ea422a1ffc38b08d60ffc41d849908ea424a1ffceed0d9a0ffc418509386220c5424c847708f620cc7488842a1170c4418a847708f211ec4278e9110c120ee21e883a9ddb0c3c6364c99893a3bb21c7c3df21150e2e1c783c907163264845c46d2115326600e800d01d20af41878c990c961c24726883101be421c5fd4c999d6e20c41e6884887170f242fc84b70952007400a800d061e0064849854d106a0e2c29a8c98a12712dc25884a909760c3c4368eb70c961c2474d8cdf0a5a35843c5438f87920c3c40f86cd0c861bfc1c78d9b1d3601f429683af1d6e20c2848c42d086a219a1c7c2bd0c861bfc1c78d9a903f11ac21a881ea11f0f4c1ec882a903f0bfc42447ef8fde207c21a881887170e341c58f0c99a733dc74d43ff8c861bfc66c83ff19a51fbe40c82bd027a04ec3f7873505a636d475b508d891a338a845c313061e0eac1d6852d211301f4786508787f20fec05a4eed8936338a3e8c7351ab21f42261c311061e0d841a78c88805b00b4776425d84ba130a842c4a3095a15425dbc345176d371615d853708ba17f232cc33f0cb23712841d08312f6141c59f50838a0a140c4b3431980560c62840c5d5083541fe36682fe8c4b0af43128e9a8dd7012c2c284e70dd6167a376cf4d1bfd1ba62b0855f1661000637486ed0daa18e40008086a0fb0b0c302507b801e0e1a83cc3d90a6a342a83bc4ed09f206c283ac55f1a893d9e0528f66a0e70aec29b8d0aa0e311f422e90169c730b1c2378e38a0db0b1466d824f0ad91aee35d906d179d41be837834f06c23272837cbd3068e2f3a031c063193a0d4c648506d86b6324235dc341069e2f22031c329068e41b2010c02100c5103635d840c9ae713ac6b9506d992a0d0464e503b9b6a32da730c2d50902398481d506b889e127a4dcc9b9086a26da834c09103b9254629c895089930f8c23684c9093d419e1618602a0cb3364831cd8d025541866fe8d8d1d653ebe1078fae9c430ac429b8e211071417e178861a8a5714fc295505d85560bea701c0a51c051a160da86851c593d4e0528f52a0b70ad408f4345868a0d741a88c6482d305a40b5800509460632821c2af20853ff61648ffc9d8b07047624dff85be37fa73dc2b51cf53df60108c529d630b8475840759efa01d22e4c5ef0b91342e22e8d0aa0b310ec21a8ae098b30abc62c505785be1c8282ac42d087610d459949ff85aa0b4416789fe92cb10ec21a8964a0a710f421689d8a0870ae482149939d7a264a62ccdb50241064e5dc819318b1414623d847d08ee24fa827c6431d6d355667b8d54a09b0b4c7594d6585a63592825c6cd0931346e68d84989777348c20d434598d20d146384bb797762ed41a18bb6a0930b1c30450479aa20a32066c0cd01d140fe0a5903ea08b0b546a25043857a26ba820c2af024140fe0a781daa07b116c22c8a1ca0770ac40bc5039999220e281bc435085a2c1a81ac435085a2e32819c2e305ca344a79ec2c51e7940c61638e730c111da621a8768811f023c00f502f89b6372a816c6431d7940ae26c831ea0530a8414d82449df700bc1224d1b9a3604aa766c2d31df508e611c8ecc8de708543795027854a0a7c1225025887a10d421d8b36a0470b3c805502188ba116c490501f998e3562778ccef1de20a9a80eccd70519406e25784a30b5d406621e90188d730ac435c5019886a24ca6fccdf90562189280bc4991a3604b280ac43d086a2c2a705c2d71c15404e2168b8b887a10d45c55011885a10f4589500f897612c42f44d2b997e331c0dc82e91a5540366c68ec0824f0b74093500b9d7a197441c4f1185e63c42804c29b0c393a0e04285391d05401e13481369fe705545fa4f9d82aa31420f3c20f01ba3e740f381931fe5385e0728e171f4d3e7610782b501ba3c7c7ce822883cf0b8407981e69fab0a3c6254e99857a190c37f8d9b1d3201f47ea4f998b323e62678ce2d19e23932801c6410cda400a802c4691bf9400e15a80dd1bfa08b422b85910c09079e7bd8f1e824f331c33c8681024e079c1264f8599e217f212bc2a704ae080277bcf851ded3c8e16c8f229feb15b46a64fd79fea) (ReplayFast.packedGroup 6 0x210c24c86cb0cee32fc00684b107660c443ae87391c5a1c846bd80970d0a1cf2188c72f0e6a04f40b78139002a210c24c86cb197e331c3a383111c5a355c43047478e5e1cd409e816f0272005442184990d9a190c3658cc7001a3ac46ac8e7b0fd209bc3e64311997e1ea43cd880e802b1cd4258801508ea353200ac72f027a05bc24c86cd0c861b2c6638015001a12c46a6830f0622124413782650ea212a43b782dd1aae1f7c0954735827a117c0b7472f801a04f40b7908f07661cd2342c55d0789186e23d8e2c89870b7c83a44b797ce3fbc64144a985ca1472230c0f30771003609e816f001a130c230813d10b911863c1881907c220c441f8848879f10d4397439185c23aca189c2df0d090c46258874a861f0b9c30d400d801a0c3c230800d061e130c3be807d027a05bc22f82b906a20484411864108e2331c6718475027210f43e8827710410c3e189830f075a1d1c1d740198572312a006c13d02de0c441e783110986003400c80950f622f82188c4a906220034187882b11060ddc1c88c5300da05b21c8c4b7095215444158390910720ac187831106ea376462984b7095215441c8477f839631da1c8c00d061e0064652809507221dfc5f0482b827a423c0b7477f83961dfa3cdc55f0aba1e6a0c9c19318a520560588f08901f394c82b8612879f0f3c41583d510290f3e1e583cf101d21e616d8d4490e73e14729473586a21cd23a3c4b709521d1c2a84867812e3a721abc35706c512c625b84b10ad221e407c816f002a219c439487981f210f40b7486d85723a0a433c0f910bb10d40b7484f86a222a2421c47b08fa1d7241fc5391ce91d1e238854e802b1d1c25b84b1002a00762b68d5c802b1d1c00e8015016216341cd483585623932413c6d30d2632ca40fc64f0fb3190c73d47478df209f43a347bd9cda37f23a3c2e7003a0054734810b04ee00340738747085a1f623a3c747103e10b43de481f81ba2fba3d3c3510f4d200617a813e8fbf03d442747c5a05a1b323d1c3cb09311d4609c843d0ea11e4e1798e688edf39ec3c9474b85ce353430d8491201d1d0e6868e7a8c1f0b7483044bb82aa083c7e74397879a0dfc6ee4251836a06660528e4a83170f341cb416f903e007400680e903162004157816f04e61f7c16782f70d16190c41a416f8f8a05bc13c87df0316200416782af1f721194436416f895200340b7876f0e8612c4188801517ea2ff41288c01032a06645fb8bad0a1206346eb8c0917de102c6d4888284a31d0c1878bfb0bea301c1fc886c83171d0c258801d002a003441382510f4612ec140827701ce1dbc0c58f6b0fbd12ee25884b704a21e8c41387c5056a1d0c44b884309761d2c13a87df041e0b5c116866d197e19e43078def1142220c2488ff48e97225c25484b10e861dbc28a8505180112ee2cc886c84a3209c42184bb114204e43a58743003a00541288d331106042c07a8bee84a3094444b88270f8a1f7c1078f9910d9094641388430976228417287c50e860c4400e80151cd209dc441810f02721f7c07b874b041e2fc420282508977209c3e284bb02721d2c14082770ede079c3ef44bb913a0b9441387c5056a007425d82c3107e1dbc13a87df043e083c16d82a71f36400a421c01d001a039a41fc191112e182c25b84b1095214542828f8f0ad232aa419c1b51b01209e13e881f912e10e4436481b99ae3a1a405c2ab1dfd1fee178851c8fef0ac477f45c1841e170412843b386260c3c2a580910765197632e811e872332541c88be08fcb0ac478d47b9855e359a3d8c80f010a1df23a1c0df10d91cd61e9885c8e5f0d4443c472783460632230c311061e03041ba43ab886a1fda18ac0a517d506b60d6816e81f3130c00a8313061e0c5407c846f0fca0eac71c908d08aa11d42458c99027a1cd4737805f01821abc393884311221d74405887f0f9a118416990608e4f1c9c17087b10f7a20cc43387fb056a11847dc47278e721d0c393872f08c20ad47e147b185c21ec441887b908d241823d8c0f501be3d9239ac735104e20643d8881b05c2322a1d5c3ab096212a4188830f0a2614541f2848e8fcb11bc1898315103d0efe1578cea871f11bc1c5c48d093d03e664c838b091a130c24f8c1d02760e2c246849f08da0eac25884a906220074187837500da145472283bf1e5a0e3c42e883f0eae1f9444583cd01f230a21c7c4c3071d123e036837487170e2c2618c99096e12c42b4838f107e217445483cd1a910e2e64c838b095212dc2a7830f08da0c4c04883ac87570c4418783ab1d160de21d5cc9909860c4400e80151912307424f848b091e206c39a810b01ea30ec1d58c3e991b122c20d4c8b88ca4182644c4c3091a127c60ec46f06a2208a5f4c48b08392f161728d6e913b0d4444e44c389862f125e3cc7106b231925e2c311061e018a5e1c46f10af122c24f481f891e1152261c0c509851d1e07980f70e8d14f61a0834d1785130e18783110d750efe248881e877311f416c8d1a8757123c41388150e6a0eec1dc8cc2871711b41d5435187160d441888313061e0c54031849d093611521a8c38b06220c3c1a884c3077e14f442b835306be06bc6454857877e0c441878c8906b206bc64d453d87160efc187834706820d340d78c92877f0efc29e48538a5a20ea41acc4b10d9130e1c5833d002a)))) (q (q (ReplayFast.packedGroup 6 0xabc3f0868b1d0e1e623f0c6ff1bea21ea2dec5bd111a1f9c6598689198e3b043ccc13b0eb116f616a80150d1232fc3cc85bd0fae37dc4254799910a37c43f0470388ba0ac440d8d008b1b1e641498702855311f46ac40db81b6322c154858d1006324c13887e110de1f6e16788308f573d7417d479187c60e3a154c791055217b406d8c9304e2090c00d801302121dd43d588310fa603cc61647ab8e7e037c60547a59e9e21ea3cfce9d1f06394a3c8cc8b0f3d0aa6645813b0f2204ec154800b0036338c13880e7087a1f043bbc0dd18150aa6659868b0c863d3c21e886881b70aa406d87ab02760a3434586431e9e21a229dc2eb029a05440828ea081b710f415487ab0b1a05340a0815102961e3438c82ad02761e1c44987a508be06d416882f70d121a2c32186ff196e048473d80d501b6035c03f87c704e209143f082c711463a0478c86810a7614c40e585870eed1dd616982cf0e510aa615487ab051a1a2c3218f4f0e7d0aa63d5858d05521e3415682d305ee1a2c3218f4f10dd0aa63d5877504e2002c00d8151029603a412282a90f973a1c344868b198e190c7a787d31ab2121c4224775991604fc3d5858d0eea1cc421f84391aaa205c0368e870d16190c3448cc705a6402c08e807d023e1104232882d07c63a4c09647ab8b1a322c401879f88721fca3c8c43d0ff91dde0bb8c488b1b322c13f85510b1a1dda3c3c14d029e0bbc64447778ffa10d43f9458d8b1a09fc2a88c8b027d1dd615582ad0ee9163613f855104f216343bb87750f0e0b3c22f8bfa8b1b163413f855104f20ab43c88fc10f821f6c7d8879f20ba083c0da8d6a8b1b0534009801b02961634757839b0be602f40d84791855a3f044ff82fb0d121a2c3218e7b0f561f2c3c881b50abe09226aac78d08721e026a4c2f319dd1cc606f87309a37002c00d80e8992b12ac64a4ce3887a1f6a645c3031915334e0da8d6899833e9c7a0864099331d342cb8722992b12f42d74c93895612f42da4c8f8ee210f43b64c1d8b2a228c3e4859910e9165660e87b50b2a1f1a645c30519dd3226058820098ef03747f94c538296314261dc43d0f8d30762cb859d10dd30262358bf79f2e3a6a3cec4b9096618743ce861890233a647d247cf85a60b543ac47b3859e2fea3d7c14d02a20bac08285d904d91e76178856c8f332fdc71845518aa2037c2a8873181ba1ed22a8c13d02761cc42a887b50fe60ad409d87990ea621fc66c87590c8604443458f1b0e511e6643a82d310c11cc600d800b01ce1cc43d687231e9e19043218cc70d161e643d58d59090e1eca3ccc111002a1f2a398c551056a3e9c321868b0e6216744028e870ea51cc625584bd0aa216dc6114601890e1eba2a8c6010e621e6409e87f30aa20ad4237849f09163bfc4314551896612ac00580130aa20f8c1f280c50bea0c9c40b8d31176d1e6621b8429056a312c3208cc70f3a15441f280bf0b2220447f88d570f9e30243cc479d88de127c1c78475091622346ac87d710963a746ab80970f3a30261748e7c8e6304ec39f846f1812122c24f83e5086e1cc2604c4290e892ff61ef849e8f5f0dfc6e446018c021eec21487b48c0311bc3da848b093e0f9421b87ae8aa311bc25c84ab0c0238741f1855097f70ad47dc4bf78e121a4c82e4bf588fa12242438b8297833b34146478b879a0f1229ec2070ede08021a2c3450f1614f45e04bf19b8204aa5f5c2d120152f863278bad8c863d3a295c1c10a552df62e7856720bd290e6648d56915303bc30e48a187da03f420f489d8bbe176c25f489785aa19262de8649002922461588e228d0b06e4342488b83723464342c20119da1a140ec465d855e197400a48838922186243fc2d510c30aac2358fb890bb331c6ab484f891a11bc30e80ef0c3d21267018d5690870aac7434831855e36d4625482b9a76078c1b9482384c63b620ebc1d503ae0a9a410c48d0add206630284490c3a33bc1d2480f876a40bc1d744cd859235d47fe86070a8212fa077c4f50c0e148c07741118ba6044218cc4cd07f60c623f4c057066d1f7e29184f7097d1f461588e868bd317a437985e48f9b00dc1d483270f63137430447a98a4a01dc1c3400d801a40c23d3c00d1e1d1e6e0068ef08203003408046c5801a1b123c1c00d1d9502ce00680b28efb0034777470d801a1c322f0c00d0bc101d60068074874b00341d2476f801a3a323aec00d1cf11d5e0068e728ea30034715474b801a384a3a3c00d1aed1ad600686b481df003407744bf801a12fa00fc00d003d1cf624885d10c3106b601881ac8e7300cc19047078e0e0c0473d47358e2e069e3498f1a808313cc0d3804e8043010401045c980561722397c72f0ac21574521472f96fa157c51441cf82aa073a047c00d0116023a390d03707651a1600684db1d1912c60048d82879f02c409f43b3961210a458843ab9bfe33046ab41798d123a1a0b7cd51002903e605882ef1a31003607c816f001a12c46ae813e82df03e4006816f02f20eaa1a8c2ef1bd505e6006813f02de117c1a883b308f605e42388ce3092642421d9c43510fd0d461e7816e8623123430c4179a11e411424c86cd0c8615747a78848802b0abc0bc400d8e5e1cd409e816f0272005442184990d9632fc006831106a2213c3ab8e2d1d621e9a188c72f0e6a04f40b78139002a) (q (ReplayFast.packedGroup 6 0x12e05a81910506012612182210bda02d40c8814d0026052c6288c5f0b2a2ecc2f98c85099636c41b7836d190e0cf46368c7307f21baa013c0b50322053400580130296302c62885951766009c02485ed0bea17cc6428c87044e0ff426585850b3e1bc434f806f067a0dbc2118c6c809302d40a6814b1766165462f8c51032212cc2558013003614646cb833d06da31b46398319009613ac34b8d6300920cbc2738c2d0806368c64340b599160d7405a824b01b612e4259814f097a054409f878702820b247ef8d4905d604cc09a856b0bce14ea0a0c35d0496036c005801b0b860b140738c0b0296314425584bd0b6205041138c8486bb092c005801b04fe039c3988c0a816b02d4240824b01b612cc255814b029a053c16481d9018206c428980c3207e11bc00983a9093e123c2458d16816b04f425584bd0e3615442d880b5100a1eb41ae800b0036039c3afc0dd180d1c6e0a8824b01b60b140a58d1b048a16440a78cbd04f6339c03e852d016a3cfc40245978ba21bba281c2df19990d7640185970f59092e125813b0ed21db2125c24b19161d8a125c71b04961dcc15782d3029a0bf43448cc7197e1e7c3af83ab0ecd092e3eb82af0e360b4c0a682fd0d12331c281848106ba1db462f8761196a092c7608c870ba21daa281cc8f0ee212cc25585150fae31fc28187650fc30f941c7435d85da0d723ebcc8b0ec602d409f47d3948634e21b1c53706c51cfe6ac8cc919650c562b0831486c70f4c22e8cca86bb34cc2e98f270e7d0d5e1b1835719460d745e947cf8a6a18923e5c2c50de51f261778fde82bf057c75f47c79b562eea3e0ce151cbe18623ddc1610f4d000e022807100051ed610d8e5c88cf119c1bf84468f5f09046de40098012001408746c780621b1a3d4c2bb0f4b40742fe479d88f632e23ccc1dd0f2b11341d741f58a6a3c320c1c2e9037208040c182c90f2a07d43a8479585920ba40dc821d11151e3e15786890d16331c3218cb5022a047a3bfc77f17b51c3624988a0873f0a8c3864223873e1ea20d6c4d5035905de1598222828b05140bb425785d2095a3c6c2f11efd1e161558e7e8f030b647f3477589223504295889c8eb3124444e861c8ea7124416182e70e9b22a46a6474585ce39a239fc14d1ffd1ca642e86ca8e470b242a58e068e3b14b431247198c922f12381c2f1054d192605d81d88bf70abc40845c5855e3bfa2e1c4b90956053c0a581d91d4640fa2dec46918b116be2b08c828b2b05346298c5f032a31fa2b8c5711ca91626157903a8a77053462f8c2d190e12dc12587948a3f0fbc6ef44819c721542215c2af08d2047a212c55f132105063d680b5084a050461d87c08283109405a842b02822262215cc1d055e117c2de842b1f320a4c7dc442b855e21d438187ab0e7e0b54167887b0fa610ac29d8862884b0abc240845f0a3e21d43e48425110e1c747dc451f8a3e10d43da451f9f76117c5fd82d3059e1cfc3e9842d0f5e218a240c0b511321f040a0cfbb10d103a623683e3093d02d62ca85890b7605042fd85510016006c07485c30b2208f405a851f0c9212022cac1410b5e165438c45af8b1216ec2e28141091612ac005801b097a05440a580e90b5e402412245c582760abc3e782fb0d16190c3d28589027616ec15782fb0d12331c41884ab029a002c00d84bd02a2052c07485af0e7e09147c8829b1e421f2a2c4c1410e4617142c4464989161e722e2c551055e002c00d80e90b86164411e87ab059a33ba2e1c55102a2052c122829b1cd2154413986488b131c8c2e182d505a616242e28eaf0f31170e157815102960bec3d5868b0b22190c66c80d50b2a170c122472382821c6638c871d85a60b541678753114e14ec3f14719906221d22fdc2af0aa209cc3f182cf0bf60bea361ce59093d17ee34586430bf516260a082af0b12154413985d10c92229c67588588c9311ac0a7814b0c921f9c2f282cf0f1e224462c82c50a5a3be2324c2d50a3e005441882c50d161bfc66f87808b870b142f2878d1eb61e022c4c589051a1a243458cbf0c861e9430885c30bf73d3c43a45c3827617122c4c14105ea002c00d85e3050a0a2464a80e90b12036a2dec8a30f8e3eec43741418b86050409d85bd08d60abc32487090bf632641698eff1f721eea324c2af0d26192c7438cd901ba1c8a2dec14f029619246cd807d19ca16f2324c64b0e123a6c296814f029632f42dec5bd05a61c742f2d01d19bd16f623582af05f61a2c37f85bd1dfe388438e45958b2a1cc405a45c58e7e3d6c3a6458982a2052c6d741418b86050424684b30016006c0a8814b0aa2391409d85c50c3a16240748245058a1dd423582af1c421f2c38e45c5853615442468e450eea0abc005801b02a2052c0748fa10489170e44382af1dfe04ec3a945bd99be1e1228fc2d50a3d120606f887a828305042a88273055e120409d87cf0b7a3bf43ac45bd85f61a2465f8df11dfe1ca228fc2af02a2052c23587ab1d921972240c1410aa209cc15787d7111a3e2c09d874482830abc0a085bd0fc20b542f2871911462214240883110fe005431287ab0d12131c65f86131c6a147c2e285c30d8517963f082d50bca192444345e58fc20b5425e84b30bca0abc0a68151029611ac44b87ab0cba16442cb80d50f76091414d813b1ffd1f864538799914a) (ReplayFast.packedGroup 6 0x14ec07985b081df05e443580ef085222021ccd0851b210e5617685dd0c410c261f5858e81df05e407784910c3a0b9c3ff8eaf0e920bc43d08851060f121c0528bc081df05e42f187dd0ba222542ef830911360c1c185886b08ca10341ca814b08021f0c1638f49009603bc3c4860308e20ae42968837010a0e6469386ac8803119415a820f0b3203943178400872b05e443584650fba22541ca87c308ff083c7cc439582f215943d088510a52148c30b830911360c1c18582c70c06352c41b82a7079a3cf43c482b9010a14e41ca86651c7910360bc84911a9a1ffc43585e30fb61f721e3c5470c110c260bc86b102f221441e382f3092a225420685570c3a39a42dd8308881b35741e34309861222021e3c1790e9221440bc83c70ffe0af423584be878f11ac0bc830d06161b1444a874511020f1c3a484830c4e193c76085b083e7158416e81f2878f05e436288950e8a22046ae8eaf0aae16ec428830988d60c34184830b08fe1afc206862b01e23c1c1e3440d88d60c34184830b08191006183830d01ca1002362c1790d6310e443546a7892601bc09b469f837a06ec6ef4697886a1fd2341c435085a219232bc435087a21c22f3c435085a21f43a288648bc314dc3d445c99aa21f922d8c2770fb91616242885088c702b4054801a87ff125411d4179827a05e41ff87ed086e1fd21c9ce53077a3a720bcc13b08c605e41c5839282f305e42e4446387c616121c9c393027605e41ff85c908c61ccc2d8873a8b930ffc236880d086e20ba231c60b0b92215c244860b07fe0abc23185e08b630f442d84463885e223c231884c8bc3204c675882488c70f4423145c982f20f241f188410b6220a22e1c03719a116c6242846386120c2c231458582f2161439b459588d22fea1d1c6bd0c82312a1c9c87d07fe10dc412417982f20ffc2ca839308d20ffc1d1813b0eaa1d6c39982d517f61c9471c843f0e9d132e186830b090a132a1c9c39307fe16561eb813b0e650e4e1578469060e0c2c1d1859505360b34179875508de181c1c982fc8b2b0e8c23483070616165409a85b10592170c3568395010a04ec38f45c3855e1a4c3258ebd1e361de21d1c30706160e8a2d8c02702761c7c2cecee91d79165609d87548b0b05e42c243938d1614b41c9417982f2121c1ff8813086e211a275c4eb1ac905e623482af02f1161641783ff086e20322b5c2f1026912fe169830d0616121c341869105f912ce15883cd0ad50ffe25f84b307fe04ec3ad82d50b0912fe1f284b307fe04ec1c78755097e1d3c088872b059e161641887408ad715846a745518d160052275cbad0d1512fe7ad8740897b0f346fd44b3827a0ffc09d872c87ff12fc25983ff07ca0e3c25e44bf87fe1f8416984b3106221f2259c3e507fe11bc24f848b09120b84259884d01ea14ec2328846896712cc23283ff08de127c24582e1097e195438a813d1f261fd2259c13d07fe11bc24f848b09120b84186830b088e195c25984bf9d662192259c30d0616122422386570d7a1904170846f093e122c75984b287271a9c1c944639f26157435843ff87ca13ac25f83ff061a0c2c2a8886508c63adc32086bd090e21322a8c30d0616120c07a842910fa11ac21886bd0a7621c432082d9022215aa1ffc4bf09d60c3418584890aa203d4432846307fd1546275848905c211ac29d44bf8916127c22b844b09d612fc2a88487108e10e442a4551861a0c2c35e84470c82195c6ac856b1a66154443e8cd9022a3e422a8c30d06160ffe35e83fe897f122c275830d0616154425f86bd088e190432b8d590ad6176420f80f11f223adc43e456b9d6e1f522a8c48b0e8a39a42e882cd083e03c429d84870fe220c4423453b861a0c2c22385198cae04aa275c30d09d6222424583e5093e11b443b883d01be04f4403842b0c96216c2438eac89d704f4403904d17c221da273c6890fa113362368bfc82f30c3418586bd02f1132e6f98e0e897f121c244885e897b04f440444b98a6a3a6a1d1c535074512ce7a787f889570bb409a448f857e35c2240c0b3026d108e21e8b0088172e545d58fbb153510166fe8f3119a90ff615e8d0a87f311bc30443a59fae2a5c5c8859d174d08ee17382c308e208ea1aec0911c510cbe058820486331fbc382425b8dc21b8c65f86ff1c6d092e1e68f930aba1c2a0cfc13b122d060e0cf86c68017002c0c1423b80161d32113c00b0ea505460058758829f002c3ba414d80161f7a0a5c00b113903be00580ee8283002c26641358016213a047c00b011d0036005800c8203002c080413380161b12085c00b0f0502ce00580b281b7002c2f040b580160e92037c00b0eb9012e00587568093002c3a8402780161d2a00fc00b097d006e005801e8027075c0b6400b991602d40c884b3095605340a7814b004e004c005828b051208ec2ca8bb304b608cc28c836d04be1082005c0270016006c02480ec802701bc01380b5032212cc255814d029e004c00d84bd0296345c025828b0512042c121823b048e314462f8595176631cc6428c2d0bd213ac28c8d97190e0cf4636840b0b91012e25980131a2e02d42ca8027016a064425984ab029a052c2fa85f30a2e314462f8bb3009631cc6428c87067a13ac1b78247080a1724636406f804e02d40c8814f1b42009c005801b00de09cc073406f804e))) (q (ReplayFast.packedGroup 6 0x179c5c347a390de1e8c5168d43149921be261886b8ac22e1a3f9c47907951e8e467855d11b11a563d18550841308243f9869502b637323d1c49105ce18742ed8d4d09ea1d1416182091b22129429490670b6a08d415344db82721542009c4db00251e3e22f878e8797116c3d1405d80ba3c721e2c3cb07891eb615a87ac897f11e425f448f85c6123a434c2ad19d521960dc817e9047068c41147ab855e1eaa431c2d317e1217e16882cf13e1217621e891e90b7417453a87e514a5212e16882d505a623623b6c4351235154637c876d1096216c3cc8793055e10d450e843508f215445ad485b8eda1fc242cc831168d215621e8cb090a320c45b9476d87b21db2427cbfb150d21366258aee877b037483241ed83de0ef40f6404b858e012c302484b8eda204c1e5881a908f3f646ac48459d7a26c2420c5351fd520f623c876a902303240014807a0f211e446747b98a6a3a023cfcf4902951db63b686f88f3310d45a34787886a289a3b6c76d10221e643c38a1b08f2117c24c86d30d261e7a3c3c2d108be201c22f847909321b2c3668cbf0c8637fc3c38cb68f33116c3b688110f721e644034837886a29f2403c80708f620c45ba4807855e354a0b7c47b02de12623dcc45b0eda204423c87a30d9a1b4c3218693100e116c23c87a30da61a4c3dc4807802a3d3c51d476d8eda1e4c4088807087a28b2403c79305a210f42c480df16e11db640384790f2620443b68237887a28820f0ceaf0bb6177c6ae82f30f260b2441487310c0608242948dcd049e08dc0f04807902220dc22d84790f461b2c33b88070da61a4c366864319663d3c4fa4837902211e422d876a905f2c045818f5b15f520b657b8af51eb62bba414c2f3011a022405d86a6900f124c78b8f090aae201a412c1bd02a12046408881b886a2bba408c811102f10d45024813886a2bea408d0150f26116c21a84c3161d203606f8a6490130ab46b34807812e0f12402c53513c9200e16782d113f91ffe15e907880bb01746c9826308411ff601983268d2b1a542b647f98b723ae40ed43c588f20f123fac74703b1135e26b82448fe715bc1738209050e06f47a347f1887a10d45ab4695837a1a523f7cd5913f508262b78e9f0411014e0298d1e8fdb133c7d647e7854a034c3a347679b221d9a3f1c4911e2d1f7e0dd807a8ecf1d9c2b6418f831e10723dac1df0f86153207fc0ff0f691f760d890771a41065662f8c7f032a31423ebc44b089242023eac0331ba51f260dc82c11c1a341a380c4a30e01145e26a85168e57376c0ee46b585ca0b046bd8bc50e5633ec67c8d8b0d691cae17281b91ede35ec008872a8f8b112c3b08e0508351f0e0ef84db03b11ede10e875c8f5b083c06e822c8e531ca417f47a986e600cc1bd44fb892215042a3877d02963502277c4fb09de0dea3d0c14b11051e7e00a8a248f330b541688a308f130b3c16889f28f0f037c5ad400d88e200323c1c10b029d1de62488e448eeb2b847d38a608ee706e43e4409381263edc3cc4771994615cc6524029832a00a21e3c2c90b4e0f1a3b6c45f0ed70abc29d476986f60dd426983268ecf06f40ef470383721c0a10fc4a3094e129410f8d5e8ecb11f480b40758efa01d2083c10701fe006a3b1c40704d91d862258dba84db0854136475d8a92150c00f475b848617da1f5c07b03a60e141f54759887610d459d448185de12023abc43d086a2e623aac43d086a2dc23a9c21b1fbd1d460ba824c8e9f39ec54940ed80220014076474d887a24ea3a5c435171d1d268098f6d17391d067748f4e819f033c100473b9ffa02d239bc0b520bd1cce7fe8d5d0b963aba2e7cffd028235d408585cf20bd172e2e5810a84c3158413047318a8e150400f472d8ac21e2a395ccfb043d09262af81b504921bf2392c31b075d1ac616886b08bd317a4152906c8c5311f439244a18c521282392c479124d1c7e4cb8f8b117d1c6e16a82cf15a11c2e16a82d3127d03be06d8eae800703bc001414581de0512311c0ef0c45128607784a08dab03bc36a462981de18a2375c6eb12751bc624386c48dd728fc6ab8b788d8f037406f8a888d8b0b6407980df20c91afe23683df07151ac616789f6821f085c36d810e8d2f132c53f436385760d8a341c43d16f117a677185e88ccb37f452c4657890e2dda317c26f13d5188666f8cd71071185e04b8bc48bcf121c2e645dd859204d22e6c561014a355c667878a8b633c8c6ac458f85aa24ac71645858d1634e2291c0970f15033e06785228aa3158c65c453b85a2354a291c059021d12d627a8d911d3e41b470482150969132e1e9855d208912fe1e99072888f011404c83a38c861bfc1d1440d85ba0f4c052907088030b4c81c8d56874703bc15e846b19b2048472680c9004636fa19dc7c51d7505e618d8e6e81df05e432b80ee861b13ec19d430b80fa31620bcc17906160e8c43e417982f21e4c186417982f204fc18580ef0bce195a186c68301dd0c2e077845f086a10043258dfd06160c3416d87b704de1f52186c0ef08be10d42658846861703bc34b80ef061a0c2c73b8550880303bc22f830d061611ec223433b9a2e0cec02b839a87d717542e6801e874710d4077c17901de227c435858502f20fac3ff82af061a0c2c23283a287d705e4435817908ca03bc44f8439112a04e43a4848905c2) (q (ReplayFast.packedGroup 6 0x2c542ab800b10f22aa21dcc42d027211ec22d85c9086a10f41ec8ebb09860cec3658cc714660ee47588d59132d172609c847b08b618bc75d86cd0b92190c13787988b931b2c3668d2b0c8609dc2e4462f88f6116c1ec8ebb09861b343218dfd0c5d1f6e7b9810e87730ee449d47999bfa239a3a5c067018d172675e9052888b10b43a54423885a2c5a1fec43d085a2e8a1f4c55d13210f5616782d311e908de1698ede843708dc1f480b11e120f541fe821b088a39ac211444587aa117c10d843509962d1a1eac21b07aa206a211cabd059e20c45ad43e98df20f5609c821b07d21d141ea89230e8a117c21182ff16a1108e23e86cb198e356413b8abc87ab117c10d842310fa246417f855d0d9a21e432188f504de0f52211c45f0436350c3cc43e990aa108c10d885d043611f422f84990d96331c6ac843d07d1108e10d885d087a2d3422f8d4287fb086c3f843d59bfa238210dc3d904350ade82382fe84370f5410d8793056e086c11b80b11e120ff4211843d107e408c561442381623c2421e89c9133611e441383ca87fb086c1ea823701620e6c08181391e120bbc0dc88291ede339c14242b7843604e41fe82b7107e108a1fec21b0f260f5215bc3d5043608dc22d83fd087a04e417789ad037220a415b82c91fbe29ac7e881d887fb04e421e8b1f160214d423c83fc87ab0f6411b821b088a0f540588f090fb6116c0b743d585de02c47af810301fa3c2422d81b91a3201241008f6f0aae339c3c783d50b911e3e27c8f5f01fa040c42445c981623c240dc82ef1ebe03f408180491ede339c100817301e21722222c3d9046e086c3c7813908b6213c4d888450a720cec04284450c8d213e11b821b0f1e116c23d84990d9a190c75e845b027202c4784847b09321b3432189930d9632fc7cf89a48f1f0bbc0588f5f020603f409c8f09037234640248f6f0aae339c1ec8f0908b61e3c3a14849859233ec0b247db8fb6408c21a8aca8fb7267c3ed89d48e8710d458743d588f60b54822861307920f5438b80c70d2601b442d45c988b61d0c1678785109e2a7c23c85c907951d0e5628a5f08f21d0c1e547d780da031a3cfc6cd0fe51e3e23d887909321d0c528470783f619022a8c2e91ae113ee05580af0035086e10d86f888c30abc3c78e8682bf0bc42488e630aca054430e85db0ace06e416482b70e62057c7e242b785e2085c17881b909f6366465e808d00eb058c03a421b84361d1411b82b710e20adc1dcc47b04ee09f475d845b0d961b3465f86431bfa236c7cf886e856f1d1415b845b04ee09f42a842b788fa0b9422d827d07723efc0dc82b71d750ee623e86cb1d750ade366902d0fad086e80c82b7046e1c1c10d879f1d7a136a10dc2370436118421e83b88fff085c767854719c23b8c02480af0a790ee622d879f1bfa1ffc0798cb107711ffe56d876d14b91e7e23e86430d9a3aea230c2370436116c21e8cb108c22b621e2c43d1539086e0dc82c105ca116c137879f1a66002c04b80af1fbe0874106821b02ca01240c281d90406054c2ab8fcf150e0f1417f479f88fa10f454e87431d751c1e23e82e508b61c1c36586cd198e3efc3218d59037237f475e879f04de350c4ca479f88b6350c4c4470788fa3aea15bc79f10921d142fc827d0ffe11ec15b870711dd212615e847d20f1211e07982d907791f5e36586cd198e190c6ac8dfd04ee260a3cfc237087a1e7c21987ff08fa230a3cfc45b058218b4658849919ea1b321b1c56106c51db624882e70c3a177c2ed879f0e6206f4767420989220b9c30e85df0bb63534699874505861cc410490668aa311f421a8acb108e2a3a0e8cebd010a0742298c6430031110e3208fa6828b14c40a243e996d234cc55c423787d215443b682370eda0fa42a887d70272110422b84430f320f4c2b088491246089c81047d78eda0fa42a888750e8a2d4417f86cb198e355c3eb48758aa20fa443a813910b921d616e8799014a21543b2476d87d215443b68a1b207a350c43a487d87a624623b6c55107d21db243ac13911991f5e09c89228f4705140f7476d82721e641d5876c846f28943a2823687d30f641f4433186621f5a3a3c43d1709136e21e843513a11116354844487d31d1c1f484db0aa204e43d148079a1a0f2a3f7c435087a28da3d1c8d7057a201a3a3c5510f461d141f484db0272116c3a3849908f211ec496474788b61b3437f84c30e8d1e8e1f484db0aa204e43d143c58d9619dc1e247a3887a251c29a862d07f90fa61f4887d08b611f424c86cd0aa21d1437f84db1102116c6a1887487d321f422d847d09321b2c66384db0fde116c23e84990d9a1bfc36587a309221f8c2f18557110219dc1bf83c10652106c1f486bc8f4704943d14881897228ba43ec45b08fa12643658cc70aa2355c43e87451ab209dc2618ac490fb116c23e84990d96331c6ab87548fdf11f421e87ee90eb12e4527486f9cf6238a15bc94b056e23ba3a3c4b912951a5603480c682cb012439881df03ba06f43a38165003d063e0c7841a89b70f6434a855110de136c43a827708b611ec24c86cb198e130c21a88d11e3e27d243ac45b10ee21d443dc435147521de21a8b7490eb11e424c86cb198e355c438c435126d21be34a855102721e8e21e845b0c5a12643658cbf0f4621bc46a8e53149921be22d84c31292) (ReplayFast.packedGroup 6 0x9d40e7865796ba2d8c2138b54839f14e475e8085096a191c4b88663039d16b60418af285ef0b3c15682f7045a1a2a2d0c487046d053e2428563197e199c7428680823b047442a814f109e04744e082af1002271c2d08ceb13c516860588f0913ae09ae00f81c58862277a0bbc6431f4e273a0a7c11d10b6260208ec2af029e04747d881c4823b200408e814f055e213c0bb842f003e09ac14982cf14b62b4c7cc8ac684d70bdc34586431e9e2b1c1168a8a82ef0abc55b82cf02ee0bda08ec14f055e047477281c4823b09ac400842f023914ae1f087d6885f0b1c788411d829e0abc77282f70d16190c7a78a8b1dca0bdc34586431e9e037408e820f158d0fbe569822d152d09ae4278a1f101205de34586431e9e2d520a7c2af1002213c130814f04d605dc146426b81620e6c1758f111d5e0a7c1358200861310bc184414f829e0abc44082d1038b20e40bbc68b0c863d3c5ca8ceb16dd053e4008495109e0984157814f02ee0b1c23884950de6071422a852b020a03ec1f7452b838a11c41cd8ed5017602fc29f83b0861310c459f414f829e0b443a08a34829f0bdc1848f09012e053a1cac43115210c2679382f70d16190c7a787db08622e42130c74116a908b606e820f023908a60aa88b28397247441f8a1e8393217447441778d320e520a7c68b0c861a24333817704c23f744f6400d801a14fc2a2878302961694184400d88e24124762800d0b5a159c0a7417795023e9c5b7411d8cde190c08e8229045a072c0e481768907120c32b413392aa3d9c4b8401f85e23d5c39b8133053a1684085852b003d16862d08d468e6f12b42b38736910f2b4c7608b9c90eb220c7608874910b28d47b38b6e910728f47b38b7691030ab45248ceb145521f649c8429126121d64fc8f67158121be5228f6716fd21764f68f671501213e427859d10ba20043c989d70852273a427c84f0b3a21564cc82cf10a921764f182d510a91546469855111d1213e427859d13be230442d898101623c2421889d690b70b4442ac831139d1dae156876a909f0bd434e4849959a3c045bb48458542086615282190a7921060aa895a907f3d9c5a5483d8f823b7214cc535112103267d38b08810712d457f40158bce2bfa001c489055e0b5400a8cb90d16157414c8489055e11a416a801518b2218c32e86890106032466380030259048e325812280eb0b240dc81db19da0bc410b807488430f3470c414d88421d840a686068e5b029439645cf85e2173c2248e630c3a159439d481b96fe179c52247fb83720bc4164800b017633b43e1821d0e62042c0c287fa9033230425a89288293271c5bb81491581201e403886d096a28aa403c9c70bce26023f9c4b516fd1fc62138b088293403475e4147828e052434047db97123e9c54847b98aba21ca25ec37f0aba12f23b5c76b1c791e7e2af88728ea7157c1bf83cd0ea51dae74b8808826b0b1c09a4763821a30b23a9c0a51bf51d467e487d086770cec76044b588d214e40428ebd1bc6062a0f0c2f31aba3abc7a4877d03c212d23a7c46920811d3679e8f948c130b242a384d10c111cce234865c8e570a2c2a882888d9706e417487528d6313dc6928204816f001405b468398da2f741c68c7889af1cac15284d68be3174418845c981ba037c53c44a984de04fa222cd8d00310f660df801a821f10b410d810f086a2d4a1e5c0f701ea23c219dc6550e2a3de2087c10f088a0cec10d85c907b23c9c21682af07963af4321868b0d9a3c6c3f98abe8797271425484791aa20f2a1ecc461085a0f622e4c10f043610b42e48ebd0c861b3434145c9887a27621ecc751124e18a4403410f84360cec222810f085a0f6222dc2f3019e0e6a1ecc45b0b920f643a782f31e4e1ccc3ed86b117f627aa1ecc2c903ca0f646ae8eaf09ea36442f8860287b30f6422d86290ed517261ec845b0b921d343a786cb087a28fa365c2f30d951d3e31490471d751d3621e883d16f117262e482d1059e0b4c3a6843d147e2b3c058800a8b930abc17d843d0d16190c3a7410f888a0cec10d842d021d130e168905c821f116c3b182f30f3e06e4058839b0402016408784c30d9a1fcc5bd85c919ee2102261c45b0c861bfc42084c28f3f1ee423c879f07951ee65bd8a2905a21ee23cfc3d908b61b3437f879f0fe220f45bd47f188b621023b1c6290ec60ac483c476388c224f23a8cebd117d1a0e3f986828ccb0b5c3a84445888a19943b147db858a16a47048ffd0a8220623ccc5571ab91b2e0dc80b10fb60e6a332c42d043618be24b827d0e91111610d84450c5e10b410d81390c52116c75d86cb0d9a331c32186651ab21e62317c62f0ec7086c81b46ef82b60b1476181bb05da0854127816302c2036c08086ef0ec60e6a317c26f0c5d1e7e25c8a40888b10b422d84450c861e7c57e462f8676086c317849502723914808462f885a18bc31483cb0d0609dc57e462f88b61b34321844504ee10f43a745c99bfa29fa261cdfd152911166fe8a6686770cec10d8444895332cc4cb433b8676086c216847b002a1a4435583cb086a2db2211c43d15250ee60c284a88677086c19d83b908450ff606f8b0e8773086c09c842d20a224fc75d86cb198e3564568827707f90cee10d8497077204fc216847b08b60f6475d84c306761b3450389a90dfe0bbc05884b91a32))))) (q (q (q (ReplayFast.packedGroup 6 0x11a406e82b5023e191432586710f5a2c2457f848507e63ab200ac00d077e0052070c26102d62aac58c80e114d1005600a890682d705ac117426b858623a20b5c16b04c23b94006869d076e0efc13583b305c50efe16482f3092a3abc39d8541037a401c05d81de876f165448e4295956e179c56041c5838a1d22130c261052a0edc5048a6915e6241c23480dd0abe0b7c82d8641197e19dc57f848506fe0f343c583c10c2a1af404b84091e122c421dbc26105aa0b8c1d983bf15010ece16a82ab0b1e11045fd43139f66383a171c2e3143d0a56130829515e62824170875315fd0a562448fb50ae232e415589ec84c305ac1308295163a3c9c483429584d63c9c3bc887c84d72d9c54d826b149109860b58261163a1de41d9426185a6089c3bc82b3209a193c66386430d120abc625905d1515089e5248b830bce2d9a0b5c16b052a098418989ed0b2a0a4c113431384d608ba171c59513d90b0e2f38a8085672ddc2418a3d0b9a2d7214acb63152e2914135c2d10b2908be54589ed045b0b4441842279f3228d20e6ca7b0ea62a020e2c4311e05047607880f71ebe2e8204cc09f01321282041cad708fe2e52006c11d001a020c09c89aa8107003409c808282ef28ac0ba8970829f2b4c21c8ac68193292456b817512fd020e08e80c9163a0ae40418aab15fe2c246258f4d1f3d020e006814f016204740bb8082829f0474006808301920ae458e8a09036a0b7c2af886d15e611c4688852d0a7e2bfc24281c51556053c32f86e11c7a0734040807f0626140c7168cfd0afa084c1088713076e131433485210f4507161638ec31daa05de78482730b59032608e80c9038a007c0b5c0e51631032608e800d01060b1c504886d1e222bca041c00d0272003408e8a6902ee032405882ef01062bcc00f8b1d02d62aac1078aff0aba1bec5888f5f020603f40478b0908ca10dc25d8ae50a56258a0b5c11d14d205dc064808315e6037400f8b1d04f22bfc4b1855d01d631dc6028cf902d5032608e8a69056628240da82271556083c16b86810c820322113c11d14d200340bb80dd1e4e2c742b78fb504f2258c0aa8c050072313a0bbc11d16320034142817701623c2414a4177823a28240bb81d1163905de08e82851a6616b2072c4391611038623f8b08809716640728fa71a06393a006c11d001a012c4d588c101c209f44ef8439139d03864c689e31ee2394c0bb870e80970034025894501c223e449482271f3d038609f826f01c1089e49885310e1d038609f804b058623a41138281126222cc72380eb01c23fca113c04b128200344a289290aba23a411382931f3224c2113c9451252121447486130e1e190c7d3893083a3157c0a4c56f1905012e09f814904fa00340258fe503a2089c5698f1f0caa1c547078b7e844f37b45608e2f0e1e190c00c8ac683a300345d481cf88722e520e4cf1f0caa1c546f68e5514890526025813f058600340e481cf0502391c075814908e218142c881d114b62a2c2228f1e83a331dc4ad8ff112e905260a48c770e6d073e0e486611fca0acc0e78ad31e3e0fbc32741cf9fca37b45608e0f0e1e190c7d38ac683930b0c56b8a9b041e07242388b951fee18120e5cd590b62193c2f7822e83932a6c5b381c90502073a0e4cb6715362b5c0798fe51d7a11a45d48645080a19c42f787ac826727e44f687811489012e09f826f027e0b8c161800d009609dc099827503922a5c4ab81cb14f639446a58a810dee35f20e5c2b90a723af40e8864103663efa0e4c277026609d41618e47039211c46a586050a7e03ac06e8e711fe615a44b8855d184107267ce814992da12d44b84133953609dc5d48b9501ba00642cc86450ce2393c13a897e8097003409f804b0586072c238860504ea137c0e4856f1f6a04cc0aa8c56809729247b38b82801b047400689ab05ce273c21489d71cd210e44ef400d801a012c43e849104761e0a025c00d05ce012c2488e69047609ac0a484b508722dba0e5c8070395052621c8b5480970524113800d058e08b42388d4b1b9e41f429f85450b4a012c331810b061e1e3410280bd017e1d2427783088cc721d42228884845b00340a4822d04fa09ae3f98b62845b17b42188748801b052408e822d141209ac579801f001a16b658c82958fe22c42135c11d010508b608e89071ece2bfa113c4a90291071608e85ac829304740a481c5135623044c689c701ba0ad4238907d0b22089c4eb822d04d62602116cd571ea6193c14b8fe2838b0524238811d045a0714534822703922a4400f8431152d0716238813f044e21f4238907d0b22396c2968227038a007c180843115a60a54443430190922b3414ac64f045f19bc3d641c591060714140843110dd08b60a48471023a08b453482271ff108b60a48471056604fc161907d04ea1644723822d116603740aa822f0cea0c0400c8930845b11c483e85911cb614b413a822701ba071400f80eb1fe625ec2188976838b0374159888302660554117866d0ce6331c3318eb3052a07320a4c11d029226ac4e088c1131a34b42348dfd0c82331c6ac89991a6609dc0e289d68293047439b86990b5a0b9c3c182b902922d2c55b848705b23564116864e829311a425a81491582124416c80f31cce101234cc6990e6d1e0e40c891c8e6f29ec25a8a808d3304742d68d3304ee) (q (ReplayFast.packedGroup 6 0x59603f883702ca05ae21a8a8e82cb0abc0b2407f887a01fa040c0df147101fe03f8081085a10d4519408180fe05ac040845f0f2628b44fd882705fd05ae0b5845f04e629342658a2c82d727fc3c382af05f6117c50a407f887a01fa082c091058a3abc6ae84f50ecd01fe0b5810f085e01fa06bc2c70b52180c6ae8f11073101fe087807f058a0bcc06b8d5d1d5e13d42f48eaf1aba13d404882f50102176c3ae8f150511035e06b810508ba0b4469c85890d22037c355842d028b0bfc5b641339dae1992082c45d05a234e42c488910d22037c29686ab05fe04cc21d8b2a80ff01fc0878105206a117c1688435085a38844e641058b2e035c08081050267165c2e883e10e1a04cc1cd8103011e0ebc18d806f07061b5c0e183b1066215b2099c3e1015a118c0478724820b0b4421a845f087638844db40d785a2035c23c885081af10d4157845f02662dca03fd01305a2020403f847910622dc203fc07f0ea902061798f090fc6178c082826d04e2101a03fc2af08be0b4426d81b5101216246a986890cce07b421a88090d16190c820807f01021a240da82af05a22e5c56486b91122035c34084c70b0e05120b5c16b05a20abc22f82fd0b121a4406f86ab05fe2dd20b5c47b055e163a0b2c5630f39057e65f861a829f11e4099c3d30a7504be22e8e211311049e2388dce823f0b7409741019b22128c67f40f785a61882072c12b025a011604d8045074503865e8834d179502de11488c080cf001c05b401580d6019c00d400d801a1b6400a402f86123aac5ce4015801a0b2400a80e1005e06e41a880b105de1dcc77186850402085c046804909f2060402c873109021d342249048805f038409c8127001a038400a802f04e603940f080f7023e3d5408081751e4a317c7248f42824f0394006801501c200bc13986a3030e03540f080f7023e3b744b1896d0e6625fa080c12712c5034e0698463026d020e0468ed0805f0394144801501c200bc0e28f09020a02f41218f44805f038400680151e92085416482eb049e03bc76181bb01ca180c30281d508ae091406a8083005e3d2c7998c82805f0bac0ca8bb31b4a00bc080408392c625fc16a8082820304041364127906225d2072c01504fe005400680e103c209c407b811f1eaa049c0998af3161211a406f80e4826732cc41886891ea22e52072c08301c9049e58c88311721047e5048a351dca20c207bcaab1dca03da070c015001a0b2409f80e103720b943ff40e1827e005413e801501c204fc08f827b029e049c4698945128222cc49889291eaa16fc24285630c2a1c3c38886430cfa312c1478e0a824f2fd40798d590c9e1944321867d024e29144bd8b911faa1992093cbf51ab2195438a86510cfa03cc7f281cf0b7e094c30a81770ac610e451a411f801a1db40e2411d8546209207bc831158d03862548014810720c432e8b94802b003400a80e10272020c2e78277050203dc53d8a5b11d22a0408f8a9a81ef038400a800d0272020c172828104ee173c0dc82c901ee047410782b5024e24c470b81530c921ad2093c20f03ce07ec2218974823f2fd478f855d0ca61ad43158522823b23e45638fa70c821ad4663886681ef2b5c4a28b95041e1c1c7d34083801a038408e808314b62a5c4748ded1536057c1ca408381ee047400a80e105ca00340dc8083023e083c0938b63128211a40fd8fa2824f0b6c3c0891d125211a4189411f956e23e42348fbf1f4503de08e80e1001a057c07b811f16c62b4c0938b9c823f120c08f85c10b6217bc180411f88622b3208ec01501c20b9400681b903ca0b2400587fb015e1b2c10e8165030a04742a88f2915350476006801501c21fec17281b9001602bc7ef820d05921b2c02481d902a6047c10e8165030a3ca408e891c823f2d9c08ec4691f9d038600a80e1027203ac08e8277023e0374099856f02d607244698cc1146907262af8c0482d729245b389450bce2e0a099c0dd04ee1d140868ef717dd049e23482d920c1047e4fc829511f1020e0418ba881c3047c00a80e1024e296c54d8139039223a2093c11f002a049c09c813302d62d8c40d8940826704cc469416b82d60ad40f487810c82401448e416b956e089c47c4127823e038400a8a4916ce2b5c2348139041e0ad44a28dfd01e6049c32040e1801a005409c820901c1047e00a8139023e05ac4f68a9b11d2316c0e6422788d23ecc72a416b823e05ac5b38a1f123a0eac5a5416b823e11a46fe8641197e05ac469894518b639020b5c11f08d205ac08f822682d737f43208cbf1e66394a08fc015027234cc070411d94f609ac4f640e18cae038407bc941086224e2070c81b08620aca00ac00d002a06e407b8a6915e611a407085cf163a04740058aab041e047c1a882ef0aae080437d878f1621047e4838fd91e3d047604b80b1120e3f6474e40e1963229a400681b901c22aac08e8b1d027e3ebc1a880b105de2c443c78200823b083c00681b905920bc46fe8fcf086219040a98b1103f60764414890681ef0054006822f0b9e03847d8811f001a005411785cf01c205ac7d881b9027e0d4405882ef040205cc3c782ef05560bec3c2868901ee047465f8f9f16ed05ae7d8816a845f0054070828482d7296c2ca8ab6823f20c454540e1801a0f3c005401582d609845558af301c2282400a8b1d14d2) (ReplayFast.packedGroup 6 0x8a2087c461041103ee08781d50116051400f845f029e0bc404881b903c202c41cd823b02ba0f241e983db018e29c4295801501f63dd20aec14505e2043c058839b0372080402c82631ede0aa423b847914aa29fc10d815d0bf50aa6058839b03720bc410081450562098c21a84990da61a4c78d8a568477117c114c2b7150907860a2814f08c209aa00fc1d5029e051400f83d30e8229f200fc10f003e05140f0845f08f2411c24c41e1887a2a0a0a7c14501ae053a0eac14500fe05940ea80a5045208ec476845d03c234e211dc14502ca0754052807f0452043c16886d9116e0aec47182ad08f2354c22c88e4825f04bc542422988c207560a2816500fe035c08780a511ba08a4536845d03a908a636c82b2828b39ec321868b051a39ec32186cd085a117c0a2822901ae0bfc3c98afc8453117c7f080d72029061e169818684330b4c11441458df2035e0a2810f0272035c1608091024e1b6410c80b50476117c1e28cf50c9e1b3417f88e30552295205ac091043206e416081df0a8607643e1812705ce0a0405a861d0f9211342248451000a0eb405f8f6e8477035c0a2810f012206e416081df0a5a1b6422f82b51cf63a54180421985ce05dc2b383b881af051408780d7003e08ec248821900120baa10cc0d7021e08ec2488145003e117c2168e7b087a190c83f8b7881af035c3a2821905c60bee2168009131612fc53f42e38432002421a8a8c8433035c3a2830108ba10b473d86430c961b3438482ff1b8a271206bc0d7043210f4004898f097e2a0a10cc0d700120f1206bc0d7060210d41e98fab16e1035e09c80d708ba10f431687bc81af035c20182fa81af04e406b845f0f79082610488b682ef06e416087b71a0d05160bb814500fe059408780a504761b64248842d11ce0b8c4c5414584321d1422f842d1cf6190c3668435028908660bb810f085a39ec1ff823b0c821244663843d0dd505de052821900fe0594184874502ee10b4473840d14fd0c26184843d11d61034541430988be23b43948a84843304e410c83011cf6192c3848e9b0a5a190c366845d085a02940878cdf05fe1d1406b89c509320a04048906907921e5210cc3011cf6192c38486430d9a3eac22e80a505fe0862180c42d05f7117c73d86430d9a0bec3a282ff16f50bee73d86430d9a117c17f874685d710b421142e39ece29fa161c901096a22e215dc3d311c50ace5318f6713090aae3968ccf023d0a9606e880c853f152c6b042958122152c1648cec84d710d447241519ff615940a8407585e2073410b807509f6151c4228cda84c30b440f7422b855608aa0dac2d70369071680981c4839b02340e6423d88fa120a11ac16513d9029611080a4845f11243e2422985a2235a113c53716d508665418e3116e1082647184bf11d907b632086432096331c65f839283c31a4435582ff11c507560b2872914c5073e434892483830b3c52a41979c761bf20c3c2cf11f5059e40289c2824f0bc410b82c50e060b140dc8091011607340ef87c3024e006a004c009092e04fc13e8167021d05b61f0874a82cf40943aa83e107a631e2045c1bf01560e0c045807a824f02bc10c40d788ee18a2004c009021d00c62258e1e801300c47578221014a02c41cd82ef039e3bcc6ae810b1e4e1e4c00480cb04fe07542f985ab061a07847ba829f048a035c82a4031839e09cc01840d787c20ed41bb80c1101d00c60e78031024e0884052827d04fe035c0b380b102da010422f8497018e01f4390842d0e3631620b6c0b105de0cbc10084ed038215a20b3c0b107c237a41a88205054a0a7c2798d3d031a1a8c12240d781620bbc7af8f751a760704747832e8063049c11080a5039e075413f85f70062035c37380b106a20814152829f1b120014351816c806317dc058827f05de168c7af821b0baa3dd469182a5053e0e7c018816703da0822018c0311df505be5df819718fd049e11080a5039e09f40ea812705de164411e8243048208d46c58f8102de125c3909035085a1c6c3d5416f8162117c1778f5f020603f410d808f030e00fc063831b079241640b78758843702c41778f5f020603f4353808f03910836102820109da0e7a104cbb112c905b60b68244840f2bec2ae8b0e83db0bbc7af810301fa10640f6831b06f107ee63c8f8717cd073e0e78403202507b61ec8f6e83d3070410341e1854a085422d40cf854a033a0e7c139039e2e2a0eac0b105de06e416280f901223b8c34241cf8442029405882ef04363d7c784810301fa023c0e486a7039e1a5414441cf87c240920e6c1b9058a3a220e4c1bf0dad035e25384a30bd5029621680d70c5e035c0e68165014a0724206827d0ea907260e784350391073e10d81270eaa0eac3ab40a58e8a0b7422f81cf014a1d520e7c76507a61d520e6c0d704fa01fc80c418f9a26063a0dac1b51c8507265b983ab1735060629b82bb0f3d05960b287ef04fa035a0bdc43511a1035e37c807f8272035c03f881681af04e406b807f029f10d4532410582f607c206bc14f00fe035c082810e81af060409c80d70f2610b457e8b1506c626a20c3c0c51f19053e0a7807f08be04e43a182df0ac60f4c6a24181827240520a7c07f0272204a03fc14f00fe059621a89e8829f10f403f8165029e08b42168a88829f1e4c541845f055e053a0bbc42d1529))) (q (ReplayFast.packedGroup 6 0x4dc2ed8d5d021606fc047852b04360c7435d83f3044a17944dc41bf801a0fc209bc00d1d5e0bcc24980bd018201a409b806f038606fc284820083873abc6ae83f10dae070c74f43f189b6154c640414f89320fc40a783828a770eb41ca87e507650a7616282a70f361eec046829c8a6314d42394523857a12e42398f0d0dfa008c66381470256204409642ab8a6a0aaa290c5f31b2914463f38fc6853b0a7479d450d81220ebc2709068805f0a446ab82b680130024017450b80123cca064c009019102de00480b6801b002400643a580120e92205c0090815140e004908289f3002477b44ef80123f9226dc0091de9132e0048fb0898f002477244c58012260225fc00911a512ee0048a4687bb00241ee44a980122e9a253c00916c912860048b4a893300245b1449780122e22241c00913f112060048a5a88fb002455b447b80122ac223cc009155511de0048ad288e3002456a446380122b5a230c0091669117e0048b5488bb0024498445b80122b1a22cc009161111260048a34888b00245c8444380122e4a21ec00913ad10ee0048b3c886f0024588443580122e72219c009173d10be0048910885b002448e4423801223e220fc00911d110360048906881300244a043ff80122c6a1fac00915e50fce0048ae487e3002458c43ef80121efa1edc00913190f660048a7a87a7002454543cf80122a421e2c00914d10efe0048a968773002454c43b780122a6a1d9c00913310eb600489e08757002446043998012271a1cac00913550e4e00489ce870700244ef43798012255a1b1c00912a90d46004894e86630024459432f8012256a189c00912c50c36004897c861300244bf4301801225d217fc00912d90bee004896685d700244bd42e380122e0216fc00916dd0aee0048ac0856f002457f42b3801225c2155c009143d0aa60048a3c85330024515429180122822135c009148908ee0048928845f0024540422d80122dfa114c009128508960048b408413002458e41ed801225120f0c00916cd07560048baa83a7002452441c18012278a0dbc0091685069e0048b2c8343002440e418980122c920bdc009167d05060048a72825f122416980f31f1635641478f7a8247303c60c8343182503fe0dc8fdb19d900565868015086e2ba206cc487055503362ef8f12802b00540048b1b01b20f942368856802b002458680df08ca2c6c1f28af7019a2c0c1e6837f08722c7c09d84b5121226bc24385e7141606e400a80f101fe2ab46c28d590c9e189c1f983f11836374c60740ff80122c6c0888273164229b47ec8f90802b002458d813b121203641f28bf301e6045c5568baf0bb203fc05e80c103a601ec00a40cd9606002458d8af7025e04ec48480eb161a119406c848b0246121c2f38a0b039a032c0668273083e2ab42dd85d105b2356459086550aba3d8a097c1411619048e57b83cd135e410c09780850316180435683f50245036606c8b14828310e458f40d988522c32040c13b0fc2044428680d90d7e0f9409e838b08ae050404088c711ae233446482cf053102060bd8a0b13fa28bc5118081100603cc2439063085505ee0bd82d30312121c14c8a1a83130b4c0c4883113e90626158823682f727bc50186f11409050635f85110a1a044428580d903121f841f2838b027a14040a0817b0342179c0d38b03045a2dca0d3c2dd08ae14d44488afb057a0b7406f8c4b0c82190c663868b1d6634e457e8aa50ba21cf411781751b3e2fe20d0c2dd0342216457641a19aae193c3218f5303420a446258b588343355c66386890c9e190c7a987d1052221320bdc1a1034e05ec47f822d1235069e4808789106224920d0c909126a200c418417b8a6a0f342b084b30afe240c82786e282831afc28881110fc204f40a0817b116a22ac25988ac82f7121c2f3895912de1b144b441418a2225740a0897282d705d462e41418a1a036408886bf0a22050442f883112d1050628680d90222144429a84b90e121a4c69c8953059e189206cc0d901c50416237814081c70bc46d640d98b96399204fc4d5034101ce23582b11aca31643d586250d121a2c2c9859b0a5e14d433381470c86336406c80e3044a1a0403980870c6e188c0db86d5013e156c0824045808a04aa0b2c0091ec2278a0afca191652179c598415d9e6e3e420a7c43317d6292a0a2c00917023fb4540412f935e14e457b40fb801203ea087c5370a6a268a07dc8411331007e5c180098012043c09c80fb021e117c06b801f086a04bc40a8a7d07a61574265887914a104be07d845f01ae10b434b8a66821f035c13580fb08be350c06b883681f703ec06bc0eb0eed0296345828c80ff0244683401f81ae029403f810f003e3ef43ec868a803f007c40b410f821e007e0528139003e029403f843505be117c5fd812f15f5035e09c80a4803f029409c801f014a01fc73d86430d16130c3a140a581ae02940bd412f8dda39ea052c12f01ae02941358e7b02be1902097c0d7003e21c206bc12f01ae059423e845f1cf607b43c3412f81ae043e00f887a81af035c21a83ab014a03ac3bb8a7c81af029406b80fb103e355a07dc01f02d5035e43b801f8012007c0a7814501ae117c07d85b302ba043c09782ff097e1b4c0d38982825f0704097410f83aa053c00f814508be03ec0ae810f01623c2417d415d828a) (q (ReplayFast.packedGroup 6 0x33c0cb8031000200740c181a71a66002200ec46b098e2fec21e4001832e033c04880930a5a41a4299852f006211ac1588389038e04e411082c51e2a077c0d981bd0152131c17e86b910623164344868b0d02051c321858719b20a2401185ed0b3e00040c184e3003902a63778182812711ac15887a4806300c403cc0cf029100c60678091032e0f84179849500f202a4296906901263584226852b01d604c401880ad0a22034a054c46b056217f4239870901ba1a4c69c823480f301e46ae87cb0dde14a4834854901dd01e603c80cf098e20c416f4079819e131c04880a9073614ac07888310892158403c40a9819e0bcc05480ad053a06f476940cf832e05b41cf8139001a033c07c81c107323e4c38b86930a76070440a8155044d03e6067816d05de065c07c81b90aae33e467d8c890ede0fc436d846b08323f841db4419856221fc675822e87e30ac423584cb0616132c6cc8bfb076e32ec117416d873e04e406782ef0162065c104839503720fc423c8183056e3e7c38786ff09720fd4048816d0a563dba1f8c139102a1c821cfc1970bca065c09c83f0819f02c41cf8419083a10fc06783b3059e20c41c9443f832e11ac20e8419073e10fc1d9848101ba2fec23982930a5a14d47e7847d02a641a221fc19708d60e7c16787b3087b20c41e944198832205420e843d08520e4a20ec1970bca0e7a20cc0b107360bbc0dc88651912348c75743d19fc20f621cfc19702720e7c1fa83d107f30e541f8c53707cf11cc1ebc0df08b10f4609383c507633eec22c439f8272065c15b80b10a6a12d4239839501ba06e41e287cb019d065e09c800d07fe0e7c0cb8815086610a42214197801a11c41678196873f04e400683ff09760b440cb431986323a6a154ceb70c961c2415e8f5b1c9a2bd20cdc2bd0552066a1cbc397055e3bfc418846917f6239471c84311265000e2b88002872f0b342ee884a837f157c72a89911986111c387419b891211a429a82bd0f7206fa030c0610a0e066a070c0e106c20d7c1a38bcc869714d441d429985220d2c14c43858476158425f434b897612fc24182b10b4103860708365069e326a10dc21b12150c7662083391871036e17680db04da0a2a16dc91f15ea13ac5ab42a9891233c214bcc3d186e0cfc61942738a6a0e5c25c42719b4e367a130c4dd07f1096e516855d149908fe11f8a250ac22d4211fc55f0aba286a119c5e715bd086e5078b230fa62c9a0e1ccad195615e465340d995ba280456f80d911f901ee0dd808900f60e143da41a79e4e060a0cbc8310885033e1cd82f30372336c7ba8ce71052033a0c1c13902ff05fc0a4c50b029105fe17780b1038633e467d817f0372080429e8d250312060c83483e7034e31e20c1c1831a7a065a0bfc17f001a070c67c8cff0436089c29b8c80844f089c0e042318a6e11ca0e1c0f9001a070c641422787b621fc1ca417f801a05fc2ab850b01f204e40e1c1c304370ffc17183ad10d207520e1c46b038615740e085e10411070e23582b70bc20e620bfc1390292320c006818905de02c467c8cfb038633fc0bf81f9073e083435881f1018a065a0f8cc81200231fa0bfc18905de02c467c8cfb0386086c0bf8cf901620bbc1008183001a33fc0c480c501820034628877f07a20adc2f282e282ff02c417782011a4a33e4006818919f6070c0f885011bd205fc10d8227055e132c5df8c7305fa0d2c2c1422787fe082415b8479057a14dc1e882db04b615ea10dc1c1072a0e641578cba83e334940cb8188838706e4162853d0d0a08040ed80c3018202442dc8d3d06ad069e1e883d70941065e7f4834f06ca31c20c4c13b013b0034112809d14260bbc0588189137206e4100817302720fcc2358197036e0e6c07881a708f61b6c7f08140834f32cc3c2868b1e1605020cbc1b9001a08940cb847b196621fc3458e99047205020cbc00d044a1b6c43f81408313070c00685e50449028e0cb8cde813b04e4006822508d6086c23d82d707e6027471089b8813b0fcc006821b08f6069c0068225057a0b5c17c86890cf2199c2358e230a5a1a2c2598189012215840e381a117f6050478a82fb02ea07c4130809d01460a5c1d186648437089410d8273028204e41f982d110c1086e112817b0436050467487090d26130c0e1421b84e2140c28d8c7e838704e41f9415582aa10f444b8382837f14d4291415582aa059c71c89db037e04ec46241bf82ce38e479a82731339059e00683ac82ab055413982b102ce1c7a0aac27302a9059e1588e6119d6171c4ca4155856204ec21e83b30e6a37c20a7c38302aa0efa09bcf4d1c5d04ce0b38539044d044e006807f045214b4235811304fa2fdc20f411383720b0404881d900fe003417282310207107c1148fab0811023e154843104d501e6263828d0d12199c33c883108b60c0422481750265008609c8289001a04e47578d5d09ea0bcc249813700423d7c05680b1017602fc03c8e9f1b22149c04783af0762112c14282390fba148420e408f89b631145eb82850466044c60f4021826e003409c8eaf080610640df8055011e136c2a9814f19422f5c631843f050a04646b98c1f0d4a08fc31a802118a9023e0df81391d5e03f40988103026e3574179808f09ea14ac1428e9f094a14a428982390fb906fe00681391d5e106407e81310206) (ReplayFast.packedGroup 6 0xdec066826300b2348401680c70162014c03bc1f7013900b6006818b1a76013402a837b08221054066826300b2348401680d100de01dc78240d184c6016468f8109002e02540dc809d827e0c1481982a680ab013469d81c31a4a015404e813b00ab098c02c8021031605cc07880550b76105c068812f11e60574559412f84a619ec33f86430caa04bc16c8f910256121c598412f893e11bc48a8eb7121d034621781b708f612247738d58819b0134010818b1a76098c02c81731f1213fc27e80e103120152054c83108c10156078810901a2106c23a848b085e06dc23d84ef1ab2194433e8253049a02a4107814104fa04bc1f9404d831634ec13180590a12068c4118dd700aa1f1c2458493009a347c68e80cd027e003425181a305ca0afc13e8217054e372c80d9026819b0a1c00684a3095e16dc2fb405584c6016401080d102120154131805901a204240c581a31bae128c41181e31a761ea4415806f01160c9a02ac139027605fa010c18b04c601642488055019a1c9c01040558922016402a818f01a20422010c18b037a12441318059019a063413f80210381070e69280e08043008c09d8020838306f413180590316124417881bf1b0a04240e081ff0c3d07061788217002e04fc24880c7012a11b424f41bf8922098c173827b1dc203346eb41bd831606f4248826305ce3b841828e630c3a07e413441bd8316098c14287930922016408480d11cd6063a0c5c263021a061e09d800082ef0d041a68c6881df03bc1ed41279aae0aea090c23b097e37fc0f640f988d606040df407580ae18ea011c121027a0734178821709f606e41008075024e0b1403d829d00b20e6c0bb8023169e24640d38aec8047048409e81cd05e2085c27d81b9040201d409382c500f60a7402c839b01f2346407f807d08d2008c00a818718b1008e0e682f1042e13ec03a8127058a346401180fe82ef0734178821709f601d409382c51a3203fc03e818b08d609cc0938121027a06e41788075058a073410b84fb00f60a7407c8d1901fe01f40bb818b034e2a8c2438d9b203e19020d3c2c50ea1062e0bb8487024204f40e682f1042e13ec0dc820100ea049c162807b053a01641cd80f9002a061c157818b1dbe2aea0c5c075024204f400a82f1039a085c27d8127058a346407f807d08d21d3c32386a900ea0bc40dc81cd042e13ec09382c51a3203fc03e818b0a5a076c0b1877c82ef048409e81cd05e2085c27d81b9040201d409382c500f60a7402c839b01f2346407f807d02ee005449081870b7905de090813d039a0bc410b84fb0372080403a8127058a01ec14e8059073603e468c80ff00fa11ac0bb88ff07aa31620bbc127058a01d417881cd042e13ec68c80ff00fa05da090c1cd05e2085c27d81b9040201d409382c500f60a7402c839b01f2346407f807d02e6048425081f505c504860908229085a05de23582728243121c090847d03ea11c2090c2d901e6356432786510c8619f46cd824d094e0a3c234812081f703ec240416d9fa61eb20b5c439088505566978d3082170a5c1aa8349185d01fe09e804b82da0554085826f00960edc06e84730a5a14d403f81e0809705ac3878139009616ec308860d047505ae0aa82c119ea042a0aac2770272042c23582bd02da09bc006816b083e0f6c1db822f02aa1ee20b6c04b0bc6174c0e2410b801a042c13a830c8217003413783b90096064406e810b04ca05b426f8039180e09dc1d2416d80960b9416081b9178a147405d84f51a0e1f0c0bb8d9e8217012c132800d02160eb4160816183721c62085c26f001a3e741dc404b827a00340b0826f04ea09dc09c822900960eb40dc82e5021607540b68f28809712a418683b90096110a0cbc5570631060e237800c82db0c1412e416b81ba3eac118838282c317e413b826f01d6155409e83a502c21d7c1e9416184ee09bc2fc83a50aaa03ac06f8c22821706e416082e9043a0c3c12b810b01761f0a0aac537077104c6098895112dd04c629b8535129903e61748e1081df3eac1c140d387fe0b8c0008229090e0a3439f868908e2331c65f904d1c5e10cc69981d4819f0c7c81587b0815b070c3b885750aee32a2054c17b036e16fc23d409381be0f4a041c537049217f203cc3c508b23eec1ff400180f204e400083f9032d01e60cb85e5032e000406784c51a721a2c00ec6431d6e0e4a000c139003a0004067819700f20a441fa8209057a33c424282b680f30004067819700f20b440008197003a033c3e781d103c101e6155809280630b1401881dc80c30b1404181610063135c0ec401d832e0074018852d012500c60cb80cf00020074018846b00c2131c18582c5019e018400e84c7032e0ac40008f1503be06cc71182f9055614d4344847d05fe199c0ba879903dd018600e82f30002033c0cb8031058a08541278ed2806311ac049853507a1007600080cf003a35740068270803b04e400e819700020fd4011c535211100760ee8197027200041fa8535019e008a000c13900020074834803102b60f140cb8139076100c609c8001032e033c048807905220adc2b0801d20d20f5c66c86470cb619043338153062600c42268d6100c20f841f94031858a1bbc0ef847903660b5c72b4023852211cc06e83c51e2a1bbc189847900aa05aa00ec139032e000429683e68003)))) (q (q (ReplayFast.packedGroup 6 0x413b84f9021a3cac05084bf090608f442340a1984e05d415d8423090e0b741de409d813600041df840908d6027403f8d3304d6183c21a409d8002102404d822d090e0efc42384768137000413e840904de025623b822d090e1b14222407785c63d9c25d4073876e037416c80f317ea4192037c1b905ca0b04683807f01fe1c041c040559f5612ea026cfab045d012e1bd80e1001100b68378008804f0ddc1a28009804e00241f9804b15d60134571802d0f2623f4088805515c201bc57486c5090e2b7a026c02700120132016c027001200b4037c06f004e00241f98ae100ee29840398105024501de013800900de0fcc0258aeb026a0bc417682f300aa23f407980d880e7009c004804b15d611fc21380551a662b8a037c02700120fcc025879115d5012e013800900962b8c026c42915c1012e013800907e6012c09d88fc8097012c0268122809700240138ae109120494025805500de1b14574406f8012009c57083f317860f8c04a404d824a009c004804b0bda0132025c0270012012c01680270012062447e8ae100de1b644d080190c8232fc7178ade80df009c0048add15be0024013818911fa0b842f384bd096a280404b800b1341012e0048027031223f41f9804b15d238e43ba8641198e3e440788391020a2b8c1f185d901f9012e0c4846b057a002401388fd0fd62b7c7178cc50aba1c3c050809b132221cc29b83a2801304f40c4842f0096015416c80f3001a089400481b71bda122409183bd00dd00260c4842f0096015416c800d044a11ac17380091cd210ec830806f84fa0502004c04b031210bc02a80f3001a08940918fab028201bc6c2800904f606fc6c382fb0a3605ba037c27b0a06146c621404b801a08942358189085e06840258a1305ba03e40db8d33087641841378140804f009c0c4806f00e6283c4858307164501ce054809d0f2201ca013c2af0312009c2ce88bb05a60bf434586430856037c4db402780e60b241c480a9013a177415187f91c36164423786070a82151c296802700aa11a424680770d161a3c321866f0dca410403e81d902a608ac0a68c6d071a160463c8557017e186425b814b1b39053603980a90592386c037824113cd01de039809d0152009c659805480e70624037807300ee20d438486931a721f44465407780ee0624037821a80e701bc0c4821900e501de15780a907c606240a682d105fa1a2c37f815d0c423a6c03b852d0a1905760c48915060e2cba0a6c18900de232c50b8797142204be3e8804585a61884344868b198e011204ec14d00de28640c4891716621ba40af87d304a206645a289bd03661c8a039c831167101be09782f1015201bc169812500e60ab40e388311dfe057402a82f7046e121c04e813514e105766998b32825f053403782d310622cea037c14d00de067c054406f80e602a4097806f122a16743c8890a80e704bc0a682f500e626f448b81b905a605745a282c9052a2ca40b9817714ee16f403e8ce70e5505de169814d02ba2d1414a8595165105ce0a680a91c72165453b415d85a605340d3886114ed01ce17880a9025e01cc2ee81351176261c421868b0c863e9c4db407380e61a2c0ae812f1aca01ba0aec0730d160abc0978e87122901ce32180731376008c53a8fa7167101ce0978077004605740b982d300e505ce09786ff1d3614b403b8023106a02a453783e30a1905763218fa911bd01de03b88ba808b121c16980451d8d05360ae8173029a05dc00189b282ef053415781771f1601520bbc177029a0abc16a8d2b0da105de157814d0912163c0b98003141d05ce1578ceb02ba0abc0c489b5121a12247c5858f00aa284414a8d2b09ce2cba0aec2d510d220c4595414d815204ec16a8831121d04be09d80a9801a08941588189085e053423080a9025e06dc0c4800d044a1de421782d31bf2048a054c055059e02a20a6ceff087504be16a80a8824705ec091813d15cd048e0918b3709d6244a091c13b02f5041609d8095027a2b8204ac095027a2b7447e82331401025671c8095027a298204ac46508de3e9c3208cc7012a38741e382c9020a35d409e85cf0b2223f4575816d08523a747c8805515c6025c07885d7030a05341054095827a0252085c44b20d503f624586c281cb11bc0298357176e126c19a84af095a0342029c31f2056014a068c337001e004428f40b38166048a049c0dd012502ce0598c15067e3042059c349016503360858c3d18620d0c61a40b386aa3032058c177178d029636f800c813b243459780f7136902564d08adf096a2b7203bc7d101ee1dec16986890d16331c4da848701c901be05282b10c86312c487405580aa2a8423d813b11e60b4c4188aae80ab04f423d40538b4e1b7a026caa115ce37b447e402d95ce2b847ad8ae88043098c69d804d00aa0dec0c58411082a0df402c80cd031a06746908021005a01bc6c28d1f0212005c09e8053050a01dc06381ff015a09543674077874e02541d4868680a704f400b819d04fe01dc06383a7012a0ea475a80531a323da467c8d7880ef2f0c0fe80bb03ee0a9c16581dd04aa13642a68d790a4a3da2037c13b005b098c69d804d00aa0dec0c58411082a0df402c80cd1a4200b418d83a700ee03f403780b3039101de1318059031a348468f80770a55014e1c3852703d100b669d804d00aa) (q (ReplayFast.packedGroup 6 0x24c006809d1f7611c415a8429189610cc320864b005232fc38481d51f3e051204ec44308b60f4c2358473041e027429685350a6e054c22f906907250136116804d05c502de05b80cd179e028464f413197aa03445e440b797aa02dc5e7412f883e3b04240405584d6015411a41238236371c7a284f10d81033e09180cf00ee2ed2091cbb90012319a08fc00b0e01046e63980cd177d039602383bb020a039208ac10b17d1041635080fa808b01145a3406580ca07ca07ecc27185607ac5f240d785d60c246f6832e810b021406b88e4810b117408d8085126a03f408a89370bca22f40ad80231d321614468408588ba04f448182c708ba0214468856b02090216082800b117a0b1c22e846f0c0e14b43b580850f22246a07ec45d115e048c24680fd058e15ac25588d1107a23da07ec0fd117a24d408f85e51205048e22e811b020b045449b40fd88ba002c08288d1004604f449b80fd1205041622e800b126a11ac08f8903020a0b4449b88910a5a14d448d83e30d7e143208fc13d08b9046e09e8902822b04140e788bc820b002c07ec935056233ac4924099836a08441098098805f1c2434986fd198e079469c802e81f70cf41ee40f9867a0c5a073c33d0659039619e832a80130d6c00440d186b20022067c361001103361a78008816f0d3400440b3868e0022058c343001102a61a0800881430d94004409f86be002204ec2b51f990206279809e80f338e40064005800a05e2037c06f0e8224ba037c00b05a620c44e682d3106201bc519840116d901be03782c70ad501be36380eb181501b64e68b8f160e21a45b64069826e3ea2014c06f1cd617c4014849100f2127c03480810012369c6f381af01d60f8c69f8f451b8e1aea034c06f092201e424f8e6b0be200a4075806d07c6369c034406d80de1afc036407980de17c424885d1089611b43b0841b00b636dc036c06f0ba202042fb8793022200a43a283e501fa36141418dd300da341203bc353001101be0148745001a01e4014806f0f2601dc2358fe080ef107c1f7812f045d01be006874501a500be017840c80cb19ac08f4063857a334c66f40298f2600a43a2813e8053174401480630eb500a624880e91cd20a8c14d82a11cd617c471c8111092217442f68065048a16ac2fa827f1b3e1f0465e806f0faa00a40ca81308053300c6578c5d18f6313463584e9005101be5d88131180604645de406980120c7c05884f71a6236e402d8f4480cb17c42e8827f048217dc04084ed0a2d018e73585f104fe02042768db280a70b6407980530882072a029c16d0bde1012027c04f04f60cc2027c00d0452004401fc43908b9006e137841e8017002c06281830592181400d81830592151c303401b801a002c24d8183001a002c1f282c907c6033c00d80090d3e11543038541044604ec05f838703b2001c007801704821ebc0d58bb7066e34c473883eb04f2042200dc1830592181c00d800b001a0f8c1f280091c72014c2fa80eb01ca2edc2088f448037003400581830b161cc42a3854107c6113c06180bf0b160f9400483a10b6a090c120803f009e006c19986ba809f002406886ba809301243fa400b801a02840c182c90db2127c245800b00d201b400486dd009e018a005c00d00ca028402f813d02760e3c36c82c90306127c24586070a8e1ff405e852d00de035406f800b0a02039c2188b0716da2d4c1258b8e80df01bc214843100ed01be037863d0c7e32fc346828d01372bf458b8e2f120901be08d809d013624ea005c0a101820a7c006806501420e3c059813d0152361c0868edb06e6002c27b80b7019a039c2188c7d00dd039e06f8076819b1cbc218825b0abe21aa054c0a90652014468a863b016e081408a80cd187a2f6418e8c33071a08fa066cc290aee30aa054c37301520022059c06900d600cc25880090dba146c054c0b3022a0332050c0b50152060c05080d90c12019427885131cde016c070c6a31e8902d60c18857001902a6050802d86ea00b2050c00d05921b6405a84dd1ba2028405483268143060c16480a0811b023469a8066816b060c1648604814302443e64065830600341648ffd1c3a1b64303813b00ca374c1d487fd01423742032c00d0592042c09d8e1d0bea38e40758bc301b203040d480b503b209e40348065021a1f9a06cc35706fa002205ac00d1c72387407581830bea04f4141849f017a002c41080b5016f2ffc6008577180902d60068e39027a0a0c05e800b02761b645e182a50b920e5c36340a98276028600380051c4e031a04ec09d087210c45a9409d887210c45838733171d026e07a8b5f1626000c5d1407797322c2c16d8003126501be458896b12c2000c4bc404f8d920984191401b88a60fb43ef801a8073000409f403580ee059a013c379108e0cba008c09b013a1d140008011083e08f413b84810d8a0f4a008c74503220b9c000800d014201fc5be84f9021a00e46d5818d009e3bac008800501ce01bc16081b9016a34643e480c3015200d40ed844d004d02a610f8d9e80df0644000816900de08f4054884701f502a606e8bec80df064405b8c2480731d1400080a100fe043427c8191001a01bc05480b701ba309401c8bee8153064411e80a880df2f1405a80bb00dd02a62358fa9108e0ef43208293198e3f3c094861701f502863a2819105ce) (ReplayFast.packedGroup 6 0x64402980070a5a14d400780911f9604740ef400f8002003406b40078002061c00682870322014c0818e9b08e61bf406e8cc709023564243804c8003000413d8038800300e4137827d030e001c00f80011d4a3924007804f028a00440068505012a12a2008c01118fd003e2b780c9096e0d8a000c26f000230b2003c01f0036061c00780170376009c2478109000e15bc28580e6800f009c007801700360b14003804903760b9c11c4027803606ec162808903be14b400f8187001a034c0a486f3053200bc74d401f80360b14006801f011602ac03d401f807209ec00d803900fe000417281b9003e02bc7ba8c2c803f006c01c82e500fe07340dc82c50f4e3dbc76781d70c91006e006803502d600d47ad82df007200d400d807f004e3a6c37e8cc7003e3eac01f84871ab20cbc13d8480807f00d40c3803e806b006c01c807f006a009c0c3800d09521024116812708ed00d600d803900fe04a40208187006a0eaa020c001004e00345fa84ef0256193c32a86ff0e2a3a6c1718e2f03a900d60c3800d0452108c11d80a303d9009e006801b02a6061c0138229002a059c171807f0572121c2388d590c9e190c6258442804f14dc0c383ab1a5a006c0a9839500fe0ecc3628392803b01fc04e401b803600740a0401f8022394200ec01b00220034013801d1ca212a200ec027003a006c0c3853719be1c14372801f081214141c2857c803f007466f86fd0cce009c419815702b2050c29b82b900220b740318e3f0ab2156c04c8e51003e006c0a7826f08ed009e00e801f0036061c0068027006a0cc413d8102806b337c37e866703e60034159827b0099007e00e8153001a00541488537190204042d782b6803700740a98187003610341488149005210dc07a8065056d006e00e800d003612ec29b800d097609f460482348037006c01482770209006e00e82b9030e003400f822903da14dc235808308e6108c06e801a803f00747b3803508d6060400f403584ee033200ec4c50732061c1d5800d075a355c00e864e805715dc641401180560694008402b807200ac13b802b007209f400884f3031a016402080ed1e8900ae00884f30dea14540408039030e003401582c10fda076c0dc80bb1bca09bc02a81031b4e0c54026402b802213cc28a84d309821bd401a8081001a31446408c6d09b600ac1c483e101f231e434d85750d6e320c07d840703f633e46d58d331a2900d628d81230a2500460c3813f011e01cc01a801101821fb405e80b9178a09f46d281ad03ba363c18784b701a1023e0398277007101ce01a801101821fb405e80b91ada01cc102800d007212dc137805480e700d400880c10fda02e428a84ad017a35b4102808f0f4201ca047c205030e13e408680fd011d02e60d78010806b00440d7803480e712dc0774035802200d46ec851b02ba0dc41b6836f18a200346368c5f190231e463984db0cb2422c05c81fa806b00e413b827d0139009e0068187006a08a2008c039001a02fc181812d00fe000407f801102520752008c0bf060604b403f800101fe044c008846304fa01ca008c07f0bda00a4008827d047a0a0401341138bda061c006822903da0044140833081ff01fc0c3800d0272108c0a883ab058214745e28113017603fa0a8c187001a08a4051823a8273182c00682e11e523e441f4864f0caa1bfc38a82e319be0592096c0bf04ee02fc0a4812980520412066c187001a08a406681d5084a12ea073c001188d00d6006803481af039c1ec40bf8606035c0c88bb309aa3ce40a4819109aa14542578d6d001a083428e80bf017605741da83af09b63202064c1870272064462f8c830abe0322077c1870271035e181818701de09ec137833101ae3ce426784d502be3202077c053060a14040c3800d02060134243816d02d201fc143812303560584077853719be3c3437e807d198e04a404b80c7040a0f240cb4129830e04b409484ef02a213e20b6c187001a040c0298f671aae03bc32786431d3233640d580dd06f1014e00684a9061a061c006822904ea09ec2388053077103be0068351075a09ec0774169801a0d8c140827b00a90546178815082bf003418685350a6e0bfc834835082bb00347bb4131830e04c20a9c2f5007104c620f858d010904160c384f90ec5039e2538fab0931028608280e6801304c40508009192d0536170819a82970f7c236836f093e030422886ae8273120c13581d31bda12fa068c363090608d40e9813903ce12fa058cc73016231b204fc09f00ee034463a409f98ce027c634414585d610e41804141889210e4135413b9f261574679413798da02a46394123835e143c09141358916103c24e845481c70c440718da6825f133c64040f3920a03cc554410f821e2d3c29c89ca824f121c74d864d1ab103de5a789bf123203dc5764121a05209b2087c5370a6a26fa034c10f00290006000800d019a0af427c8069013a021406f8c4b1c6611cc32084090a5a14d429b8cbf005210b41d580911b320482034c0f300d2037c22d406981e6000400680cd09f2049c2408fab057611dc034802908c5049e2398537076614b429a847d012233643208cc71b32049c24140cd845203cc238409d801a024c04e83a501d61554611409d801a024c04e80cd0772120475b86410002331c20f812f1e3e0f3c014840a819b))) (q (ReplayFast.packedGroup 6 0x61c01480490041003e002800100222c3c0a68aee8007001416982af0002000c3e787d110621a240a38044800700240018041000a0b4c000883116b200141578e870d16190c16988310026000c00c900b0b7a1654215807d01aa002402080010022274c546802300c200c40ad8163001e0a22001c00505a60abc4188003002e006a001c005055e3a1c3448cbf05a600044188003003e3e4c5a3401f80022d6a001c00b000a0b4c41880032016275200cc0130052002405a800505a60abc0008011106200643e7806716b500660098029001202d4157801900370014000801100ce2daa00cc00505a620c40148009016a005e0018b9a8027004c00282d3055e3bfc41880190016006c0018016803700045a94019800a0abc7438689197e000477f80191f26000c5a44019800a0b4c0008b610f9e2e9200bd00b13b9004e00e80050036001416982af00023bfc41887cf16a5003e10a82c500220bb43e5824f0376017408380da800b061c042800101be004400788ff0a62001400a400f830e1d04042400580160b0a000c011030e005c0028903002e0044000801510a6004a002c0170022000400a82bd08d6004c29680050c1611cc43980df040d001600b801100020054009852d004e013c0074001804e007c005801700220024020800113522c1c00c8641197e005c00881870135000621880170022061c00084291205000600480410026151400580170022009c2148b0b161e269c03c8207054a03ac532800106760014553817104f23fcc4af4021821a01a4616401d8012010200dc2d30b8a20c45c64017804e013c00d8017002614b406f84651e9e190c34582af030e11cc32e8e871295006e00d801d030e00240198055002e00740c3805a803b10a400bc017055e061c77f8084802f005c00d8011030e0024019801d00160154036401d803600240198b8c802f061c04282d30e3a004e013800900a600fc0608027001200ec1b381f0801f0ff4239400d801a00240008bd2801b045c02f800d0012012c016805109a6061c012824700de008412f826704b2003c2588039003a004c7be8193002d004e004804b0356004c01e40178012005c3188c60804b002402f8117185200240c38027021a361400f8768802f010c013863302f900360048c9c8003002463c8027001a0dbc004800100b20304008801707761a0c0394017804e00341b6836f001203046488071006d00360048c7918fe009c03580bd00b2030400b8369004e00245ee8c6d0056003401240178012009c1b98c7309ca011c1c481f100c600ac00b804d1a51016605e8be6806f009c00480bd0002061c035801100b203c4065807300ea2bbc0428487006d01d61fd842917c6039460b407395da1d045a34071993a2f7c1c68c90807700ec5df403d805a012c01e802703560ed41ae87688077045c6168119181600ec016405980b2061c61681fb1afd0096012838d014e07c45f3869b00e218e404381c70aa60104754406f801230fa023c04700dd003600f80d9001a0dca037c3bb014101a61e580f280a738a4029401f803e006c01940679d0e1a2465f812509123e2c65c8f93047e03dc6958ab480cb38bc57640639a6e07c2015cc79005631fa02dc70b1061015e58289b1096a2be201ac37f090e0f0428c86b2806700d400e402f80160052013c009004e01dc017802700660024060806f1c4a38a201bc2af10c500be013800900ae031c0178037002201dc1ce84e10b860c946e184a3009634c40328d25066a1a8c02d841300c600a414581210511018e0048057004e031c01b8dc3064a337467c80ac80af046c3f48d0f030e009c251832500ce015c68484e1095a356c00480ad016a153c0dc8075011900be00d8dd4804f009c00480ce804f002404f8009067201ca004c02f004e018c18f8137001200bc19c807b06d5002603f8081010600bc0138063063e00240348ca88103018c0138017005e0c7c0404083805e009c031831f0112005c0414089811200bc058800989ee0022044c069190101966928db90361018e0318cf900ca01a4251802f011232a41d080808113018c67c806500d2128c0178c810742020e00480b080d331fc2b98c8280cb018c0618501099e13443f680a5025e004401383c900d204cc09d810e80c7018c032802f004e020a032c4a50946009c0178e011a6241ec0324083826e1ce469f80b68103002403fc02f00fd00260178db9001101fe06280b680f7371c07040779a7e0c7c39c832109463a9c025407585360552039c073016601dc632407398de02a4633400182960002037c0e90001019609a800080c7038c0004059822a000202ac06f0001014e266800080a3042c000404f8d7e0002026c38b00010126088800080830e3c000403f8992000201ccd79000100d62458000805f0f94000402787c6000200fc3df0001007624f8000803711b40004017823e4212008c13d0001003e6468000801b014431d4007840601d41004001800e00e4000801c800f0524008800f0052001c13b8001030e003411480150772202c2194011800e003c13b8001030e0044098840c802300440078029002e202c2c68496802f001c007827700521c82008c00f0052001c13b8001078a1fdc1e7400f800200340758555074a024c6034007800204a41428129020a006c1608001050e) (q (ReplayFast.packedGroup 3 0x54580807914c5002e00180010022007400a800b15da0d2c57d400b80060044004801d001e12d40058429134d003e008801500022bbc00982a88013005c0078003000200440048af1005201044164017801e000c0088009002e12d400589a9005201044d680151eb6269a005c0050bce004400580150002004c1548531140a008c1524017801e000c008800915fa00a4020882e801f000c00280010022002400b803308ae060c00a82bd001e312c3208cbf0032019457c4019857a312c32587090c8e1aa40028011029a14d42ff8b050842121c1fb8466802f0014000801115e22bf458b84b5029a00bc4d440138022) (ReplayFast.packedGroup 2 0x160004002800901ea000c008800f000e0fa457c400780060024005800f0002001407a84030022179c1bf83cd001a0ca468a83c3012e004c02b8a0d037208140038557059a00d2009c3cd001a0ca400282e10aba00d2007c005000200445768b0508d20b840a68f5920c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22180 : (runProg 6 (evenMask 217) (s22180,get4 s22180 0) p22180).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h24 h28 h44 h56 h64 h72 h76 h80 h88 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u13 := (R (R (R (R Z6489 u24 24) u64 64) u88 88) u128 128)
  have u77 := (R (R (R (R Z6490 u24 24) u64 64) u88 88) u128 128)
  have u61 := (R (R (R (R Z6491 u24 24) u64 64) u88 88) u128 128)
  have u125 := (R (R (R (R Z6492 u24 24) u64 64) u88 88) u128 128)
  have u92 := (R (R (R (R (R Z7642 u24 24) u28 28) u64 64) u88 88) u128 128)
  have good : Claims4 f s22180 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4536,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1195 u88 88),Z5532,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2161,(R (R Z7232 u24 24) u88 88),Z2161,Z2161⟩,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R u14 Z264 14),Z4675,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u92 Z1457 92),(R Z5627 u103 103),(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨(R u45 Z2394 45),(R (R (R (R Z7681 u24 24) u64 64) u88 88) u128 128),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3589⟩,⟨⟨Z555,(R Z5260 u103 103),Z555,Z555⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R Z5729 u103 103),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,Z2628,Z3875⟩,⟨⟨Z968,Z5426,Z968,Z968⟩,⟨(R u109 Z1905 109),(R Z5830 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R Z4342 u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4580,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1307,Z5556,Z1307,Z1307⟩,⟨(R Z2239 u108 108),(R (R Z7289 u64 64) u128 128),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R Z3263 u125 125)⟩,⟨⟨Z318,Z4708,Z318,Z318⟩,⟨(R u93 Z1489 93),Z5653,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2505 49),(R (R Z7790 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3642⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z5283,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R Z1760 u106 106),Z5752,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R Z2705 u61 61),Z4200⟩,⟨⟨Z1019,Z5454,Z1019,Z1019⟩,⟨Z1962,Z5856,Z1962,Z1962⟩,Z2973,Z4403⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4619,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u92 Z1348 92),Z5575,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u45 Z2297 45),Z7384,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3451⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z5217,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1528 93),(R Z5682 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,Z2522,Z3737⟩,⟨⟨Z830,Z5304,Z830,Z830⟩,⟨(R u44 Z1820 44),Z5781,(R u44 Z1820 44),(R u44 Z1820 44)⟩,Z2769,(R Z4227 u106 106)⟩,⟨⟨(R u93 Z1083 93),Z5476,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1998,Z6839,Z1998,Z1998⟩,Z3009,Z4450⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4648 u103 103),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u92 Z1393 92),Z5598,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u45 Z2334 45),Z7610,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3528⟩,⟨⟨(R u12 Z475 12),Z5238,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1569 29),(R Z5710 u106 106),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2558 113),Z3826⟩,⟨⟨Z926,Z5367,Z926,Z926⟩,⟨(R u44 Z1836 44),Z5806,(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R u56 Z2797 56),Z4266⟩,⟨⟨Z1146,Z5501,Z1146,Z1146⟩,⟨(R u72 Z2069 72),(R (R Z7015 u64 64) u128 128),(R u72 Z2069 72),(R u72 Z2069 72)⟩,Z3043,Z4502⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4551,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1199 u88 88),Z5537,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2203,(R (R Z7236 u24 24) u88 88),Z2203,Z2203⟩,(R Z3209 u125 125)⟩,⟨⟨(R u72 Z276 72),Z4687,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u92 (R Z1464 u76 76) 92),(R Z5632 u106 106),(R u92 (R Z1464 u76 76) 92),(R u92 (R Z1464 u76 76) 92)⟩,⟨(R u45 Z2398 45),Z7733,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3614⟩,⟨⟨(R Z559 u76 76),Z5266,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5733 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2652,Z3879⟩,⟨⟨Z984,(R Z5435 u103 103),Z984,Z984⟩,⟨Z1924,(R Z5838 u106 106),Z1924,Z1924⟩,(R u113 Z2921 113),Z4351⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4591 u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1328 u28 28),(R Z5560 u103 103),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u44 (R u12 Z2246 12) 44),(R (R Z7335 u24 24) u88 88),(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,Z3325⟩,⟨⟨(R u72 Z328 72),Z4732,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1500,Z5657,Z1500,Z1500⟩,⟨(R u113 Z2509 113),(R (R Z7836 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3675⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z5287 u103 103),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1765,Z5760,Z1765,Z1765⟩,(R u113 Z2720 113),Z4206⟩,⟨⟨(R u92 Z1029 92),Z5458,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1969,Z5867,Z1969,Z1969⟩,Z2985,Z4420⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4624 u103 103) u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1375,Z5580,Z1375,Z1375⟩,⟨(R u109 Z2313 109),(R (R Z7489 u24 24) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3456⟩,⟨⟨(R u1 Z408 1),Z5224,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1535 93),(R Z5690 u106 106),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2530 49),Z3756⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5311,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1824,(R Z5790 u103 103),Z1824,Z1824⟩,Z2779,Z4235⟩,⟨⟨Z1101,(R Z5485 u103 103),Z1101,Z1101⟩,⟨Z2030,(R (R Z6847 u64 64) u128 128),Z2030,Z2030⟩,Z3023,Z4462⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z4654 u106 106),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1402,Z5603,Z1402,Z1402⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z7646 u24 24) u88 88),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3540⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z5242,(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1590 93),Z5715,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2590 49),Z3842⟩,⟨⟨Z930,(R Z5383 u106 106),Z930,Z930⟩,⟨Z1848,Z5815,Z1848,Z1848⟩,(R (R Z2834 u103 103) u120 120),(R Z4286 u106 106)⟩,⟨⟨Z1161,(R Z5514 u106 106),Z1161,Z1161⟩,⟨Z2083,Z7132,Z2083,Z2083⟩,Z3049,Z4512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4558 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1266 29),(R Z5543 u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2230,Z7251,Z2230,Z2230⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u72 Z289 72),Z4692,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u29 Z1470 29),Z5638,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2420 109),(R (R Z7740 u64 64) u128 128),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3618⟩,⟨⟨(R Z563 u76 76),Z5272,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5738,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2674,Z3883⟩,⟨⟨Z989,Z5441,Z989,Z989⟩,⟨Z1943,(R Z5844 u106 106),Z1943,Z1943⟩,Z2946,Z4370⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4596 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u92 Z1335 92),(R Z5565 u103 103),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u44 (R u12 Z2252 12) 44),Z7354,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,Z3351⟩,⟨⟨(R u72 Z334 72),Z5202,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u29 Z1504 29),Z5667,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2513 113),Z3684⟩,⟨⟨(R u80 Z755 80),(R Z5293 u106 106),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1799,(R Z5767 u103 103),Z1799,Z1799⟩,Z2743,Z4214⟩,⟨⟨(R Z1038 u88 88),Z5463,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1974,(R (R Z6794 u24 24) u88 88),Z1974,Z1974⟩,Z2994,Z4432⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4631 u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1383 u28 28),Z5587,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2319 109),(R (R (R (R Z7511 u24 24) u64 64) u88 88) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3463⟩,⟨⟨(R u65 Z447 65),(R Z5228 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1555 29),Z5697,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2550 113),Z3763⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5325,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1828,(R Z5795 u103 103),Z1828,Z1828⟩,(R Z2783 u120 120),Z4244⟩,⟨⟨(R Z1119 u24 24),(R Z5491 u106 106),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u56 Z2036 56),Z6857,(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3031,Z4476⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4663 u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u92 Z1441 92),(R Z5609 u103 103),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u109 Z2363 109),(R (R Z7654 u24 24) u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3566⟩,⟨⟨Z512,Z5247,Z512,Z512⟩,⟨(R u93 Z1594 93),Z5719,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2604 113),Z3848⟩,⟨⟨Z934,(R Z5392 u103 103),Z934,Z934⟩,⟨Z1863,(R (R Z5820 u103 103) u106 106),Z1863,Z1863⟩,(R (R Z2838 u103 103) u120 120),Z4302⟩,⟨⟨(R Z1171 u24 24),Z5523,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u44 Z2138 44),Z7179,(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R u92 Z3082 92),(R Z4523 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4564 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1287 93),Z5550,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2235,Z7266,Z2235,Z2235⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z314,Z4702,Z314,Z314⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5645,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7762 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3633⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R Z5277 u103 103),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨Z1736,Z5744,Z1736,Z1736⟩,Z2678,Z3963⟩,⟨⟨Z1005,Z5449,Z1005,Z1005⟩,⟨Z1949,(R Z5851 u106 106),Z1949,Z1949⟩,Z2962,Z4382⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4604,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u92 Z1344 92),(R Z5570 u106 106),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u44 (R u12 Z2258 12) 44),Z7366,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,Z3375⟩,⟨⟨(R u72 Z380 72),Z5211,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5677,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,(R u113 Z2517 113),Z3715⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5298,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R Z1814 u103 103),(R Z5772 u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u56 Z2750 56),Z4220⟩,⟨⟨(R u93 Z1070 93),Z5468,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1983,(R (R Z6821 u24 24) u88 88),Z1983,Z1983⟩,(R Z2998 u106 106),(R Z4444 u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4642 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u92 Z1389 92),Z5592,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u45 Z2330 45),(R (R Z7570 u24 24) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3505⟩,⟨⟨(R u14 Z465 14),Z5234,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u29 Z1565 29),Z5705,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2554 113),Z3773⟩,⟨⟨Z896,Z5354,Z896,Z896⟩,⟨(R u44 Z1832 44),(R Z5800 u106 106),(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u56 Z2791 56),Z4250⟩,⟨⟨(R Z1142 u88 88),Z5496,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u56 Z2044 56),Z6926,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3035,Z4492⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4668 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u92 Z1448 92),(R Z5618 u106 106),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u45 Z2384 45),(R (R (R (R Z7666 u24 24) u64 64) u88 88) u128 128),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3572⟩,⟨⟨Z531,Z5253,Z531,Z531⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5724,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,(R u113 Z2614 113),Z3866⟩,⟨⟨Z954,Z5407,Z954,Z954⟩,⟨(R Z1868 u108 108),(R Z5825 u103 103),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u56 Z2852 56),Z4323⟩,⟨⟨Z1187,Z5527,Z1187,Z1187⟩,⟨(R u44 Z2150 44),Z7222,(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3158,Z4531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4542,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1196 u88 88),(R Z5534 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2189,(R (R Z7233 u24 24) u88 88),Z2189,Z2189⟩,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨(R u14 Z265 14),Z4676,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u92 (R Z1460 u76 76) 92),(R Z5629 u103 103),(R u92 (R Z1460 u76 76) 92),(R u92 (R Z1460 u76 76) 92)⟩,⟨(R u45 Z2395 45),(R (R (R (R Z7684 u24 24) u64 64) u88 88) u128 128),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3591⟩,⟨⟨Z556,(R Z5261 u106 106),Z556,Z556⟩,⟨(R u92 (R u80 Z1638 80) 92),(R Z5730 u103 103),(R u92 (R u80 Z1638 80) 92),(R u92 (R u80 Z1638 80) 92)⟩,(R u56 Z2645 56),Z3876⟩,⟨⟨Z979,Z5431,Z979,Z979⟩,⟨(R u109 Z1906 109),(R Z5831 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R Z4344 u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4584,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1316,Z5557,Z1316,Z1316⟩,⟨(R Z2240 u108 108),(R (R Z7291 u64 64) u128 128),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3317⟩,⟨⟨Z319,Z4722,Z319,Z319⟩,⟨(R u93 Z1490 93),Z5654,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2506 113),(R (R Z7807 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3644⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z5284,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1761,(R Z5753 u103 103),Z1761,Z1761⟩,(R u113 Z2708 113),Z4202⟩,⟨⟨(R u92 Z1023 92),Z5455,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1966,Z5861,Z1966,Z1966⟩,Z2976,Z4404⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4620,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u92 Z1349 92),Z5576,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u45 Z2299 45),(R (R Z7387 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3452⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z5219,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u93 Z1530 93),(R Z5684 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u49 Z2525 49),Z3738⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5305,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1821,Z5782,Z1821,Z1821⟩,Z2770,(R Z4228 u106 106)⟩,⟨⟨(R u93 Z1088 93),Z5480,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1999,Z6842,Z1999,Z1999⟩,Z3011,Z4451⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4650 u106 106),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u92 Z1394 92),(R Z5600 u103 103),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u45 Z2335 45),(R (R Z7626 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3531⟩,⟨⟨(R u14 Z476 14),(R Z5239 u103 103),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1580 93),Z5711,(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2575,Z3827⟩,⟨⟨Z927,Z5368,Z927,Z927⟩,⟨Z1837,Z5808,Z1837,Z1837⟩,Z2807,Z4270⟩,⟨⟨(R Z1147 u88 88),Z5502,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u72 Z2071 72),(R (R Z7052 u64 64) u128 128),(R u72 Z2071 72),(R u72 Z2071 72)⟩,Z3044,Z4506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4552,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1200,Z5540,Z1200,Z1200⟩,⟨Z2209,(R (R (R (R Z7237 u24 24) u64 64) u88 88) u128 128),Z2209,Z2209⟩,Z3211⟩,⟨⟨(R u72 Z277 72),Z4688,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u92 (R Z1465 u76 76) 92),(R Z5633 u106 106),(R u92 (R Z1465 u76 76) 92),(R u92 (R Z1465 u76 76) 92)⟩,⟨(R u109 Z2409 109),Z7735,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3615⟩,⟨⟨(R Z560 u76 76),Z5268,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5735 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2662,Z3880⟩,⟨⟨Z985,Z5437,Z985,Z985⟩,⟨Z1936,(R Z5840 u106 106),Z1936,Z1936⟩,(R u113 Z2927 113),Z4352⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4592 u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1329 u28 28),(R Z5561 u103 103),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u44 Z2248 44),(R (R Z7339 u24 24) u88 88),(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3335⟩,⟨⟨(R u72 Z329 72),Z5197,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1501 29),Z5658,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2510 113),(R (R Z7839 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3677⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z5289 u103 103),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1787,(R (R Z5761 u103 103) u106 106),Z1787,Z1787⟩,(R Z2731 u125 125),Z4207⟩,⟨⟨(R u92 Z1030 92),Z5459,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1971,Z5868,Z1971,Z1971⟩,Z2987,Z4422⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4626 u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1380,Z5584,Z1380,Z1380⟩,⟨(R u109 Z2314 109),(R (R Z7506 u24 24) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3458⟩,⟨⟨(R u65 Z434 65),Z5225,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1552 u78 78),(R Z5692 u106 106),(R Z1552 u78 78),(R Z1552 u78 78)⟩,(R u49 Z2531 49),Z3758⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5312,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1825,(R Z5791 u103 103),Z1825,Z1825⟩,Z2780,Z4236⟩,⟨⟨Z1114,(R Z5486 u103 103),Z1114,Z1114⟩,⟨Z2032,Z6848,Z2032,Z2032⟩,Z3026,Z4466⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z4655 u106 106),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1406,Z5605,Z1406,Z1406⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z7647 u24 24) u88 88),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3542⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z5244,(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1591 93),Z5716,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2591 49),Z3843⟩,⟨⟨Z931,Z5384,Z931,Z931⟩,⟨Z1850,Z5816,Z1850,Z1850⟩,(R Z2835 u120 120),Z4290⟩,⟨⟨Z1167,Z5515,Z1167,Z1167⟩,⟨(R u109 Z2121 109),(R (R Z7169 u64 64) u128 128),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3051,Z4513⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4559 u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1267 29),(R Z5544 u106 106),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2232,Z7257,Z2232,Z2232⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z292,Z4698,Z292,Z292⟩,⟨(R u29 Z1473 29),Z5640,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2421 109),Z7742,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3619⟩,⟨⟨(R u12 Z567 12),Z5274,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5740,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2675 u120 120),Z3884⟩,⟨⟨Z992,Z5443,Z992,Z992⟩,⟨Z1945,(R Z5845 u106 106),Z1945,Z1945⟩,Z2953,Z4372⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4600,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u92 Z1336 92),(R Z5566 u106 106),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u44 Z2253 44),Z7356,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3357⟩,⟨⟨Z340,Z5203,Z340,Z340⟩,⟨(R u29 Z1505 29),Z5671,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2514 113),Z3688⟩,⟨⟨(R u80 Z756 80),(R Z5295 u106 106),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1811,(R Z5768 u106 106),Z1811,Z1811⟩,(R u56 Z2745 56),Z4215⟩,⟨⟨Z1042,Z5464,Z1042,Z1042⟩,⟨Z1975,(R (R Z6806 u24 24) u88 88),Z1975,Z1975⟩,(R Z2995 u106 106),(R Z4438 u103 103)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4632 u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1384 u28 28),Z5588,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2322 109),(R (R Z7545 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3464⟩,⟨⟨(R Z455 u77 77),Z5230,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1556 29),Z5699,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2551 113),Z3764⟩,⟨⟨Z883,Z5328,Z883,Z883⟩,⟨(R u44 Z1829 44),(R Z5796 u106 106),(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R Z2784 u120 120),Z4246⟩,⟨⟨(R Z1121 u24 24),(R Z5492 u106 106),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u56 Z2038 56),(R (R Z6862 u64 64) u128 128),(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z3032,(R Z4486 u106 106)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4664 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u92 Z1443 92),Z5612,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R (R Z2381 u78 78) u106 106),(R (R (R (R Z7659 u24 24) u64 64) u88 88) u128 128),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,Z3568⟩,⟨⟨(R u12 Z518 12),Z5248,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1595 93),Z5720,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u113 Z2605 113),Z3854⟩,⟨⟨Z936,(R Z5395 u103 103),Z936,Z936⟩,⟨(R Z1865 u108 108),(R (R Z5821 u103 103) u106 106),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u56 Z2841 56),Z4310⟩,⟨⟨(R Z1172 u24 24),(R Z5524 u103 103),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u44 Z2139 44),Z7180,(R u44 Z2139 44),(R u44 Z2139 44)⟩,(R u92 Z3087 92),(R Z4526 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4568,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1292 93),(R Z5551 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2236 u108 108),Z7269,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z315,Z4703,Z315,Z315⟩,⟨(R u93 Z1484 93),Z5646,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u80 Z2470 80),Z7770,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3635⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z5278 u106 106),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1751,Z5745,Z1751,Z1751⟩,(R Z2679 u120 120),Z4190⟩,⟨⟨(R (R Z1015 u24 24) u28 28),Z5451,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1956,(R Z5852 u106 106),Z1956,Z1956⟩,Z2964,(R Z4392 u103 103)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4612,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u92 Z1345 92),(R Z5571 u106 106),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u44 (R u12 Z2260 12) 44),(R (R Z7369 u64 64) u128 128),(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,Z3385⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z5212,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1509 29),Z5678,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2518 113),Z3719⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5300,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R Z1817 u103 103),(R Z5773 u106 106),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2752,(R Z4223 u103 103)⟩,⟨⟨(R u93 Z1076 93),Z5471,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1984,(R (R Z6823 u24 24) u88 88),Z1984,Z1984⟩,Z2999,Z4446⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4643 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u92 Z1390 92),Z5593,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u45 Z2331 45),(R (R Z7572 u24 24) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3512⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z5235,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u29 Z1566 29),Z5706,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2555 113),Z3794⟩,⟨⟨Z920,Z5358,Z920,Z920⟩,⟨(R u44 Z1833 44),(R Z5801 u106 106),(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u56 Z2794 56),Z4251⟩,⟨⟨(R Z1143 u88 88),Z5497,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u56 Z2047 56),(R (R Z6974 u24 24) u88 88),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3037,Z4494⟩⟩,⟨⟨⟨(R Z244 u77 77),(R Z4670 u106 106),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u92 Z1450 92),Z5620,(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u45 Z2385 45),(R (R Z7673 u24 24) u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3574⟩,⟨⟨Z550,Z5256,Z550,Z550⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z5725 u103 103) u106 106),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,(R u113 Z2615 113),Z3868⟩,⟨⟨Z955,Z5409,Z955,Z955⟩,⟨(R Z1869 u108 108),(R Z5826 u103 103),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R (R u56 Z2861 56) u64 64),Z4329⟩,⟨⟨Z1190,Z5529,Z1190,Z1190⟩,⟨(R u44 Z2151 44),(R (R Z7228 u24 24) u88 88),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R (R Z3181 u61 61) u64 64),Z4532⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4546,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1197 u88 88),(R Z5535 u106 106),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u44 Z2197 44),(R (R Z7234 u24 24) u88 88),(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨(R u14 Z267 14),Z4682,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u92 (R Z1462 u76 76) 92),(R Z5630 u103 103),(R u92 (R Z1462 u76 76) 92),(R u92 (R Z1462 u76 76) 92)⟩,⟨(R u45 Z2396 45),(R (R (R (R Z7686 u24 24) u64 64) u88 88) u128 128),(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3596⟩,⟨⟨Z557,Z5262,Z557,Z557⟩,⟨(R u92 (R u80 Z1644 80) 92),(R Z5731 u103 103),(R u92 (R u80 Z1644 80) 92),(R u92 (R u80 Z1644 80) 92)⟩,(R u56 Z2646 56),Z3877⟩,⟨⟨Z980,Z5432,Z980,Z980⟩,⟨(R u109 Z1917 109),(R Z5835 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u49 Z2895 49),Z4346⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4587,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1317,Z5558,Z1317,Z1317⟩,⟨(R u44 Z2243 44),(R (R Z7308 u24 24) u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3318⟩,⟨⟨Z320,Z4726,Z320,Z320⟩,⟨(R u93 Z1493 93),(R Z5655 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2507 113),(R (R Z7811 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3651⟩,⟨⟨Z724,(R (R Z5285 u103 103) u106 106),Z724,Z724⟩,⟨(R Z1762 u106 106),Z5756,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u113 Z2713 113),Z4203⟩,⟨⟨(R u92 Z1024 92),(R Z5456 u103 103),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1967,Z5862,Z1967,Z1967⟩,Z2979,Z4410⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4622 u103 103) u106 106),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1358,Z5578,Z1358,Z1358⟩,⟨(R u45 Z2303 45),(R (R Z7391 u64 64) u128 128),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3454⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z5220,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u93 Z1531 93),(R Z5686 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2526 49),Z3739⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5306,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1822,Z5788,Z1822,Z1822⟩,Z2777,Z4230⟩,⟨⟨Z1091,(R Z5482 u103 103),Z1091,Z1091⟩,⟨Z2001,Z6843,Z2001,Z2001⟩,Z3016,Z4452⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4651 u106 106),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u92 Z1395 92),(R Z5601 u106 106),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z7643 u24 24) u88 88),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3533⟩,⟨⟨(R u14 Z478 14),(R Z5240 u106 106),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1581 93),Z5712,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2578 49),Z3829⟩,⟨⟨Z928,(R Z5375 u106 106),Z928,Z928⟩,⟨(R u44 Z1838 44),Z5809,(R u44 Z1838 44),(R u44 Z1838 44)⟩,Z2828,Z4274⟩,⟨⟨Z1148,Z5508,Z1148,Z1148⟩,⟨(R u72 Z2074 72),(R (R Z7056 u24 24) u88 88),(R u72 Z2074 72),(R u72 Z2074 72)⟩,Z3046,Z4508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4555,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1254,Z5541,Z1254,Z1254⟩,⟨Z2215,Z7248,Z2215,Z2215⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u72 Z285 72),Z4690,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u29 Z1468 29),(R Z5636 u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2411 109),Z7736,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3616⟩,⟨⟨(R Z561 u76 76),(R Z5269 u103 103),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5736 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2668,Z3881⟩,⟨⟨Z986,Z5438,Z986,Z986⟩,⟨Z1937,(R Z5841 u106 106),Z1937,Z1937⟩,(R u113 Z2934 113),Z4358⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4594 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1330 u28 28),(R Z5563 u103 103),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u44 (R u12 Z2249 12) 44),(R (R (R (R Z7342 u24 24) u64 64) u88 88) u128 128),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,Z3337⟩,⟨⟨(R u72 Z331 72),Z5199,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u29 Z1502 29),Z5661,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2511 113),(R (R Z7845 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3679⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z5291 u103 103),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1788,(R Z5763 u103 103),Z1788,Z1788⟩,Z2734,Z4211⟩,⟨⟨Z1031,Z5461,Z1031,Z1031⟩,⟨Z1972,(R (R Z6752 u24 24) u88 88),Z1972,Z1972⟩,Z2990,Z4426⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4627 u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1381 u28 28),Z5585,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2315 109),(R (R Z7507 u24 24) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3460⟩,⟨⟨(R u65 Z441 65),Z5226,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1553,Z5693,Z1553,Z1553⟩,(R u49 Z2532 49),Z3759⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5318,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u44 Z1826 44),(R Z5793 u103 103),(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R Z2781 u120 120),Z4242⟩,⟨⟨(R Z1117 u24 24),(R Z5488 u106 106),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u56 Z2033 56),Z6850,(R u56 Z2033 56),(R u56 Z2033 56)⟩,Z3028,Z4468⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z4656 u106 106),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1412,Z5606,Z1412,Z1412⟩,⟨(R u109 Z2357 109),(R (R (R (R Z7651 u24 24) u64 64) u88 88) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3563⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z5245,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1592 93),(R Z5717 u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2602 113),Z3845⟩,⟨⟨Z932,Z5385,Z932,Z932⟩,⟨Z1854,(R (R Z5817 u103 103) u106 106),Z1854,Z1854⟩,(R (R Z2836 u103 103) u120 120),Z4294⟩,⟨⟨(R Z1169 u24 24),Z5516,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 Z2122 109),Z7174,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3052,Z4515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4560 u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1281 93),Z5546,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2233,Z7259,Z2233,Z2233⟩,(R Z3237 u61 61)⟩,⟨⟨(R Z298 u78 78),Z4699,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u29 Z1474 29),Z5641,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2424 109),(R (R Z7747 u64 64) u128 128),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3620⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z5275,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5741,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2676 u120 120),Z3885⟩,⟨⟨Z993,(R Z5446 u103 103),Z993,Z993⟩,⟨Z1946,(R Z5846 u106 106),Z1946,Z1946⟩,Z2958,Z4374⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4602,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u92 Z1337 92),(R Z5567 u106 106),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u44 (R u12 Z2255 12) 44),Z7362,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,Z3359⟩,⟨⟨Z343,Z5206,Z343,Z343⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5672 u103 103),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,(R u113 Z2515 113),Z3689⟩,⟨⟨(R u80 Z758 80),(R Z5296 u106 106),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R Z1812 u103 103),(R Z5769 u106 106),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u56 Z2748 56),Z4216⟩,⟨⟨(R u29 Z1044 29),(R Z5465 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1976,(R (R Z6819 u24 24) u88 88),Z1976,Z1976⟩,(R Z2996 u106 106),(R Z4442 u106 106)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4639 u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1385 u28 28),(R Z5590 u103 103),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z7560 u64 64) u128 128),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3465⟩,⟨⟨Z459,Z5232,Z459,Z459⟩,⟨(R u29 Z1557 29),Z5700,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2552 113),Z3765⟩,⟨⟨Z894,Z5335,Z894,Z894⟩,⟨Z1830,(R Z5797 u106 106),Z1830,Z1830⟩,(R Z2786 u120 120),Z4247⟩,⟨⟨Z1128,(R Z5493 u106 106),Z1128,Z1128⟩,⟨Z2041,(R (R Z6873 u64 64) u128 128),Z2041,Z2041⟩,Z3033,(R Z4487 u106 106)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4666 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u92 Z1444 92),Z5615,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨Z2382,(R (R Z7661 u24 24) u88 88),Z2382,Z2382⟩,Z3569⟩,⟨⟨(R u12 Z519 12),Z5249,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1606,Z5722,Z1606,Z1606⟩,(R u113 Z2612 113),Z3855⟩,⟨⟨Z941,(R Z5398 u106 106),Z941,Z941⟩,⟨(R Z1866 u108 108),(R (R Z5822 u103 103) u106 106),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u56 Z2843 56),Z4318⟩,⟨⟨(R Z1173 u24 24),(R Z5525 u106 106),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u44 Z2140 44),(R (R Z7203 u24 24) u88 88),(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R u92 Z3093 92),(R Z4527 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4569,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1293 93),(R Z5552 u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2237 u108 108),(R (R Z7271 u64 64) u128 128),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z316,Z4704,Z316,Z316⟩,⟨(R u93 Z1485 93),Z5650,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u80 Z2476 80),(R (R Z7775 u64 64) u128 128),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3637⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z5280,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1757,Z5746,Z1757,Z1757⟩,(R Z2680 u120 120),Z4194⟩,⟨⟨(R u92 Z1017 92),Z5452,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1957,Z5854,Z1957,Z1957⟩,Z2965,Z4398⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4615,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u92 Z1346 92),Z5572,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u44 (R u12 Z2261 12) 44),Z7371,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,Z3432⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z5215 u106 106),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5679,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,(R u113 Z2519 113),Z3733⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5301,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1818,Z5774,Z1818,Z1818⟩,Z2754,(R Z4224 u103 103)⟩,⟨⟨(R u93 Z1077 93),Z5472,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1987,(R (R Z6824 u24 24) u88 88),Z1987,Z1987⟩,Z3005,Z4448⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4644 u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u92 Z1391 92),Z5595,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u45 Z2332 45),(R (R Z7573 u24 24) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3517⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z5236,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u29 Z1567 29),Z5708,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2556 113),Z3806⟩,⟨⟨Z921,(R Z5365 u103 103),Z921,Z921⟩,⟨Z1834,Z5802,Z1834,Z1834⟩,(R u56 Z2795 56),Z4252⟩,⟨⟨(R Z1144 u88 88),Z5498,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2052 u8 8),(R (R (R (R Z6981 u24 24) u64 64) u88 88) u128 128),(R Z2052 u8 8),(R Z2052 u8 8)⟩,Z3038,Z4495⟩⟩,⟨⟨⟨Z247,(R Z4671 u106 106),Z247,Z247⟩,⟨(R u92 Z1452 92),(R (R Z5625 u103 103) u106 106),(R u92 Z1452 92),(R u92 Z1452 92)⟩,⟨(R u45 Z2386 45),(R (R Z7674 u24 24) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3575⟩,⟨⟨Z551,Z5258,Z551,Z551⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5726 u103 103),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u113 Z2616 113),Z3873⟩,⟨⟨Z960,Z5410,Z960,Z960⟩,⟨(R Z1870 u108 108),(R Z5827 u103 103),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R (R u56 (R Z2862 u24 24) 56) u64 64),Z4332⟩,⟨⟨Z1191,Z5530,Z1191,Z1191⟩,⟨(R u44 Z2152 44),(R (R Z7229 u24 24) u88 88),(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R (R Z3182 u61 61) u64 64),Z4534⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4547,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1198 u88 88),Z5536,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u44 Z2198 44),(R (R Z7235 u24 24) u88 88),(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R Z270 u8 8),Z4686,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u92 (R Z1463 u76 76) 92),(R Z5631 u103 103),(R u92 (R Z1463 u76 76) 92),(R u92 (R Z1463 u76 76) 92)⟩,⟨(R u45 Z2397 45),(R (R (R (R Z7687 u24 24) u64 64) u88 88) u128 128),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3613⟩,⟨⟨Z558,Z5263,Z558,Z558⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5732 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u56 Z2647 56),Z3878⟩,⟨⟨Z983,Z5433,Z983,Z983⟩,⟨(R Z1920 u103 103),(R Z5836 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u49 Z2902 49),Z4350⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4588,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1327,(R (R Z5559 u103 103) u106 106),Z1327,Z1327⟩,⟨(R u44 Z2245 44),(R (R Z7320 u24 24) u88 88),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3321⟩,⟨⟨(R Z323 u8 8),Z4730,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R Z5656 u106 106),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u113 Z2508 113),(R (R Z7814 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3672⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z5286 u103 103),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R Z1763 u106 106),Z5759,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u113 Z2719 113),Z4204⟩,⟨⟨Z1025,(R Z5457 u106 106),Z1025,Z1025⟩,⟨Z1968,Z5866,Z1968,Z1968⟩,Z2983,Z4416⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4623 u103 103) u106 106),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1360,Z5579,Z1360,Z1360⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z7394 u64 64) u128 128),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3455⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z5223,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u93 Z1533 93),(R Z5688 u106 106),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2527 49),Z3741⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5310,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u44 Z1823 44),(R (R Z5789 u103 103) u106 106),(R u44 Z1823 44),(R u44 Z1823 44)⟩,Z2778,Z4232⟩,⟨⟨Z1095,(R Z5483 u103 103),Z1095,Z1095⟩,⟨Z2003,Z6844,Z2003,Z2003⟩,Z3018,Z4458⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z4652 u106 106),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u92 Z1396 92),Z5602,(R u92 Z1396 92),(R u92 Z1396 92)⟩,⟨(R u45 Z2337 45),(R (R Z7644 u24 24) u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3536⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z5241,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1583 93),Z5714,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u49 Z2589 49),Z3830⟩,⟨⟨Z929,Z5377,Z929,Z929⟩,⟨Z1847,Z5810,Z1847,Z1847⟩,Z2831,(R Z4282 u103 103)⟩,⟨⟨Z1160,Z5511,Z1160,Z1160⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R (R (R Z7117 u24 24) u64 64) u88 88) u128 128),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,Z3047,Z4510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4556,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1255 29),Z5542,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2229,Z7249,Z2229,Z2229⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u72 Z286 72),Z4691,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u29 Z1469 29),(R Z5637 u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2412 109),Z7737,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3617⟩,⟨⟨(R Z562 u76 76),(R Z5270 u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5737 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2670,Z3882⟩,⟨⟨Z988,Z5440,Z988,Z988⟩,⟨Z1940,(R Z5842 u106 106),Z1940,Z1940⟩,(R Z2942 u125 125),Z4366⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4595 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1333 u28 28),(R Z5564 u103 103),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u44 (R u12 Z2251 12) 44),Z7353,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,Z3339⟩,⟨⟨(R u72 Z332 72),(R Z5201 u106 106),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5665 u106 106),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2512 113),(R (R Z7848 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3680⟩,⟨⟨(R Z750 u13 13),(R Z5292 u106 106),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1789,(R Z5766 u103 103),Z1789,Z1789⟩,(R u56 Z2736 56),Z4212⟩,⟨⟨(R u92 Z1035 92),Z5462,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1973,Z6756,Z1973,Z1973⟩,(R Z2993 u106 106),Z4430⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4628 u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1382 u28 28),Z5586,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2318 109),(R (R Z7508 u24 24) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3462⟩,⟨⟨(R u65 Z446 65),(R Z5227 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1554 29),Z5695,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2549 113),Z3762⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5322,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u44 Z1827 44),(R Z5794 u103 103),(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R Z2782 u120 120),Z4243⟩,⟨⟨(R Z1118 u24 24),(R Z5489 u106 106),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2035,(R (R Z6855 u64 64) u128 128),Z2035,Z2035⟩,Z3030,Z4474⟩⟩,⟨⟨⟨(R Z191 u76 76),(R Z4662 u106 106),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u92 Z1440 92),Z5608,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u109 Z2358 109),(R (R Z7652 u24 24) u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3564⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z5246,(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1593 93),(R Z5718 u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2603 113),Z3847⟩,⟨⟨Z933,Z5388,Z933,Z933⟩,⟨Z1860,(R (R Z5818 u103 103) u106 106),Z1860,Z1860⟩,(R (R Z2837 u103 103) u120 120),Z4296⟩,⟨⟨(R Z1170 u24 24),Z5521,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z2133 u106 106),(R (R Z7176 u24 24) u88 88),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u44 Z3055 44),Z4516⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4562 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1286 93),Z5549,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2234,(R (R Z7264 u64 64) u128 128),Z2234,Z2234⟩,Z3255⟩,⟨⟨Z300,Z4700,Z300,Z300⟩,⟨(R u29 Z1477 29),Z5644,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2435,(R (R Z7758 u64 64) u128 128),Z2435,Z2435⟩,Z3632⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z5276,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨Z1735,Z5742,Z1735,Z1735⟩,(R Z2677 u120 120),Z3886⟩,⟨⟨Z999,Z5448,Z999,Z999⟩,⟨Z1948,(R Z5850 u106 106),Z1948,Z1948⟩,Z2959,Z4381⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4603,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1342,(R Z5569 u106 106),Z1342,Z1342⟩,⟨(R u44 (R u12 Z2257 12) 44),Z7364,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,Z3372⟩,⟨⟨(R Z352 u103 103),Z5209,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1507 29),Z5675,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2516 113),Z3691⟩,⟨⟨(R Z776 u77 77),(R Z5297 u106 106),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R Z1813 u103 103),(R Z5771 u106 106),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u56 Z2749 56),Z4219⟩,⟨⟨Z1065,(R Z5466 u106 106),Z1065,Z1065⟩,⟨Z1981,(R (R Z6820 u24 24) u88 88),Z1981,Z1981⟩,(R Z2997 u106 106),(R Z4443 u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4640 u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u92 Z1388 92),(R Z5591 u106 106),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2329,(R (R Z7563 u64 64) u128 128),Z2329,Z2329⟩,Z3467⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z5233,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u29 Z1564 29),Z5701,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2553 113),Z3771⟩,⟨⟨Z895,Z5347,Z895,Z895⟩,⟨Z1831,(R Z5799 u106 106),Z1831,Z1831⟩,Z2787,Z4248⟩,⟨⟨Z1139,Z5494,Z1139,Z1139⟩,⟨(R u56 Z2042 56),(R (R Z6877 u64 64) u128 128),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3034,Z4490⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4667 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u92 Z1446 92),Z5616,(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R u45 Z2383 45),(R (R Z7662 u24 24) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3570⟩,⟨⟨(R u12 Z522 12),(R Z5251 u106 106),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5723,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,(R u113 Z2613 113),Z3861⟩,⟨⟨Z953,Z5403,Z953,Z953⟩,⟨Z1867,(R Z5823 u103 103),Z1867,Z1867⟩,(R u56 Z2846 56),Z4322⟩,⟨⟨Z1186,Z5526,Z1186,Z1186⟩,⟨Z2144,(R (R Z7215 u24 24) u88 88),Z2144,Z2144⟩,(R (R Z3099 u108 108) u128 128),(R Z4528 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4572,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1304,Z5554,Z1304,Z1304⟩,⟨(R Z2238 u108 108),(R (R Z7286 u64 64) u128 128),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z317,Z4707,Z317,Z317⟩,⟨(R u93 Z1486 93),Z5652,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R Z7786 u64 64) u128 128),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3639⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z5282,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R Z1759 u106 106),Z5750,(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R u49 Z2682 49),Z4195⟩,⟨⟨Z1018,Z5453,Z1018,Z1018⟩,⟨Z1960,Z5855,Z1960,Z1960⟩,Z2970,Z4402⟩⟩,⟨⟨⟨Z87,Z4616,Z87,Z87⟩,⟨(R u92 Z1347 92),Z5574,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u44 (R u12 Z2262 12) 44),(R (R Z7376 u64 64) u128 128),(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,Z3434⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z5216,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u93 Z1527 93),(R Z5681 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2521 113),Z3735⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z5302,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨Z1819,Z5780,Z1819,Z1819⟩,Z2768,(R Z4226 u106 106)⟩,⟨⟨(R u93 Z1082 93),(R Z5473 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1996,(R (R (R (R Z6828 u24 24) u64 64) u88 88) u128 128),Z1996,Z1996⟩,Z3006,Z4449⟩⟩,⟨⟨⟨Z141,(R Z4647 u103 103),Z141,Z141⟩,⟨(R u92 Z1392 92),Z5597,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R (R (R Z7577 u24 24) u64 64) u88 88) u128 128),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3527⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z5237,(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u29 Z1568 29),(R Z5709 u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2557 113),Z3823⟩,⟨⟨Z922,(R Z5366 u106 106),Z922,Z922⟩,⟨(R u44 Z1835 44),Z5804,(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R u56 Z2796 56),Z4258⟩,⟨⟨(R Z1145 u88 88),Z5500,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2067,(R (R Z7008 u64 64) u128 128),Z2067,Z2067⟩,Z3042,Z4496⟩⟩,⟨⟨⟨(R u14 Z255 14),(R Z4672 u106 106),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u92 Z1454 92),(R Z5626 u103 103),(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨(R u45 Z2393 45),(R (R (R (R Z7677 u24 24) u64 64) u88 88) u128 128),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3578⟩,⟨⟨Z554,Z5259,Z554,Z554⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R Z5727 u103 103),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,(R u113 Z2617 113),Z3874⟩,⟨⟨Z967,Z5411,Z967,Z967⟩,⟨(R u45 Z1873 45),(R Z5829 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u56 (R Z2863 u24 24) 56),Z4336⟩,⟨⟨Z1193,Z5531,Z1193,Z1193⟩,⟨Z2156,(R (R Z7230 u24 24) u88 88),Z2156,Z2156⟩,(R Z3183 u61 61),Z4535⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22180 ok22180)
