import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1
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
private def s33773 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391797) (lf 57349) (lf 57349)) (node (lf 127005875364007) (lf 7822203199355556839452) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728707) (lf 891802896575283236) (lf 1728707) (lf 1728707)) (node (lf 123709958095056) (lf 1153051256375050252) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1188989885655097348) (lf 3260777) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 91277957943850287122169870) (lf 139653010145376) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1679563) (lf 1130511270958104632) (lf 1679563) (lf 1679563)) (node (lf 16577781927) (lf 6789194542823244169252) (lf 16577781927) (lf 16577781927))) (node (node (lf 46732801155093) (lf 12080144436) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772796951) (lf 90170355646472) (lf 31339772796951) (lf 31339772796951)) (node (lf 1712333) (lf 140754334384208) (lf 1712333) (lf 1712333)) (node (lf 16309182643) (lf 1153052358302613552) (lf 16309182643) (lf 16309182643))) (node (node (lf 3825410057) (lf 1008918477656555596) (lf 3825410057) (lf 3825410057)) (node (lf 2056381) (lf 891797947900542990) (lf 2056381) (lf 2056381)) (node (lf 48934106505241) (lf 882796790993436680) (lf 48934106505241) (lf 48934106505241)) (node (lf 9445881521099197104318) (lf 9076861048134287851600) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1597575) (lf 3522875) (lf 1597575) (lf 1597575)) (node (lf 127555698294950) (lf 112161729380396) (lf 127555698294950) (lf 127555698294950)) (node (lf 8412670170696942895236) (lf 140754334023716) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876131) (lf 6789194534027151147028) (lf 1876131) (lf 1876131))) (node (node (lf 13758472331) (lf 3449251) (lf 13758472331) (lf 13758472331)) (node (lf 11879702701) (lf 9371954890327439704108) (lf 11879702701) (lf 11879702701)) (node (lf 100344827939109294114947084) (lf 891820488761327684) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 9076734923155465437220) (lf 1941613) (lf 1941613))) (node (node (lf 117110136316053) (lf 14362001475) (lf 117110136316053) (lf 117110136316053)) (node (lf 135801968320663) (lf 16845045768) (lf 135801968320663) (lf 135801968320663)) (node (lf 64327135158341) (lf 1130537662458789992) (lf 64327135158341) (lf 64327135158341)) (node (lf 13798732086116386390102) (lf 8781713129760258621496) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1269899) (lf 98966247473176) (lf 1269899) (lf 1269899)) (node (lf 532541) (lf 792718756500865044) (lf 532541) (lf 532541)) (node (lf 1810643) (lf 936849882931986440) (lf 1810643) (lf 1810643)) (node (lf 3514795) (lf 1153056760375722092) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630814725) (lf 3244363) (lf 4630814725) (lf 4630814725)) (node (lf 59926672416781) (lf 112162266251316) (lf 59926672416781) (lf 59926672416781)) (node (lf 1646665) (lf 1071947981182058534) (lf 1646665) (lf 1646665)) (node (lf 7852564517) (lf 8707610882799672016918) (lf 7852564517) (lf 7852564517))) (node (node (lf 1215997189164187654) (lf 3539327) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 12282388627) (lf 7896107282434980642868) (lf 12282388627) (lf 12282388627)) (node (lf 8117504253868195217548) (lf 140750642962500) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449927727) (lf 9076861025044543668262) (lf 7449927727) (lf 7449927727))) (node (node (lf 84023517546404981246148614) (lf 864786796906020910) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115288719541) (lf 698139315498287116) (lf 106115288719541) (lf 106115288719541)) (node (lf 121510330671253) (lf 1108016360619688046) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249001717) (lf 1044942872669519940) (lf 17249001717) (lf 17249001717))) (node (node (lf 319523) (lf 7379508360984463310872) (lf 319523) (lf 319523)) (node (lf 8523358271) (lf 1098963531162615828) (lf 8523358271) (lf 8523358271)) (node (lf 6510321741) (lf 1062958370958917640) (lf 6510321741) (lf 6510321741)) (lf 3162391))) (node (node (node (lf 2617434119) (lf 3342681) (lf 2617434119) (lf 2617434119)) (node (lf 8707655931444491223180) (lf 123158187999296) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729259970569) (lf 96767425839152) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274567) (lf 8707745990788493377558) (lf 7047274567) (lf 7047274567))) (node (node (lf 114361021612172) (lf 963877532842246168) (lf 114361021612172) (lf 114361021612172)) (node (lf 99517816152213) (lf 8265096213702441074752) (lf 99517816152213) (lf 99517816152213)) (node (lf 16040648847) (lf 140750777180230) (lf 16040648847) (lf 16040648847)) (node (lf 7449747505) (lf 8560181059691454447664) (lf 7449747505) (lf 7449747505))) (node (node (lf 1677910037) (lf 900827140072210486) (lf 1677910037) (lf 1677910037)) (node (lf 1581241) (lf 1130531059214909452) (lf 1581241) (lf 1581241)) (node (lf 118211661586583) (lf 747680004065902600) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089211) (lf 1062958370959065158) (lf 2089211) (lf 2089211))) (node (node (lf 15369412773) (lf 94568469331996) (lf 15369412773) (lf 15369412773)) (node (lf 141300197728441) (lf 1130531059885998102) (lf 141300197728441) (lf 141300197728441)) (node (lf 8523620447) (lf 1108015258624950280) (lf 8523620447) (lf 8523620447)) (lf 3309861)))) (node (node (node (node (lf 90119) (lf 3408183) (lf 90119) (lf 90119)) (node (lf 15637733541) (lf 8264952078723155656732) (lf 15637733541) (lf 15637733541)) (node (lf 97926090784102505085681668) (lf 90170356072484) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 140752589652176) (lf 1153022669206519822) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 2885804043) (lf 3375473) (lf 2885804043) (lf 2885804043)) (node (lf 131403384938639) (lf 8264952087519248678956) (lf 131403384938639) (lf 131403384938639)) (node (lf 1663115) (lf 101165472350264) (lf 1663115) (lf 1663115)) (node (lf 1621353597059760200) (lf 7305793448880598712356) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 83418980840616371656237060) (lf 12886237248) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 65424767508503) (lf 96767425511432) (lf 65424767508503) (lf 65424767508503)) (node (lf 123709085556937) (lf 138004547862616) (lf 123709085556937) (lf 123709085556937)) (node (lf 13724904574675183108148) (lf 1153029269094957112) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 101715094462613) (lf 963886881576763476) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056383) (lf 137998239465486) (lf 2056383) (lf 2056383)) (node (lf 53332287234073) (lf 140748628738056) (lf 53332287234073) (lf 53332287234073)) (node (lf 141304358772929) (lf 1062977062656868440) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1597587) (lf 3473729) (lf 1597587) (lf 1597587)) (node (lf 7181017131) (lf 139649520484396) (lf 7181017131) (lf 7181017131)) (node (lf 47833655336967) (lf 882796796832153638) (lf 47833655336967) (lf 47833655336967)) (node (lf 1990891) (lf 1153022669609173012) (lf 1990891) (lf 1990891))) (node (node (lf 11610988677) (lf 3391869) (lf 11610988677) (lf 11610988677)) (node (lf 1450159) (lf 7527091332868290822190) (lf 1450159) (lf 1450159)) (node (lf 130305886871749) (lf 107762542116932) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315497005) (lf 1153051257985663012) (lf 7315497005) (lf 7315497005))) (node (node (lf 117110136283269) (lf 17046986878) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076626847213796245654) (lf 129752774836232) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48933972254741) (lf 1071986461069115419) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880279) (lf 1153055657374416952) (lf 16577880279) (lf 16577880279))) (node (node (lf 121506572181645) (lf 112160387203096) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094009373) (lf 882790749048438804) (lf 4094009373) (lf 4094009373)) (node (lf 1827027) (lf 140749836845064) (lf 1827027) (lf 1827027)) (lf 3227913))) (node (node (node (lf 11074183301) (lf 3440973) (lf 11074183301) (lf 11074183301)) (node (lf 90673421238059478307651620) (lf 139650057355316) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 40136939708425) (lf 1107976778201088038) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241477) (lf 8560081966206000955414) (lf 15638241477) (lf 15638241477))) (node (node (lf 1171595) (lf 10939990040) (lf 1171595) (lf 1171595)) (node (lf 31339638579237) (lf 9371900851529957670964) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707854109071898083468) (lf 108862053744710) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203773485231) (lf 7305739412282139934768) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 100615582834823) (lf 918841538044854318) (lf 100615582834823) (lf 100615582834823)) (node (lf 106115288719513) (lf 747682759690207244) (lf 106115288719513) (lf 106115288719513)) (node (lf 1098999269653364884) (lf 1130538762775740532) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17249001657) (lf 1107993268392230980) (lf 17249001657) (lf 17249001657))) (node (node (lf 1400995) (lf 7379562404179991855128) (lf 1400995) (lf 1400995)) (node (lf 12953575607) (lf 738675561106538518) (lf 12953575607) (lf 12953575607)) (node (lf 761941) (lf 114355115524104) (lf 761941) (lf 761941)) (lf 3391773))) (node (node (node (lf 11208351879) (lf 3473755) (lf 11208351879) (lf 11208351879)) (node (lf 1433647) (lf 117661166649416) (lf 1433647) (lf 1433647)) (node (lf 57730333745161) (lf 1062946276330831899) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449927719) (lf 8707800033984021921814) (lf 7449927719) (lf 7449927719))) (node (node (lf 1543675923) (lf 13087506460) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025301) (lf 8265096220299510841420) (lf 134702591025301) (lf 134702591025301)) (node (lf 1071971074081079438) (lf 138002668650576) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 7047094321) (lf 8707800048277673082928) (lf 7047094321) (lf 7047094321))) (node (node (lf 1677910025) (lf 918839888039215168) (lf 1677910025) (lf 1677910025)) (node (lf 499763) (lf 1130534357749841932) (lf 499763) (lf 499763)) (node (lf 135804116066455) (lf 891795194289242120) (lf 135804116066455) (lf 135804116066455)) (node (lf 208914994790460) (lf 8707908146763358076998) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 8412526040113556504708) (lf 105563585773596) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620231151800) (lf 1130537656955863062) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 17114603743) (lf 1152999579327774732) (lf 17114603743) (lf 17114603743)) (lf 3227943)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211577) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416589989) (lf 8265060165114212745244) (lf 12416589989) (lf 12416589989)) (node (lf 112713432342661) (lf 1062939682415673380) (lf 112713432342661) (lf 112713432342661)) (node (lf 942183) (lf 140747018534926) (lf 942183) (lf 942183))) (node (node (lf 1155085) (lf 3195253) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715651726) (lf 7527172396562072010796) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928551710733) (lf 1062950677531951160) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449976939) (lf 7674737337554715590692) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516339626131) (lf 13422362691) (lf 99516339626131) (lf 99516339626131)) (node (lf 93694038668630720082395158) (lf 107762541953032) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5839167571) (lf 138005219033176) (lf 5839167571) (lf 5839167571)) (node (lf 16443547861) (lf 8560226100085774745656) (lf 16443547861) (lf 16443547861))) (node (node (lf 101165338640532) (lf 1144030866671910996) (lf 101165338640532) (lf 101165338640532)) (node (lf 1400987) (lf 1071941932995690510) (lf 1400987) (lf 1400987)) (node (lf 778333) (lf 936845484885409800) (lf 778333) (lf 778333)) (node (lf 3195139) (lf 140753461166168) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409359877) (lf 3195205) (lf 1409359877) (lf 1409359877)) (node (lf 11611234443) (lf 109962840309806) (lf 11611234443) (lf 11611234443)) (node (lf 98531217821732469624815622) (lf 936839992360697894) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876069) (lf 936830092259754004) (lf 1876069) (lf 1876069))) (node (node (lf 13758734477) (lf 3506557) (lf 13758734477) (lf 13758734477)) (node (lf 12953460909) (lf 9371846805035894243374) (lf 12953460909) (lf 12953460909)) (node (lf 114912724033677) (lf 1062957274601717828) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307833233612) (lf 882796792335859750) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 7822230218758660702340) (lf 819749701120606252) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737953558581) (lf 134150821412872) (lf 35737953558581) (lf 35737953558581)) (node (lf 102762974726248130400632900) (lf 1130537662727225452) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114783927) (lf 8707755023276515573828) (lf 17114783927) (lf 17114783927))) (node (node (lf 990895282651873420) (lf 139648178307096) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953559213) (lf 85222083985428) (lf 12953559213) (lf 12953559213)) (node (lf 1728715) (lf 1044942872669356040) (lf 1728715) (lf 1728715)) (lf 3178765))) (node (node (node (lf 1105927) (lf 3178833) (lf 1105927) (lf 1105927)) (node (lf 130303739125925) (lf 116560447045686) (lf 130303739125925) (lf 130303739125925)) (node (lf 57730333745223) (lf 828759098861748272) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676901) (lf 1153018271696814102) (lf 15906676901) (lf 15906676901))) (node (node (lf 11745222795) (lf 878300893584719896) (lf 11745222795) (lf 11745222795)) (node (lf 31339638464533) (lf 9371846809433940754486) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027382927) (lf 1062958374113345606) (lf 14027382927) (lf 14027382927)) (node (lf 16040911023) (lf 9076626843361478115376) (lf 16040911023) (lf 16040911023))) (node (node (lf 118209782145159) (lf 819754099167117364) (lf 118209782145159) (lf 118209782145159)) (node (lf 12416639129) (lf 1130504670935449612) (lf 12416639129) (lf 12416639129)) (node (lf 65426915254343) (lf 76971719622664) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443580601) (lf 9076861041537218084932) (lf 16443580601) (lf 16443580601))) (node (node (lf 10773132750418740527108) (lf 9371810764144247308312) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 17114325175) (lf 1130500273559961622) (lf 17114325175) (lf 17114325175)) (node (lf 761885) (lf 127550328864776) (lf 761885) (lf 761885)) (lf 3178785))) (node (node (node (lf 13356032135) (lf 3408225) (lf 13356032135) (lf 13356032135)) (node (lf 61026184060943) (lf 117661435084876) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107132035269) (lf 1130534360165761072) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040927463) (lf 8707908120375079010326) (lf 16040927463) (lf 16040927463))) (node (node (lf 12013723795) (lf 900827138327379996) (lf 12013723795) (lf 12013723795)) (node (lf 6936804533563976614036) (lf 138005084799003) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1712209) (lf 1062963871671484496) (lf 1712209) (lf 1712209)) (node (lf 1657385142991847472) (lf 1062946276331159600) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 48929945346057) (lf 963877535526600768) (lf 48929945346057) (lf 48929945346057)) (node (lf 516139) (lf 140754333827084) (lf 516139) (lf 516139)) (node (lf 1108003719927611542) (lf 1071939182068416520) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2089087) (lf 1153055658313941062) (lf 2089087) (lf 2089087))) (node (node (lf 10847144907794593103878) (lf 117658213859356) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1597507) (lf 747687708499165220) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 7674584201973245181964) (lf 1843297) (lf 1843297)) (lf 3162411)))) (node (node (node (node (lf 1597573) (lf 3326265) (lf 1597573) (lf 1597573)) (node (lf 101166882275492) (lf 98967589650476) (lf 101166882275492) (lf 101166882275492)) (node (lf 125907840311429) (lf 1098968479434702884) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892581) (lf 8707538824106122330132) (lf 1892581) (lf 1892581))) (node (node (lf 9887797112474035109892) (lf 3211639) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 35737416622125) (lf 7822338316140471222316) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928820162573) (lf 1130537659237564472) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 8560226089090658467876) (lf 15906726059) (lf 15906726059))) (node (node (lf 99516339658901) (lf 13691805772) (lf 99516339658901) (lf 99516339658901)) (node (lf 135802102669479) (lf 114359611817992) (lf 135802102669479) (lf 135802102669479)) (node (lf 16309215443) (lf 1130533264412213352) (lf 16309215443) (lf 16309215443)) (node (lf 1103514964915290292) (lf 1062950674377670712) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 237595) (lf 7084252369413516525592) (lf 237595) (lf 237595)) (node (lf 1548349) (lf 140754333843470) (lf 1548349) (lf 1548349)) (node (lf 778315) (lf 1071953475719790600) (lf 778315) (lf 778315)) (node (lf 3350935) (lf 1153051262549065832) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3227975) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 123156980039726) (lf 1417261) (lf 1417261)) (node (lf 118210990497927) (lf 1044926383417786406) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047258149) (lf 1153055654958497812) (lf 7047258149) (lf 7047258149))) (node (node (lf 112711552966797) (lf 3408255) (lf 112711552966797) (lf 112711552966797)) (node (lf 3691405331) (lf 9371954891426951331886) (lf 3691405331) (lf 3691405331)) (node (lf 130306960629957) (lf 1098986071620747332) (lf 130306960629957) (lf 130306960629957)) (node (lf 1067481769849749676) (lf 1153030367398641702) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 47832447000599) (lf 918841537910636588) (lf 47832447000599) (lf 47832447000599)) (node (lf 1405158271937331252) (lf 17180090376) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 102762974726248130400518164) (lf 140753326931995) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140204310421687) (lf 936856480538820676) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 6510092317) (lf 8264916047727113371672) (lf 6510092317) (lf 6510092317)) (node (lf 12684992669) (lf 1062934734143586324) (lf 12684992669) (lf 12684992669)) (node (lf 1663131) (lf 140750642249736) (lf 1663131) (lf 1663131)) (lf 3162383))) (node (node (node (lf 4764803079) (lf 3359063) (lf 4764803079) (lf 4764803079)) (node (lf 130304812884133) (lf 109964048269376) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729796874309) (lf 891809493645049904) (lf 57729796874309) (lf 57729796874309)) (node (lf 9003074085041038983332) (lf 8707691947592964833302) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 14027202703) (lf 900809545872900120) (lf 14027202703) (lf 14027202703)) (node (lf 93089501971846011145191444) (lf 8265042170506912530496) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 13624729743) (lf 1098987171132375110) (lf 13624729743) (lf 13624729743)) (node (lf 7449976913) (lf 882802289893998640) (lf 7449976913) (lf 7449976913))) (node (node (lf 7896026202252887867526) (lf 918841538447507508) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416622745) (lf 936833944040112140) (lf 12416622745) (lf 12416622745)) (node (lf 65426780905495) (lf 792714901499052040) (lf 65426780905495) (lf 65426780905495)) (node (lf 140753999134904) (lf 936857580050448454) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 12148121765) (lf 7822338305145354944536) (lf 12148121765) (lf 12148121765)) (node (lf 35738222010417) (lf 891797948437413910) (lf 35738222010417) (lf 35738222010417)) (node (lf 14832804045) (lf 135247849783304) (lf 14832804045) (lf 14832804045)) (lf 3178789))) (node (node (node (lf 9740205143286557491204) (lf 3195235) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 61027123585063) (lf 123159530176596) (lf 61027123585063) (lf 61027123585063)) (node (lf 127557309112518) (lf 1130538758212337712) (lf 127557309112518) (lf 127557309112518)) (node (lf 16577847527) (lf 1153051257046138902) (lf 16577847527) (lf 16577847527))) (node (node (lf 46731190509587) (lf 13087637548) (lf 46731190509587) (lf 46731190509587)) (node (lf 9002857884217955877012) (lf 137998238859272) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510223433) (lf 1098992668690514000) (lf 6510223433) (lf 6510223433)) (node (lf 7986896947) (lf 1153049059767681072) (lf 7986896947) (lf 7986896947))) (node (node (lf 5972893717) (lf 963880284506996808) (lf 5972893717) (lf 5972893717)) (node (lf 1564861) (lf 747682759824424974) (lf 1564861) (lf 1564861)) (node (lf 48934106603593) (lf 936838887815544840) (lf 48934106603593) (lf 48934106603593)) (node (lf 1720444884026638398) (lf 140751447720016) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 15503581351) (lf 8264916049926136627228) (lf 15503581351) (lf 15503581351)) (node (lf 680003) (lf 828752501791981604) (lf 680003) (lf 680003)) (node (lf 12986944728738600517712) (lf 1153030365653811212) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3506477))))) (node (node (node (node (node (lf 90117) (lf 3424565) (lf 90117) (lf 90117)) (node (lf 8486322024707295297670) (lf 7895990175650529263644) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1613893) (lf 1130512369127571492) (lf 1613893) (lf 1613893)) (node (lf 140752589668572) (lf 1153055654421626892) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 1138699) (lf 3309929) (lf 1138699) (lf 1138699)) (node (lf 97318524477583) (lf 8264925065921484406828) (lf 97318524477583) (lf 97318524477583)) (node (lf 15772262603) (lf 891813891691561016) (lf 15772262603) (lf 15772262603)) (node (lf 15503777959) (lf 7674638258362913259556) (lf 15503777959) (lf 15503777959))) (node (node (lf 46732801187861) (lf 12215148598) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424767508531) (lf 137999715434504) (lf 65424767508531) (lf 65424767508531)) (node (lf 15101206729) (lf 127553751547992) (lf 15101206729) (lf 15101206729)) (node (lf 9224480056519836713138) (lf 7305793459875714990136) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5972893705) (lf 1008918473160097859) (lf 5972893705) (lf 5972893705)) (node (lf 1564851) (lf 1130512367651176462) (lf 1564851) (lf 1564851)) (node (lf 53332287332425) (lf 891803990382395400) (lf 53332287332425) (lf 53332287332425)) (node (lf 9408965512754617893054) (lf 1153051260938453072) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1204363) (lf 3350935) (lf 1204363) (lf 1204363)) (node (lf 127555698294948) (lf 116559775957036) (lf 127555698294948) (lf 127555698294948)) (node (lf 8412670172895966150788) (lf 792724804284579878) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925351) (lf 792714904183635988) (lf 1925351) (lf 1925351))) (node (node (lf 95118293049483) (lf 3187075) (lf 95118293049483) (lf 95118293049483)) (node (lf 106114751783085) (lf 7822230230848925761582) (lf 106114751783085) (lf 106114751783085)) (node (lf 100344827939107644646129676) (lf 1130512371275055172) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315742765) (lf 1153035864822644772) (lf 7315742765) (lf 7315742765))) (node (node (lf 99516339626117) (lf 15033720928) (lf 99516339626117) (lf 99516339626117)) (node (lf 7010591510958326464662) (lf 127553751547912) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 46734814781461) (lf 1108013062084804712) (lf 46734814781461) (lf 46734814781461)) (node (lf 13798732086116386390070) (lf 9076861034940148318264) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1286173) (lf 100065759117336) (lf 1286173) (lf 1286173)) (node (lf 4094074925) (lf 1130500273425743892) (lf 4094074925) (lf 4094074925)) (node (lf 1810635) (lf 101160975794184) (lf 1810635) (lf 1810635)) (lf 3547567))) (node (node (node (lf 10000375941) (lf 3342667) (lf 10000375941) (lf 10000375941)) (node (lf 33538124849165) (lf 116560312827956) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535120453701) (lf 1130534359494672422) (lf 44535120453701) (lf 44535120453701)) (node (lf 6778560549) (lf 1153012774138593302) (lf 6778560549) (lf 6778560549))) (node (node (lf 148437156880394) (lf 107212852977692) (lf 148437156880394) (lf 148437156880394)) (node (lf 16308953267) (lf 7822338320538517733428) (lf 16308953267) (lf 16308953267)) (node (lf 8707800064226900869260) (lf 140754334285892) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735087) (lf 1153051258119880742) (lf 8523735087) (lf 8523735087))) (node (node (lf 10256777044238889312262) (lf 900815593925050414) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 101717107974297) (lf 1130484879725854732) (lf 101717107974297) (lf 101717107974297)) (node (lf 134704470204565) (lf 1130538762373087342) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577896681) (lf 1062957271447437380) (lf 16577896681) (lf 16577896681))) (node (node (lf 352291) (lf 7822230218754297856024) (lf 352291) (lf 352291)) (node (lf 4228309039) (lf 1130538756333289492) (lf 4228309039) (lf 4228309039)) (node (lf 794717) (lf 1098987168514752520) (lf 794717) (lf 794717)) (lf 3277079))) (node (node (node (lf 4764917767) (lf 3359067) (lf 4764917767) (lf 4764917767)) (node (lf 8707709976289488486540) (lf 139650862661696) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57730333810761) (lf 138000521166896) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047274535) (lf 1153029266813255702) (lf 7047274535) (lf 7047274535))) (node (node (lf 114361021612172) (lf 1008895936929988632) (lf 114361021612172) (lf 114361021612172)) (node (lf 103916265447589) (lf 8265105220901695832128) (lf 103916265447589) (lf 103916265447589)) (node (lf 16040845455) (lf 140754334302278) (lf 16040845455) (lf 16040845455)) (node (lf 7315726417) (lf 1153030368069730352) (lf 7315726417) (lf 7315726417))) (node (node (lf 13745439023113) (lf 918841538581725238) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526425) (lf 1062934733606715404) (lf 12953526425) (lf 12953526425)) (node (lf 135804653068487) (lf 792716001010696200) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056435) (lf 1098987168514900038) (lf 2056435) (lf 2056435))) (node (node (lf 15369281669) (lf 95667980976156) (lf 15369281669) (lf 15369281669)) (node (lf 141300197695665) (lf 1062934734277804054) (lf 141300197695665) (lf 141300197695665)) (node (lf 8523604055) (lf 140753326931976) (lf 8523604055) (lf 8523604055)) (lf 3326245)))) (node (node (node (node (lf 155655) (lf 3424567) (lf 155655) (lf 155655)) (node (lf 12416589991) (lf 8264961085922410414108) (lf 12416589991) (lf 12416589991)) (node (lf 97926681079912863791333380) (lf 137999715860516) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843877) (lf 1153029266276384782) (lf 843877) (lf 843877))) (node (node (lf 9597722763) (lf 3408241) (lf 9597722763) (lf 9597722763)) (node (lf 7010555477762724118670) (lf 8264961094718503436332) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1679437) (lf 138001058037816) (lf 1679437) (lf 1679437)) (node (lf 1908967) (lf 7674728330355460833316) (lf 1908967) (lf 1908967))) (node (node (lf 86321931657363) (lf 12885450816) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424633258023) (lf 138000520839176) (lf 65424633258023) (lf 65424633258023)) (node (lf 14027432137) (lf 130852286480472) (lf 14027432137) (lf 14027432137)) (node (lf 16443662549) (lf 891813887195267128) (lf 16443662549) (lf 16443662549))) (node (node (lf 101165338640532) (lf 1008922875703066708) (lf 101165338640532) (lf 101165338640532)) (node (lf 1466539) (lf 1044920335231418382) (lf 1466539) (lf 1466539)) (node (lf 12691760790363645214744) (lf 828759092217905160) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17248821441) (lf 1099008059235991640) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 7158066364012550996100) (lf 3522881) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7181033515) (lf 98967723868206) (lf 7181033515) (lf 7181033515)) (node (lf 12027736550504451858498) (lf 1130511269750145062) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1925315) (lf 882786896731209748) (lf 1925315) (lf 1925315))) (node (node (lf 13758472325) (lf 3416479) (lf 13758472325) (lf 13758472325)) (node (lf 12953460911) (lf 7896026214343152943150) (lf 12953460911) (lf 12953460911)) (node (lf 112713566560397) (lf 138001863344196) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315497005) (lf 8707655927592038826022) (lf 7315497005) (lf 7315497005))) (node (node (lf 6641530511650192507012) (lf 17046683715) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076653869361651826838) (lf 138004547862536) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327403610133) (lf 1071986464089030764) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577880247) (lf 7674737355146901635140) (lf 16577880247) (lf 16577880247))) (node (node (lf 846763051944411276) (lf 116558433779736) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 499757) (lf 891797948303196180) (lf 499757) (lf 499757)) (node (lf 1827019) (lf 891820483057057800) (lf 1827019) (lf 1827019)) (lf 3260681))) (node (node (node (lf 13221666949) (lf 3457357) (lf 13221666949) (lf 13221666949)) (node (lf 90673421184014633310388236) (lf 105565330604086) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 48933703852103) (lf 1130538757541249062) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638241445) (lf 8707655918795945803798) (lf 15638241445) (lf 15638241445))) (node (node (lf 11745222791) (lf 10201096216) (lf 11745222791) (lf 11745222791)) (node (lf 31339638579221) (lf 9371954894725486215220) (lf 31339638579221) (lf 31339638579221)) (node (lf 16040730827) (lf 138001997561926) (lf 16040730827) (lf 16040730827)) (node (lf 16040943791) (lf 828759094365454384) (lf 16040943791) (lf 16040943791))) (node (node (lf 118207768879239) (lf 954870335063883822) (lf 118207768879239) (lf 118207768879239)) (node (lf 12953526455) (lf 1130494775330652172) (lf 12953526455) (lf 12953526455)) (node (lf 1098995421161226388) (lf 140753864188020) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577798329) (lf 140750642413636) (lf 16577798329) (lf 16577798329))) (node (node (lf 1466531) (lf 7822284261949826400280) (lf 1466531) (lf 1466531)) (node (lf 12953575599) (lf 747682760361295894) (lf 12953575599) (lf 12953575599)) (node (lf 6241820701) (lf 1044949469739221000) (lf 6241820701) (lf 6241820701)) (lf 3473693))) (node (node (node (lf 13355835527) (lf 3490139) (lf 13355835527) (lf 13355835527)) (node (lf 26941189349415) (lf 123158724870216) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912455614661) (lf 1062946279485440048) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986798663) (lf 1153035863883120662) (lf 7986798663) (lf 7986798663))) (node (node (lf 10134659219) (lf 783715955829489692) (lf 10134659219) (lf 10134659219)) (node (lf 103915996881045) (lf 8265105231896812109908) (lf 103915996881045) (lf 103915996881045)) (node (lf 1071978771065159822) (lf 1044949473161969744) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1657385143260479568) (lf 8781587024572645507120) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 3825410071) (lf 918839882200670272) (lf 3825410071) (lf 3825410071)) (node (lf 499755) (lf 1130537656284774412) (lf 499755) (lf 499755)) (node (lf 1108007568553951430) (lf 936831191234035720) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 208914994659388) (lf 9076861042636729712710) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 1368103) (lf 109961632350236) (lf 1368103) (lf 1368103)) (node (lf 1153027620231151792) (lf 1130538756467507222) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1827031) (lf 1153002877862707212) (lf 1827031) (lf 1827031)) (lf 3260711)))) (node (node (node (node (lf 1106053) (lf 3227961) (lf 1106053) (lf 1106053)) (node (lf 15637815461) (lf 8265096193911231774748) (lf 15637815461) (lf 15637815461)) (node (lf 117111478853765) (lf 1130533259848810532) (lf 117111478853765) (lf 117111478853765)) (node (lf 843843) (lf 9076861011850404134926) (lf 843843) (lf 843843))) (node (node (lf 42334217674757) (lf 3277173) (lf 42334217674757) (lf 42334217674757)) (node (lf 8781505959783715618958) (lf 7822320301741961707564) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 51132727140421) (lf 1130533261190987832) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315742795) (lf 891802892078989348) (lf 7315742795) (lf 7315742795))) (node (node (lf 117108525670547) (lf 13423370312) (lf 117108525670547) (lf 117108525670547)) (node (lf 93696104730989123407855638) (lf 138001863180296) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430150867) (lf 17181139032) (lf 14430150867) (lf 14430150867)) (node (lf 16443547829) (lf 8707800052675719594040) (lf 16443547829) (lf 16443547829))) (node (node (lf 12349284502) (lf 1008923977362178134) (lf 12349284502) (lf 12349284502)) (node (lf 2056363) (lf 1130534357884059662) (lf 2056363) (lf 2056363)) (node (lf 761931) (lf 96762929217544) (lf 761931) (lf 761931)) (node (lf 3219847) (lf 140753863868504) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483101701) (lf 3293509) (lf 2483101701) (lf 2483101701)) (node (lf 15772000427) (lf 112161863598126) (lf 15772000427) (lf 15772000427)) (node (lf 12027736550504384708614) (lf 1130517866820010022) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315726437) (lf 1153035863748902932) (lf 7315726437) (lf 7315726437))) (node (node (lf 95118293049477) (lf 3539325) (lf 95118293049477) (lf 95118293049477)) (node (lf 1581233) (lf 8265060175009817395246) (lf 1581233) (lf 1581233)) (node (lf 130306960662733) (lf 1130533261996294212) (lf 130306960662733) (lf 130306960662733)) (node (lf 130307833233580) (lf 8707745999584586399782) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 7822230220957683957892) (lf 864785697394393132) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339772813337) (lf 138005084798984) (lf 31339772813337) (lf 31339772813337)) (node (lf 102762089264516544363790356) (lf 1108015258624950299) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577781975) (lf 9002902928456405270596) (lf 16577781975) (lf 16577781975))) (node (node (lf 8117414155484147122316) (lf 6641602569237720039448) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559197) (lf 137998642118676) (lf 12953559197) (lf 12953559197)) (node (lf 2056403) (lf 1062957271447273480) (lf 2056403) (lf 2056403)) (lf 3195149))) (node (node (node (lf 1006706695) (lf 3244369) (lf 1006706695) (lf 1006706695)) (node (lf 97318390243469) (lf 117659958689846) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933166964745) (lf 1130504673351368752) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443547845) (lf 7305739397988488773654) (lf 16443547845) (lf 16443547845))) (node (node (lf 11745222791) (lf 819744752580083736) (lf 11745222791) (lf 11745222791)) (node (lf 64325255864357) (lf 9371864823832450269238) (lf 64325255864357) (lf 64325255864357)) (node (lf 14966988943) (lf 1130533262130511942) (lf 14966988943) (lf 14966988943)) (node (lf 17114718383) (lf 1153022671488221232) (lf 17114718383) (lf 17114718383))) (node (node (lf 819738705199775878) (lf 878307492533633076) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12953526453) (lf 882790748511567884) (lf 12953526453) (lf 12953526453)) (node (lf 48934106488855) (lf 140746883694600) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248886969) (lf 1153051260133146692) (lf 17248886969) (lf 17248886969))) (node (node (lf 10773348927599370608674) (lf 7896107267041817853976) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 17114325167) (lf 1130504671606538262) (lf 17114325167) (lf 17114325167)) (node (lf 15101305045) (lf 129749620555784) (lf 15101305045) (lf 15101305045)) (lf 3211553))) (node (node (node (lf 891803995751956615) (lf 3473761) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 25841409253391) (lf 123158993305676) (lf 25841409253391) (lf 25841409253391)) (node (lf 114362699792580) (lf 1098975076504469552) (lf 114362699792580) (lf 114362699792580)) (node (lf 16577798375) (lf 1153049058022850582) (lf 16577798375) (lf 16577798375))) (node (node (lf 14161207443) (lf 1008895937198424092) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 138005219033115) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53331750395977) (lf 1130533262801600592) (lf 53331750395977) (lf 53331750395977)) (node (lf 1657384043480219696) (lf 140749300236336) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 48932092846103) (lf 1008911880586788928) (lf 48932092846103) (lf 48932092846103)) (node (lf 516123) (lf 1130484879860072462) (lf 516123) (lf 516123)) (node (lf 1108007568553853078) (lf 140747554865160) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1720444884563640414) (lf 1044949469739286608) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10847144912192639614982) (lf 123155772080156) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 565315) (lf 1130494776941264932) (lf 565315) (lf 565315)) (node (lf 6510338137) (lf 1153011673955860492) (lf 6510338137) (lf 6510338137)) (lf 3375405)))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 1138823) (lf 1138823)) (node (lf 1044936280432230564) (lf 100067101294636) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 8412670172896167502018) (lf 1130537657895387172) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925349) (lf 7674584206371291693076) (lf 1925349) (lf 1925349))) (node (node (lf 9887797121270128132100) (lf 3252619) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3288719405) (lf 8265060173910305767468) (lf 3288719405) (lf 3288719405)) (node (lf 59928551661581) (lf 1130538758749208632) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 8707800041680603316260) (lf 16040943819) (lf 16040943819))) (node (node (lf 117108525703317) (lf 14228414548) (lf 117108525703317) (lf 117108525703317)) (node (lf 135802102669463) (lf 138002668584968) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430134419) (lf 1071984265065775208) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 140749837107256) (lf 2023543) (lf 2023543))) (node (node (lf 221195) (lf 8264843990133075312664) (lf 221195) (lf 221195)) (node (lf 4362575925) (lf 738675560972320788) (lf 4362575925) (lf 4362575925)) (node (lf 778267) (lf 140749299908616) (lf 778267) (lf 778267)) (node (lf 3416479) (lf 9076870070726705397868) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630618117) (lf 3260743) (lf 4630618117) (lf 4630618117)) (node (lf 24741897609229) (lf 139649654702126) (lf 24741897609229) (lf 24741897609229)) (node (lf 15503909063) (lf 1130531060959739942) (lf 15503909063) (lf 15503909063)) (node (lf 7315693637) (lf 7674584207470803320854) (lf 7315693637) (lf 7315693637))) (node (node (lf 7527046286980775231620) (lf 3441023) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12282405043) (lf 7379517383576880857140) (lf 12282405043) (lf 12282405043)) (node (lf 121509793800333) (lf 1130537660042870852) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307430383788) (lf 1153035864956862502) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 10256632912558071889926) (lf 954870334929666092) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1405154423445291032) (lf 17181138952) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 134704470319301) (lf 140754334613612) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204310323383) (lf 8560226106682844512324) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 6510092313) (lf 6641611576436974796824) (lf 6510092313) (lf 6510092313)) (node (lf 1564735) (lf 1130533258775068692) (lf 1564735) (lf 1564735)) (node (lf 9224371956932425629850) (lf 936857579513495560) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3244303))) (node (node (node (lf 1543626759) (lf 3424599) (lf 1543626759) (lf 1543626759)) (node (lf 130303739076749) (lf 112163071557696) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535120437257) (lf 1130512369932877872) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 8781478923887937257494) (lf 1892455) (lf 1892455))) (node (node (lf 14027202701) (lf 918817891968114712) (lf 14027202701) (lf 14027202701)) (node (lf 93091568025198314593337364) (lf 9371846814931498893376) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16040681615) (lf 1130537660177088582) (lf 16040681615) (lf 16040681615)) (node (lf 7449976881) (lf 8707746005082144538672) (lf 7449976881) (lf 7449976881))) (node (node (lf 963870386017198214) (lf 1008905279020490804) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1515701) (lf 1130517865075179532) (lf 1515701) (lf 1515701)) (node (lf 103366625961301253300994070) (lf 828743699054886920) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 135256306679992) (lf 8560226107782356140102) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 11611185285) (lf 8265096191712208519192) (lf 11611185285) (lf 11611185285)) (node (lf 4362575929) (lf 1130512368188047382) (lf 4362575929) (lf 4362575929)) (node (lf 14832803997) (lf 17180590088) (lf 14832803997) (lf 14832803997)) (lf 3195173))) (node (node (node (lf 1188989884648439812) (lf 3228003) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 61026049777679) (lf 139652204838996) (lf 61026049777679) (lf 61026049777679)) (node (lf 127557309112516) (lf 140749300785200) (lf 127557309112516) (lf 127557309112516)) (node (lf 16040911047) (lf 1153052356557783062) (lf 16040911047) (lf 16040911047))) (node (node (lf 46732801122323) (lf 11678277678) (lf 46732801122323) (lf 46732801122323)) (node (lf 9002857885867424645268) (lf 85222083428360) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1513262256791060552) (lf 1130537660848177232) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16577896691) (lf 8781713125362212110384) (lf 16577896691) (lf 16577896691))) (node (node (lf 31337759285257) (lf 1144024269602144328) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548467) (lf 792718756098211854) (lf 1548467) (lf 1548467)) (node (lf 48934106603545) (lf 90165859352584) (lf 48934106603545) (lf 48934106603545)) (node (lf 141304358953199) (lf 8707908152260916215888) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 12282290311) (lf 6715398554930970476572) (lf 12282290311) (lf 12282290311)) (node (lf 1614019) (lf 1130504672546062372) (lf 1614019) (lf 1614019)) (node (lf 141302345490641) (lf 936825694213242892) (lf 141302345490641) (lf 141302345490641)) (lf 3359023))))) (node (node (node (node (node (lf 155653) (lf 3506485) (lf 155653) (lf 155653)) (node (lf 11879637157) (lf 8264925057125391384604) (lf 11879637157) (lf 11879637157)) (node (lf 46734412161093) (lf 936838892849070116) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214564942032) (lf 7674584203072756809742) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1006739467) (lf 3342697) (lf 1006739467) (lf 1006739467)) (node (lf 131403519221927) (lf 7379508371979579588652) (lf 131403519221927) (lf 131403519221927)) (node (lf 13758980235) (lf 1130512370469748792) (lf 13758980235) (lf 13758980235)) (node (lf 9076870068535266164902) (lf 7674674287159932289060) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 83418980840616371656237074) (lf 12214362166) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 31339772698647) (lf 91269867290632) (lf 31339772698647) (lf 31339772698647)) (node (lf 1712329) (lf 138004279394392) (lf 1712329) (lf 1712329)) (node (lf 2007157) (lf 882806687940509752) (lf 2007157) (lf 2007157))) (node (node (lf 5973155865) (lf 1008918479804039244) (lf 5973155865) (lf 5973155865)) (node (lf 1564843) (lf 936833944174329870) (lf 1564843) (lf 1564843)) (node (lf 53332287332377) (lf 91265370996744) (lf 53332287332377) (lf 53332287332377)) (node (lf 17249067233) (lf 1153052360450097232) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1335435) (lf 3375425) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 117659287601196) (lf 1400875) (lf 1400875)) (node (lf 1630279) (lf 1130500274633703462) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 8707655917696434176020) (lf 1892547) (lf 1892547))) (node (node (lf 112711552835723) (lf 3219847) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879702701) (lf 8264952088618760306734) (lf 11879702701) (lf 11879702701)) (node (lf 100344827939109294114897932) (lf 936856485035114564) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 893005) (lf 140748494929956) (lf 893005) (lf 893005))) (node (node (lf 117108525670533) (lf 15033172035) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651925158) (lf 138004279394312) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133264076869) (lf 1130538761970434152) (lf 51133264076869) (lf 51133264076869)) (node (lf 13798700558169410289718) (lf 1153051259327840312) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1946329101) (lf 105563317338136) (lf 1946329101) (lf 1946329101)) (node (lf 4094074909) (lf 828747553519894548) (lf 4094074909) (lf 4094074909)) (node (lf 2056413) (lf 1062950674377408520) (lf 2056413) (lf 2056413)) (lf 3178761))) (node (node (node (lf 11074117765) (lf 3375437) (lf 11074117765) (lf 11074117765)) (node (lf 59926403915789) (lf 117659824472116) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933166964805) (lf 1098969578946330662) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906709733) (lf 6789194535126662774806) (lf 15906709733) (lf 15906709733))) (node (node (lf 148437156880390) (lf 107214463729699) (lf 148437156880390) (lf 148437156880390)) (node (lf 8929043885775664726162) (lf 8265060178308352278580) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854109071898132620) (lf 936857584546742342) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826438324271) (lf 1153055656166457382) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 100615582834835) (lf 900827139535339566) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416639157) (lf 698140415009931276) (lf 12416639157) (lf 12416639157)) (node (lf 1098999269653364932) (lf 140753461534830) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577896633) (lf 1071964470836396100) (lf 16577896633) (lf 16577896633))) (node (node (lf 1351843) (lf 8264952076524132401176) (lf 1351843) (lf 1351843)) (node (lf 8523341879) (lf 140747891441684) (lf 8523341879) (lf 8523341879)) (node (lf 6510321693) (lf 1107994367903711240) (lf 6510321693) (lf 6510321693)) (lf 3326231))) (node (node (node (lf 4765048839) (lf 3391835) (lf 4765048839) (lf 4765048839)) (node (lf 8707709974640019669132) (lf 112163608428616) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933703852041) (lf 1044931880975925296) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986864231) (lf 891795195497594902) (lf 7986864231) (lf 7986864231))) (node (node (lf 13960085646) (lf 10940022812) (lf 13960085646) (lf 13960085646)) (node (lf 101716973625493) (lf 9371954901322555981888) (lf 101716973625493) (lf 101716973625493)) (node (lf 1071978771065159878) (lf 114355115524123) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 7315726385) (lf 936845485422542896) (lf 7315726385) (lf 7315726385))) (node (node (lf 31337759301653) (lf 954870335600754742) (lf 31337759301653) (lf 31337759301653)) (node (lf 1515673) (lf 1130533258238197772) (lf 1515673) (lf 1515673)) (node (lf 122609976533143) (lf 828744798566531080) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056427) (lf 1107994367903858758) (lf 2056427) (lf 2056427))) (node (node (lf 99517413499013) (lf 98966515908636) (lf 99517413499013) (lf 99517413499013)) (node (lf 869299194305118384) (lf 1130533258909286422) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101321431) (lf 140753461166088) (lf 15101321431) (lf 15101321431)) (lf 3162407)))) (node (node (node (node (lf 548871) (lf 3522871) (lf 548871) (lf 548871)) (node (lf 15637815463) (lf 8265006121918684200988) (lf 15637815463) (lf 15637815463)) (node (lf 97926681115941660810297348) (lf 1044925283906158628) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942181) (lf 1153030365788028942) (lf 942181) (lf 942181))) (node (node (lf 11476787339) (lf 3457393) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715651750) (lf 7527136367765052981292) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535388921925) (lf 1044936279022436408) (lf 44535388921925) (lf 44535388921925)) (node (lf 1908965) (lf 882795692824231972) (lf 1908965) (lf 1908965))) (node (node (lf 99516071190675) (lf 13087801408) (lf 99516071190675) (lf 99516071190675)) (node (lf 65425170161703) (lf 101165472088072) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101206733) (lf 138004682096728) (lf 15101206733) (lf 15101206733)) (node (lf 16443662517) (lf 1153030368606601272) (lf 16443662517) (lf 16443662517))) (node (node (lf 10268885140) (lf 1008922871206674499) (lf 10268885140) (lf 10268885140)) (node (lf 1466523) (lf 1130531059349127182) (lf 1466523) (lf 1466523)) (node (lf 12691792317210438467608) (lf 882802288551657480) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 141304291655872) (lf 1108015258624950360) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 1089541) (lf 3547567) (lf 1089541) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 100067235512366) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12027664485213765386246) (lf 891803996086911014) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1925283) (lf 891794095985967124) (lf 1925283) (lf 1925283))) (node (node (lf 11611119757) (lf 3441021) (lf 11611119757) (lf 11611119757)) (node (lf 12953460909) (lf 8264961095818015064110) (lf 12953460909) (lf 12953460909)) (node (lf 121510062301381) (lf 1044942876092203076) (lf 121510062301381) (lf 121510062301381)) (node (lf 130307900154029) (lf 1153022670817132582) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7822122132367603810436) (lf 783720904101576748) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076653868811560468630) (lf 130852286480392) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327672045637) (lf 1130534364192292972) (lf 64327672045637) (lf 64327672045637)) (node (lf 17114783975) (lf 891820484265033796) (lf 17114783975) (lf 17114783975))) (node (node (lf 990878240020267148) (lf 117657945423896) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 499741) (lf 936833944576983060) (lf 499741) (lf 499741)) (node (lf 2056415) (lf 936856480001851400) (lf 2056415) (lf 2056415)) (lf 3293449))) (node (node (node (lf 13221798021) (lf 3490125) (lf 13221798021) (lf 13221798021)) (node (lf 90673421238059478307651596) (lf 109963377180726) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729796874311) (lf 140748629696550) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443613413) (lf 9002803823975835500566) (lf 16443613413) (lf 16443613413))) (node (node (lf 1171591) (lf 774708756306296856) (lf 1171591) (lf 1171591)) (node (lf 64325255864371) (lf 8265006136212335362102) (lf 64325255864371) (lf 64325255864371)) (node (lf 14966988999) (lf 1044943975603830854) (lf 14966988999) (lf 14966988999)) (node (lf 17114718439) (lf 8707691961886615994416) (lf 17114718439) (lf 17114718439))) (node (node (lf 118209782161559) (lf 1008901984982138926) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639129) (lf 792718755963994124) (lf 12416639129) (lf 12416639129)) (node (lf 1098999269653250196) (lf 140754334679156) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17248985321) (lf 8707908145663846449220) (lf 17248985321) (lf 17248985321))) (node (node (lf 1351717) (lf 7896071238244798824472) (lf 1351717) (lf 1351717)) (node (lf 17114341567) (lf 1130494776001740822) (lf 17114341567) (lf 17114341567)) (node (lf 761933) (lf 1062963868517138440) (lf 761933) (lf 761933)) (lf 3490077))) (node (node (node (lf 11208417415) (lf 3318163) (lf 11208417415) (lf 11208417415)) (node (lf 26941189316623) (lf 139651399532616) (lf 26941189316623) (lf 26941189316623)) (node (lf 128106595147973) (lf 1130533260654116912) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986798631) (lf 1062931982679998486) (lf 7986798631) (lf 7986798631))) (node (node (lf 12013707411) (lf 878297595318222876) (lf 12013707411) (lf 12013707411)) (node (lf 134702859460757) (lf 138000520839195) (lf 134702859460757) (lf 134702859460757)) (node (lf 1071978771065127054) (lf 1130531063778312272) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1657385143260479536) (lf 1153035865627951152) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 5972893719) (lf 954868679756505152) (lf 5972893719) (lf 5972893719)) (node (lf 499739) (lf 1107970729880502284) (lf 499739) (lf 499739)) (node (lf 999917328870719638) (lf 82469277843464) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 208914457788476) (lf 1153051260267364422) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 56628540203047) (lf 112160655638556) (lf 56628540203047) (lf 56628540203047)) (node (lf 1153027620231119024) (lf 140747891458070) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 17114587351) (lf 6493929530858903093260) (lf 17114587351) (lf 17114587351)) (lf 3309863)))) (node (node (node (node (lf 1204357) (lf 3277113) (lf 1204357) (lf 1204357)) (node (lf 15637880997) (lf 9371954881531346681884) (lf 15637880997) (lf 15637880997)) (node (lf 125908377247941) (lf 1071946881670430756) (lf 125908377247941) (lf 125908377247941)) (node (lf 942187) (lf 1153051256509267982) (lf 942187) (lf 942187))) (node (node (lf 42334217805837) (lf 3342709) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781505959233624260750) (lf 8265042159511796252716) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162629) (lf 1071957876786708536) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 1153030367264423972) (lf 16040960235) (lf 16040960235))) (node (node (lf 117110136283283) (lf 13691543628) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104730988573316399126) (lf 108862053597192) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16309199059) (lf 17181925464) (lf 16309199059) (lf 16309199059)) (node (lf 16443416757) (lf 8781587028970692018232) (lf 16443416757) (lf 16443416757))) (node (node (lf 12349284500) (lf 1144037463741677664) (lf 12349284500) (lf 12349284500)) (node (lf 2056347) (lf 1130537656418992142) (lf 2056347) (lf 2056347)) (node (lf 761883) (lf 1044931877552914440) (lf 761883) (lf 761883)) (node (lf 3260675) (lf 8781713156148537688168) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630585349) (lf 3342661) (lf 4630585349) (lf 4630585349)) (node (lf 11745452171) (lf 116559910174766) (lf 11745452171) (lf 11745452171)) (node (lf 14430052551) (lf 91269867700262) (lf 14430052551) (lf 14430052551)) (node (lf 7852597349) (lf 140747421188116) (lf 7852597349) (lf 7852597349))) (node (node (lf 112710479093893) (lf 3359103) (lf 112710479093893) (lf 112710479093893)) (node (lf 1466419) (lf 9371864819434403758126) (lf 1466419) (lf 1466419)) (node (lf 121510062301325) (lf 1071964473856475204) (lf 121510062301325) (lf 121510062301325)) (node (lf 1067481769849749676) (lf 1153029267886997542) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7822230220957885309060) (lf 864785690951942188) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737953558553) (lf 135250333057032) (lf 35737953558553) (lf 35737953558553)) (node (lf 102762974726248130400632852) (lf 1108015261108060268) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577781943) (lf 9076689904751377694788) (lf 16577781943) (lf 16577781943))) (node (node (lf 4362313753) (lf 7084324427007554584600) (lf 4362313753) (lf 4362313753)) (node (lf 12685058221) (lf 1044920335634071572) (lf 12685058221) (lf 12685058221)) (node (lf 1728667) (lf 1098986069003108360) (lf 1728667) (lf 1728667)) (lf 3244301))) (node (node (node (lf 1543577607) (lf 3391829) (lf 1543577607) (lf 1543577607)) (node (lf 130304007577765) (lf 123157516910646) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259986953) (lf 882802294390292528) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547813) (lf 7674674279463350894614) (lf 16443547813) (lf 16443547813))) (node (node (lf 11879440525) (lf 878301993096364056) (lf 11879440525) (lf 11879440525)) (node (lf 64325255864341) (lf 9371909859828724056118) (lf 64325255864341) (lf 64325255864341)) (node (lf 16040730767) (lf 1071965573368102982) (lf 16040730767) (lf 16040730767)) (node (lf 1144045712696983726) (lf 7305793455477668479024) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 963853893275631750) (lf 900818892459933748) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 106115288703129) (lf 891789696731144204) (lf 106115288703129) (lf 106115288703129)) (node (lf 65426915254295) (lf 140747017928712) (lf 65426915254295) (lf 65426915254295)) (node (lf 140753999134952) (lf 1153052359644790852) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 10773348923200854310916) (lf 8265042148516679974936) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1581121) (lf 882790749182656534) (lf 1581121) (lf 1581121)) (node (lf 15101305037) (lf 130849266401288) (lf 15101305037) (lf 15101305037)) (lf 3244321))) (node (node (node (lf 40133852209159) (lf 3490145) (lf 40133852209159) (lf 40133852209159)) (node (lf 61026049810471) (lf 139651667968076) (lf 61026049810471) (lf 61026049810471)) (node (lf 1044949476249747652) (lf 1130537658700693552) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638257863) (lf 9003074039953478221846) (lf 15638257863) (lf 15638257863))) (node (node (lf 7748434236364146507923) (lf 11544059948) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 85221546491912) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5436448841) (lf 1071971070926241872) (lf 5436448841) (lf 5436448841)) (node (lf 7986913395) (lf 8707908134668730171440) (lf 7986913395) (lf 7986913395))) (node (node (lf 1677893641) (lf 1008913531800387648) (lf 1677893641) (lf 1677893641)) (node (lf 417835) (lf 738675560569667598) (lf 417835) (lf 417835)) (node (lf 9076798001593970114710) (lf 882795691481792520) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1720444884563640382) (lf 1062963868517204048) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12282355879) (lf 139648446742556) (lf 12282355879) (lf 12282355879)) (node (lf 581699) (lf 792723704772952100) (lf 581699) (lf 581699)) (node (lf 6510338129) (lf 1153012773467504652) (lf 6510338129) (lf 6510338129)) (lf 3391789)))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 1204359) (lf 1204359)) (node (lf 127555161342116) (lf 105564659515436) (lf 127555161342116) (lf 127555161342116)) (node (lf 7822338331541218279556) (lf 1130538757407031332) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990885) (lf 747678907909849108) (lf 1990885) (lf 1990885))) (node (node (lf 10537246859) (lf 3277175) (lf 10537246859) (lf 10537246859)) (node (lf 4362477615) (lf 8265096202707324796972) (lf 4362477615) (lf 4362477615)) (node (lf 100344827939109294114947140) (lf 140749837656120) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943787) (lf 8781587017975575740452) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516071190661) (lf 14227767363) (lf 99516071190661) (lf 99516071190661)) (node (lf 100617327796375) (lf 5905801224) (lf 100617327796375) (lf 100617327796375)) (node (lf 8929188018558074372242) (lf 1130534363923857512) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826975260727) (lf 8707908139066776682552) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1286299) (lf 94568200896536) (lf 1286299) (lf 1286299)) (node (lf 4362575917) (lf 747682760227078164) (lf 4362575917) (lf 4362575917)) (node (lf 12765570287955020955674) (lf 882806686598234120) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3449251) (lf 1153052362329145452) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483200005) (lf 3293511) (lf 2483200005) (lf 2483200005)) (node (lf 26941055082509) (lf 105565196386356) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430036103) (lf 1062940781927301158) (lf 14430036103) (lf 14430036103)) (node (lf 7315693605) (lf 8707601875600417259542) (lf 7315693605) (lf 7315693605))) (node (node (lf 1171471) (lf 3473791) (lf 1171471) (lf 1171471)) (node (lf 12148170899) (lf 8264961099116549947444) (lf 12148170899) (lf 12148170899)) (node (lf 130305886822541) (lf 1107993270875504708) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 1062940778773020710) (lf 1957999) (lf 1957999))) (node (node (lf 10256777027746147745798) (lf 1008913530458210348) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1405158271937331224) (lf 17181925384) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 117112149942421) (lf 1099009161364930670) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204310192311) (lf 8707800059272789360708) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 158336117080088) (lf 8264925054926368129048) (lf 158336117080088) (lf 158336117080088)) (node (lf 4362592311) (lf 1071941933398343700) (lf 4362592311) (lf 4362592311)) (node (lf 1810525) (lf 108857557303304) (lf 1810525) (lf 1810525)) (lf 3195157))) (node (node (node (lf 2617368583) (lf 3178841) (lf 2617368583) (lf 2617368583)) (node (lf 6936768500368374268044) (lf 116561118134336) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57730333745221) (lf 936845489918836784) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449944167) (lf 1153022669743390742) (lf 7449944167) (lf 7449944167))) (node (node (lf 11812323468) (lf 954852741401444376) (lf 11812323468) (lf 11812323468)) (node (lf 93091568025196665124454420) (lf 8265060184905422045248) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16040845511) (lf 1107994370387132486) (lf 16040845511) (lf 16040845511)) (node (lf 7449944145) (lf 1153029268558086192) (lf 7449944145) (lf 7449944145))) (node (node (lf 963870385950048390) (lf 1008913530995081268) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12416622745) (lf 85221547114508) (lf 12416622745) (lf 12416622745)) (node (lf 103367511432038939215151126) (lf 81369766199304) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140753999036600) (lf 1153035867104346182) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 15369347237) (lf 9371900836136794882072) (lf 15369347237) (lf 15369347237)) (node (lf 4362543153) (lf 137998776336406) (lf 4362543153) (lf 4362543153)) (node (lf 14832738461) (lf 1062977062656868360) (lf 14832738461) (lf 14832738461)) (lf 3227941))) (node (node (node (lf 9740205143286557491204) (lf 3178857) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 91276186993368266130636814) (lf 123159664394326) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1663051) (lf 140754334122032) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 7674593222366639472676) (lf 16040911015) (lf 16040911015))) (node (node (lf 29139004497941) (lf 11677491246) (lf 29139004497941) (lf 29139004497941)) (node (lf 1499191) (lf 85222217662472) (lf 1499191) (lf 1499191)) (node (lf 14027432137) (lf 1130538760359821392) (lf 14027432137) (lf 14027432137)) (node (lf 16443662547) (lf 9076861030542101807152) (lf 16443662547) (lf 16443662547))) (node (node (lf 48929945329673) (lf 954875276826345539) (lf 48929945329673) (lf 48929945329673)) (node (lf 1548459) (lf 882790748645785614) (lf 1548459) (lf 1548459)) (node (lf 53332287348809) (lf 1062939679260966920) (lf 53332287348809) (lf 53332287348809)) (node (lf 9445881521099734106334) (lf 8781695128555888640080) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 15503515783) (lf 7379481341585722294300) (lf 15503515783) (lf 15503515783)) (node (lf 1630403) (lf 882795697320525860) (lf 1630403) (lf 1630403)) (node (lf 141302345474257) (lf 140746884317196) (lf 141302345474257) (lf 141302345474257)) (lf 3408175))))) (node (node (node (node (node (lf 548869) (lf 3359031) (lf 548869) (lf 548869)) (node (lf 12416508069) (lf 9371729701549977747484) (lf 12416508069) (lf 12416508069)) (node (lf 55531042086981) (lf 1130517866685792292) (lf 55531042086981) (lf 55531042086981)) (node (lf 140752589668560) (lf 1153012773601722382) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 5033271307) (lf 3285391) (lf 5033271307) (lf 5033271307)) (node (lf 105015105872015) (lf 7527082324569524437036) (lf 105015105872015) (lf 105015105872015)) (node (lf 1925323) (lf 1130517868027969592) (lf 1925323) (lf 1925323)) (node (lf 1908841) (lf 1153022670682914852) (lf 1908841) (lf 1908841))) (node (node (lf 83418980840614172431630340) (lf 12885426211) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424767508519) (lf 137999849668616) (lf 65424767508519) (lf 65424767508519)) (node (lf 1843409) (lf 129752774836312) (lf 1843409) (lf 1843409)) (node (lf 7852433461) (lf 8707746009480191049784) (lf 7852433461) (lf 7852433461))) (node (node (lf 48932092846089) (lf 1144026468625399884) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564827) (lf 85221681332238) (lf 1564827) (lf 1564827)) (node (lf 48933972287513) (lf 1062940778772611080) (lf 48933972287513) (lf 48933972287513)) (node (lf 17249067201) (lf 1153055658985029712) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1335443) (lf 3408193) (lf 1335443) (lf 1335443)) (node (lf 3154485291) (lf 123156845821996) (lf 3154485291) (lf 3154485291)) (node (lf 56630687899719) (lf 1130504672680280102) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892515) (lf 828743701202665492) (lf 1892515) (lf 1892515))) (node (node (lf 10537246853) (lf 3375485) (lf 10537246853) (lf 10537246853)) (node (lf 12953460911) (lf 7379517380278345973806) (lf 12953460911) (lf 12953460911)) (node (lf 114912724082885) (lf 1130517868833275972) (lf 114912724082885) (lf 114912724082885)) (node (lf 892973) (lf 9076861023945032040484) (lf 892973) (lf 892973))) (node (node (lf 117110136348821) (lf 15033983072) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361651925142) (lf 129749620056072) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327403610181) (lf 140754334580840) (lf 64327403610181) (lf 64327403610181)) (node (lf 17114783987) (lf 1153052358839484472) (lf 17114783987) (lf 17114783987))) (node (node (lf 85837127663780156267462668) (lf 109961363914776) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 499765) (lf 1130504671472320532) (lf 499765) (lf 499765)) (node (lf 1810587) (lf 1071957873766367240) (lf 1810587) (lf 1810587)) (lf 3211529))) (node (node (node (lf 13221601413) (lf 3391821) (lf 13221601413) (lf 13221601413)) (node (lf 90671650296583557193433100) (lf 123157382692916) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729259987013) (lf 1130537658029604902) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443580645) (lf 792716003695263766) (lf 16443580645) (lf 16443580645))) (node (node (lf 11745222795) (lf 734172511369134104) (lf 11745222795) (lf 11745222795)) (node (lf 1482805) (lf 8265096207105371308084) (lf 1482805) (lf 1482805)) (node (lf 8707854107422429315212) (lf 1130517868967493702) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718443) (lf 7231952435987167510576) (lf 17114718443) (lf 17114718443))) (node (node (lf 118207768879251) (lf 918829992434565166) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953526455) (lf 738675560435449868) (lf 12953526455) (lf 12953526455)) (node (lf 990909030104334484) (lf 140754334629998) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17249001705) (lf 1098986069003272260) (lf 17249001705) (lf 17249001705))) (node (node (lf 1368227) (lf 8264961083723387158552) (lf 1368227) (lf 1368227)) (node (lf 8523341871) (lf 140754333892628) (lf 8523341871) (lf 8523341871)) (node (lf 6241820749) (lf 140750776483848) (lf 6241820749) (lf 6241820749)) (lf 3375389))) (node (node (node (lf 10134610055) (lf 3440987) (lf 10134610055) (lf 10134610055)) (node (lf 8707709976289488437388) (lf 116561655005256) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729796874249) (lf 1130531061630828592) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927751) (lf 936831191771381782) (lf 7449927751) (lf 7449927751))) (node (node (lf 13960085644) (lf 10469531676) (lf 13960085644) (lf 13960085644)) (node (lf 134702591025317) (lf 7896161336625625464904) (lf 134702591025317) (lf 134702591025317)) (node (lf 999913480043151502) (lf 114359611883600) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 7315529777) (lf 8560226095687728234544) (lf 7315529777) (lf 7315529777))) (node (node (lf 48929945346069) (lf 1008913531129298998) (lf 48929945346069) (lf 48929945346069)) (node (lf 516157) (lf 1071941932861472780) (lf 516157) (lf 516157)) (node (lf 135804653068439) (lf 882787994900283400) (lf 135804653068439) (lf 135804653068439)) (node (lf 208914994790492) (lf 140750776631366) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 125906229502117) (lf 100066027552796) (lf 125906229502117) (lf 125906229502117)) (node (lf 9445602264933595545776) (lf 1130534358420930582) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1843423) (lf 140753863868424) (lf 1843423) (lf 1843423)) (lf 3211559)))) (node (node (node (node (lf 155659) (lf 3178809) (lf 155659) (lf 155659)) (node (lf 15637880999) (lf 7822320292945868685340) (lf 15637880999) (lf 15637880999)) (node (lf 117111747322053) (lf 1130531060825522212) (lf 117111747322053) (lf 117111747322053)) (node (lf 827427) (lf 1153035863346249742) (lf 827427) (lf 827427))) (node (node (lf 7453250302387237781643) (lf 3482023) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781442908838841073806) (lf 8265006130714777223212) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 42336231399437) (lf 1130531062167699512) (lf 42336231399437) (lf 42336231399437)) (node (lf 1908937) (lf 1153029267752779812) (lf 1908937) (lf 1908937))) (node (node (lf 117108257235091) (lf 13423108168) (lf 117108257235091) (lf 117108257235091)) (node (lf 65424633159703) (lf 138001057775624) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101206729) (lf 138005084799064) (lf 15101206729) (lf 15101206729)) (node (lf 134706483601589) (lf 936849883469054008) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 101165338640532) (lf 1008922877850550356) (lf 101165338640532) (lf 101165338640532)) (node (lf 2056371) (lf 1062934733740933134) (lf 2056371) (lf 2056371)) (node (lf 12691792317210304249880) (lf 891809487940616200) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3187075) (lf 140753326932056) (lf 3187075) (lf 3187075)))) (node (node (node (lf 872488965) (lf 3178821) (lf 872488965) (lf 872488965)) (node (lf 11745468587) (lf 105564793733166) (lf 11745468587) (lf 11745468587)) (node (lf 12027736542807803314182) (lf 1130512369261789222) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 8929278100447367282850) (lf 1153030366190682132) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13758603405) (lf 3473789) (lf 13758603405) (lf 13758603405)) (node (lf 1450157) (lf 8265006131814288850990) (lf 1450157) (lf 1450157)) (node (lf 130306155323589) (lf 1130531062973005892) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307497500845) (lf 7305793449980110340134) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7822230220957885309074) (lf 878297596391964716) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1515577) (lf 138004682096648) (lf 1515577) (lf 1515577)) (node (lf 64327135043605) (lf 1099008061853302892) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783959) (lf 8560181070686570725444) (lf 17114783959) (lf 17114783959))) (node (node (lf 990895282651873428) (lf 123155503644696) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953559221) (lf 1130517865612050452) (lf 12953559221) (lf 12953559221)) (node (lf 1826971) (lf 107758045659144) (lf 1826971) (lf 1826971)) (lf 3326217))) (node (node (node (lf 882795696851353733) (lf 3539277) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 90673421238059478307602444) (lf 112162400469046) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535120453641) (lf 140754334040102) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676933) (lf 9076590800270807924758) (lf 15906676933) (lf 15906676933))) (node (node (lf 1433743) (lf 810731500307120152) (lf 1433743) (lf 1433743)) (node (lf 64324987412517) (lf 7896107283534492270646) (lf 64324987412517) (lf 64324987412517)) (node (lf 16040730823) (lf 1130531063107223622) (lf 16040730823) (lf 16040730823)) (node (lf 140203773452463) (lf 9002839867066505691184) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 118209782145171) (lf 1008913530592428078) (lf 118209782145171) (lf 118209782145171)) (node (lf 1515703) (lf 828747552983023628) (lf 1515703) (lf 1515703)) (node (lf 1761367) (lf 140754334695542) (lf 1761367) (lf 1761367)) (node (lf 17248985273) (lf 9003074065242245660740) (lf 17248985273) (lf 17248985273))) (node (node (lf 29140078338053) (lf 8265006119719660945432) (lf 29140078338053) (lf 29140078338053)) (node (lf 12819292335) (lf 792718756635082774) (lf 12819292335) (lf 12819292335)) (node (lf 6241755165) (lf 140751447654408) (lf 6241755165) (lf 6241755165)) (lf 3522845))) (node (node (node (lf 13355901063) (lf 3375457) (lf 13355901063) (lf 13355901063)) (node (lf 61026184060967) (lf 116561923440716) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107132035271) (lf 1071953478740197424) (lf 128107132035271) (lf 128107132035271)) (node (lf 6912794663) (lf 140747555405846) (lf 6912794663) (lf 6912794663))) (node (node (lf 14161191059) (lf 864780749122306076) (lf 14161191059) (lf 14161191059)) (node (lf 134702322458773) (lf 138004682096667) (lf 134702322458773) (lf 134702322458773)) (node (lf 1071978770662473870) (lf 1062963868517138459) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1657385143260282928) (lf 1044931877553242160) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 31337759301641) (lf 954870336271843392) (lf 31337759301641) (lf 31337759301641)) (node (lf 516147) (lf 140747891376140) (lf 516147) (lf 516147)) (node (lf 1108007568553951382) (lf 1062931982679457800) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1711431637323710524) (lf 1153052359779008582) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 10846928735012479320070) (lf 116558702215196) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1153027620096901296) (lf 140754333909014) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 2089183) (lf 1153003977374351372) (lf 2089183) (lf 2089183)) (lf 3326247)))) (node (node (node (node (lf 1335429) (lf 3309881) (lf 1335429) (lf 1335429)) (node (lf 15637881009) (lf 95669054717996) (lf 15637881009) (lf 15637881009)) (node (lf 117111747289221) (lf 1130534359360454692) (lf 117111747289221) (lf 117111747289221)) (node (lf 106994141370981130044981282) (lf 675621313871790100) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9887652997285959254020) (lf 3162487) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1450033) (lf 9371846803936382615596) (lf 1450033) (lf 1450033)) (node (lf 44535388872717) (lf 1130534360702631992) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 936838888352776228) (lf 15906726091) (lf 15906726091))) (node (node (lf 86321931657349) (lf 13690830915) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107859607) (lf 138001997414408) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295916691) (lf 1062977065811017832) (lf 14295916691) (lf 14295916691)) (node (lf 134705544077493) (lf 1153035866164822072) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1269787) (lf 85772107743256) (lf 1269787) (lf 1269787)) (node (lf 9224227824150015983770) (lf 140747891392526) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 778323) (lf 1062946276330831880) (lf 778323) (lf 778323)) (node (lf 3285391) (lf 9076861061328427384936) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409392645) (lf 3162439) (lf 1409392645) (lf 1409392645)) (node (lf 15772016811) (lf 117659421818926) (lf 15772016811) (lf 15772016811)) (node (lf 13490512007) (lf 137999850078246) (lf 13490512007) (lf 13490512007)) (node (lf 7047258181) (lf 9076861015148939018260) (lf 7047258181) (lf 7047258181))) (node (node (lf 112711552835717) (lf 3383707) (lf 112711552835717) (lf 112711552835717)) (node (lf 3691421747) (lf 8265105211006091182126) (lf 3691421747) (lf 3691421747)) (node (lf 130306155323533) (lf 1130534361507938372) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307833036972) (lf 891803991590617126) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 1237015) (lf 918828892922937388) (lf 1237015) (lf 1237015)) (node (lf 35737953542169) (lf 138005219033096) (lf 35737953542169) (lf 35737953542169)) (node (lf 102762974726246480931749908) (lf 1130538762238869612) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577650871) (lf 1153030369411907652) (lf 16577650871) (lf 16577650871))) (node (node (lf 6509797401) (lf 7822194189957278826520) (lf 6509797401) (lf 6509797401)) (node (lf 12685058205) (lf 1130531059751780372) (lf 12685058205) (lf 12685058205)) (node (lf 2056395) (lf 1107993268392067080) (lf 2056395) (lf 2056395)) (lf 3260685))) (node (node (node (lf 2617319431) (lf 3424597) (lf 2617319431) (lf 2617319431)) (node (lf 130304007577741) (lf 139650191573046) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933703852101) (lf 1130511270421233712) (lf 48933703852101) (lf 48933703852101)) (node (lf 15369543845) (lf 828744800714293270) (lf 15369543845) (lf 15369543845))) (node (node (lf 14026924173) (lf 878307490654584856) (lf 14026924173) (lf 14026924173)) (node (lf 64324987297813) (lf 7822320312737077985344) (lf 64324987297813) (lf 64324987297813)) (node (lf 16040681671) (lf 1130534361642156102) (lf 16040681671) (lf 16040681671)) (node (lf 7449976937) (lf 7674728336952530599984) (lf 7449976937) (lf 7449976937))) (node (node (lf 963870386017198226) (lf 900827139937992756) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12953526453) (lf 891797947766325260) (lf 12953526453) (lf 12953526453)) (node (lf 65427317907527) (lf 675621309442588680) (lf 65427317907527) (lf 65427317907527)) (node (lf 1153056760913526968) (lf 1153055658179723332) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 10773348927598900822020) (lf 9371846792941266337816) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4362592313) (lf 1130511268676403222) (lf 4362592313) (lf 4362592313)) (node (lf 15101304989) (lf 134148203937800) (lf 15101304989) (lf 15101304989)) (lf 3277089))) (node (node (node (lf 1188963496369373188) (lf 3514795) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 34637770711055) (lf 117661971955796) (lf 34637770711055) (lf 34637770711055)) (node (lf 127556839325892) (lf 1107982275759226928) (lf 127556839325892) (lf 127556839325892)) (node (lf 15638257831) (lf 9076861016248450646038) (lf 15638257831) (lf 15638257831))) (node (node (lf 1220629) (lf 11543273516) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 85221680726024) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510223437) (lf 1130534362313244752) (lf 6510223437) (lf 6510223437)) (node (lf 7852679219) (lf 8781695110963702595632) (lf 7852679219) (lf 7852679219))) (node (node (lf 3825410069) (lf 954873085252239432) (lf 3825410069) (lf 3825410069)) (node (lf 11584834534455200006170) (lf 1130493675953225742) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 53332287348821) (lf 891802890870751240) (lf 53332287348821) (lf 53332287348821)) (node (lf 1720444884563509310) (lf 1107999865461997648) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 11745419399) (lf 7527046286976412385308) (lf 11745419399) (lf 11745419399)) (node (lf 614467) (lf 1130500274499485732) (lf 614467) (lf 614467)) (node (lf 6510288977) (lf 1153022669072302092) (lf 6510288977) (lf 6510288977)) (lf 3457325)))) (node (node (node (node (lf 1335431) (lf 3473723) (lf 1335431) (lf 1335431)) (node (lf 127555698213028) (lf 109962706092076) (lf 127555698213028) (lf 127555698213028)) (node (lf 8412634141899923931268) (lf 140748495478820) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876163) (lf 1153012774004375572) (lf 1876163) (lf 1876163))) (node (node (lf 11610988683) (lf 3342711) (lf 11610988683) (lf 11610988683)) (node (lf 4362477613) (lf 8265105209906579554348) (lf 4362477613) (lf 4362477613)) (node (lf 100344827885064449117683724) (lf 140754334187576) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9224444023324234301610) (lf 9002947946860493013028) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117108257235077) (lf 14362632278) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015642742935) (lf 10402594824) (lf 105015642742935) (lf 105015642742935)) (node (lf 1744981) (lf 1099005862830047336) (lf 1744981) (lf 1744981)) (node (lf 69826975031351) (lf 8781695115361749106744) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1269907) (lf 95667712540696) (lf 1269907) (lf 1269907)) (node (lf 4362575901) (lf 1130494775867523092) (lf 4362575901) (lf 4362575901)) (node (lf 1827037) (lf 891813885987192840) (lf 1827037) (lf 1827037)) (node (lf 3482023) (lf 9076897092324469669996) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630683653) (lf 3342663) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416805) (lf 109963242962996) (lf 59926672416805) (lf 59926672416805)) (node (lf 8486466154191170060422) (lf 1130533259983028262) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564549) (lf 7305658333195195957270) (lf 7852564549) (lf 7852564549))) (node (node (lf 148435076464646) (lf 3506559) (lf 148435076464646) (lf 148435076464646)) (node (lf 16308936883) (lf 8265006135112823734324) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898132676) (lf 1130538759554515012) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449960495) (lf 140748629147686) (lf 7449960495) (lf 7449960495))) (node (node (lf 10256777044238889312274) (lf 819750800632234030) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 1405158271937314840) (lf 698136016963354636) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 134705007206597) (lf 1130537662861443182) (lf 134705007206597) (lf 134705007206597)) (node (lf 9372058511608756486326) (lf 1153035866970128452) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 303139) (lf 6715425574329711493144) (lf 303139) (lf 303139)) (node (lf 4362592303) (lf 1130534358286712852) (lf 4362592303) (lf 4362592303)) (node (lf 6510321749) (lf 1044943972181000200) (lf 6510321749) (lf 6510321749)) (lf 3277077))) (node (node (node (lf 4764852231) (lf 3277145) (lf 4764852231) (lf 4764852231)) (node (lf 8707709976289488486564) (lf 117660629778496) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933166948361) (lf 1130517867491098672) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986815079) (lf 882787996242837526) (lf 7986815079) (lf 7986815079))) (node (node (lf 13959807116) (lf 954870333587488792) (lf 13959807116) (lf 13959807116)) (node (lf 101716973740197) (lf 7896161332227578953792) (lf 101716973740197) (lf 101716973740197)) (node (lf 14966907023) (lf 1130538759688732742) (lf 14966907023) (lf 14966907023)) (node (lf 7449944113) (lf 891809489148756016) (lf 7449944113) (lf 7449944113))) (node (node (lf 1253401) (lf 900819991971561526) (lf 1253401) (lf 1253401)) (node (lf 12953526425) (lf 1044920335097200652) (lf 12953526425) (lf 12953526425)) (node (lf 135804116164807) (lf 140747420631048) (lf 135804116164807) (lf 135804116164807)) (node (lf 140753864818872) (lf 1044943972181147718) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 12148056197) (lf 9371954879332323426328) (lf 12148056197) (lf 12148056197)) (node (lf 11806208975238779568176) (lf 1044920335768289302) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6510338135) (lf 1099008059235991560) (lf 6510338135) (lf 6510338135)) (lf 3260709))) (node (node (node (lf 1188989885655097350) (lf 3211625) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 91277957943850287122169894) (lf 139652339056726) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12175328511995280900106) (lf 882806692436803640) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16577781959) (lf 1153012775078117412) (lf 16577781959) (lf 16577781959))) (node (node (lf 46731190542357) (lf 12080930868) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772796967) (lf 137998775795720) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101206733) (lf 140751448268880) (lf 15101206733) (lf 15101206733)) (node (lf 16577880275) (lf 1153051258790969392) (lf 16577880275) (lf 16577880275))) (node (node (lf 48932092846101) (lf 963882483530252364) (lf 48932092846101) (lf 48932092846101)) (node (lf 1548443) (lf 1130511268139532302) (lf 1548443) (lf 1548443)) (node (lf 53332287348761) (lf 140748494503944) (lf 53332287348761) (lf 53332287348761)) (node (lf 9445881521099733975230) (lf 8781713142954398154832) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 100617059360903) (lf 7527055294175667142684) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663171) (lf 1130511269615927332) (lf 1663171) (lf 1663171)) (node (lf 1153045214564942032) (lf 9076861010750892507148) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3457327))))))
set_option maxRecDepth 524288 in
private def p33773 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44b613681f0a24f3a4474b91271cfa01640c1912ca25f20f488e81f0a25b01fc895c7af2253208c41f9094a24f083c74b8e9100b23a140c3807f0f5e208c41f9123224b4484750512387ea19ac2a88430a2431d1c751511f91061a222b9c5730fdd447643687eca23718cc344511980da39f40378e910cde35e422980510306428a88bc689222b417c43e511384de07c2888c3f30c7e149c2064573904620fc84945718ae216a42b9510f8a2615ba886c6fb0ca618ba885c52908193f061fd8fc0a21301540a0c141000a01f2883c30f21e94416019802f1be1274e0b8855313a5440e33585590861440686d805921ff220c87ec07d065721b43d6432986520e0c195504d837e413287ac1c121e943ee3f487bb91361eea87cc0150026054a87bc1c103e2421403e50f58cc601840f950f3838203a40b2830503e605043f590f1910e1f0a877c507209d0bee397873102ad0bde17d837b05ed43b62f584350ad543ae2e990e98bca1802873c11b0bb61522872c5e70c09400630b872110f2229444c415b87a640020abc15b003a055a871c48109cd4386075812a8d77174c30046b78d76186c35b50df849a437645787f7911e1fda86dc6610d1143663a08ea2a1af089c14050d58cae07a2869c53d0b75434634a86d4a19f26944d08331134543361e78322a19703ac0aa50c98f16181a78ac64f097a1aea788cf111e2a1b5c7894fb99f720a0285ec82311091fd685e87f4a18f193c7f650c58cc60194861c68921831e3c43e41d5837e00e412281d4a17f03ac0984eeb8bd616ea773cee91dd61b5c773506986ee41a445350bd915622e285dc1c721731a0410150b78baa413a85ac59f0b461392304c36107d9181e304859f0c0d42ce460882186ee20b441050b1862642be45d880b9142202a856c52b138510ce2a883f50cbe1a2443e88a3106e10ca0d8c19d036142ae1b083e4a15312f435850a78a2a1c0a448c8a5112142960e482310055428e849907700fd428602c907aa13f0c1c0f9509d819a039284dc059006641ea84cc7a50f1f1e3c41b9092a12f007c31750958cde424e1fa842ea123012c2a4508f87ea0194218508d8fbe224e4438892a1170dfc1c8825ca113071c33e862ea10f07cc842cfbf0f49420e27185baa10301ec3edc7db20ff22943d3507d9f7e21f2428d05f10a141ee1fa842f20f301ec83bc83711461e9283ac53120e722b442bc8a110ad41c631787630dfe16ea837c0cd005541b60258420a0d70ddc4129069916e206a833c3bf07bd41961d08768a0c7170c3b3440b87e6102a830c3f50855417e4518836a0bb169c2dc84c0a0b7002404d5059837e075282bc06920ab01c427346fd8ec61bf2829c3f30c6e1164205505189021302827c5e70c011bf637e85baa09b0b4431c803d03ad412e31b845d0d11412619d90478fca228c407504581d604b2821c5d9081e13022c9c3cd0ec21c9c3c3877e894b0eac355876c893f127c2c984a487df16fc2c185f8826b17343528fb2825f04bc00a813487db0fbc1bc83ec8f27012c20e479180221e4c3c850418ec21c9c3bf85a90e0540fe7d6886e9fd30a8c7f4503d87a61e0a81dc649083540e6040858b20261eaa81bc63903a940d6392860d0d1140ce2ec84c4a0631c543ad502f87fa11bc33a843ea05b0aec192502b809604c2814c04b0a8604c2813c7e31021217e451887c8f2f1e5c42f858aa04b03ac0ac47838ec21e0a40ac8871029408e1fd81c5009a00aa810c5130b75407e3128619084613f4210501d8a3e162a80dc64f0972108a80cc5d90b751ef645287bc97272e4c5c885baa02f195c026841e906721b441947e3914a1f6a076c0ed072d1e663cc87e2a02b06840475013910e217a808c4d1099e0a42807c37d05214036011815ca017071c10140f181e2054a804c0eb02a504961dc81ae82270494089802aa00f043c08f802a835f176c0d750058bb2151a801c11700553fe60ce8ff8a0031d842f786d30f013ffe0e3868304051ed644d87b49fef06747fb47bf910e1efa7fec8a51061216645b88589ff722ac3fa485b9f5e21c23cec79d10b53fe62ee8ff7876606c27fac83310da1f827f9c68f08f51f362ee87cc9fe30d940ca400d801a000431b840b0d123fbe41888a510fd3fb634a86b29fcf0a9c7f3488991121bba45ac803114222b2454c22f05191e6e45486a70f36222c3794889916a22dc44441298252105c2a6488d9fa61a9c45786ef0f3f1e7c4464fd387523f4a7f5cfad114d3fa61d883e49fcf0d7c1f24fe586aa3ea21b4c36906253f8e0e481cb072d3f8611782628f9322ac3e44fdf9f9a0f7a3f8c3b5045e0a840ec8fdd096e097a116c78f0fe208b27eec1d9076a0972400c827115620027edc3ff080216ea7ecc5110ab93f5e7d886f29fab1a9c1264fd38ba23f46353876c9f9f0aec11783b5072d3f367d788269f970edc08c8fa49f9306c40d683b702613f1e1a681929f8b17443b54fc3824206527e0c65308413efe45187e49f7b2304415c3df0f471e8c4154fb99f721de27ddc34d0292064a7dcc8bd0fff223c3ff47fb916e1fea7dbc0eb00553ed628985489f671bbc3b68fb191163ebe45588a89f5b22dc45a4fab86a63ea61d783e49f4f0ed412f47cd833a02e41dc81b08f431e843e641af833a046c0d74fa5833a06ba7d1c483097d) (ReplayFast.packedGroup 6 0x42e60a088171d2e35e4742818701023a0c8c58e9d0cba465c03f48179d2e35e474281410d0e38ec3e28ea1102e087a3e2c5550f89205e6bc8e971d0a061c03f81410d0e464c03883fd0d0610fc23d81c71d2e35e4742818701023a0c6038c050f5a21b440b8193232e197474e828509ba135c85c82fd232a0cec36a82c70c363a8c3a08e9f05aa386c02590d3025e04c421185dd01de16ea8cbc7af1046221486c51958ef63a8a869c54121a543660a086890c6a436474f51939d2e35e47429035830e3a4402c903500fd1f16184816f1d32208c3e24e998cbe3a628c8c64d0d6110361f9840ca31f02041058e82a31b07040f9516d8382198c8b6518b850a452a897c1c122ae09ec89751878cc242628a5c06d038e0c8485c50358f5e208c41f8141205319848494e99910a227c81a47c58f5e1f148844081a29635e474b80810a9e3a6474891871c7615a40c19028a307012c015502982823a8432f84692052458e41187af00fd40a60a0888523053a660a0846907ea198402c843103063a62217d04b0d123a2c31a8e9f05d240a2040d14b085e05046bc8e9708d20a5c343821d00e2461c71d831722c6208c3d7913d1c3600c40be8080a31300c40be807ca2c7458c0a05187828211a40b8807f0f5e208c8b1c88522c63a8432f91838d1218d48b2ce9f0e9e3a8a8b1c7491d454096343822293a70344015442f828235e474b82970d0e3a4423c914b043a01640a0866107ea11a44e98e1b02fa10ba4e9c14108d2458c4e98e3b00da0c5c812516380b2050433083f508d2057c0c48e991c7645862a98430a297050434382970445444e0e09112a28b198c41c51378c6a436a217ce99085d449e34a86b0a17b42f43d751218da640f274cc14108aa20dc45187a500fd050674c9137028143ce8428076a0db137c2dd504787fa01bc2b4843e937f17642a447b9a08e0cf22afc89d110e1fac84f41418f7239f4742918307fa05042208e991af2015c2af801300de38ec18291211d4219b474b855508be225c8798e8b1d3e386c32484218a8610822afcd790f7239f47428e99230619d41fe81410882301c602843f22ca153c83685eb228a3a7c44b8ea10ad2157c39b8e9708be3a2c32490911c360bdc0c882d5137d42460258421083e1504276489780ae452a3dcce9723063a6433a814100e2071c7428d7922ca458c22f8e8b112e083427084d71d06381402980770f5a1e9443688a3102e1ee484880c104d2080c17e9126a123460c0a084411d3219d41fe8071087e17ac0e38c07180a020c0429160912f44847508d79228a3a6474b814108be3a2c3249183088219d41fe8071087e17ac7428897061238ec2b090911d32460c7428d79228a448444b82fd0cea01c40e380cf0405225e7508e9d0cca460c74c8675028211041fe8071087e153c74f86f50e4a225c451880f1d32459410691271d0545168a28e98a2c345846f8509189d6168c240841f212240ea8c2c17b05aa44ca8c1ce9102823a5c2298d78a243448474c44ed890216ea274c4e90b5613b2899c3072092427a418c0c11037228c3dc47c3916e206c1bb41419d3220c402887c300e201bc73e8e3b1af244cc3a587511d2e3a8474f8171061e19b42aa86f50e4a227444f888710461eac3e28140a26701bc0388e7d1af23a140288e3b2266421a896c68d0c5d1f0e74c8831226e1f0a892c17d0a56162a41cc1c122591f0e7428e9100a23a5c3e18e7d107238ec88c8e969073154c41c47c39d0a01b471d8e911d2e35e43e19124a30319148a0442d87ea10b241cc3f510711f0e18487c2907319bc41c917f860a44c2894c065225244c2418c8311af145f687d80c0a29719b484f86f50e4a452c3f7454d8e6e0ca22a5c54b0b4215328b5c06522d544a689487eea2f70ec412e51798e8e0fb28bbc7370ae144761fd84209073447421847bb81821eec41c51758bb606b28b9c5b10b5615aa8b8c8a30f8145be307860b22db0c140f9515987f6011c8ac516ba246447484f516980b244ae895807ca2cf1204275509f8382427a8b1d163220941b6183830520da3a828b2c1871d2d458e33a83fd180e3014016803500623a2c70d864908da107c21084bb095610fc29e8eeaa2c30ff4324804708da107c21084bb0056145c2dd515f8a3615ba8aec3f5061e440c898911da23a20f28adc3fd0c8a011c2369159897a107a8abc6672125455625485baa2a70164849515180b2448a8a7c5ef0f05453630590a08f8705c433587c2a297208c44f4879914a21e430b51499146225a8a3d07f00f11f0e02c83f50aa610c441b883b1146221c3d287c3028145163a68ea2a287070402b909f8cda427a8a0c6950d6901fe03f8001010144fe1f98035081944f60c49024a24f0f7419e50398cde4282418ce99224e40e473e88311d0a44de3a98ea29063015c74b867507fa061c03f87a70f5a229443688310fda44f418283071c763a842b49136a27b07040f991338cda4492836c5691c7540e68998e970cea0ff40c3868d0d1e10fc2a79039000200b401a807f1d161ebc21088230a3e21842c55039830e40e428f8ea30e9a3a7c293852b1d1641b470d513b819e039289cc237072d41fe83f8830a26f1d0c21f8e9f08da3a2c89ac035222144ce1078e84a24f449c74c5131838219bc0f95087838205bc182908700fd)) (q (ReplayFast.packedGroup 6 0x21413d9037818243ec0f850359d3619bc136901b907e1fbc0f85017a09e179c6f840118f7e00427ffc74d07d93fa6341843e9fab19d421f485fa09e179c42f4fc987f6424271dc05721ed35e622a9100916f06747e4451d8cc61472455c667225d229602b913291430eac7ea489d87f638ea44dc451226d225e0299144911f0c1c44b488780ae461243dc057107121de030916e90eb0fec886486d80ca4572435c3f5220521a6032917e90cf06fc81b41298bb204a20e9c1bf03a507460df81d083af06fc0eb41a78332069a204c3f3081107be0e081ee88630fd421841f1838207c2416c45d1af12036416880c8f9f20b43e7484190ee2102426c87710e9208e43b884c9033208c40c47af90461eba41ec86d1079212e447884a90072284401481f9156207a3cac8ab0f29211e4558846908722dc4214807916e201a432c88711391f5e44387d6903b226c40e48539136214a3eac89b0fa91ece45287b28c2f21ec30b459d90ce1672431c8690b39210e431859c908321ac2ce481f90ca167223fc84308fd2076420847e86ef207c1bb4795903a0dda008c79500213f3e31486b29f8b06748ba4ea380be455a750c06522613a7e22991509d3b071486a463d8ec6429a0eac63d03a93a6e03290948f270fec3c94e9987963fa274bc3fb207503d60cf80f48e071d8c381477d8ec21df23bfc7610efd1e063b08780835706740d541ad833a06b20d9c19d036507a60e281e8883b0fec20e442387f6108a34fc7650d3d10fe1fe843e858b072c1624e91875a3f1220fc3fb083d106e1fd841a9d1717bc8904e858cfe411a741c0711ffd39f61fd90169c7712c420f4e1b87160e14192442b8cc20fd488b842a9c0b144c2b5460f88ba183a217c5db026107ce33181c1085e07ca133c0c900550986130837d04cd37c62d184ea850711741414d79807e0a0a603c0cf01c5301632f842f220d228e2cf885f8b46139a3f2c6610fca217c86d48858c9e456242ac3cf1f9d20de16381308fdf208c3f747e583820fd43f2883703e610c417e88178a9e056205fc085017d1f1624084c48ae719842b947c18cc243023d6c6950c5d183e01f904b1fde0a0a28ed09f085f41f434444218c6e198486142038bd615ba0a0cd79028202042348e96827b21c4041c8ab10a902066bc84211cfa015c0a084211cfa198c10183fd01063a5c6bc860f1c36020471d85610aca04f474587c1110621b43d68257830601fa09ec14103061472040cd791d2e04f42108e7d0282198c0408e8302e2147474587c50d12446c31a8e9b1d3e095c882842f00f91f166bc8e9702e2137a307cd791d2e020c09e854f23121ebc4118861224a4592217c7ad10da1fb488387451d4110868c7813c85070fcc31b910a8407020c2a78e971af205043438e9108f20fd43308059086220f441b886d1146220c3d2913723123a7c70d90db209618c474583fb0096108209ec0830a9e3a5c0408e831af205047428187085e04f4028805700aa014c73e8e3b1c0a071c341856905063a8410182fd22c63a6209ece85085e0ff474b8d79030e0504041813d0c1e15842b485651d42197c28e8e8b09be1f060258141180e3014344911b0c6218d474d8e9f0a86108c80d91548c1f3a1421781410d0e183c038821e8c1f020c0a08e971d0a10bc6bc8e3b0f8a3a84307867f01023a0c3e090d90cba198c74e8e7d050a1cdc10147c19af23a5c0c384de8c1f0504343860d838e087a09ece85085e3a5c6bc81870282020c2a780811d06386c8c487af0f5a208c4368861110a227c3f6858d0be204f42b4856500de3a8432f909f1d321a2488d8e7d05fa183474d81c70d06080c8c582a7207a1e34751413d8106153c74b8d791d0a061c70d91890f4a228c3e08e3b01d204f2217ce97206a35e2041ce9701023a0c6bc81410106205c6f88ea10cbe183c0c480eb217201bc105913d1cfa0bf40e0805703e61fbc4118885085d42e630781411be23a8432f881701063a5c6bc86871d2211e402c91230aa220f44bc886d069e220c89e904b0d1244dc0098e8b0c62108474f460f810602047418d79041639f402b80811d0605046bc8e971c3637c4750865f23121ebc41188850d12183c3d6886d0fda020c40b820b1cfa07cc17e836502ad37c640b80831d2e0c6c6f88e1b223244f26f8c0831d2e02047418d7902821d141058e9f1cfa18d433180570d1242f48c448179c7635e474b81710106205c73e807f0282198c3d787ad104621b444287ed0d12441c31a8ea10e8a3a7a40bd18f010514fe1fa9160810705043438083043d147601a90ff2095137e441808f90da1eb403f40839d2e35e4742818700fe050485c8ea10cbe1a1c8c9881700de0ff4341843f08f6071c6bc80811d06301c60287a70f5e229441187b3110a1a2488d86310c6a3a6c74f82571be214fc88280eb0096150c015901b0846020c244848b0136147411c84df0d661a64047453f9af202047418e9702823a140c3919307fa205c0378683087e1a1c23d90b90f5e208c750865f110a1a2488d8e9b0c6a3a7c75182570c6221846038c05032a14fc03783fd01be137c26c851d02aa005480d453f881e14fc15886b6a317071c142869504061b5417e87710e45147637e85bb01e6147212bc2571e2914fe28f853f0a76103c2c786b10be21a5c3c685ef0b75) (ReplayFast.packedGroup 6 0x3e6c90486dd1f02481429d8e131d463daa902d1d90f4a417c1218f971f361b749028f80a41347641218f971f36378402c8f6b0dba14ec7c051d9a3ee37848ec807ea40300bc03d453ba4023d44235853aa4030cac4418f9b04863e5c32e904a8a77090c7cb8f9b0656220c8fb865d0cae39f402684ad094e447434482431f2e34dc69a86351f3e14ec9005207809a4472902d1f71f36090c7cb865d09a2424c7b5520391060cac03d5201899a16ea8f9d1f31bc147de6f0824323e63e5a8e8c2431f2e37848e891f388d23e328e8cde123a2014c8f951d1a3b2090c7cb91f71d4e18e48e88f9b0cba378488f807ca3ff122c205511f8656447a8ecd1d91bc147f61038f22a3ef47f48f9ce1323e63dac1218f971f3613448fb51fda3fe47f477e51ff9f36090c36f8f96a3fb378402991d100f6378402982431f2e3e6c3d28fbf040a3b048fdc27b21b147468f98f6b1bc200d47a880331d4e195c8fc91d11f0147e623591a4a3e73e6c1218f970cba378402c9093214220f4016888323e647de36e8f80a3eb058c03e51f384863e5c6f08033006a00c47538f511c6e195c258842323bb150c7c6889b1f3d47467cd82430dba3e5a83dc64323551ec632484712349090e6f087b11ed641ec7cd87b11ed6090c77e91d108123b028e8cf9b0f623dac3338de10412426c75351cd80963f028d2c04711391ec63d882431dfa3e6c26886e11f01444e8ee8de0a0db19248e244d989b241b281dc66922251ec61218efd1f363784709903b1e461ec47df91f1041e3b02429c8530f511ec681d8f23234a37841218efd00a61e943d8807b00ee47cc6ff808523a2473471b51d1a3e637fc2208de123ea47447a851f5a34a19240258215083e3a9c245823d013547ce2208de1239a38dc02191f31ea23e34232864923e947ce8e88de0a34b378401982151d4d40ee6f082431dfa3e6c8d28dff207600b40018033006a3a9c7a8864b1f1a061c8f987a500fe110423291f5913a3e028f9cde104e2014c418503b9bc2090c77e8f9b00a640ec3d387a50fc63efc8f88ec104123e867d08ea70e9a47bc7cf51f18cd221ea8f7c2d323dd476e3a68fa0a34b37841218efd1f3609c4029802f010a472481dcde100ee061c7c642439f36476c8d28dff041a3b04334824323e240ec70951f19bc247c47b584d123ba3e028f8cde120f7114c7c642439f3608347608de1234a37fc01791db04863e0413c8e1309a241ec7b551eb8916474e321840aa0f73e6c3348565a0f6378213cc669005e474a121cf9b041a3b0433482171e46084c7538de1234a37fc01791db1a6634dc69a91eb23aa479c03d90871c263dac3d387a51cee01ac7fe87e31f7e3f548f681f1231a15942b084d91ea209d413c82ff0b7619242de8fc91c6e0b440e881d70486190441088b30edd47be32081d6a3d711046f091a51bfe00bc8ed8f9b00f61e9c7fe91ed23d63d428f6c64321f547ae2368f6b23d3199c8f3c02f21414796241869ea3c30aec19351cfa39e3daa813d0270675476e6f08057041a3b028ecc1831f19469610b8f2323b23e6c1068ec10cd2378402b82131d4e00cc8ed91e103e209ec70984d11ed6469489551e3a2a21e928f0cde1006643ca8efc32b00ed46966f091a50892011c7a851db9bc23e048ed91dd88ca3e328edcf9b041a3b046f082131d4e00cc8ea80d51c2547660c08de0a3af1d447cf51d58cd2015c8e9c27b00f642140f851d188be3e328e7c4d11c2547368e38de0a397021413d80c0a39320c43d251c782fa3e328e2c46d083d47063338059005e470484951a59bc2110422784492349470e0298ea3238341dc03c519da33a3bf28dcc05d237146fe01c823d20b146f601f82d103ad46ee0308305231946e6042910ca18701943318637088e430a8dbc8570b3946d61ee833ea367167c2b740f5828e03d28d8c3cb1f553bae2898eea8407144c10151af8b5218028d6c0410c8646ac16888350f32075a8d5c529081946a628f8130a33b1ba436f919d1f01469e40a833ea34b3e047a886491139468e2a9844b086146861d883e5233f0e1413147978f2e20ea8cec4cf1f35466e1068f96a33317ac2b55197860a44ca8cac11923270edc8c7c5dd1f49462e31c8688906f010420681d70a3e20da264c0572311130e26185a309911026337806504de406a144c03f08110596144867d201504ee0748165027514fe031853e86930d241f251858fee0dda3ddc05f1d4609c43dd517f85760bc2440c865110145d611b862e818b16a42d884ea8187031400480c2a2df16bc2dc84e6a2db150c21151658c461ac28b0c48b0d6d457638a854490a33a6c42884fa881314a4204515987a20e5a885d1230aa2442a8abc06122d945561748544980b18dc6025151a0be3a6a8a2c6370d1144f6809858e90eb1a5443a51338c6e07ca898c11501e944be31a8688a18300ec86051258c7e1032890c6e9028143463bd90d0a23306ec53551178c92107a886c26d206d442e41d90130b1944161829128a207071c01551018c9e1f127e0c5431f8143fe6008c030b7543ee24b840aa1ef01748a250d98cc607c286ac67b087d430624b9052a17b017c81a501ba0363a6a85cc64f083d429e2d485b109cd42561e783248faf027401547b78fae1eda848c5d7076e06c2823c7850c0d40f62eb81aca077))) (q (q (ReplayFast.packedGroup 6 0x4cc0ce81a90b75090e3248fc88277019c7db412fa13604bc09d82431bc234dc69a84e309b615940168033006a00c47538f511c6e192c869911c8acb37fc121813b09c23dac6f084d51f02113c2b2807a9bff090c09d909b09c23dac6f084d51f02113c26d84e30aca04bc69b8d350f4e1e947fe87e320be3a6c8498ec10c16071c034820d0412083c77e8ea71e4646fc01991ef20b2075c6ff8f9f04720b440458e3700863f047a8840b091602ec0d48fdb0b7603bc015511f8cde07c284dc68f025d420e84091be9f2f182c0f84565848604ec2b28de0825f04ec1218de1025e159602c911e825f04ec121911f1f2e19846f084550aca00b401a8f51006238dc0178dff2126426c75386571bc23e5c22a8661107e20f43d7888321060b9490291dd025e3e6a902cde102be01fa841d09b1d4e195c7cb813b048634dc69a912f1f3e0bbc2a181e91f36094c097822100d2420a097c1e9017204ba841c08b07f6071401580ef021e3e6c25d84ab210515966f08f9708aa19842b251f380d205928ebc3b90265473e077812aa38f18e401987a70f4a1f8c7df886703ae43648a3c3a3044e0dda84dcde11f2e451c7b584550cc2426a8b8c0332102466a8a3c13b09c2090a892c18700fd0dde331805721b2463415b83c305021ffc1bb511f89c23daa889c035030e451c88842838062462483f82829f4305ec8954f8d8a5e4492709c0351af1186e19588830a77198c344413b9f1a14ec760813b1ea2186c6f08e1300a600d403d832b110639dc7cb87a71ffa44448e74e778cc6412a30dc2431bc204ec7a884491ed6116c30d413b82763e3213bc6390066198c02987a70f4a1f8c7df886703ae225c86c918d056e0e8c139827709af1f0c3f9824c8277135c6ff8e771f2e1ec47c09113027539de6f08469027704ec12b8de0827714ec7608de11c26014c3d2832b1f7e220c09d8f970cc611a444b8fa1231a3bf49028e771e4504ee3d2905f09ae37fc09d804b0a763b041218d371a6a19243d88f8122263a6c7b5846d238a447425584dd21a53e8619588830a763b046f0866308d21a2226bc13b009614ec7608e131bc2135c7cb86631f423f047cf86351f1a11a488f4fa18a763b046f084d71f2e198c709844123b21e947df8053231a0cac4418e771f423c8a73bc53b1d82198c09d804b060a39dc34480eb0c6218e431a8ea71f3e0bbc2a181e91f361f340994fa18a763b046f08e1309ae3e5c33191d90f4a3efc43d92071df9135e6f0802f0a763b047c684d71ed619bc2b0c4532141135e324813b00964714240813b0c92012c236911d0a824714121809107b7133c262413b8a763b046f08e1300a6090c69b8d351c6e00c48e38f2302f601dc3d387a50f5604ec7fe881b102a39dc1ed860b0cde198c7b58f9700de3e346998f510c9211b486a84cf09ba135c2b085bb1f4237fc0708085018207b4109833b05a23a9a7d0c0470976107a699c03108be46aa1edc53b1d8237848e38f231c6e00c4709805302f601dc3d28fbf10723bf41ed8f970f4e1f8c1098fa087b714ec76091c71e46378470980531c6e00c40bd80770f4a3efc41c8efd0f5620543d387e3209a3a9c8b88f51009a195c1ed833f058e475c0f443db9bc2384c71b91c71e4614ec7608053006205ec03b87a51f7e463441c8efd0f4e1f8c8268ea722e23d448f98f8108ce0bfc0f8827704e60cac4418d330d1218d41ed92098f86229c3b451f38cae01346f0803100a605ec03b87ab102a1e9c3de87b301b637fc0d28085012e026411c848b23e6108c1989208a2e3471c7918de11c6e00c4709805302f601dc1958883241504ee3d29171060a04ea905c461228947ce02691f31d39482628f8108a3e70b1c19f51d79bc238dc01891c71e46384c029817b00ee1e9440d8253017e37fa0e8c2d103a1471e71b91d71f2e471c77e853b1d82198c6f080311c26014c8f9807b240f0cac4418689240b18e41088ea6a3fb195c90351c78a763b046f080311c26014c87b87ed0656471c03b51d79bc2471c6f082151d4e00c4709805323ae476e32082d700ee1f6c0eb453b8a763e5c8fe8de10302476a41bc643106d476e9028ea71c2614ec8ed8f96a40b14ec1048f96a3fb083c79151db9bc200cc02980770f4e1f8c8f791cfa3b63e7a8cec7ab102a0cea29dd1cf1ed614ec8ce51f7808e10728e7d1cf1f19474622a90a0a39f378422a86611c26014c84c8de100f601fc019818723fa3a9a8cdc639237d3e6e32b804d084514ee8cd82431c26378429d8f9b08ce11547c084cf1ed53e6e6f08053040a3a9c37ec03300f5163601a807c8a7714ec1028ea68a77090c6f08e1300a614ec7b5858d08ce186e2678f808b1b090c6f08e1300a618e401987a70fc6075c163820b1e4647bc7cf904d1c6e14ec7b5807107fa1a1c69b8d35099e137426b861b1f1a061c2c690d508f6012c32990d30846422437e84bb01bd186e30d86290486135c26e84cf0d0e378469b8d351f1a061c2c690d508f6434c38c458d8486133c7c087ab20261e9c7fe854f086a163427b9053239a3d4229dc7a520be378422a90288487090c29d8e12848748147cd82431f2e1b747c08de100a601648e7453b84863e5c29d8ea70c7247dc8e88dff1f3619746f0911fa23e4766017805300f514ee7c691d90f4a417c8fb82431f2e) (ReplayFast.packedGroup 6 0x16c42d5856e8497093c1b5824aa5a7178453152d1819a10f427452cd8b921c1c3b7907325994b3e15480e4a59b14442bd8534a56f0e7414c92b6a4970df41bc81f724954b2e2809050a59319540f452c783ee0862962c34d03f60862961c5eb087a13ba149c72f0bda1dfa147c293070a0a3a960c5eb028e15ba95fc11b1f894a761db929ca57b046c7f852bb8e5e3a2a252c5c12452129295cc0f703294ade113824ca56b024406f525da4ba1db2952c73d25494ace08d8546a56307d470d828ca55f192c0f452ad815e06b2955c3cb05193f9e1e58fe6a55310f4871529186c64a42953c29b044e1aa404a824ca43f487c45652a5829a0c9a951c2c90f854a862449014a53f0f2c15583e4a53b04640d5529b8d4a13dc444528387964a0a910c3a90b8e1c1c3e788b324414a561e483e4a52717343b644d7844e135a947c31700da4022918c29b24614a363e187f3049148b62eb922c87d30d5c1f4528b8f164a26159860894cf1cc43bf426794ce29641b0826694db1e1c0ad4a4d894216642fc426784ce287c35383ab14ce296494583ed149a0f941dd83cb079a29b494488b91f5e1db47e9928f13d54a2651886c30ef2178494652178a02038a526d29314da299c52c928b04ce287c1d989eb1fa6229c3fd8fad06fa0de41bd9295149a4a24192871b242e4a660678ec0a42f28c490b86c30ee94a260f581f51462485c113829b25114a5e0fa828ca52b4a4c5368a6714b24a2c1f68267143e0ecc4f58fd3114e3eb40cc83af147e0df41bc83ab078a0adc3e1822714621e2c53585e10ef21af40678290a527299c52c928b0f0e0fb2948c3b307d14a3e2de85cd036202bc532528d8f1629aa945ca67056629627fcc0af1ff14a26361827ea50f13dc2fc528385563f9293cc22705360932910c6ab0b9a1dba534c5cd0949299e93c8a6b037248841338a1f13d60e741b28193032a03dc08c811b147e299c2df928714d215dc9415287829a29341989285856e1c1c45a500386ca064c06e819501d6019c0639002a507177c28885bf0d4e1db445688b110ae21342fc84f109ee29942ee80af20a206b420180f70a6549e61338a1f21de175453285d713d602542e98a670b7a48841ce84a511621e842e381a7147e03dc937c359032948861ea9221134e06ec9178a6aa4c71af43bc522f8bae43ba88cc5d712271e142f4926e84cf099c1ea89132442269c9249118a43f215c29a52198912498a85bc1ff219941be1e087769227099c489890f216e29ac0dc89eb055e41ba85bd0b724ca29b285bc2af1226243c85b89eb20df0ee405681ab022e042c06e80c920dd42de13383c1073e06e453590b711723ebc87785bd0baa2994352876ca16f244c48785e70a0e43bc2d090b70ef21dd42f1871b14d248bc2b7814724ce039a85bc5070d7a1b0c80b80cf1461201628690b684cf29641d8826713d649e4536880514d606dc2e285e1134e0ac41a48a4d078a0d8c74c8a310d860eb490f877886930f241a4480584ce27ac52c83b10ba20ac43c5921907da0fac526832f06ae0e1451f82b7100a48d4533521f91723ebc3b686a1243e4a0605891a0a4ff08bc93ec0cf051549e652c83cd07620ac4912426794b20ec43e692790b7a175c2ed8a6b14ce0ac490f8267244e29b2133c7cd14ca13dc05682b104ce269c2c285e124fa17e44388faf24f61db451f83670ef20d5c3618e99146149f62f088bf109a17e427880e6a4f70e9c383876aa4f30ec47b55277868e0f92133c363121e244c1d882b1015a03740d5819300ce045c0858266a4eb1b0c09a527383b20af417852718296064a937c5070c0949b628685d50c01499e0549266a4d708bc15280cf0da60f4c14852698d861de2933c09f005549963c2923aa4c7032480a5261855e076410c525f8c9e447292ec8411161496e7ef876a93ab0d944ea52598d4a495e1ef8fcd0ed949567c0849ca15f0c4c8578776a4a702c4073525182421522927c6a5093922d61d388b50ed549261dc9248a49b17a4300524b81960a2a924c5d71ed5491e1af81929faf3f5c3b352458d421db2921c1d905e5426e1d882a321354906289856ca47f10ec317523d86c60fb291dc5070c0d48e615683eca46f048417a52358ba643ba919c069005548c63618888a45f10f40a58570a45b179c301522b870a3f72914c8b1109a17e2913c3cd244b1e1c1f5522380de4022444c8890ef148864f58a59036a269a90fc6a514c948763538fd324374374124521987920d2c1f45217878e28c2402c3a70e0e040c16d880510061e8445681a70ede02443508262916b22d416d52158716097a909c38504bd484604881a6a41f0f343c483eaa41b3fac7485207824e3e92902c8570a613e7e04a8f9ea3bb179430151bf8556426e1e583eaa0ef0f2c14850278e3e1dda7e4c2b70f853e7e20285c71f3e127a2e3c3a30b8e02547e0c103034d3ede1af82b307d93ea67f587769f3f212c3e54f81904622c27b5c0ad03613d4612e8f4f84661ac2791c04b21713bf61e483411f513b060fa828a9c7f175c0d84d619c7e3b0403280631ac13b0671f8d8300c235a271fc05500ae016471f4ea780ae114c337807d20ee10c271bc643237d37fe8f782d3204d378632386491e9d34de02980768acb05ec8de84e38fb601fa26dc04123de3fd488841a98086)) (q (ReplayFast.packedGroup 6 0x1e9c7fe8d330c1608246118e3b25e209ec62c84d116f54b8e02781db0d690f6e03a8b4d07220dfc026825d07b52a66337844f21410f6e0258ba1161231840be8a9907b547062a88ea695332c243228441082211b462c91c1228231ba1edcb0907b6138e25786b687b7318462e828388ca099a03ac3db00ea31ac5a6828318aa012c5d08b09009a2fd40168c6102fa138c229846518b231742688b7b00a60754507c7db00ed138e584804b174231840be804d17ea138c0ea428380ea2d3463583db0c760a0c1228bf500922c245d08c6108be05f469988eda2c620d2141c5a70b72100c2638075169a31ac24d83db06fe0e441318283009223b40ef8a8691db2e840ce89f708062a62141c075169a31ac1ed802d16122fd424d863b03aa1f84419840b03a3117c630407591da2ca4476837f0722098c1ed81d119622d8c0168075182201245078d1705064bbc66884e10dbe34aa141c8ed06fe0e4413183db03a232c40168b6300ea30440248a0f1a2e11845dc8b8f00a60a0c6834a0f9962283c549c45f1a0d283e658807518222ee498387a70f4a3ff482f8a0f19a23a6c1048c3c941f2ee4658819d0b4e16d46838547051214a424b8cf108de2a4c04a8a0e80eb38dc3f0832b00ea334402c844900f501d69718e370fc220cc19587d9103601d48ec91ed26062e3a03ac45b00ea33c426784d11a562e3c042827101814b8e71b87e1065601fc69b844908b64c120e8c02d009a012c9718c1116522ee40e89307a60e341a0b1c05502c601da983c17d00fe34dc2298465260b2e3c668930389a233c20e8cb630f4e1f8c82c919b03a2190468b8c910ea234ba980c08501354bf697e80e691db039c47692fd89aa037297dc49b08c2102a97cc46709c2333297bd2f7198a119466452f7889e114c6734a998b4e16d4081854715312f06383810317814bce02585491d2d4ba6205907fa0fe01ea973cc1f0e9a3062497c31721f123e62688cf491db0f6c1bf839104c623e436d92e3182a2d9c01685b90b4e07543f0832b125e012c5968bbd2206131467a849911d9440e2dc85af0b4e16d40ba8d3700ee2e4c02c84d119a923b60ce88ec925f2d9c2dc85a7098e32d424d8a2091f30f6c1bf839104c616e40cf819d0b4e06848118049098e1b6c65a8b67177a126c12088ed834a27da3c7c46919510f6e0cf81a107b624bc0e290230f1e00ac47c88ed04824bca476c5a70b72131c1c8819d070e2d8c6959103051a30f41378949012a23b2881c2090dbe345a47cc37f0722098c49781a1033e071447c802a925f0f6c1bf839104c6067c1c381a125ce4bec97192fd125e0a340e3802b22064bcc24d9300a2072d8c9748c10925f4b8c0cf81a1125e4bdc8818d2b182209bc61e81c725d200aa881c92f25fa16e40cf85af0342126424d92f919ea139413783fd220630c297cc19f03421414980802b0c42107c97c530187f64be636d8cb4a5ef2d8c979c6db16cd4b8e97992e316c54bce11e824118214bae975827104da3102975c5b90b5e169c2da8b7904de2e4a973c37f0722098c2dc85a718d64b9c5a643db86fe0e4413185b90b4e0f6c6358b4d0f1e4b9e97c8bf5048a067c0d092fd0932126c62e8c5507f600ac0e38621083e11c410e478f969a31ac0cf81a1038a408c0158c5507fa126c31d803b18b21e3c205883516121ebc975478f88922c221edc37f0722098c2dc819f070e169c0d092e725e61e3c14583db038a408c01584c707fa4bdc5a48b3f16a62d5c02e903508922bd297bc241260224ba1edc38706fe0e4413192e70f1e0a2c97985b9033e169c0d092f704820f6c497802b07f6131c980d2fd093630a41368b7ca5ef2d2459f8b4704da08fc49743db870e0dfc1c8826325ce1e3c14592f304820f6c120892f0c5a189c31086d5053a24cc280850525fa107c24d878719810f6e1bf839104c64bcc3c792e70c4216e42d785a7098a139c97e83db25ed1e3e979837f0722098c97385b90b4e135426284e109aa067c0d0930104824bf497b849907f6408c6188cc50056050433780650c42075420f87d908821e3a980c4d50dce2d6297fd08500f54bf60cf81a1126e24e401552f7a5ee126424a8b52a5ef2d6424d8ca4a5e70dfc1c8826325ce067c0d08c3d25e600ac0e2862125ee32c41ed8cd10cde2d8c0e28c110072188497d841f0882428459452fb8b72169c97cc50109890f6e2dc85a725f20f6c20f52f988da087297bc37f0722098c61e81c518222d8c11e85b90b4e100c71b84c70fb224dc7df849719e24bd697a84cf19a14bd6337806525e94bce1bf839104c64b9c9798b62a5eb20e426a8b8ea5e730f41fe8cd10cde0fec658803b16524bc622490a0a5cf067c0d081c700560fec1fe92e716c632c4668803b25d230441048b291a2e4bbe23092ed8cc24282974c3fb1962190c01d83fd19a22ca422492e8a5d7016403d52e78b4e16e41fd84c725ce169c2dc83fb098e08fc3528938a5d3016484152e787f64b9c120893909362ff410486e519594b9e5a382090dca2d7a972cb670dbe2d32497c19f034224bc496802aa5c708fc5a347978aa21e5c89152e183ea0d3411052df88020ff42b6469b8eca1a6c2dd52dd8392071c145481f8bc206642e2881ea5b7144c2a352d985de4b2296bc23505214b561fd83ff097d0dae05a81b2849f) (q (ReplayFast.packedGroup 6 0x118422a8d409a8b2c542238b1095eb01d446286950076059c1c8819f06fe068469e864f204609746a28af516022c6411e8039233611343ee8b150f6a138457b930109161ae26a2c03b118a119c22a8cc509c2038269ecd3d08c2119c6524d3d9632116458848c5a24200ec220816700ea23146a2846908c22d7401786df182a32d48cd84af1e461f845de832b2205231601d8167168206840cf90230f1f11843c740f9a5da059201dc0f902ce00ec12bc6df1a15059636f8cd481f3095c0b293151a7a00bc0d0819f204601d432881c5033a1a549828d4107e618dc26a84cf1702021402991d90f4e3ff43d9840d0816147c24586b50472076c0ec8097005604cc5d580f9020623143c8530584ae059498a93051a7b06840cf902316a634f45b38035262d4c560b2816704ae1b7c98a8b4716ce00cc98bc4cf25da2d5a67cc64f19f14c560b38257007600bc98b8167262a30220b2c16702ca4c663748b5882cb16e42d381a1033e059481184c100ea1944893912182ce1ba436f8cf482cb059c12b803b260a059498a912102cd4c5e97681658d0e16e42d785a70b6a43fc8b886df00ae014c02a8cd5185a2e045ec8165062e088a98ad1710dbe014c68584e1170d4c1601792ec9a8b2cb469ec6df02cd33762dc85af09c9095e0b3825716831b7c59647bb8a0a099a3d6c0850f75095e12b8b1102ce1eb43748b188f5b133c58a84d50842017c57b425795ea059c0cf81a10f5900ee0b3819f034200ec12b8af516221eb68118b0123361b7c3f18b2d10fe06840cf9023160218e486d8cdc84af059c3d68b5316821b7c3748cb5194a330412b87a520be34f46a0c4cf194134f674f889b197a1d0465c4b41805e21fc44187e30656466c03f807b17fa061c02b8c7f040e30a23d6c16700ea0e440cf837f033a0684811825d0f5a2d1c31c80331a7a21fc44187e30656075c03f82c702be05c40be8b451682012c8704d3d8342067c8118b470c721b7c86d86e916ce2d5c2678b588f5b193c3d681a1033e408c32786df0dd230540a08cf9895e45023d6c02f047a466c8b886df0fba1f8400480590f6a0cac04d848b0dd21ad43d6869519a900ee0b3803b00e9312667c867d0cf2312267ccd410d0231021edc059086100ee01d87a706563ff444183db209500ee12b803a8f5b1eb45ac8cf523b213845c247ad899e13445b391d9172100ee3d68af500762c32670c4cf162900ee01d8663160a081c580919b0fc220cc1ed403b807618dc0cf819d0d12183c43f8afb1ffa1f8c20691111c6e147c5988b0105d2012409947ad8c6e067c0ce87ad0d12183c43f88831ffa1f8c195912515ea2bec01d8e37081a4444580851f1662012417781328f5b19743308ce10f4e1eb48928cdd962a1ba466e4ce19ffa0f6a3d6d12516590f6e33186610cbe197431b86e90f5a0f6c5968b1519bb133c58c43db806a44d4205848b07b6337469e84cf19f133763268cdd224e350266ec64d0df61d046a28c4d19b31a5484443db99ba0f6c67047ad87fa2c5466e8ce1226a0f6e3a08cd882cf01d45a683db18ca31840b38c51161200bc234818700fe1e9c1958ffd0fc6220c3d683fb07fa315462c866120951eb69828c550c6e444473b904b260e31cc611865b0cba31dc32686fb038e1eb46375305833e0684811930517ea00ac31c81c70d12198c611421b838a071c10d53138a0a039a988c3fb07fa11da986c43504cd059e1b28c6107b6319403a819f02ce05540a982fd062e0c6c611930d26224c2c0f9805716114c362da931321da099a0b3cc61033e06845e7930d02ce0fec98a802b038e308a0b3c19f0b4e16d40d08c5522aa2e842a3852902ce237c46e802aa2ab067c0ce85a70b6a04b48aa812aa62b0f6c0f5819f0342408c10e531388821174231930f98aa3174978c64f25e14c365e78c6107b631949868c23261e4c462348b08a61f198c985868911060cac584817100fd4c369868c5918ca00b45e785af0b6a2c242348171261e3154988856f1fd2141423d531180fe1e9c7fe91110e8a31ca987c05508d24c2c016804d00962fd45d091890f4e0cac3f1888303ae0b5c63993070e8a31da986c02d179e319433084510a7e018c41f87af161205c403c530b8c6e18e462a804d17e94c261958883260f197c3445305809a012c5fa904d17414bc6257841ea5c7191435843db969a06840cf83db25c600ac1fd8c5500760ff462c862b00ea19141c8837f18c21114978825d17ea1ad4321848b081620bc41a905f0f5e2c2474f930318ee1d2c628530380b24bba978c3fd18b20fec62a8c6100761114104821518463144584806522c24bbe0c3807ca5c701d40e2837f07220974316928f8c8a1aca8b0c45f0f4e1e947fe905f226a3a7c639874318ed125e31186b887b72c2424b867100ea191400b80190d2a18bc63083db18aa117c8b084cf18b24bc402c845f0f4e1e947fe905f226a448c63986fb18ed45866308c55169a317482e928f25c5125e63083db18aa2d34584845f22c2317424b928f174205f44768288a51f117c016804917ea47b441a87af00fe01ec0af818702e2015c6288bcf251e308a8b0c3db18aa3184584845f005a01d41c8837f25de012412e8bf50c864bc43d38ffd22c2102a978c25718c14bbe1ed8c5518c22c2422f8c6f005a2e84027817d00fe) (ReplayFast.packedGroup 6 0x3ee54c80fa89272a6427880e4891b067c0d081c700e200aa07dc5af0b7213c4273408983da3044658864300820fcc27885a70b7212fc54c8b8f037e059c5b18197033a0684594845b00a601ec82b87a70f5208e47fe87e30faa02ec8e9840d03ae010c249848d07462ee42918101020603ec3c8808901ca0a5c12687f3037a17d442150578c86010484090589533059c5b190c103da059c5b184f10b720e441bf819d0b4e068414b825f16522a6482b80bb097e4cfc133846d21f5415e0f68c1102ce2d8c5948047008632c45dc845b0c8605d403f87a71ffa37866998d06953307b4608816716c613c41c8837f052e097c5948de1033e0684668844f04ce2a6461e81c700d200ac0238043196211d45dc86430aca083c6484a9983da30445948033153137860ce85a70342006496a80ba83db059c5b1819f0342071402281ed187a43d46f09023005632c41fe8cd11652415601a90389bc343d40f68c3d20aa33446f08be320ae2ca46358e9b107e1ebc108807f030232426f0d05509e216e42d784e702ce2d8c6f090c181aa31aa6f0cb2921ea43046f08266a18305a403f4de183da30f487a90c10f4a417c6f090fb8dd2345a860d05500a243d40f6816716c6011427885b9033a169c0d084bf0176094c635905716524cd4133821508e9415e82a8cd121ea07b461e8067217a2e3a82ac05121ea07b461e816716c6011427885b9033a169c0d0806b00de2ca45c78be320aa32c425f80350176094c635826d0dd201ec68b87a51f7e07c40f7866d060a34d43a58c90a0ab01bc0358b2900a22f8c87a81ed187a415468b8663210e324410886e918d541565f18b8f187a0e441c3838d08da084c10a8c6b05163244191826d060a2a9a0f6cb2903da067c0d0844f08b633446588071204507b627885b90b5e415c0f6504d82de01fa0f6c16716c6068402284f1033e408c0e2802b07fa099c104847482cf02440f68b8f02ce43d48268c3d00d2081403a504d82ce2ca40f68b8f09e202448268d1720aa084c03a505580ae07ac0358067042a4cd2826cb29005e015c03d87a71ffa059c0f68b8f09e216e42d38091098a067c0d08687218232c48118e7d00d611e20b3cb29005e07b40cb8c1102ce345c233904d187a015c36e807b22e2471a826cc111652059c68b846703da2e3c048819f0342071c0348075041632440c0807f0f4e3ff43f190c1209a32c45dc83fb2305059e0f68b8f0122059c61e820d00d200ea0b3cc1102ce32c482a90f5a67e2ca282acb2900ae00bc03d87a520be099c6f0c46d1d3633420b3cb29005e116c0b391ed18d620d410687af187a184e02b807a83db2ca405e84f10b7202442d781ed0c26415401d46138c2632440f6802f033e067499f8205041a47646088d170f4e18e47fe87e303ae47b48f7904d058e32c46978bb90096150c0994613841607b699f91d9210a02140298c3d21f62f8c0e0802f23b21e9c3d2832b1ffa1f8c82f883111063a6c1368cd118d607b48c690f50c2619b468b8791025e03a43a58bb9192237841098c109bc313c42dc85a7012213148f691ef1962378402591c483db0c140f6830f192204bc3a58d170422462c60850fb987a00bc029933f23b21e9c3d28ffd20be3a6c66890fb1f7e463417e930ca1f7182c331866d1a2e34d4742846d21f632c299fc4651a0d4c363d2905f033e3a6c668806f261a057281bc27b0cd240da97cc44f25f14cf662e8cf5207630c299dc5d1075a1db299cc16915454cde632845518b14cd661e8be319a23244678866f089e421a999c03b2666033457b40118022041a999c0bd01b94cc6397856aa65f05c42a98ea6a65b0d440a69304a59b0404966532b8b7216bc2d385b516ae08f487f532998721b7c6205327971609b461c532597e209b45ba532397e243dc60653218c5a1ae298fc42519b94c761ac8218a63719147f65317841230b20b3c45b02cd4c5698a8ca908b6339a98ac45f08ca3292982c737064d4b660bd82d11381466e3708b2ca28301ec842903a807700ec073510d9862116c6144aa380ae43cc81d456180fe05f461a41679c6e3fd48f6403b8076134406e403b80762a8c666803b15462c8c0b38d1b0cce2d7c01785611a05440e5a48c41185a1eb45bc4aa38342067c1bf8391154609740e280750c8a14040ed802b0c561ac25a9c02f006a2d4a791c66721412d1e02e910c954701d428086b691e30b54551416780ea1a54478928f02cd2bd6019802f168d059e03a88f119f200ec0b38b5f164632b40178af5181a38dc32187e106563c8c84191d900b2466a791c4491e452bd657a8651220645028cdcccd09c22e2a890c04925b1440e27e826691e30e441bf825d11e22bd40d0819f2046133c83cc47704cd3c8e2678ccc92af016483c8e9e91e319c403a869506fe0e4412e8af50b5e0e1c4ab88f10efe082479148f18b6a19c40d0819f06fe0e4412e902300ea19440e286950b4e0e343a685450e0618bc00c874d072223c2791c391070e1b545e0c4d50515255e1bf839104ba2bd40d0819f204607142d385b50e8615140ed802b11e33f740cf819d02661a3c4bb8957178223c257ac1a1033e408c26788c5162a2c442228b1e918b2314224845f199123166508453195100ee03a8391033e0dfc0d0803b118a2bd46a2902304ba33e26a2c4cf1a8a))))) (q (q (q (ReplayFast.packedGroup 6 0x23e45c946b58d6a030402384f10f2311ec13346b58d6a03e41fe80c100ea067c0d0848d0f22122c25e8b49177201ec3d387a51ffa3efc5ba905317fa30a40e28897005601ac5af4bb9833e06840288057005607145f84b4981f20ff424681cd04391e4607c83fd091a030403a819d034202ec12d821c8d6b030403a86e90f59148e5fe8ba90ca2096c0f482e5044103e6060807501f22d2435a802d006a00cc01885230f2213c45dc84bd08e92ee60ce81a10176096c5fe847911091e4603a819d03422e3c5dc80bb04b62ff45cd864f0846150c604879118324c8c83e889a8d6b1ba435a92ed00ea06740d08cc5096e035c05d8b810472096c0298c0100f61f6c433447588ea099a35ac0750d2a02a405580450086011c35a87a700f601fc02c805700aa057c6508bab180230b45ec86370aca24bc64146b580ea1f8c5f18ba917fa18e40eb86b505ae193465c4be39ffa4bb45d5882d19912d2603a819d0342316402c87ad00f61e9c1958ffd0fc6220c5a48b7501764c2c86d4b75891612dc25e8c5d20a631525a4c0750472096c4338bf48f5b06740d087ac81f303045a48b7501f12f2611c80ba97732e3c0ce81a116be02ec06b825b02812e3e25b84bd19492dd603a802d006a00cc36f8b748a4716e40ce85af0b4e16d40d090ff0a4632825bac19d034232d42918c1496bf06740d08b7d0a462dd25a4c0c100ea06740d08b8f0f5b00b401a803318aa2fd4291c4bd03db096c05d4165805a4282060c03b018201a429181652652308a0b2c03b018201a4291807503da05943d68b49005e4b925a4c6630076014403d87a51f7e43645a4826f214231625a4c663214233523d6c03b00a231945af8c391a3600bc8a0416582ca1eb45dc8ccc8f5b11543d645238182135401d80c100d207b42918b49199a2d7c61c802f20712d260f680c10a462d2433090a1005e4c645a64b4983da31643748cc48a474be46758455198903060f6803b00a201d45e486510a46333462c8b8116ae02143d691d90f4a206c060827117c6335259fc5010d611eb62338cc5088211845498ca08a4700ec02887ad08aa19845a4806d23ce198422a8b3f2132148a5a4c4550076014461e802f169a2cfc81a8b48987b19848e847ad80ea31945c58b5f17721eb468d8bc90ca207b45f1c6950b7216bc358850109cd2f260f6803b00a201d457a816500f61e9c3f18bc917c530460fb828a97c7333462c932b10ce30025e4caf500ea07b40b292ed007608740fe806d00a22bd403a81ed02ca01ec3d2905f0f4e1f8c00f8c65181a2d7c5c58bdf1c6e420c3d6886b195a190468d8d2310eb21d468f4165a1164cdc5dc8ccd08ce11846628ca119f205925dcc45508a6340a5c8cb751d4630525c7d33718b23194637865d214107b601d807103da08725b1c46b25e12d16632846118a91e3e334903b03e209ec5bd41ed807601ac038806f00a201d40f684cf16521e3c6378c5518462dec6328b4d08c209e23c7c78f168a2e4436f8b8a968b148c3d28fbf2652225c8f88d1a965311ac549478f80ea1104549878f0ef732b422f8d0283db00ec3bd81ed1652119c2348ce6965333ac2328d0283db01ac038805116522d7c5c5932703d92ca6028807100de01ac3748a99970a2d646188523010a09b48e4452380fe4764291477b870e00ec035839100e20a2c037807518462dec6328b4d179e3174017846723aa476463787a50d2a19ec7df910718ee1b543bd8c7a952712bc73e49278d6213f4273489da206308a039c43700e520ee21b8472905f14ac16a89c28f23193c1fd8c0908d2071c2dc819f0b5e169c2da81a10096123401590ff00da19845e481710aa614fc41d9013203a497c21184af08f1148e0b48b448927243447481b9124d09de5d0852918a9065e0cf81a10c5618b401540fb8c461aca044c18300f901d603a80890a0a33c205fc44100f501d603a8267017e2e3c03580fa817f099c03a80bf17c601bc07d40bf832e32c403a8013011233c405f8b29006600bc6088b630cae227205fc277032e32c403a8013011233c405f87b1113a036c32b821c817f01d40288b2902d201dc3d2881b017e2d8a13bc26700ea01c407dc0fb19a107b68ec80852391065e1338a931651059e136816f060a34dc84281ee80eb01d468b8b2904ce11a468340759652022467880750f6232c401a8197177207b4608864302ce30f41078c9102f646f43ec87e120be0cac69b8b8f09a213546688d2b00b2199c13b416780ea059c0cb8bb903da3044635808919e2015c249882f1f7e40ec97a8d2a8927022467887b11962190c6f042778892424a0f6c08919e21ec46588035033e06840e28045041208540158c3d19220ff402b817b03d9065e0b3808919e21ec465880350722067c1bf819d0342010c0cb825f038a08240ec802b187a04ac1fe805702be07b666884492255065e0ce81a10a0202ea0b3c08901b633c203ac08919e22d8c03a816719a213442678b8f1a5602145948053041a40dc61e416784ce03ee59484531a0d02260b38b630112011c1fd8a99171e07b46088197165200cc02980fb091a30f42498c9121ea01ec3d387a504ee1f8c7df8d1723de427c69787431a69124e594933f01120fec0b38b63008e03ec2468c3d1652124c54c8b8f00a607b46088033032e01ec13b82171a2d) (ReplayFast.packedGroup 6 0x1eb425e80bb0472096c5fa807b0f4e1f8c8a690588ac301d4060816518b20744040827918aa318401a8c5900b2458403d44758182059462c81d104cd09e623892f083a31104224844f261d0596060807502ca3184232845f18ba2d8c62a416598c205940358b7b07fa03042468c2300ae07445a6827918de133c07041d182ca01bc5e78171070e0ff4060848d072201ac145801f1846015c040867500ea19142d787ad22b601f462a87a70f4a3ff47df91110f1e31cc63786950daa18bc37d874d0efd05961fe80c1091a308c02b808100ea067c0ce81a1007600ac0cb87ad22b6071462a8bf50c8605945c98c6103a22f3c0b8807d0f4e3ff43f191d320b209de2458bc883a3071410c8c6118ba16bc2d385b503a206242a382770c0217dc4c541d198c2067c2d3815522aa4b6c5d0827702fa23720b2c64508b6317425b86b08183004c01d8047018231540e880130076010c0608ba1008a2fd40238c55010205941078c51235a31820b2c0c1002600ec0238c55008a2fd43218043174200b4611805700f61e9c7fe8d3318c10306009803b008a010c023802d010201d406084750ef615840b2820f0aca016449789bb02f62d1403e86b50f4a417c5c84b45996a470c5be49bb802600ec021802d1e462ef2497cf2319291ad635a817b11f343f43f0456599422eac600856519050596009803b01821dec0b248978372265a2b0c0130076011c2b084b701521ada3bdc07510ea020223ac77b0182004c01d8075010211d4009803b008e30a46168449005a21ee7918c4090eb004c23a803a8ef7004c01d80470182231403a808108ea1dea416c66f20351dee016805700f61e947df905f20763a6c66a45618ac2112422d8cc48ac332842278ca482cb035c66e40c1802600ec04080c103d6095c02b8675008a010c023802d002e006403a8645262a05942b08b9b00f6415c3d387a504723ff47df91d32076122c8c08bbc8ac3011c98a8057008a00b403a807b0f4e1e947fe8fbf20761584699840b1812342c2459057047246022b0c04500ea190c60a84758c8a1a5435880b70d65059698a805700ea2ea45fe8ca902ca462455191db0f4a32d465c8fbf0d2a18bc37d8cbd0cda21ec2708b7c81830204060847508df11bc13344758102004c01d8045018211d4023802d0ac2083c3bd817d00fe1e9c7fe87e3105a31fc83d8bf8905b004c01d8047008a00b44168bfd1f1a4b9a416c6b523de32e43a68cc08ef732a46048c890acb190c2b246b58c8646f22b0c081002600ec060847500862ec42b0820f17491586009803b008a010c5cd80471752190c5d6802d010201d40c3807f0f4e3ff43f191d320b2122c11c91810dc22ef223ac0c1002600ec0228043008e00b46148b9d17e2190c2b087a71ffa46ac61a4257802600ec022819f0b5e16d4817821906ca1d2c1a781530add0306060845f186a117c040801308823f5401d80450086011c1c8837f070e0e3498a84cf09a24044741820f0e6e0bc41938b8718122ec46858c89029a09c4168817b13750306009803b0086011c5d48c29018205960be8ca88183004c01d8045008e2ff40218ba9010200b41c88387262a083c268901118fe2df474182d11a6e0bf48ce408180ea03040408441110a2d140b284611a7a351447c41658102030403a8441110a1dea040c08108ea30e44168ccd04ae19bc0b24257810211d461c80570182319412b8cad006a01d435a807b181a1e9c328825b03d23ff411082e505ce2ed47c68d1e905b030423a80811872319402b8257195a00d403d87a51f7e40ec5ba8d1a88eb02040608c6504ae32b423a83fd091a010c0228bb5181a190c2b2882d191a01545ef892f02be01fc68187a71ffa34ca416c0810182319412b8cad08ea0ff42468045181a190c021882d176911d612b8075033a06846668875181a096c02280bb096e11d243ac05904ae32b435a8043176a190c02c882d806a01ec3d38ffd2356340a35ac257195a148e3218035033a068403d90570f4e08e47fe91ff0175095e03a819f033a06841fd8047097a221405d823904b6303401982571872071c246802b199a0144034806d00f62e2c5ef87a70f4a1f8c82f90591d4621ac3208d1b1a46312443a42578066015c03d87a70f4a1f8c7df90592076182c68d887b1716035c07cc4e108f102060608075033a068407c83fd0d6a095c0168035006600c42468b8f0a4602ec44b825b0101095e35a80f90182095c4168b5f07fa109424680471a823292416c0c101f2095c1fe882d091a011c62a88f98dbe32d2416c0c101f21ad412b8075105a225c67a86df18b920b662a8c2911f2015c416807a912f193c8fc482d98aa4bac5a442578d6a03e40608075033a068412b882d002601440358897096e133c05d823904b601ec82b8bf5264a2d2244bcc5d112e30c2416c2570d6a03e44168b5f899e30c402b8b5f099e138444bcb8525fe225a416c2570d6a03e41fe80c1105a308c62e80571726011410e4b9380ea12dc0cf819d034200ac05d81c50472415c5fa482d91f24bac416805300f62d263d28fbf21b24ca247cc0bd105b1b7c47c4257818203e41fe848d00861ad412b8ba1175a1b7c2678bbc84af03e45a487a71ffa20b412b8b7589c2133c0724b5f899e317212bc25718c12d260ba807e91f316e42d785a70b6a)) (q (ReplayFast.packedGroup 6 0x485492148758d9a1cb43be4863890213fc26248378e5e1df2416c06921751eb602590d324bd1e3e2ee81b08ef71b1c31746fb808a096c0f444a9895212e42dd46b5806a18dc6bc86610c6e436c01a887f10fa3ff482f840d0af60f6a333c36d10c5182e01986391af116e629582d7020d158602b90d88a473ff43f1883688eb012c8b6446f8c9211b48e28071223a3f54216c5d909023baa1c6c2d703ad09c632786b284af13f487140c1860a07ca040c4af0d61017e21680e5085a02041c8838700be0a44670808104ae2c8c216838700be4b740608b1f266610942288271008e41e2138c19f034200ac988826684af01d42168391070e017c148869501024ccc25b92e280bf10b40408b1f2666095c02f82090f622c4413884cf162a11143dd4271841e4ccc57b8b090b7216bc5968271167613bc58687b116222c7c1bf85a7071a16d41fe848d00861d3457d854705e22cc429488f080bf02045848b2316820204591933300ea12dc2168af7163e1a542678b1500be11443309093107a220c44d91911661095e0608081085a2bdc58f8b0900ea2c1402e8257162a11bc5918451206911be0408075163e03042168af7160a017412b8b1516124ccc3d88b11088a40d212bd333096e2c242678b2d0dbe2c8c3228257032e1ac2060c081266601d425b842d163e2c241c8819d070e0684010801300a202ec11c825b16021eec22088851622111422e80c1162a2c8c3ec848d1f7e2c14145903b0ac22cb2216c0812666035c040842d00d62c5458f806715fa01a4582866f00a22c2403a8b19089610248d1886d165a20fc59a87ef0cf2447c13490d1167510b60408b1f266601d42d785a701ae2c6430085f708de2c4422b826708e611ec1fe8b1f0bee067c0d0842d161221d48cd446f833e06841fd8047085b248c01541d18c86074213bc0651059074602081d083db0194455416581621ac2060c0410c864162040c075010203040f68165118a09e497b416582ca00ec03580dc82cb0ff4060848d03da110403a888502ca015c029910d09a22de20b2c1ed088201d4442816509a24c520b2c1ed088201d44428165099e4c520b2c3fd018212340f6844100ea2214040864504ee05940378197167e4c5213bc003006a30a45be9037196905962dc85af09d607b42208075110a0ff4060848d010205940ce81a1096e02ec12d82190ea609dc22f8d1284ef30a465a933917a907b6040827708de01d404080c104ee07b413c842d02ca3284291803b00a201ec3d28fbf08ea01a4616903b09aa335223ac5af085a169c2dc85b500ea0204060827704f232842918b5702ca07b401d805100f61e9c3f18e3721fe1e947df847519aa1e3c98b452380ea06740d084b701ae02ec5c0825b00a6148c60042778b7216bc13b84e504ee10b403a80810d6a191434a860b0806199a305d0a9194109de35a81650182020403a819f0b5e169c0d083fd091a456c305802b0df621ec13b8ca50f5a32a213bc3fd091a06840cf802b038a09dc01a807b0f4a3efc81d84e10ef509de13b8c2890f716bc2d38057186230d43d6c6010bee248a37dc3fd0182123437d805700a62de237dc38707fa03042468391051605940d0819f0c1600ac0cb86b5010201d48ad86fb16fa30a4136868f12851bee0e2808100ea456c1fe80c1091a059401a807b0f4e1e947fe8fbf04ee1bec24591d308164c947cb46fb81024b8c03a4277833a06845f886fb04ee415a305c6b5010201d48ad83fd018212340b28391033a0e1c0d0805100de01ac145856125d61eb412d82150176122c44e803500f61e9c3d28ffd1f7e102c43d860b0e9a07c4626489d97aa30a465a8c7f0cd2421a43dc0350816182c31f81f11889158600f867507fa19142b047ad8ef61b84652933d006a4bfa3bdc19d0342305465a803320ae01ec11c87a701763ff48f546fb97e230a4019907f23a51ad60608165085a00ec35a86fa88eb11d401d46fb80a20084662848d00de01ac54c46b580761ad403580e08ac31a5436a85610c5d1ad601d842d02ca020403a84750dc23352216c1650182020403a842500b210b401781ed0d6a00ec57a8b59042a2d745a7818700fe1e9482f912316da19cc3708b670df62dba35ac0750102030421681ed006600d432286b502822ff425e8c090846147c0c185f700fe44f43d546b580ea0204060842d03da10940ce81a104b602ec25e866788e6099a0f6c033006a06740d0827916a62ff425b81ec885b0164060808100ea06740d0842d0cce1ad413c84b701ae02ec11c825b00f61e9482f8b9120ae2df47518cb48d6b4c7c333c42d00ea020432286950d6202c435945658042425a216c03b00ea020421282670aca199c033806900b201ec3d2905f00b240e42168bcb0aa630d2333c6450d2a16e42d789268acb016403d87a520be3efc0b280810aca1ad4850860b0cce2d9c84182091721159601d80690ac91ad6212889d25d6447a2b2d03910f511d600f80210c8a0e441c386950ce218bc2b086d508ea135460845618b5e0e1c1c685b50e4e1dfc3a6870288eb16e42d786b50da9059603a816508e907462058ff520b105962b080750182059462c81d101023184239856500762d3401791e912ae31bc63b867118f61bee2dc85af21a21ad606984e68acb01d4060816518b2074402c819d0342) (q (ReplayFast.packedGroup 6 0x1fd693c87f516b143361e08a80a183401c0ca50b78d52025412550b196b20ca67f58b8e83ff05240ff832899e333c452a4b498bb62d22854c5db036142861a781f51c3623c284cc6550e31425e036900aa1270ecc913508b95fa07a432884be99e333c44d74c1186b63042843c0b32103045c0d543eb879a0faa37fcfdb0dfe16ea83fc1e90092065283ec35903be0862069c0d3051d172e1d285ca9f830d940c945cb8b963f0283dc19913e541e62d090eca0e3193438c50218bba045c8104af7828a2bda7decfbd15e9415e1d083311632414e7e69066a06f1a1c3ae50358e2a48da3e3d0dd0495091e0cc87c7048e069a05cc3b9017134d607e8d3484770e8c11d82d30592482216dc39b05b5409e024825ca04302d40d6501d954a0cc4556501b87421db2809c7290a3215aa7facd931b2a11446c74fe98bb63baa7ecc67f20e13f4611383a30f291dbe1d3876e9f4b194411142cf9ff61e5416782489f031a9c1d58faf1f023e5e2ca876c9f1b3fb434a8d2e9f03089c1d58ffb0f2a0b240d94bc98d4a2f22052c0a504c91ce61e885ef0e721b1c3c14f6b8e5e443a791c7310f05219643287229d830ec491347398bde18bc39c86cd0f051c0639e910e858b1c0428d82c49d3b0b0c1924df18b3e37c274dc2a103ea0f3c4544e3786ca08626f0c7070b92040445a42d986660b626a2c3cb07620a848554d41879249da0a1c34f07620ab494a413f8286002c09f4d3d886a11e269ac1011425348e1d38b8e86eb1cdc3ae42b586ea0ad46914d2f8c321b52193c1391a350b06160832687d70ec41f54d2b8d863c02614c3d118510f9e1e4834707cd0b2e33a862e848f0b441659185048d1f1e1d187c69a3f1a3c1104af785822bda3e3c7c70f961f0c3fb8d1e9a470c940f5827e9a3f0dd416482469a370f1438f90b115e9080e0a682029a2f1c443af4d0b8e2218ba367c40107f61512364c6c90d9d341e1ce824c9a071a5c2774cf985ea01241794cf5893e3e045344cf1827229f2675c40f2009339e32686b299c307240e3828c8ed343743b44cdd8ca21aca100c2bb0e261c341004cd58eca44e2368c6cb0da218ba668c5130bb2103c2a24ccd8086011417b4cc98bb240821b5c5dd076e0daa662c51b0b75330627584e9090e48fa093c7150bb6049a533c3d114cd32f6178865505e932e61798397039a08941244127824e3ed265ac6511fd9250e1e387fb128532c61e187c2995b0f1c3618280995310ec2724ca5878e2a02650c149216d325633e86d499231c141794c8d8a321ca43868bca99131b4c14a4c8385760c8a63fc3b5024602cc0d54c77914e31ce7d68af498df10d4635c5eb09c921d61c5825c802314ac008477b8bde21d43bd878085c30b841cb4c6582de376a630c2bb0e620c9262ec68f043d31660f3887a98ab0ab47d54c5188821a22624c5271e1131162f18b58988315ec7ec4c3d8d7a0a025d4c5db175112662e684990ed930e62ee87c498330aec60088550ec6306261ad08d0e1130c615e80eb05e130b61d0876a98531cf43c14c23873e0e744fc4c19857621541e787650401305638a812105ed304638981e105ed08de11b869e981b10d42394439886a13a2084c14b087215c2082c405093d0016084800502092ef60e58bbc98133ebc9224c01876a079c38982f29287250c13f41b38d4e089c12440b9817206ca4e9c0d313a52ff60f2811d05ed0dae091836a901b20344594bf98fee1f2a5fac111024600aa5f8c3bf14712f8e1da838b05c209725efc091256d2f668a5819297ab1a3c3ad4bb987160df41c88bb8979f0e2c1be82f297970afc3814bc98d4e2a6a34fc4870d3d2ef615e802a8e771c4c3ab41b38bba06ca39cc73b0e712ee67f19175072d2ed61de8a5497630efc1de8aac8e6b17344c042f98e6a0be25d6c04708451bfe37f862e85bf0b7c1cb4bab8b923f425d4c12703652e9617282608d9f1b3c31747398e7218ba5d0c68f08ed2e7611991e497371cc47454b9389fa410a5c8c7f7256d21ae1db886a971f1a949494b8b8242152a5c3c1f506490806317872b04020c9239ac38b04c91cae39587350c5d2e161db8fa4970307641114b7d8bd613aa5bdc4350ae12de61e3923096eb0eb490e4b6d807a476a35ac4470d6916e601e85b882cf015c0b34b6780ae4bba5afc4532605255e229895696bb11748994421888e10825acc3c724d12a662408a9888df12342374b578c6a4c1a1c6c64107192d4e1e892a4969f0e9c9664b4d8a364b025a4c51325652d1606592ce82c700c40b14b41876a490a264c469099120e602b91fa845b017441c41c3838608b240ec3f7103911fe1fb847e95f70a8457d4af5878a2bd259ac5e709fd21d62f7887490c717544314b318082474a596c065223d2c8e154924a9633172493d4b0d88be44d201fc03f1f192c261dc8f6a90d7176c903406380c621aa582c3b3035d1bee32886fa88eb194c23a448d87fa1232580c0711fd12bf60268e9c95f70f4c36781f911512bde0fa90cc95eb178c813477f8bd20f443bf4a99a20213024ddc0ad2539262e05792be8bff1cc419344ff8baa13fc2ff49439f5a1de43ba859b06161f0a497c38506f20abc12f4927876e06ba008c085006e0042478c3cf1d81237638a925091570a34148808b246521ee1da887a913b0ed41ad81d910f7) (ReplayFast.packedGroup 6 0x19c0ae82fd0f723a820e1cd531b3619bc8dc8d54801f1d1c0e1807880171ec42208209041a11b428a800b0096107c13c848b001e070e0c081851bb5003e007803323de1f743f087b50656070c02c8076838700cc7718df9047a416c03b400f9b36354c6f181d5047a00e43ee8dff0f6a0bf49808d5523e61b6c6f2400b88e20e2c0e1800b1abe354c01b803d1bfe1f7c00791a6801700cc00591ee8387376c7b38e3500b22db2007c3bd0fbe224c3df87d90c8207ac38d800b1672366c6af8d5307b214ac2dc823d0e12003c07482b90c2a35cc18a914b101209a40e1879480171f8419587df0f7e0e4471785b900162db228acf931bce114c7b844ab9dc63ae45518f6e895312a42558f67089e3de2255c45308ca3d72254cddb1b9e112c6e3447188e2376c0bf8d5e88e3061c0bd8e3488db35fc75284531d290e2e16882d31c710b5e22f80351d7e3bcc0b38e6e82c73cdc22f8f66820f384422f8e0a818b03146dc8ddb08ae373a062c0c508ca117c79f40c59e96116c7bc409b8136376c2248f4a813711142298db8810b17644df8fb50b5216cc28a86ff23ca0e2c1c283230f021cfa03cc079088248743a587430e8e3ca478d868d010a012c0268e291d0e36a401e84530fc23c341958e8502c63972042c441193e36a423284531e2e3c348fc8b6309a23a142378df71e4a382472e8ead005e014c042817100ee1e9c3d287e310620754136810680f31d2c3a38da90e8e1d2c90e8f1b08e2397403c8f0d02e21d0c794868d0d1e163c2c5916310c101e63a3874b193e48743a184711e3639740b8846d05ae11bc756906d0916015434680c51e2e47e45b184d11bee3c94704802f010a01e43d387b30136091412081079d0e084c76940c58e8e19cc3a1874b0d1a4874238846d1e3639740b882d720da13c4062911d193a327c08384bd09563c9486984dd0db23c9a083d21d0d1a11b43a387430e9611c478d8e5d02e20b5c88e867320da031429e85d900aa327464f8df70f8a00bc25480790ac61e9421f881b00d6137470491cb1e4d031678d8e5d02e20b5c88e85d91e52163c02a83fb193a064471489bf23223ed446c803101d216a421f80791fb201ac3d380c50f7a1a5408385b921a20b1c57e8e8685af3ca4025804d05ee06447148e8705ae27022c7c51f0a5644740258e2888e348743a5874708e23c342368e8488e348743a587430e8e3ca478d868d00b2420c756858f0a3e14ac714804b0846447424584711e2e3c6c2fb88508b1f1d1c3a5805921063ab42c7915110b9163e3a3874b00b2420c2c78eaca10748743a587430e8e3ca4347820d04123b4c74386410066420c6fb87b1110a3c5c3738f248b1f48743a587471e36478c02c81830b1e17dc78b87b11bee00bc03c458b82e2154c2c5521d8e8e1d2c7848f1b0e863ca46d48b0d106a1ebc01a921d00f6016402a8f0d1cba1a3c742521f80ae0222847c66f211d48763a587471e123c6c22f8da88c231c2430891baa11b42340eb4f039e163c0c22f8d9e98933c6c6248f289b1f36342228d8e9b6b36742228d9e9aef36d41698d9c9aeb35d42228d76a42b11247465209876642a2903c5b10b4615128ffc5d90a8947ee8fd818708be3c228fdcdb91b5211140b98dc71d0a35ca8f8c44902de3d9c7428e6ea3db174c7da504f8ba217e442d8e90864f0adc19345038a06413a859c2ad07620d22670c29f07bd318619883de96bf089c8598b5895ef2c64383921e8d970d14630439180662d7a1c6c34d15ed00f601e838c846f1b2c11b437f8722017c350837f04c52b5e01981408fcb01943f248ab99c222aa418c05b1061272e1d0925c9393272c56b85851391272e2c48583139547ae4fa81b7136131663238c58a3d3333405d51db8c9211b488e51d5a2e244cc8e9cdaf08b237428e8c9a3036e279a8e4c2f3239a0bc28e3c1bb119145de0a69176a38b279c57a89f4a27b292c57a8a6283cb44f4484404f83ca013a60ac35d1829006e00d8013017524362be8583131103d608680f491d324340dc88e8a38717842ef8a7ea37b194c21151ad8bd615b28d5c06f087d468e341862ea33b011c20f4a91897a2a4217cc2f90839466e41383dea2eb45c46d791751ba146462d885a30a91462e1c1837905e5462608c8194a30703bc0965131838a460a215c55108552ea61db8ba88c7b145c89842bf857e18f28c2c4611e7145c68b88f4108923d7a8c1c1c904bd46068b88daf22eb111c6de517188aa1184796516d9d0a1d6a07ac51b01e92b7e323864b05e5077e0ef804b05ed27364e689cb0afe2b7a4e6c5850aee27328b0ce83043d0be602682f8a2b70edc5de82f505e607145fa5159a29615aa306c1c50c1944d60e29134a2ab107c00b862ea29b28943558a70a28302ac0155131857a44c2387c621264103d615e80f4892f186424b463d8e1e18f289ec1b911c944e61bc8782a26b071c10c51339eb23dcc22a8dc8a23f296c0dc89ec912f225c4d281b713d1225e0dd8896975b193c20d4a918c9e2eb2027c11d009d0b8e24d8a9085bf0b8c16f510d8ec20aec8ac42f9876a011c02582f8a207019c0348c82a203076498e478f815e1e3a87ece211b2605ec7114e219d96362c0be8e20a1f7177c25250f58bb62c22871c2af25f9436600e80130265342e3858d0aa1a3120405885012065)))) (q (q (ReplayFast.packedGroup 6 0x111422f8b1689571d943b185ad0ec219cc39f92df0c5d12a63728cb2894f225c4d7847194c206d44f9446f899e329a236c6df19ed111e399856a87b31ba4663438b8716111c2288caa8717332c22e8ca2862b1b7c6a342d78db6346216ac67f0ad21cfa15cc67b048509b66428065184d090e36f8c4284831c143508766847b1ba467e422d98e21b7462f41df8dba316c33d8c70837f1d943b181c5032218bc6578655007e34820c8c7650ec607141fd86570c5d059e3728c3e82c71b948978d30827f19843318c2e820f19e436a40e98dd230ca062c6e919ed026e61b8c6321ee2e22042cccf195e112459240618c6e18d465d405b8c6e111c86d4037876606aa007c5270c7e1c22005c4812031001601a863b0819000e002844100f21d2c3a3800323f63d2c8f88dda80071d1c0028011018a026c00180790e86003c005820d1d7e117c6c440118136058c6e3400b8e8e1d0c03c80050006026c062800f09a200440c88de71b3635fc020800a802300d422f81071f263afc69b82090f4e3a943f191ee801f3d5c75a8db91e6e08242688e8f1c1600cc69b87db23dd000e3a387430e9601e4002800f0882004401b8f570006084c04d91fb1b723a3c79b80331d0a016c6ff4003801e3cfc2208edd00c2382c02e826d013636e479b8e851cc60c140b381ef000645f2030c4d101363cda02dc3051cc500de3a3874300f2001400780110882117c22280371d0a371a01bc7470e8601e4002874b001e0044222845f0882016c01b8213018a47ec6b98dc71b36134418280611aaa09b40f787eb102a0cf41ee8d9a80b71d1c3a18079000a003c008845f1bcd00de3a3874300f2001400780110a4e117c02d82d3006e35ca02dc7471afd00460f584411e963e4c7bc809b1bb63d9c01a91f11d0a13447378107060a0b5c6ff82131d49003e27880c4800b110403c874b0e861d1c002800f0022016c7c98ebf041212a46ed8ea51d0a0214237816f00aa012c5b68e3480b703a42208465095204fc0c88e85010a05cc02d41918412362202dc465088236246bf8b0108de0b4c0ef804b00b6357c0c891ed215903a62208f791f0e3aec10484a91b9e2b5c0a08e85030e47bc04287e100aa477a008c0050e8e0044254403782e603a2008c0050e8e004467f8d1308ca2cea008c7470e860014007813f00221104742808500f200dc6ed8f791d4a05bc8fe82130a3e3bcc07482d51c6a14f412184dd0dc23e4201bc7470e860014007813f00221104742808500f21a343398173037e11940a081c523fa39f4109851f1dda03a416a8e330a7a00dc21f806b048613747078f8502ce19a40018b46806f0fec01b41bf801e1d1c3a18005027e00442208e85010a01e46e78d7f23fa084c28f8d9b01d20b546af853d037d00de3948563006e18ba0dfc24309ba1b846f240e9860a0cec40780e91f7e21da09fcf931f0e11946f3401180f21d1c00284411d0a0214182868d05a61904008911d0a3e03a419d817318c903a6408880f11223efc30840859cd639bc2328d7280b711c40c884f9138900de24190d2802300b402584711bfd003e00287471a2a34042328b3c800b0fec220868d0ce61d1c3d8800509a200dc007838907021d8c1c987651732133c31791551a8e07140e384af04ca308462782951a76091413d892c801f00dc00284d108823a1403c874b0e861d1c0078d4b17da344c5cb8173002211bc6268b3b060a00bc0b38dff18f6084c60f40119a262fb40b98d4b0b4e16d40ef804b03222f142a4882e801f11040028e8500f21d2c3a186730e8e003c00981df00960134008843f08e206440f5873704320acc867400f88de003a008c005006e11042688e850f6201e43a587430e8e077c025804d08e2064402d8d891d8a3afc7218e071c3e39fc02a82d501d206fc467801080b7083406e4037800a13442208e850f6201e43a187471bfa2dc47018def1bd205cc02d8d53006e37d4104846f1be6012c5b68dea806f1ec43a38dfd00f211040028e851bde05cc5b787431c062dc40f58305001e00b40268dff1be5003e2668e850d1a1d2c3a186730e8e447420f8279095a129c8698fb5205e007c267808480170b4c8f787df102a46d2002c7470e861a3403c800b0f62003c002813f00ae08b401790f3000a1d1c3d8822d0e861a3403c800f001600dc017813f00ae145422091fd08da070e50791ee806f00143a387b1045a00bc3a1868d00f2003c005813f006e122c02b8515082e01dc3d387ab0f661f8c40a91ef08da084c0e1903b236a0b1c0f48239260208f42298e1109aa3e4211ec4ab09aa3832116cdfd08a637e20e1cef308a63b8a01bc5150882107c73e802d08da47bc3f0832b006d04fe75f84531d7100de016805700ed001600787470e861454346807900161ec4220874b1bb6354c6e38037042611b416986410072075c3ee87df0f6a1efc09f8e97083e147c02580051abd04fe01c848b095e378c1229301094e2cec59e8d55027e357c025911d09a6434a09fc52b000b069400240379b1219bc6a98ddb088208646cd8a9323fa39f46f1848b095a129c120813f1ae6070c6af89bf1f6a00dc16a851703aa0bf41168d5500ce06540ac422d845a4c043da87e883ab412475041c396762cf40e190d2827f154c43483050fd643c409f41c39b3603ac2b383dd0386) (ReplayFast.packedGroup 6 0x115486244df88aa30dc0c38691005e2d2c1299121188e137c44d4691986e061c3c08d7904aa18d48908c468b1f163c5cf80310b721e022c7c7ab08aa01640c8858f225611540188bb3175e45ac5e186790dba2efa2c7c7ab0d22036c2c747b5884a195c0268687084647f428584788f57061c0bd8bb28f0330dc61f81870c6635e2348c45522d1163e01780311685147626e86870442018c5838191164211448b58b370cf2147226ec1910d0e088426e8b170cf614763088b2e89bb1a1c11080630322100c2dc84dd185e334c02b86330dae335c33c851d19bd13760c8865707f61d942db83950b5a16940e28fd90cf613746a186d7025d13760c8867b080613746968c430c66015c28ec51d08d21bfa26ec65708061b5c36e878119e6450c8fc87ed16ca0cac0178d09081311a45b3406380c632040c88409190a19d433d82210b1e323a204c06319020644204868b191d10260318c8103222c3c61380570d0e1154110865b0b72324c3e0911a80c7309c0318c850812323c5878057084110265878063190a1124613821318a61374338840889bb314c61382770813102464b42778eca1d8436a826904ed018e3b28763038a0ff40318c8f0c960b2a031cc27038a00b4587805700c6326c1fe86870442137433d858f992e1b5c2dc8c9289bb18dc3368b0f07e6015c0e087650ec61d840e2862f0ca219546498c9924161bd443f887d10f23efc34881f1192e12ae13486d480c70ff43b285b70ec60e542d685a50ec23a142b4867f1fb2110439f86310d1a0bf40f98c8e805b12ac109802d161e309c6478bd300ae198c0318c9b09ba163c640914511060cac2c681711915163e5878213191e137402b87650b6e0e542d685a5038a0fec32b8fd9190a1f042d681c507f616943b285b7072a195c7ec8c85161e084c64784dd0cc61eac64c858f04aa446c64947ab9136322a2c7c5ad038a0fec2d287650b6e0e5432b8fd9190a44845d38031265e322a26ec46108aa3204642867f0321018e0168b0f184e015c5e984ab0426323c88387ed1f7e0cac43e806309ba11a464544dd96ae32648908ba7006247d2031c4ab042600b4647825500c61b8c64940638956084c0168c8f184e2f4c88387e71ffa2c3c12a825319262d4403184dd08aa163c64244dd8e3613742c7c46f0dae325a031c02f0c664bea016c4ab042600b42c7806318762f8402b914302de1fb419587ab195e00d403b47ab842630ec8a187ed065605bc3d58afd058e22923d5c2131876015c12987ab16c1018e255802d00c616e43da86d7187d1ed62dc858f00ae450c3f6832b0dae2f940b788a5058e1ed42c68cb28f6b16e457e825316ca1eae01780768f0330cc6158c2f165230fa031c02d0956163c32f85b90f0230fc5e68c430c661b8c02a816f0f6a1a2443e888320be0cac031858d0f551ed623084550f5711bc61747818b72197c02b909f1f7e21f43c08be717ca446c371846108aa11bc5ed45b98eca16e23c0c057213e1fb4195816f00fe05bc02b909f0fda0cac2c6846908aa1bfa237c67b032211ba37fcccb1956343433d81908b1f084c5928b0715fe163c3088b2f0cf62c5c436861588a22c82308c7650dae2cac2dcc25519b9163e8838fbf10fa1d943b181c503222c4c602805b08b22c5c58d83fd0c5e194459586d7011f133c597402d8956084c016808f164a2c1c57f8b370cc6455c33f8fbf032221f4589904b1641023e1fe87650b6e0e542d685a5038a023c61d8bcd189601540b7867f1fb2064432a8c2b188e163461b858f0f4d023e047867f1a4a2fac8ab816f0fda0cac03f84691a211636230858c811f015c1fe87650ec607140c8862f0c62195404785b90cc6015c060868917ae2fa45ee858f10fd16e60478be1195e34840b7803500fa16d63d38d050b1f3ff4586408f811e159e657855388be3412047c46908c232aa016c4ab04260e3c1c48323005a06442568d610ace023c5928b07232e2c4a047c5670aa6023a2b3c7630ec22f845f58bdb17ae04fc39f854f0862445402d4553860a05bc2a9886922ae333a2a9c7630ec21fac3f690f10656442403e854f006a1cfc65f408f98762f346178c2b02de18dc709402d8956084c32d802d18762c1c5e68c2f08aa023c3d2905f0a7e30da047c16f08aa01fa016c4ab042600b433c8d25166e2fac66f845522ae05bc04787ec805b196c6b084ab04260e3c1c483230d0a00b41828aff17c22f6c22a87c10aa514ae82f9028805b16b42d9856d0cb646347df887d0fd6205430c82130eca163c2a9852b04d20a84359802d0ace2c9459785a98dae2caa016c65b005a2c9488d8b2a805b186432d816f1c7600b419d458f8cb6333c2c7912f19c61d0466d458f962e162e2348cca8a57196c8c68fbf10fa084c29585528acf05bc22a833b010a0b1c57e402d858e00b40f4455395fe2f8422a912f17de1d045f4452b8a561104882452b8aa614ac5978d1d0ac71154133452b8ec21b0c56a852b15a1154e5538aab0a57154c28acd0508aa2c82255c2210d1612aa266ccc308922cf2255c1c5071e0e2419182210c9612ac3b287630322133431744dd984e2f4c642886d193513361fe84ad0d1e16b42d983fd0aea0e3c1c483230ec225844bc897b0e3e326c625830517d512b62568b211996112465544ad895a2c4c2298ca2895b)) (q (ReplayFast.packedGroup 6 0xcac89f803f0b1a147c5d1815f00920b9409880eb02d22f4204dc6370ec60b9c32a87190a3e10347f7853a80c700b400282110eca16dc1ca85ad0b4a07141fd865700c6026c0be8fd918f22d5c63a874f18f905f604d805718b644dc63a9187018b195c3b182e70e32150c5d184c918c5026e441832b00fe060c631406380ae00b481d8063018a018c016819100ae001433c809b230e480411e817d0dca2d5c0ee81ed0df61ba45ad41ed8dd233ca0eec6570eca0b9c0ec8d3116d612f435c417d805a015c03187c10137064433d83d880c7015c81d802d21ee0644031887d11060cac900809b0cf605f426a8b8282fb00b402b87c100c5026e32b8b6923f2454466b406380ae40ec0c8865707f600b4002821504221d942db83950b5a16940e280630cf23f6466b8d0d11361d1469f40638dca015c81d90f70322195c3b2809b0cf6018c040812e813706443428b291a59018e5ab8191009a015c342901f09aa147c5ca854316e6026c5c1817d0f2d01761728afc805b001410a8c3b164a08441ad805d17c2018c0df8caf15fa00b413b8cce837f154c592406386b6085459280570422319c3b28763038a018c657803500f61e9c3d28ffd1f7e40ec68e81bf199e0ff433d862f0c6219442058d19092a133c67641bfa65e3412031cafd005a333c43680631a490176002835b06ca085461d8b250422319c02e8caf006a07742a9861307fa2c9402b87650ec607143d387a51ffa3efc81d8d1d0cf618bc0df863103c62edc89f80eb235107765928caf1876333c042905480bb2bf402e80638e92349a02ecc3b005a333c692805d16c200bc4ab8d0480bb00b46678657009a0fec02b81c500ba46942588d0508823e6c28f81830f2d01766338ced089e42f45c68067011600ac0758bb7006240e2016c19118ce19ec68e802d16c2096c16b402d832219ec68e8c6707260e04048826316521b84676400587120e3c016806300ba0b2c1378221187600141928d2503da333c0ee804d04a60a240f78bb684a734948a187ed0656015c1298b61005e34140c3807683bb0ff40028d25060e1d942db87630b4a1d840e28caf092e077412a8253054218bc68c84c716c219ec24d8aa91a3a1b0c5694497806a34948a187ed0656015c1448bb702f6154c03e4289a2421d6a0f7c17b110e229469082c7259107b6031805d04de30ec165802d0442001469291430fda0cac02b842503da32bc042803503dd07b6137805d059600b403182211876001469291430fda1094195805703da094c5b0802f05a907b66928afd058e060445240058b5a00140e285a50eca16dc1ca8289195e0fec7ec8ccf04ee0a2465781910cf234742d68005038a16943b285b7072a0fec7ec8ccf00ae07b45db80311f4107b60f68b8d00ce064432d80eb2046022c8f38b6085130014201803509be125c6828b670f4e3ff41448d190c7613746999121176d0a263b282550d7244842458289176d125e201849709bf11047428084892f348401a8497161a341224bc057092d137601a805704a62d8424d840b092f20d43d781ef830201f2002c0570ec61d8430c86510caa078c32b81e11a323484657803503de333c042866f000a463417e873f0a9e34140c38ea683df32bc69080570eca1d8c3b08e850ad2110439f82fd000a46340f7866904d21b5468e4005806a1f9c3f68ffd065600fc002807d176e147c204c15f217d0b56667807b04ef114c682426f8d160714325813f04260b2c03187650ec60644317826f194600d425682770e8e338a13bcc2f00ae337c97f914284df16b41c48761071e16cc16a844908120c94137868f12f6258438f856b12f109be6258c7907260e243478277051a350c137894488130b5422485a50b661d1c3a1868f0a8a25dc68a85271a990b5616a8cbf0e8e330a16acc2b22861fb441e8e9f19550b2e02e8063038a2c94325868b03222c4c09f82cb166e1d1c59e42cb962e2c1c1839129080612b209fc7650ec60ff4165405d80c600b43438221092e04fc5838b1321862c5c16a805d15f218442708b2e85ab430c58b86630ec61d84204887d1f7e427c8c68b3705fa0b52204ce77164104fe24b8687044204fc02c842108aa198426e82ef88aa01643e0413f892e1a1c1108063005a071409f8c2b1946015c17791431f7e21f426f8467194e133c65b86d70811137e33184dda23610262dc8cb285df328c3b18761197e13742b4867f1d0a18c439f844105fa07ca09fc687044218dc23082ef1ffa21fc344853b0cba04fc2dc8c43187e133c3718c3285df018c17784610c6e137c19588830a76102226fc06305de102402b81810b1910266238b0d186d0bbe23086370ec61954204865f0d1221fc43e88831ffa3efc195913f2286147c38c82ef173e05ec03f44098caa118431b87650b6e1d8c1ca85ad0b4a071420483fd0c5e3f6432d868910fe220c7fe832b227e137c28f82ef0e3110262308637006a30bc29d88830656102466544df98962f0c02b817b0b1913763b285b7072a16b42d28cbf19460ff47ec449780c61a1c11084dd0a3a1a44016858f01d6137c24b87810c6618d42dc8d308f0300bc22a853b1af2220c0af818706561f948ec806717111a462c785430f69125e34382210d220644319863516d634c412984bd092d1a4603186870442137428e858f09be) (q (ReplayFast.packedGroup 6 0x446d584511b621d4c1ee81de84ab0ff42009199132506462f6819083ab0fec6d783fd1b5611446d882131aea08346c082171b3a061400880030e9a36dc6bb830703a9094e1fd897511ae15f42c1897112de2d2447441ef87f609540f78453088a0ff425681631622094a137c45d1b7d07be12a816307f60ff425681ef162a094a0f7c25502c60fec1fe84ad118a117c0f78f3684ab0fec1fe84ad047a090c129c1ef0021090e1fe83fb048636bc6de84431b91090e1fe83fb0486113c22d8f2c84870ff41fd8f3908923d6211ec3fd07f6231458f41ef87fe10042fd85fd0b75058e0b183fd07f607b46d5844b1b5907b622b84451b75058e22f816283bf0ff41fd8db51b4507762e89255267506fe3cf86ea83230ff4200933082cf1764367416387fa0fec23284531e55003e3208041211a003a03dc05308ce01ea074c055006605bc03e40639c5605ec782406187561a9c2e1876c80b71a5469786b0807f010420640318c021e32016d1111fde412a006c7650ec20a1464a4005800a0824016800d0d06064401881bf08c211745904031962632bc2348caa801b00b4006800504122c5c2c58cce805b00c4006802d198e00141028c5b0412333c3b286e519a6194459f402d838a001402e865100620814104802d18ce31b462f86d7099e31c2016c1c5000a01743288031041203a403180050412081c0168031038a01743288655007e016c0f181e100c200d46908be100aa16d403d406180c203a667680c58dca33ca030c5a50b66151403080638dca1b7c2678d2c80c300d46478d211a0a0184476911080c3057c85f87aa80b700fc0068005040a08240e28ca3195e315c02e8651095100fe0068005040a08243b28763038a0fec32b908900ba335c66786df18b500c60068005040a08240e280310caa01740308cce806300b400282070412071401f80310d0601740c8863100b61b8c6578be1006a125402a92e880b713c423d916c806300fc3508031005a00340028207040a08246428ccf18b6018c0b1403f806200b40068005040e071402d803f0cae01746428cdb225e018e441832b030201fa01fc05b006200b40028207040a018c32881e303c2324c6598c6d1a62058c43f88831ffa0cac062803f209a01fc28f8bbb08122f92031c05b001a001410281c500ba01863748c5a80bb1d943b183fd2345016e006800504121d943b181c5199e34641fe86830ca218ba018c00504120814018800d000a08143b285b7072a16b42d281c500b61ba432f8c5b18f231b41fe86511fb1016e0068005040a08243b18c67199e346437083fd0ca2336468e40318dce1b8c633402d801a001410282090eca1d8c0e28b2516162c5c1fe86830c5e19443728b2a801b00b40028209164a0814585803100b621f482f86610eca1b9459586510d62018c2458b13001a40a202dd0db00b618c40318b1280630014104802d0c2a2c92016c005041200b413b8005041200b41038c8f006220fc3d791251a0900c601881910cb6454a018c42500b200b40028209195e00d401887a520be1e9c7fe8d05161a3a7c6908d250e82349a018c00504120b52016c005040a1d943b1866108aa00b41fd865721120bbc3b2911b0062017436f8cf7010234b202ec76518da020462f40318dd21b74638402d88aa01640028207005a320402d8035240500b602c8421005a061c655402d88aa198402c90a2800b0014108802d00ba309458380311856018461786b5186d018661b83fd0eca16dc1ca85ad0b4a07140308c4b1fb219440b3406188c218dc01a87630cbe4c1c307887f173e3ff417280c52222147c84c8c46806301740028211184a00b40188c2f05720642018c05d000a0844612802d01d201740168b07186e115402c8061005e00c45a58b9f096211d462387c11135018602e8005005a08446128b07186e06444ab8c4b0cf2090a02ec02d00ba077458b861500ba00b4030887d03ba2c5c032852a83bb01740028211161600b4030887d1f7e43dc57c84e100ba2cbc002821116161b7c01640638eca1ba43728b1b01022caa030c05d00c22c4c32b800504222c2c01686630eca018c88d8b2b0dd21ac42578b1a80c701740308b13000a0844585802d0882018a0becb1b08c62c82031c6e90dca2c6c5498b2a80c30014108805d161600b4331863700b61a2458b84590dbe023c58d405d805a018c02e845500ae15ca02ec0631f7e21f43f6832b0fce3ff401680050422017403081df032101860f6805d80ba05f40308c5718c62c3463a406180c214ec23484610dbe1bfa0bec76305ce195438c851f0e9e330c062c63708c244fa02ec4f108060174062817c80bb100c278805d018b03143a781dc80bb198c11e805d03de11ac62d423d98a22a4a0f7c05d08d61b94669405d8cae0e4c1c085a50b6647f48d2854904c601720efc1ef0dd2077a0f7cc5f198e19ec23641ed83da119c2308ca683db07b462b809b8dd2329a031c057005a0014108806308d2118422a809a83bb0c542378ce282fb18cc31a8d3119f62ca466d409b98c640ec37f4063805a0014031817d0e9e330c01a809a82fb00b403181dd11060cac0be81ed806a184a0bec057000a0844016806302fa21f481d90f7196e2dfc270915119450776030853a82fb198c02b8c57006a18dc04d8c750d1218dc43f88831ffa) (ReplayFast.packedGroup 6 0x1aca007c26705960fec1fe800f047a0ae40b382e50e9a1d1c12987710042082400c806305a63d8c2248f4680c70b2c00783fd07f648547494019810e0fec1fe800f047a0ae40b382e50e9a1d1c12987710042083403187870412064400c81ef07ba254c8c4849280c70b2c00783fd07f600a676c84491dbd0066165816309e20fec00c854b05ee018c46f88d111c2172458c85df24510086165800f07fa0fec0148f651ec63adc37a9143060e19b4010402988923d247a38eb10cd61bd48a18307004321943f5401983aa1dc40b382cb001e00a401083fb179e00642248f491e8e3a3433586f5006647bc3ec91490e421c8c2ac82fd02b2397a00cc1d5058e0b2c1fe83fb001e2314014802100323cb47b28f631d2600d431f86f523de1f7c44987090a3e04b41db910d02b2090c0b7830911a9094e1fd83fd001e08f417287470e9a0ae40b382cb03de094c16a803508923d947b182d71d6e082412a8e9285af0ff47b19143060e221c3f58e2d102a0754163833907aa1e320eac02900320fec20081d485ab0fec1fe800f047a1d1c3a68167059600a40108f2d1e923d1c16a8e8d04123ac4447854f0ab2055472f41d583aa04c216ac2cb07f60ff4007823d0e9a3d1c0b381ef006609568f782d30fbe20543c683d503020cfa129c2e503de1e340af83fb07fa003c11e82e50e8e1d3415c816705960f5412982fd067a204440787e31f7e095401a84491eca3d8c8a191ef1d6e0824749425587fa0fec7968f471d423ac41048e8d006647ba129c2b903260fec1fe800f047a0b943a3802900420b540ae4063801e059c0bd82cb07fa0fec03184491c59090e165800f07fa0fec73284491cbd021e1fd83fd001e08f4043824302cf0b2c00783fd07f63c2c2248f04810f0b2c1fd83fd001e08f4043844902ce3d24129820d04263ac4746914300661f9c3f191ef05ae3d1a129c2cb001e021c22483fb02ce3d240f781631db20b94173897504aa0a7c14e893d129e094c93589670e3e2652173c3fb1db23d2430f862b0f0e26541738f450db61b0c16a8f43129e264c359871f1d36259a173c9950c56189436a82d509aa264c850871f12cd0b961fd83fd0021059e00783fb07fa000c11e408787f60ff4007823d00060fec1fe800f047a0b2c04382d71ec5021e1fe82cb1eca07bc0b187050c3e18ac1fe808702ce263c383895d05ca1acc49e86a71ec10b96197862507fa00845a087f10576402c4b383071d6d021e315861f07fa1ac40438f6085970fec1fe800f047a07bc315861f08a6117c15c8f030022000c3a68f351e660b2c16a82e502ce1ac40438f3085971bd422f845307fa0fec2be8583111e3abc1048e89006619048f782d318690ae61fd83fd001e08f4121c753002108f68b8845308d2117c79741df888a11446d841d58a8a176c095416382c6090a007c3fd07f6003c0ea918105ae37420eac3fd07f6003c0ea844508ba0b5c6df40878d4a2612007c1d503de18ac30f83fd001e153c04384450afa0b940b389850d621a946e04087801e18941fe802107f646046e88087047a0bf415c81670022000c3a981df1bb21c7c18389911b0a3a2c80542b98c56187c3588dd30d4a246211ec0870c56187c11e896502ce258c35886a51ba508f61fd83fd2302374400183fb07fa46046e8834f1b46021c0ea8dd70c7e003c6de8429084e376437a823d0ee21c8c44c889f11221fbc384909f05a636141048d7a847b0ff41a787591b7a003c6ec8557010e090c27881ef047a059c4c789910f1a170c1e485f910de21c47d68faf188a01844a5893b03ea0a9c74d822f178108f61a7875903de08f4159878c847b364c12986250c561b546ea861f0db61ac46e9408787f60ff48c08dd1048613c400781d503de1014043823d130a261c2ef800307de3764437871f1f5a258c62289490552094e06790a0847b1404121408783aa101412181ef010e14044c2408783aa375c29685210a5e101430f83fb07fa46046e8863f001e36f4213824309e22c7411e84ad0c56177c008800307de1d4c0ef8dd910de21c437a88431f5e021c358870700c2256449c82af1139021e6ae851f07e200a400c85ef1fb612cc2ee84b51ba604b40998d510d26057c163808708fe207440c8617067e06e4461400f83aa003c12182b904a62624202850112fd094e00783fb07fa46046e883fd080217ac12942b98c3e003c1fd83fd23023744315840102ce15142cf86b11ba60ae42b587471bb5003e0ea81ef0c56187c1fe8445001e0b940b386b105723702007c3fd03aa111422e8dbf1b860fec200800f0a8a167c129c0030ad5003e1fe81d5088a11746df852703de263c2c488df06ca45dc6cf8965001e25bc15982ca801f0ff4222845d1b7e0fec19880031b8a1bd4183800f1b0608246ba41d587f6075412982b31b190b9648689930af2263a129c3fb1b5e0ff46d584511b62094c16bc74d00210b561fe84012331094e14b83fb1b5e0ff46d584511b6207541b081ef04a615e42c18993059717ac1fe840122f215aa129c2970c3e0fec6d783fd1b5611446d881d506c218ac20083ed0e8e36dc12981670a8a1ac42cf8db30ad6154415cc6a512fd094e1fd8daf03de0ff4200898f233224320eac3fb1b5e0ff46d584511b6207bc0018db70aa209542c4825307f636bc0ea8d8d07fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c4341807880830a5c020876504e10106002839307020974442833c805b01440168caf19da099c22b8d04805b00b401e86e9194e00140a087651636118402082390d6e339c2458cfb16623ff443f8b570e9233f2020c461000a0504020876503a2219c24587e10d6220cc3268cfb161a33a203cc34f2015019614b8005043900b6028802d013632ba016c051007a00b437286e719d900b66798d1908b21d3c0078d19000a1d943b186591a6200b432d86630c5e071c61f402d800a304c020802d1a1101463a9803c807f16942d9864925e6107a01ec03f19c600f468a8453167900f601e8d27007e338c02880650e96353c2a88d1480cb00f4693803f19c6014403c8d47018220fc3f7820f189e019481d821718f90306847820f189d01e601e8d27007e338c02886710eca1d841078c4f0cde0194847883f0fde12ac0f8403d807e338c0028c210c723454228803d0856353a01ec0791a8e00fc6718d1500a211443308005184218e43a286891a9a21fc43e87e320be00f429f8ea3178e2fbc5cc818901d60c6c03381590a9e0f6c59e4079807e338c68a84510cc201443b1876100f2313c33e80c106321d1439f8b3d1a9a153c1ed91151135030600787630eca00fc6718d1500f2313c844867d038e11443438051065e16b42d98d4f0ad615443aa87130e0a342c3298ac115ce330c2928529116a0adc1a78ace80f311440028c210c72019403c84331a9d01e603280051842114433086390a7607cc43e82fd20be10c201fcd1500f2353c2d68389071e16cc0748cc3007e2fbc2b785551602313c196830f159e117c59e403f801e01bc03c8d4f01d200fc69386750eca1d8c34680c10c5d00fe0028c211986190c02080510ec6197c22e802d0c1e412c6a68bc710fe0ba407581891ffa148c01f80430a3e41c417140e981d219d4693810700f203a43418675189e07f459e40e980f2353c0748d27000a308431c817b260e21fc3f18051167a00cc43381fd189e071c02e820b0c9e0ffa0fec0051842353c6938639260e00cc441832b243d05ee0748d27020f11a459e40e9801e01e43b287630b5a16cc32485650c5e10fc2b780c1804e01441b2834f02a501e6028832f018201e469340c1967a014468a8e8517de05c40028c21006611a402a807d0656220c31c853b0d12313c32e8d470416133c2568c7c80a300146108c9f167a014408381fd1a4e18e40bd823f19c63a1468a8bef08d2015407480c10656313c44190bb0d12088c32e82851a8d08fe0028c210c16061c68a417b800a30840fe8d270c72041c0288c9f167a353c32f8269047e338c22a860b21b6057c0b7817b10fa2fbc5e3905f01d6205c1ed426983fa097e002821e847f07f43ab8d27020e00140e3805d1d0619341118285095107f60fe8759001e07f46a78b3d193e34540c38005184200cc3b287630c8e08fc317813f0cee338c8e08c4e847f07f46a78b3d193e34540c38107000a30840e38c4f060e22944af82d108be2f1c8e68cc283fb003c64f800518421d943b18381071e19cc3468743000618bc6a682f305a62552083c23f020e07f46718b0107120e3c9828e850eb908fe08381c703fa338c02e8c9f000a308459e80330c8e19246a68cc323de1f844198b0d1a2907f60078107038e327c0028c210eca0e4c3b18381071e07f469386770c5e191c324864515be08346a684cd1a7631f412f82d3047e2a120fec00518422cf464f81810c15041e17e8c9f000a308459e8389071e313c19283231d0a07f2028cc9f000a308459e8389071e014417e8107189e0c8c03781fd99c63a8425887ec820f07ec028cc9f167a1d943b185ad0b660144038806d19c62fbc0b781071a9e15d41848559159e07f426684550aca1924693410780e2338c59e800518421d943b186810aca1a343058d2680a3003c028801f193e1d942db83950b5a169462784af1a9e041c671806f1fb22fbc68a868d0ebe194c1828d2716ba330a083c4af1a9e313c64f87650ec219bc25987ed165a46ec1348bef00ce2e6413d81071a8d12ce64f800518422cf4258c32b07223452257cc4f00a2327c84f87ed107a12c403784af19c512c664f800518422cf40198c4f00a2427c3f6832b17de05bc03b44af967a3a7c68a44ad8dd23402218c6790ec61d8439f854f086211440018d268953351c36b8d3a893f21fc29d42e3998634ec0028c21072616dc1c085a516e20994263824505c5126e26287ad20a1125e1fe8a26892b003c05091408927003c05387d688ff003c3288cd888df447c53943fd93c206e450e43fb93c206dc4ce400f87fa0fec5d0800e852308bc152829088db13e40318b58885317a43be4341868240b2213c5e116b110861d88fe6881b02b412e440b854e0ce2204c3c716bd10063538b7887ff34ec11f8c7c867b0e4c19e43f18162130200cc0190d6104062e4851102022bda1ecc5770bf10e2e0f48222867f0ac41d8920e867b001412f40858716021219cc3b307c90c561d08b8e85cf0f3417342ef8f0e3eda173c78725210b9638a8b8a85af09ac3e142d5974a4682165c0af17510ae628080e684ab089c14d8b7484a717749564243971e1a94457884b093d07be15d83d10bfd07561b1819483230e8492d4167874e3f7c58c416387a21b2a043c5e120dd018e81f85f8804316bc30140198f9a) (ReplayFast.packedGroup 6 0x22aa03cc00f0e550176007900680b3003c0894057801e499a02ac00f2005014600790a4807f003c317402b801e00aa01ec5ed106d00ce288800d8b922bda003c267001a001c019846908ba2c4a019ccab08c22c82003c00d000e071c01e803f00ba193c684809b099e00ca01fc6870a2a332a01ec46908a22c5c234803d011e026a01ec1c700ba193c23485a880671b5c6864007801a1a1c003825e80631a9c3528a86801b003401e8055000e00cc10680310e9a2cca018cb07000a2c0c58787650ec60e041c4838f0e0a0b4c17980310e8e2cda018c00f0e360c1c1928951006100ce0068055007a001c10680050066302c02b8051007e306a02bc00517e62fec1c98389071e119422f845302822ffc60184d1099e19243a3813f16ee0a5460b8325183a09ec183893e807f00145f9805717f616dc2d685a50b66444c5ff8649007e43fc8b58747183900fe0028bf317f60e241c78747027e0c9460e830712bd00ce0068055007a001c1068033007e01443a3808500b2344464d807d1895016601980590e8e02141c78389064a00141c082f300f2322c61b82d3060e2aea03cc005071e0e041798079030e020416988a4810b32646878c471a922d9c84291428103311c16984db12aa30ac324813e80f300cc64c8c2700ae01e43d3808880f319043b287e320b208e494786a71925016601980791916343c66591ef00b2060447c4079806601e46428c2704da060c8954079806601e466d8c2f00fb47bc3ed8b6680f300cc02c83910f4e1e943f1905f23de448c3a38d4880a300343a6803c807f003402a803d000e083401f874d006601446458d0f199647bc02c8181141d0146019845319b6321461791ef030e015c507403f801a015401e80070cea1d3410687650ec61d1c34685651faa153c028803f00fa01e4645407d8e9a119403e8501190d01f60c3807d0a0230ca03ec07d0a0233ea03ec0570066070a028c05100f2117c65d8cbf111e30aa03ccd0f1a22223c61b4055801a1d8c0038765001e44d401840519916320422f8b0e80631a2c896400d800a001c01e821f04ce2c9400680510ace071c02e8c8f17c205bc02a8005181e00cc32981c31a4100360e38b25001a3a1402e8d0504ce117c65786530eb500360028c0f164a00cc6478ccf00b20144006815f00fa1e9c3d287e320be47bc6908d050e82448c692400d80a22c94018800c80a3333c13b8b24806300146078c8f07020e3c01891cd05e6348416989c1030e3412018c005181e323c1c0838f05e24b645db400d810a099a003c03d00a2001c0068b25000a303c3b080330062319c1f1878d1a0a1d242f88d250306019466784cf1a3a19941058c3b00ae01dc3d28fbf03e209ec06c8b8c80cb0164229910a80630a5c03287491a4a01e46678d05000a303c0198956805b0fec513400d801a00b40288064805b003414b8007007a00143a48079005a2c0c59b8b170c72197c01890db164221f42a8905f20c100b6003800d052e01e4016826680f30e4c1c4901100f100c630a8b16805b11a422a8cca801b001c028803d005a00c46128b0b0e92003463c83930b5a0e242d98c6308d24c1c43e905f1d3e316c580856f20220c5c7414031800a07ac10e402d807a001c016800d0062099c040846908aa00cc2308ccb1956133c68680c1107213445c440c18fce1f8c82c86d70472138c68440818eca2c84228845d162e2c4c2678b2f0dae2cac327808080f7015c37e403184ce00c41058c36806311a41058b06805b00146058267000a11a45814007807a041c003800d8e9e0302003c159007a00b40068051006203a4083817b02fa015c1978005000e14ec43f887d11061f8c7df832b0ac20f0c3a48c1d15e600cc0eb886700fa0adc7e88809062605c46884007820e00f4016800d00a200c4074817d093e001c0628107007a00b40068051006205f433181c10fc601ec43c4007807a00b40068051006203a4083815902fa015c331800724061a22062c03d005a0034028803101d2041c0ac817b02fa0c2c1868663065e1d8437a871d0d1221f43a783611f7e2bc469f8adb0ac209d41d0906b07bd01ee01e802d001a014401880e9020e05640bd817d06160c3419780050ec201ec10e83e315b60e841ef8825104e3ebc0628a9705422ac411586bf15de1f0a062c2290d463e5c3e1407b8cc60014344887d11063efc19585610d8a08ac67b8c1715de00cc0eb886700f603120becc330dba310a0bdc159020e03a401e8051005a0034018800502f6305c621863900ae07ca0bdc159020e03a401e80050312015c0be817b0e9230720c4c107001a1b74619417d8cba001402b918d1f7e21f45ab817b0e9e306a0bdc63903e50566083803d00a200b4006803116361b74597410780a22c9402880e91a0a33b42d685a50c0217dc0c189d481d3014404d8ced1a0a119459240419fa2209a018c03118ce317c020803118be319c0028bf70c72309433186bd0d12220c195887d1f7e21fc3f18c67000a2fdc31c8c2515da2c2c019856100f6219c8a381d6818b0eac1bb40c1800a18e431a8c1a813705f4233846919d100360168051013600346338c5f0082099a04dc02d00a2026c1168c66813700c401e404188ce2c2a018c5ad0b4a1d841f18030805b01440168041013633b43738d188137010437480c480f3)) (q (ReplayFast.packedGroup 6 0x1db47d886f309ea13e44c04017897a04b42f784c707420e4414b8017004e1834197836506b61d241ef882710521e7c0e5809103da1e0c1bc81b1085e06aa0f6c391052e188400b86bd0dde13c406f84e108f2107c0f6890e863712f43c2812c83973ebc7fd83a1171e24dc95b8946825b072c0e2812d076e0d6c18d82f2897b0abc25e801f803e079225ec297097a0aa425a44af819e12ba263c3bf11f512f649988ef012a25a225ac941126625a411383ab0d56437c53444b3875629a4355921a8963245453488f4895f071c0e483d3191112b63b083d11fc512ae2e187348953170c9148b1884cb0ee4132447f822611fa24fc05d2011111e28985eb0876111a069c1f701a511fe2ed80591f690c7618f831d072d11662168b0088671a3468b44318d5633d2215c2af24a5103658c89ee87c31a9420281dc87b70a9411788f086eb17b41ba42038e6e080a074c34501d106262bb818880ef001403b40b58bba02d20efc45303bd0c9e199832686eb0534380436f879e0dd20d9c29b03650a561a8829486830f241a041ef868a07ba042c385010907063c281c0859f1ab45ce424587460b3a11dc2450475091e1d48246856b0dbc15a437785363e0202ac2a900a903a61e780e8813717ac04d42f9975a0be21bac2a925310c963228fa483670eac0d94081868a020218bc64518b10b7e00282de861f0d7481a430d86a20dd2042c39301090c2e280842d22de06840cf843d092a00ac20b905c85db12042808b7c85b7144c128427b879a1e1c149421b91d625040dc801f129905961d8816483a70ee420641658c5a18840e481c504ba059489841d1843624220c8c331056e0b6a0aac43503a1007e47281b51192007c472839f07aa071c932830d06ba0a5449489030616201489a831705520abc45388fb07c223d2010c4f504cd007e47281d303221e142f4815507aa0c345338761038a0d7460a8021004e007c0ae8621002e13fc0c7891b06ee108c1768c4880433f8c2d3802082ab0f541868027003e1e142f48a6702ba05541ae819282ab0de41ea81550619064610d892911ca064419783d5061a0e7c1e0830f04f60c9445c430f91ca0c3c0c8438f8a0e405a192c5d1039607143e48faf0ed64cec38286a105ee0bcc07b83b5034e024443186a7171e24da187c32f07aa0c340e381cb038a247c2f18377064a0c3c8c588fb0e0a48345ac4377865e007c013815d032509ee38d87770bc6247a0c8c8e504360f54186835d073e24a41e0819111ea0c2c7ef8fd2832317441cf81c9039607141da82f305e21c1407b876b032222c414b87a12422097210dc8e503a706d4464417d8e3643b20aac35b04f504b6186878c804b0c140128179025a0c341bb88c70372238a096c02506b6086c0be862d0c4209ec3598379058e071c00b8027038a05543a6874705ee40b4096851f071e3b3c7668e811da2190437a8709112a1e6435381d2871f18b431086b302f2071c1c78ef1025e3aac0c2830711a50556316862104f61acc1bc8179038e007c0138ed31dfe0e3c641902d0e6e05521c7c6a707b505f613d837902f2071c0e4927d071d00960bc8017003e009c012842b06b60edc10d817d0f1e1d343a18431071e0c3c0a9870f07ba3c9478d8e5d0d4e05b446644318e1e3bcc7698eff030a1a9c466442b82f20c3446481bb1245102e15b8de08813170c61643ff8bc21de21f0c2270d86250a1edc933119a0cd4498438f871e24b414f8940871f0a6c14e893282f3072c0e2838f06f205e41ab82f31ffe0f6a0bcc179071e0f2c1e483cd11fe24a448185e111f624a447a862d0c4e188435986d507c21b0c3538d2887c7089c834417982f2248a1f0c2b7074e10221edc35304350e4635386a5126d0e3e30490ab07c244d20f2c1e512450e2619882b71a350dde1bb81bb036e23ba1bbc8f3036a25ca0bcd28b061905d60ba8179030606146ad417582ea368c0bb8d5c82eb06040ba8e2686e30dc41bb816902ea385a1bbc3711aba05846b6437182f2060c0b68d56867b06040b48e56865b143c8644323915e22cc3fb87a31a0e0dc41ef430da45e0c3447281b512110c3618688c886371d3c3a6860c862f2e3c48a43138c5a18843e683b90d6244c2187c1c703964252186c365032a43bc00b80270ba6175c099430b852e0c161b2913485d3179493642e58ba6244a171c34f17a90ab62678570854f0ab412e4295829a1532145c56b0ada1c6c09b90ae850b17b47b5427b802e009c0e581c505e60bc438a812c84ef14f426c427583b608620f6c23d23aa07b4138c1df1b55095e2f5843504ad09b61728e7d182908b63c285e90e5e080448986070b4208b2134c29920cd097e1e582a71f5509661e583610815094621a91ac847f08bc1458fe108fe0972068c22f01460344950422d899e15aa115c0cf259d08a6202849c840317b43be41fd8d9a1b1c01f407784a209641cb405380a6060403b41f3a3de1bd43ec91490e4907c62f7859283a3429c87641c38116010c00741c18e621dfa05ac411016a13020c4c5110bbe156a09dc14502921252007c00f027505f6007915a82f7003c5de4159801e430209fc00f17e9044e0078d0a820f003c39c40e9801e0802062c00f0da1030600786c88137003c660408f801e1dea044c00f13a502160078bb88103003c60c407d801e) (ReplayFast.packedGroup 6 0x13340db81b90b8a06641fc83f7121624ac46583630bc2207c42088b911622d6447e8e991fa623da0f8c125099a06dc0dc890b05de232a047c1f10866023a258c7330e5200fa256c50122cd126615492e0892b12045c94487812a49e223fc519179506862ec81a087eb10d424084fd18d507761a89188816b1774285819d090217ac12b80b50b760324066851b005504960ee812512490dce3c39288832320040c84125824a239a18dc51304ae120467581c3208504f6207850b240e1302092c13d024a0c6c1b943f38662059a1b9c373119615fc490827b12550dce26e88ca8637170c09e831b07e6245c8ca837312390fce09e831b1316245a18dc5f70be60fd20d7d0730a6d06b6938802a824b04f40d78921063611fc2bb857f0bc2170c2fb81ad024a125448b41ad87e612d2092c96d12d604940d6893488ff15fc2f085c311b617dc1f9431b924215fc057831b257e232a1fac5c307e71a941f983f907ee127442588af0cce1db218dc9210aee24720d7c31b0b8606741fa81af024a4afc1c08091085a138a1fac31b123a0fd4206c11901ea4a740c6814b02c90fd62e1837387e60fe44808b190e0e22b442b853706db03dc7f8431b827a232c2c48585063624721b3c7770ef21c6c35e847e8637176c2f085c307f20fdc18d836706e60f0442188a70ed61c14488890b19a23fdc2068916863721ac28985e1120224442f5843506161cdc4828333056e0a2a0d6c6ab096105f60be8776827b0c6c47384ad099a04f41b682530b8606b428a81aa835b094c1db81ad1202136c48e436d86da247426d88cb023224021b6c11b119504f649084dd0b860fcc1fb8ff9027a0db401b413d9ff2170c1f983f7027a0db604880ad090d04f67fc89171fee176c07b85e107ea247409e84bd09be13cc42b836d04ce22b421a849916a9137e1fc83f70b9246dc25ec3f307f212f20d6c5db0b8643d40d6809109c512b6473831b125612b4490827b121512b626684ad092b13dc24a44ad8b862484397891706162474256802712011326534829920a5131e35e80cf05d90c6e47384df098e0c6c95f851503ba170c264451d828a05240b2431b898e137c28e85bd0b2216542e18fcb0635147648e8515253a136c4804515812202b4271c3f307ee121e47b8487122d1036048840c863707744c6831b12b5137e26385dd13163f2c12980f707f22474006890089b71724256431b87e60fe41fb85c90e0e0c6a263c8cb11ce133426384db09bb06ec48544db9ff2247448b85db21ea3fdc47b809107e613dc21844cd83ba2492264c5cd130504f62df83f307f200dc07b8533027a17e2263c1dd07e60fdc49288e70bbe06ec2df890b1ff2245c263924f03ba13dc49244c787e60fe41fa88451092216442b855b02c214ca25ec5c90a6512d64be8b0511b512c61f983f70b9a495453444af8f1248ea0d0c4811dd6144c0d0819f095e052c21e9240895f017401584170a8d077691790ef0baa0772256c3f307f22c64255c70720e912561f983f709290cb64a187f283bb0cb41f983f71222245c47384f503b90cb61fc83f7065a143c24f892b0c0e201448b85cd0d4a43bc2d085d711ce06644e585e31242128e21a90ed0e8e11e224fc50f208d12561d085cd0d4a49545c7449385760d0c5a9432d865a242a243ca690d5622bc42584a288ff10d48b98c6e885f175c87444298e5e43b2206c3f307f20fdc2e68843108a1a9425143918d4a4cea0eec6a503b90c6e902859c862710344f2430b888e17ac2ed819d0a2615ac876843d000e3bac2438489002d0c161e792b080d701ac7ea427382160592132c68b03b23e9c18b887b04661c3401f424d873a338210dc5e114f5028e015812b0262028c85441fd87a60a9445441bf837e22ba0f6c7850851079634a8d0283a330d40eb4017802e11fa0e5c017093d071e00b830a8387005c0e1413b802e04ea0e2c01703f9059600b849282b3005c24a400f802e003a09fc01702b1044e00b813e820f005c08940e9802e041a06ac01701d1031600b80c48183005c060409b802e026a047c017011d022600b80888103005c0404079802e01e202ec01700b9016600b805880af005c02b4055802e015201fc017007d00ae00b802a804b0f1c7dc4017802e03541898165004a24220bcc50b01cd059600b831302f1035600b80d5060a074206ac01702ca05e2013c3b70f1d007e1138cac802f005c00f82b30c5a188415786b3025a2cd40f2401f8566005c00f922d05520a5c3168621038e1ac401383911d86071404880d5096a38541d088fb11ea09cc12684ab03931fdc457901a838b0a5c1598017003e188431686b1004e0e4469c81c51d5238040e48399076e242447a84b111fe131c459823b10550726310862d0d62009c0ce82971c7e06c42ed82a9039212b448488fb1206248c48d91c720ae4a7447f41c98722188431686b10c4e1b547ce88fb0d8624a2013c1c9038a02b4132401f856612f200bc2af0552009c15980170c4218b4359812d003d009e15980170c4218b4359812d11ca24cc3538027267504b628080af1871009e47a86210c5a1acc15980170756009c45787f7012202bc93c821a804f0acc00b850110c61f142ee81e4802f0acc15784bd004e12bc00b8908804f48bc3c6401787420e4414b831b002e1a1c34784ab04ce))) (q (q (ReplayFast.packedGroup 6 0x29d21b4c36905aa26a21b4c12505aa06dc4f685e1084e22e445f8faf109a170c0308a2121ea29bc2c285f9093a182a16ac36914760da416a899e873314147c142d5824a0da40db89e309ee17842e086a505aa1adc50b8061094a22bc0c18585109628d49048091094211f459582ea85ab0da409281b713c60ecc15890f51a8228d4516840b05aa28aa1b4c36913620f1c2f083690732170409284f7084e1b0c45c88bd117e3ebc3cf884d0aca17e431886b70d4a42c42909063074e0a5c38289b31f5621ac1ab89b72316160c2938f9b04ce141479e46318bc2109c45f884d06d20e6409290f5093a099c858856d05aa0e9c4e1449d8a0a0ac405680e685ab02b401b8b090b460ac463f835705aa044419c805b070a4864318802a86d30da41cc849d024919be2e0884d1046293224ec4f70b821a943328a290cba089c31f829b115e1af43fb884b114202449048ff714f6168c2c284a50b321274202863304cd19961d982b1015a43d46a0866f0cc90da62f083990b82049427b84270d8622ec45e88bf10161e7c42685650bf216140b6818506d2288c8588127074e28621b4c3c707660ac458480ad21ea35042cf803714a216cc858871b06d119be1ab922b06710e6609283991362265c31bc5e10c6d19ae361829b0a4119a627b86c30c7d0e660db85f113ea13dc35285e1078e109c36190b10a4218fc45c83990ca60a5c0168faf1f5607641a9906307063242333c5830951199653d8a490816295a031c5e100c61dca331c5051a7919861588d408cbb29a451443678a0a0d9a32dc2b31a81194e1d686528cab01b40a94653874e2792328c2b31f55191e4eb840513b904960928647037626a2305c4f914c904f62ec813c88670054219426586b60992092c48b02491556373860a85d706747f442e185d60b821bfc3cf0aa90b7e1da9272803f0a6c00f41018af6040211fc3af047d0a8e74c822f07960a8c1bf83b105bd0a2e1e2828a86470e74191464f877e0f0451d4575a01215d2326c3bf07822ad2092c4f70249191e09284f714b5190e2f5843520261cbc8b983f68873141421c462f8b8216fc4ec4603855e180a2b2c6a90c5d049609281bb112e26a44cf83a10aca0ca44d8456587420efc2f5872f053a2e3c09a86a5115e22cc35e87f70f4630a43c183df06f20e148678565133a02b41578fdc8acb49e404884c9835616cc0d844078d7a11fa134c39d04d1053e1d084c8824b225c4d28a2f14b6170409292d314c60f1c0a7856514b9053e87a830b143a1c6c7d48a68824b296c2e085eb0a9e1cbc1858a5d0b0a053c2cc85970b3604941dc8b09015a06ac07b800d0c8628f2092ca5b0d4a1dc44838a1d0d6e089c53483ab053618fc09788a7115e1af435f884b0f3e1e0c24e83bb080e1f0c37c8124829f1cbc25284a9143a28f41dc8b09015a053c2d981aa8c87053c2d9463f87560a6c09a463b80ae3f7231bc3ad216117fe28285ff0e660552319c50518dd18c606692c28c5f0a6c377462d991a1c4c01f447795fa11da315c7490ae10b163a482c48c4f3a0c8d68e8322b117fe21a916f0bfd185639986848bff10d42f584390c2a429c2ff425d8a2643b2128c56704a10146028825c8c4b1a5433886d48c430d7c11042df85be0972156c14d0559187e0b78e668c2f17b461441a18bd60682156c5eb18521cf41564615886a228a258c4b1020e1d620bfd0fd1c42061c0bf8d588c2718648b246118086409a307cd9302e6358a306cee70c163dec36f8f7e8c171b6c3728f7c81db067c07646099ea20982301c1d9179e3f72300d25f20a10e5e1cb826303ca1ac22ffc69b0da916ce2d085a7244615aa1cbc2630ca20972162c2c50bd643b40788007072d0b162d982c5072d03c6162856b0ade10f407845fd9d061d1c33b90970ae117ee234845d1b5916e621284728b6f144c8ae441ba1f2411217cc41b0ca60be220ac717082916d6289856b00de443a20cc3c1077a295a167cc8d18220712052c1470296159c02880a4816f167405b84d109c2130c1678419007d16be0cf8cc48b5b192421143f7886a31bc60683f708f116a6352901a82a3019c804414f868a0f4439e83b9033a31fc88691e1046205440a7802a8b4f16848d9459d8d5e1ab401f42e1800a0b822cac43b0e6615c220ac41523fd164e28c870285430d6415081d9258d159e0a585668b1f16fc2e08a6e8b1b1c1c537458b8296491a2b9c5130bb223722b6c4f307dd159e0a3802a8acb109c2c28062831f051c085818e8ac3097413086451e9d0ca619484268ab713dc25445598e0e03dc15b83311169102e199840a8aaf007400981308aab07d41a68e9c8aa70f3c94b45518c3a3f3a2a6c6c3044e250c45345498772421a2a1ca450e0e29da092c1250d82197c378453f9fa614ee86e88a08a5f1b0c012452d9fd62c62059c117016600da295c0ef205514962e4901a824b049480045238b921c1c3b745098baa142492643e987562eaa161c793207909167d7901b20ca1654122423f879a1e1c1f440779fc2097411f82c300ed14862f0929a8a2b3f4c7e6824c89c7025495b44df8766489226ec7872479136e1ab833887930f241a38338899b1e2c59a44bd8f0a056a25ac2a3236111fe1d0829d026910ce0b2908087f311fc01f43f78c9207120f8c7110e1603a2092c1f1024a) (ReplayFast.packedGroup 6 0x24494e433b853a0e6c2e6901b11661e8c83381c986622952029cbc900a6068c2e78497012a28e40e492b680a72f2435b82fd0102014c34a869b029e0cec40987d503791a6e1a88a0523122a9234ac35113f246245444377849a0f7c14e8a8280a71cc41e8839b1472289c1df829d044e173480d814f06ee12cc0de88a70ffa0b240e787d50bde1f0c3d48783164e014c61e46938196031c13a802a8d230d747e142a1854a08bc15046898a0a4272342c2a901b919fe282883a820b13d40824673821a0474015463b8a0a037a150c2a10c75199611892188cc30abc1ac887a8cbb2a3c04a8a0c8103020494589ae890f1aac2438a688c8f10fc85a45038d5629a404a8487972222ba161d2a3114d02064d78081058510be1d685e32161020604089a481c7033c1c7408193520e8492485cd0d4a2e3c45388b11f5a1e8493285e70a0e1aec4cb89b1135610bc4cf82a5019e017c07180910b96069c4d080f70102268c57a89ad21d232346f88c11018910be1e083a1171e229c7d6829d0d86311493a8775135a13d438d90e920f2099a161c9a9134a1a944d782c30b9a0e842d488af11621fdc3d0842f133a267c4cb829f012a069c191824b01ee0cbc0e682d10a0e033c4d082f70e1a1c4c0629016885f48bc4d742c38586269436186a50b9a0e842d4847f216222bc27885e30fee26b4217848685871adc35282c3136a27441d591191332025493c87f7115e3f4a161c6a50b9a0e842d488af0fee121c35285d70bce141c281924d0d76099c32384f504863cf404882c2890f2674243899686a7036c77f424183b20d4c62a892f0482462a318c1571ca1180e1548efe85f74aec74582fb0e621adc67882a91c95162639880e88b0b0edc5c2811102ca06c22bfc2a911e115962838b448a533cec7b9845f1b9509c68ba823d04e1149e1b091a089bf01dc29384b5896a08fc19c44b589be0ce403b810702ae12d40dd8a71149e290452d8529081629bc87a86b714421a9c3c38e788a5304e452745278376296a26fc4b500ee06ec1cb8a5a896b01dc293433980ee29d403b81bb0672296a21ecfeb00c10ce603b85e1020e149c5388339149e2bd419381390e3e22ec520879d10d63104537433987660b145108061114e3eb42138339146510c61d991be852304e45254077837601da098c29f142d01de083813100ee297c2bf85df09ee19ca03bc077047e041c03b82910bbe15fc21884f70afe43ea218c5c1086228621f3c4f724510a4611f8a2502fa1aa427b86b714d222b445888570522060c3c38de2852321342e085f90cde165c0488037241203dc53b85430a69078e0f180c0826304c41488107112e21ac4e685c1015a297c2ef84f707ce17e2148c131112e041c87a8a3d14be040452e413180ee041c11f8131052110c627b92291a450a462e0817d0bbe15fc27b922905210f9e4388faf0b821a943b3870506b6180a098c3cd0562137a092c3b105621e1c1f34077837601da076c0ed026101de092807714c6041c8e185c109ee29fc2bf85f910e23ebc332865c80ef041c21880770bc2170427b8a5f0afe17e45258c7310dd01de2188125020e17842e084f714be15fc2fc886f1f5a109c51780cf00ee19ca218c125087a17842e084f7096a15fc2fc886f1f5a109c21844b5820e12d412c8a36896b13dc2f085c1084e1b0c45e88bf0f3e21342b285f9144a161487a8a76887b0e5c092443195ea0964516439785660f22162c3b30cc104963188107238605f444b85c10afe06dc27b85f910de21c47d68faf024a109c16289e286730aac6a042c585563bf4148c653171d05f60db89f0824f0c9c4f3412595ea279a083c087135206ec0438a5b020e09640924107810e149a068c85b00c1028e2018472810f049c0688107024a26944d883c10be2028c4ce86ab14d2229c45788b31f5a1e7c3d180870e361e3427b824d053e0cbc81b86f2814726942e085a9114e225c7d680ad07722c2404381ab0b3e1c6c05185b2820f09ec068812505560f2c3528291133a1adc083817d132d041e03088b10f4213dc4d885e1094a0eac2e080950862069c20180f70a5226ac11b854b088e041a148c12505560b12145c0cf01b905f61b08338824f4aec09240d183760342089c22f03a50346148867f02fa049452580d1257613dc2e08a6325a617e42c48585030a296452e8513024e28f415b85eb086a0a2a068c29102fa292c33f812510de3eb495d812514c64b4c1e287770ef21c6c35e84b50616272452e85eb019e13dc33984a9077208bc05682a501a228f41cb81ab087a044a148c1bb02fa049433f80a3257613dc96986730b121a0c52c40a3879e06741dc822f015a0a9404081d300ee06ac0028049019603b40514077879e06741dc822f015a0a9403b82908d070d3c15481f51a3d1a062f59013018919fe0be88968cf329a44f0467590e23ebc1c84673894a28720bec12504b205f2338c50502a912d6067843882fb09ec09282ab0be206dc4fa85e109ee1a9416286b7005a29a425288a7030616242c281851f5a099c4f78513096a279c1e2817c896b0d2c6d242c580be0f2c1d8822f096a426c74c8d41058918c60db89f485ab13dc2524125824a09ec16a4527935206dc4f64521856e166c658449d8d520da627b866f0ff249e216ac2d5093a0da4519449d85aa)) (q (ReplayFast.packedGroup 6 0x89c2e88247047601ea10fcbf107360f7c41386a70a2a1ad412242178bba02d203dd28d059a01ea020c04104d101ee3b4824880a70acc52382a900f61e340298297055e1b545e48d39043e0cdc5478add155e2b9410b83a314d2089c1e382c2843f2f2410f8a9b15ba0e84559864d060a089c259c245104d087e5e483a70b9a1db445987a3060a298210bca8f09662b72108c20d043d082e03484e881e30054009815c81d30334323407b80f61e1c944807b80a60abc36a8bc901d20abc5e486d500a603c403d8211008a146496487310eb501ee1578bc90daa014c07880db00f6146426584c904cd01ee36a82af1792014c0af80f101b6082c1a7807b1792190c27a407b8dca01ea106c20d0bf614a2106c45708c611946d840f180a629cc35280f10daa03a610b868d041a03a428cc5190aad03a61e887311d3a03a2078c2af01e10bee6e5913308a236ea10fd1d31b9103c602980f11792057c14b82fa81e303c45e480530daa087c27885ef0aae146418086bd148e0cdc5478add0c7e2aba2abcda503063c6210fc0f10daa132c10f45198da2146455f44cb88822f2402984cb148e060419b86d71b99132e78e8f1308ce369210fc26700a603c410f84c98e621d6c23d847502e90bae0c08d6e843f099c10f8afd1fe5087e10f8e8308f103c636a820b04221b7c5e4805302be1dc41a782eb0e9e1d2409784cb088217bc31c80f10b2611c418584c906f21e0c26781c50c56196487c841c8997057c03d854f0996155c7c581831bbd155e32f86f50d962d5a265cddd03063e22175cbc900a6057c3b0861b04ce17bc31c803d05261cbc26784cb06f211c40d582eb0362155c2d085748c73057c67881571ade39c42348e6c8c37057c220807b05261cbc2f68379099211c203dccf102ae390471e8d6f1ce201ec31c861a8dbf08441058bc900a6057c36a834f0dbe1d3c3a4812f09ea11043218cf102ae390471e8d6f1cea39c403d864126111b7e5e4805302be1b5436f84f584ce1bb413384f514e51b7e1a786430dbd1bb66e68f7b08d23dd2372ccf102ae39a473884671add1b7e67881571cf112ce557822709651b6e54f857915391b5e56e84f515b11b5615786b68257004c09546d1866a0cdc55e46cb91021c820a4c1490d951b3e0a28fc68d97051402b46c9853a09fa362c06d03250d2615883488d83028402e46bf818e4b5a35ccafd044516be2d781588d6b089c50244ad819e17ac256416982d206040b58d7082d3369c0b48e5a8d5f089c14d8025017a2de43fa84f125691ab61a8833a8d2f0ea495344d78536135a301c50101ce42740ac45bb8a16038228cc33315991306345803e895b120417685bb0a32031224dc41709810dde28580de860b0f7c83383c115710a5696784b70d0908c62f780cf046102d62f580af033a120428080b5093508c636984ac84530cd419641e389ea08a2061d2c5046219ca029c05314e5016e1d08331048a466a029ca6100a61dc43c6808100b6030c1d085cd0b52229c4588fad0f42033c0f180890d0a29544f980910152027c57a81a714fa03dc06cc5670319030e35b8bc90c060a7c513405b80a61dc43c680c3055e1a9451c8771053a0c1402d8efe8187014c3b8878d01021adc5e48de3052a2f2435b83c1034606f43e887d510361ea403f84f51f060e842e685a911661e8c1bb83dd1dfe49d406c80c31c290a861ac82a081a7034c3428b4d00ad02261dc8549015a06ac342810b01111a5615780dd0cca1a4e066802a85430a8408682de8c47027c2b381928a3b02f407244ef8a0a0392196c3c11f790a5614a832c89c70d4428e819286ff033c28292ce867705340c9432d984628e451389f314aa0a74361832c852b308c1e08a39144e27cc14e86c30d52089c04a833b0fea1fcc2f187fb14fa09fc0f58294865b089c196833b8d52138a192c0f505410c16361829d1e0103e6007819280a7298404080530d4a03e217fc35d055e0bfa07cc0f91501078e15281f5071a0f6c1a6869282b7438c18040f9a4d60abc0ad836514720efc14e83a10b9a17bc92b80f90602295419882ff148d03e61d08b8f115e1e7c14e86bd08fe1bb427884f50d0e039407c8a6a82b728e41d085cd171e22bc3cf829d0bde0d941d08a39077e0abc92b815b0602295419283310d62291c311869724c2402c74181e286030f44791415b855e056a17fc2651701078e06684ee82b71af487186ed04b64092029c0810d6e2f24029878d154234e414f8eff02b60aa455c415b87422e3c45787f7114e0efc113814f24f206cc3e18091012a0b2450a929d1595014e02981e302b507fe77f83dd1e49078e040805317921adc513829f05520d940498ecd14aa0cc4523836505520f4c06786d31d16078c34292d70e8247a20f1c3650552033c369868501a609cc0ca409386a21cc40ff82a9214207d41c6821906fe0c1406381e30055014e51c809300a62ec404086b717920e842e6901b067622bc45983650fee3c945139279012a34e411392791042024434a830106060bfc73c812f22963b0a049c09314711a8e339819483af024408282668127014c35b8bc90676289c14e83a10b9a406c45987a320ce22bc3fb92790366025404981bd0fa61f543f187a903ae47bc31c8fd709ea01fc6ef874d1bb91a6e08c8ff08d2b2af494e8a0a8b9f) (q (ReplayFast.packedGroup 6 0x22c40488fad109a039c5ac84f107b229ea031c5df13c228a450d8a2316b21b0c38f85771172018c2368faf04ce4cec34786e7043d032e07280cb02b2039a276c37f04cd13a60cf85170819139e118911e897f27845828a1c846b0aa41ac82bb03ea0e34650907d0056031c11a857e87cf0f9c4d88c77134512d64d6857d134d126e4d5857713590f9e4d48a69133909c611a80c7090a028480a426f819e095a11ec00505e5077e8ba8271047a077c13741f983f21a2c1104249889e3d7a120c0e5096e03720f3c077061e0924120823f1362311445c88bf1f5e21341f3899703ce0e444d441e7932e0d5c0f3933b056202c435091a087cf177c4358ff91356170c4d48577250d09262f882db0482170c44b886b0bbe26944d48249135509061f3849b047e06dc4fa85c3188a22e47d78241049d126e1f3823f1ff20ce2249c61d0c321cfa216c5d9090203340648159093600aa206c7610bde13b21a4c68f044505f60be89ac80ef021c0528077061d0b0660081d90c1106f605e921681eb06f4275407781ea29c403b82c1144a0ac44dd8fe513e20f3431b8a7e858310b423989f081eb3fe44f881b7135a0b045128ff913e23f4c4538fad084e08fc53f4087814a0c3c07a848b010e0d541d7840d06920ac491c92610bfa2e02206c48b010e0d54206827b088e11cc244c637145111ce04a83f4888f278433489f4885b173c1fa4429826e064a206c119253a02740538567031503d6052830f081a03d413d8a75084e22e47d785c300c2090451040f581ea0acc30144158f360182208c1c303251036052830f020e170c13d8ff923d6109c45c8faf00c209041fd43fd81220fd6113829b0a76018203bc07713590f8e04884868613177409680af0c010bb62e285bf13dd0296052830f05da297c53885c106121a942d481b9115e27c43fb89bb253a2f7c512430989be26b2176c0a514be009c0cbc1b913e102961878197014a041c14e8c8d0b860bb40dc911f09ee0e8435285a924ea22bc45889f5109621341fb826704da27bc181c3ef0b32078a176c40d020d02961df85f10372009c16d80f506ba15cc4f78501016e099c1d084f90b0633947bc8f0f0f1a1cbc24980a51eee279c1fe824f06060f8a127c06113c1079e4cb8fd31339065e184830e82530fbc13340b78a021042052cc8d06ba03d40948501076a02dc36686c7038a18b42ce81e717fa029412740b781621994240850105da4b44635802b087602da094c72f0ec217ac64687150a26111c21681290b6a10540cb803e861332342e183f5020e296c206835d0d4a27a499d88a7115e22c47d687f71096109c34b8a63143a1cbc2498a4b07ee099c1368a5d0b060c221fbc4290a0a16c41fb4309909a13dc2fc866f0b3202440f1866504ce141418443f58be2009c16d89e907ea298c21388b91f5e3f4c99d84bf14390fd624085010be20b6c2b98a5d06ba009c4f48c8d0e5e124c52583f704ce13e42c183f501621994184cf0f1bf63ddc0d283091c62399c0a5867287eb140401389e90be20b6c1b38a1d044e018444688af0d7a1fdc17683f525a2228406482670ce606942c18e3086d30ea4354809506d1104e28985eb086a1414239841304a2122406484e6882310d412b8473019a032420844258bd614049544367853a0a6c50e430f9456028e05184b485830ac47f280f9870a02c47ee40a3858208fc1ae8a3b014626ec0a182b113c628b407c8a3715ea22e47d7933b07221a849408a3281f30ebc1588fe507060c3c51a823f1476050c51683c51376278c2f0835d191a03e45198391114e22c47d6884d0ada0d9c51840f9878a0ac405891a10d42167499d88a71f5a1de435e85eb0a02120465440a3858208fc51d85e10b860d743488a17146a0eac03088a7115a22c442c88570f42213434d89e309ae28c407c8195032628dc07b81370aee14440c485f90a66109427880a281f30d740ca80f7034e025407c8a3289af160c26442c1945e06e44f18927137646542068a35142e28cc1608a36898b177c16a44bf8d420bfa127c35d0e5e15c43ad824f0b4e131425f8ccd23b51046208802a899716b423c44c98b86018427c922881f30d540ca8257023a032407c44b5896a28aa05ac0b5017112d6264899f096a009c18244c9933e0f9e26f831b8be20b6a182c1b713c50b6e01384a6859b0f9c1c842c9885a001c27e831b05b5045631e811501e626fa161c6c30d5d0b062ef828d8aee0b52124c577048f13dc91485a8843f1b8c77741cf86be188410c868d20fd0216042828c80a70acc0298a60837b12042ec9033218e41420cdc3d10e620d440a282c08133103c04c904280a7014c523413d8a02486434980de8133120c2618ce70279014e0298297055e0aa410f878f04a60dec1bc80f7048e0cc419b8099151626e44c5932d153a2a7c58c87070b921444456800d10ae1b6c29b8a9508060b0a04cc33700a6094c07b878f06f20dec0d182a917e20e6c24582970d4e092458c88af0fee0b2403d81b3256e066c0e781bd0f6e0262164cb19115a215c2e48707066e40744de932d156e144400685370af2100c13382c38a163fca124c33714f2262c4d7407b844e1a9c03d424797e20e6c1ef88271472289c35382270489087e5f8839b092e087c353824680f701ec164823b09ad091e83d8a3913e6) (ReplayFast.packedGroup 6 0x2902068c00300ba17c4068811b1f8a1e3435b829f0d4e3bfc7c780db0bee3e0a068d1c300ba17c43c686b7027a0344084413d94de29dc35482d509ee15f43dd8f828213163c35b81090bee1a9c7c741098bf20fbc2bb8267229a0e6205dc3650d7211ea02ec00300831e3c1be825302164084057813c801b14042164003817617140208003004a17c424b8519019e28bc03083f5115a069404a8857223e140408485f709f2099c02e8a5d0e0e003429c8511080630340cb4109817617c424b80410006033c5178061115e1fdc0d981cd07ea025488f850109020d9c35380bd044e04242f783a90b8a10547d986870d7a1394180836522c1017628080c9019a10b402e840f0a2e4012084d2d30a5e298a065c2a9071a032a05dc04113d102ae09b8fc0808306e402040739492109c1874041808227b44f0802513ca000c03980cf13c60a7c1df82270d52024c02d823c812717bc27b8407060101ce22380cf13c5010600180bd00e60d54118804113c501ce2f88497053e000c05e80cf13c6089c29789f5008317bc2f88497044e0efc14f80250a32093c45386a70ff6016c86b823d0d7a0c02001c00313d228740208a2f00e611cc88f407380060104517837f1439010603985f7000627a42e28a1d004a28f4020911f0d52025404980ab094211f436985ef09d61414133857d0aad02ae88f8095074a171442787cf06da069a049c00313d228740128a3d00e6010488f80950d520e94276911f0bee17c435b878d0486117c6f14073800628744f4807305da28ba039c00313d22874039911f0d5213dc04a866f11620182039c231000628741aa83e700e5006e1e88731229d000e00d80ab03720ff488f800313c6111c05d85f1092e0a7c1ce80250a32419c198823d0e620dd40cb857d04ce07c417140038be2125c0dc80250a32024c00180bb8ae2209a049c3c1077a02ec049823c80070934198823d0d060aa4970826700064282020c0ab0a76001c133857d0211006e05580250be2125c28c81b907fa447c00d89e3088e04a41df859b0bbe065c1ba823d056e0cc4020401b8be2125c14f801b032e056495d835482b3447c094c5c1048d006e88f84f70be2125c35485c10a9e177c2fc88730f3e1bcc343836505521a140c992e1003504260d081968157078c01285f1092e146405585e102b213f40eb8a2f084e042445c88bf223e1f2442685370122037c1bb84f10251075e0ac84fd004a14642f88497055a160c133853b223e1aa42e387cb1096075a156c0250a32078c2f884970aba0f9c88f415983c627a2055c0bb0be2125c012851903c627a427e82ad145e042488f83690b0615dc13381970bda1cbc05541098b8e2fe434b40ab82120ddc05580a102b2159c8af436983c617c424b80250a320ab451789e905db0da41bf911e855b13f415685770aad0ab62ae84e682630d9c09841e389fa0ff488f81e30be615dc2c185f7032e099c0dc85f1092e0ab44f184470e5e19c2156c6a9053e4aec21c80bb0d7a0f0444441e387fa447c27e82ed0be2125c1ce81b9004a146435484f70ae6278c2238227077e12742a380910bf2037c2cc859b0bbe14140cb8267055a078c11e8fc9108915ce27b85730bf2177c2ab83548ae706e443885719f5e19e21fec5f1092e06e41f389e306ff14041fe41d78d0a0dfc0eb455d93d213f4354836909ee3e7c2768a2e8aaf4aec0cb4547837221c47d7831287fb0ff406f453b8a164b3a29bc9e90b9613f228cca3d0372279227ac11b0bb6439c2a387112339135e3528a8c882f047c20b854a88db15f4264442986ca04fa18dc36305662f640e740338aee00ca012c5c3004a0c6c08384df006e17c44ce89ad1352129c27b85df10d6126c252431b804a00dc18d40ab81560dda012c69b004904362ef84d6820b28741238a208147297c1238a70804b00dc163810500ee10a42ef85f1092e08d401b85f1092e0b1c08280a300ee10a408684c5223e00941e8834307ea02441bb910304ff03243398ff0821b00dc163810500ee10a42ef85f1092e043411ac4c904cd043601b82c7020a01dc2a780a30be2125c1ae8193032a04340ae8067046a0ff41bb4235858e041403b80370852177c2f8849700e70b5488f4025806e0b1c08280770852177c05180bb004a11b41334025806e02ec11a8343058e041405183c7006e01dc2ef85f1092e089c1b38b590d8619ac01288bd223e02f43ff837704fe028409d81eb031601cc33944298aee1a4427e4235806e0b1c0828077085222e47d785f100c2125a082c37f04ce04142f88037092e1a4427e8583257608d40cb423d949606e44f342358bbe1322082c235006e17c424b8691020902ee05d8a62820b13f41ae835505520dfc0ca819304ce047427c858307de13d44388197108e159c11e82710122447c354810489fb27bc0dc8a5c89eb099c1aa8429117e213427c85f8885344f40dc91c487cf140496743558bc24b4c05dc1b913e9006e078801b201a02ea11ec19301ba031c2b34197832e297a10fc11d0329046626f83e6806f0b1c01b825f03cd018e11e8cb8806f0d541639283014601dc031886b023200dc0ee8091047e0fd410f4063875e196c031421f8bbe28a450d8a2316b21c7c2bb851111761e74214855c80c71a4411f82c7250601dc05182b300c6177c03083f5114e))))) (q (q (q (ReplayFast.packedGroup 6 0x1f342e183a113ea278c213829d117223040418faf0f46406c83386a1065e4344261831313de100c03b85110aee4ae42994165854a301a02ec5df00b90566280830882ab0efc36441478b924a120a2c1d90cc105061cd81d6827b0d6493041338bb213a208fc62f0101044e1d9929e810f153c043410f819a1092084c2a5022503d616381e680ef0b1c03b40a782be0ce204fc09f0cc9028e0af84de813b167c2d9408f8c820742018ca010b0627f2001c0310146000a018c267000600c4053809d000600c4582808f021227845108a290722122427985e1114e22c450b8fad109a033c2fc80f50afa1af451287790d5a0f1450d41098b8a17044fb408f813a000c0188109004a28642ec8363011e1204280810f1452001c50f85e1034213e4512857d209e3c3c38282d3082e422c0a0410f86c6103c0ca84950cfe1b02084c09d000600c41ea84be811f0f3404740f587960aac8078fe681470094159868f0145031e2ef846c817717bc24085d90a0213a421680f4813b02ec00183cd013a00c205dc003004a031c159835f039e3f047f8831b00da0414084822304ce1a1c34584f920161ab48e1810f017615f42008a36821f28ec14d8414820b082414440c7820a0de40188003004a0aac1af8b23039e04fc7e08ff103ea008c06392d702ba4b3c0878223099e1a34340410f95fa0824890875b0ad2104c086c1df04cd04160018031004a3f9c7db82b306be196c0e78fc11fe201b408f810f02ba402c2fe8619071502ee2f08234814f0f3404ec363011f1e1c04740318062027451140a38a0a02ea04ec031000602740128a1905ce28a42f08b19114e3eb45ac8259142d02760188003004a28644f08103074a066458c8033114e28947d686ad04f6286c51482b7078a17845ac87c307fe029c50b406188220652018c003020a0b9c030821b06c63fe41d9929f0061018605185770006041417383b306c64a7c08681950216045c03088a71f5a04cc2138a37035a1ab404e8a2d1fee0f142d183ff0d7a18ca099ca7f035a03242ff410d8006041417380a31ff20ecc1b1929f021a086c018c0310746086c5378a7b216228d2018c02500622b0c564830f09ee2de2086c58304cd029e15580a682130acc1a44105821a000c17781050146018445887a1114e3eb4001810914ee29ec2be8c4515ea099c51a868314a104268e1811b0b0615dc91085cb04ce0244084411b93e215dc4f741058146000c01289e514860ea41b185830aee28fc5228195032609ec0a38a490266178402186a705860c3c15593128147000c08d8105014600941b183971f6e0acc0e78ff1063617f414482228237028c086c003004a1ab41b18fb70566073c7e08ff1028e04cc021804901ba088c06785fc814f1af411280cf20ed028e05380a300060b9c8e182d4820b0ecc7f340a7804a028c05382d50bbe27c49108a76814f131452240a38006028c7fc85c3004a29045378a710e0e144403080330bbe0562051c00305de029c051800306c6170c01291c3020a099c0ca80f703260514099804300c2229c4588fad109a04242fc803309e229ec0738b59055628d2084ca7114fe05e45ac82ab146d029e00183630b8600945208a451486029c2888061032a142c45388ad01ee064c42c88570a6604dc20185b90311028e0018025014504168e184c8814f2914521810d147d028e1b1819521b2064c00dc0eb02b9000e00d800314390176279805c80e7177c52f405d8afa1292001c00300ba028c084801b00e61aac35b85f109ee29a445788b11096213452e8191014e099a051c003257a006c52f801b14ba177c14680738036017452d401b80e6006c0128a190736017451085f10d6e1a9427b8b8f115e22c4425884d0146029e05380d18bda10d480983f6814f1e341cc40a380ba288400182670322046c5114073803628942ef801b0006017451085c1020a15dc95e8a2280373f04012800300ba006c0688073028e052c0b292bf014629a445987a302a9028e00d814b0006051c0b2814d004a01740688073073a1c1c053814f1fe2015407b8131014628b2053c0250006017400d80d100e61aac0a5814702ca0534053839d07ba0f5c19880550d6e28b427b807b01b3141467740a7804a000c02e801b01a201cc13380a702963f02053c01b000604f4053809d04e6036209ec01b0006034495f813d14d222cc3d18155031e053c02a8a34831f0cbc0c94155829a29441de8331049904f600180d10b82017401284050b06055495f813c82ab15b42cb84ab14d101ce53486ab114e22bc4588fad109621340cb8365031e064c0a58165028e3fc408b802b00aa01cc3978505019205520cbc2670322290c08dc11b0a2613d47e2419189e6170418140d180ba006c012800301a2042608d8b491f8a011c04e80d881a329042e18a6f06ca0cec0ca8559149d028e0c881d68037000c95e805d0b1e065c00d85f50bee028a00dc02500ba065c068810911661e8c457879f229a0094522839d053e1bbc0eb86bd0036294a0cbc0d1032e0e7402e802503c617dc2bb8a43053e042409a88b30d7a1e8c0eb801b14a1078e262819683af0ef463041978bbe01742c78025148229bc2888577021200cc3838159895222b407b88570a62100c27886b70c161a9c23d81950ea23e2a09ec8711f5e042653484090b1a) (ReplayFast.packedGroup 6 0x29e4cb800313ea00dc09380a707f6031c08d40a7828602d201bc5c3006e0e9c4cb8003014e0c1400189f50bc2170c5ac88b91f5e1db412786a101b302c41588526814b029405dc05d015e02ec28080cf01bd02ee06c805d0f9a28bc05d800325a6287421e8b588177000c53140b5824e265a02cc03113450036164819f072a00340e3400380060dcc2f8803105b60172001c031000601640dd89a080b3000c1b98a3c8007000c1b980a4800701640dd805d0f9a000c018825301ee02bc3b080330133085c4d640338062017401980c713560264133405980ba02ec05a80178e5e17b40ce87610a2633242b58483090a16d400b80590cf644e48c74107842e094a05ac0bb0e5e17b402e8031058e02d42ee80af033a04b408392cb231e431c89c40b5817601742ee8761016902ee02e80af0176046204cc50b0131046602e837304a603dc52f803314b9041e965852b0819000e001899c81eb26840db89e481b33fe402e40bb826602ea051d1cf0a8900de02e80310be2129c4f280f5006e01ce05882a280bb0174159805d055200c408380a3023200c40518073014a017414b810721ea26a44d689a5133e26742e085df07360efc27b86a90daa495c16a807b01b212d2052c031112d017601881070146017408f8129014a0ecc4d489ad0936177c09f91bf09ee17e44378fad0792268c57a8787136104fe01880a3020e26b42ef849b135626a42ad8072814b00c4051805d020e26a44d6849b132e177c05241298062028c02e8107023326a44d689a50936177c094405d827e01740a290f5076610c43c380310146041c08c4145827e01745368031027e028c4cb8107135a177c4d489b1075a02945c784b5114e3eb457a8683134501760188107014617c44d489ad094e269427b90f5133a1aa414f86b700ba1eec774413f8062041c0518073135226b44cf85df027e348c45787f7028a0e9c8588997212626c20a2c3a5216226c43c383eb0d2e267209fc0310146267c4d480730be2129c4d290f5077e0e6c098899d0d521adc634807b029d046e3418266823326b46a0811880e703d44d04031800601cc158816500e6000c158803101670d8c2778061262500c6018800300e60ac426e82670166046c09f85990bc2086c1f08a74827f000c03982b1076213747f3811b016600c409f8a7b031229d209fc3ad00060d8c2e2819501ee034c43883ef146a42c4537411b800601cc1588363013e13740c9813f0296470c0398003056202cc04f8363006217140c98195027e03dc066814b01ba02441d680d3034e21c43e785f9116615f499d86a514e1034e7d787c9075a4cec0d386a10122468205bc11b016d02962e282cc80e7000c157800300e6029403980cf09de05140018a5b00e649ac969803114b2034c52e81898cea15b2069c145000629640398a5b09ee49ac9698a63006217141c888a711623eb442685f90afa297c1018a4b078a034a039c00302ca00c42e28145145e296c27b86a50722229c45788b11f5a212c426842714c6062452e819114b2034452f807307b106260a28003145e296c0188391114e3eb42138a630bde22c442686a509ee0eb404f85c50332063c1368189147a17e43378073034a080c14285131496189c0a581cb07860adc70e82d71c45063e04f8689085106262f7809f14b215f452f82850e5e159c70280a901ba13440734145837200c2059c4f70c15008e01180b28237005408d40b386b219cc16f407784da0be2018c07700060ec41588031015a06ac059808781ba042c041c09f0d2500c60438189058e000c03b82b109ba00c44fa8653065100c6001807705620ec41b183e50776137427b85c10312051485989fb140e348c2f088a711623eb44268af50eee17e404f8a030e3617ac5a68083006216d409f408783120b1c001807705620d8c26e818f010d065e280842a831f0ac42e189ed13ea194c05884272342302445c4087800601dc15883b106c60f941c384dd0312051485989fb140e27fc2e183a70bc202c40bc91a113fa1a84043876d1402229c7d682c915ea280a0c4c9e5000601dc15883b106c60f941c1923d16821d345c0416581620ae20a2c003084201da08dc51b04a10296058850102c9024e15781d280ef01dc0018549015a0ee40d5810b0d2a000a041d3130d12015a03bc9e90106278c14e83bf00ee447c0a2811b014a0e6c2e080928107020c0a240a593e2000c05289e482b70e8492c411b80ee447c0a285c1000649ac4f183bf053a046c28c839b0127024c11e86a50662495a08dc077223e177c08d414593d201dc88f89f5028a056c4f8818913c60a7421388c10f46050435689e68313033c001868506ca02a431140d3819e000c152877707fe1c6c35e80d282b70e6c1aa89f502b642c44f1415b80060a94067815b0afa13bc4f5415b86aa04a20a2c00300ee447c4f2814513e2029619280a4828b0d5408dc1290a9e1a4408d407780061f3403b89e8810f13e43334077800601dc09985ef03121f3405889e3053a27bc043905702b6279a043c0030f9a01dc0998189016227940528087028904ce28080b10266003406f41458bbe046c001809f0b860d740a285f909f227ac31d8195019a19ca0a2c5c3000621c47d78c2d20361c143508144831301dc041d26b000501de00187cd13d2000c058850102ca)) (q (ReplayFast.packedGroup 6 0x69c07e81b885ab0874111831910590006336800082e305c47328f0b02de36f20b8c2d51ca605c46cf42d582e6061c6b442d1866a0cdc0f840e381c6046c1e3811881c70f041df80e2833f03fc0cf42cd8d4e15343b6411f8d4e06d408f8131066e0b261df8227096609a20dfc1bf26750b0e28780e685633c441588f210dc63c7a158cf1105621b7478e42b18db23c42156ce551b4205c47874275849211346e84249842208d4231844b1b7d08d623384650491087e0b1878c82b30dac0ac421185f644cc23484531eb507860f089ec814f143405341e1836a296a0e4c5a1235d03a687280e91be1065e0b582ea829b0a740da811e8293052409f829d0469052e108829b0479052614d829f023500a60148d8f1b2500a6014845f08a63b5208ecff5023a3b7c2348ee0823b114c22a8eee81f71a9c1d583bd053e0cd492b40d787d2067a061c61901f502a635286a71441027e15b80fd05b1021e0a480c280ef07841fc4011855a052c1578087014a0abc0a582ad06ca065c1da809f03b22e048808317160207242b0807705fe02a4358811d01ae07942f7878d00210476072909d0046020a04fc365032e027c7e18505032a19cc08e8437099620ea027c0a9009d052e1b2819306ca027c2b3814b043e014a0a5c09f06ca052c2b380a9029a065c06e80cf032a01241308613201609d2156c2ad05620ec41b283e5070a027c7e08ff10c22159a156c2b107620d941f283cd010e4a7c0cb80ab0436073c07a842f038d021e2a480ad0772021c0d542a58aaa183437086e91f290a8e0558391038d0a561bd8874851b000c0f9c3a124ad000618386f503e61c94000855e8007000c5f84289800634d2029c00300a50206001808084e7000c32e406580060192136c00308e1094e0018cf084a3000c866424f80062f22126c0031949091e0018bb48487000c4d7423d800626e211ac0031505086e0018a388423000c4de420d800613ea105c00315d5080e0018aac83e3000c55e41e780062b320f1c00315d1075e0018a7883a7000c4ed41d180062b820e7c00314f9072e0018ae28393000c53541c7800629ca0ddc00314a906e60018a46836f000c53041af8006273a0d6c00315b906a60018a88834b000c56241a1800627120cfc003158d06460018abe831f000c4e341898006277a0bec0031335053e0018a8a828b000c513414180062a6a09fc003151d04ce0018a0c8263000c504412980062aca08fc0031409046e0018aae8233000c57240f580062a02071c0031571030e0ec83b51fba030c8bf40cb86f2467a063ce7d08b247f205ac5d7170902960018a6100e7000c0398a47019601cc05280b5015649ac0018bb50392000c28a8a26816b000c03980cb176a029405a80c714162814198829d01c5031e00185d1176a28e452a829d0662031a065c00300e6291c052819b00e617bc5cd8301019602d2071c00307420f7c0b3882714263ebc09983151421032e8718fbb00ad031e00183a102ce495c53c86a5026611ba05ac00313e6000c5f883a120f6125c0638a38814b000c0398a47000601cc02980a506a202d205dc00314fa2a046228a38816b000c53e8a810bc602d451c80cf07b61e3424b829f0d4e3bfc14a86b6816b000c54090cd20f60e843c6829d21623b4c539807b0a0210ac24b40ab800627ca052c00314fa2a0452a80ab071101ce9328033804a00cc039829f1fa622cc3d180a50a1a29240a08a5701960a7c0cc839d0c9e02ec51d40a59fa61a9c2e88a4901ea29d2039c025006601cc14f83c103320e7428a8a4500f60292039c5e3078217443538fd3114e3eb462287790d7a20141c780cf145603d4519403393ea27c41ce811a804b047c0128a250bce141c35d8543148a29dc74888b10f42172c04880b4804b009451480250252179c28390ef0b42168c2d28a3b0d760a7408c8072804b047c40285e307820e7c0128a2121620e4450b80e3114d0096094839f0bc604c491a90ef0b7a00cc519802514dd00ce2f1839f03321a948588391146a22c408185110f42069c01989ca826329048588a2b02530a94093c5072275047e4f889f513ca0e6c08dc8050bc627b41e083152162229c4f180e39f5a038c3bc41199fe20abc36781a901cd038e35e80e281eb22c43d088af0fee0a7c1ce8095216e069c168832281b3498c8b340c7826202ee03d8514816b0abc07340a78baa0fc2052ca370a0e08aa04cc50d085501ce20c8a4914f60fcc52b405d80062a240b38a9c80b3084410680590a52116c7a0405988ce461201bce830416402a019c5c90e0e123c24881af0a4500c635384d6804b14b45ac4003800606e40dd8031132e01743c7838104a60094018800303760262012c05d0062000c0dd83d50be2129c01380af04a61f344d080f700662672001c003006200940db89b1006e02941e5805d034601cc1fd8fd3114e3eb402c817d06c24a7c1bd80a723a20f1426383fe814f1cdc5c34059804a068c018807307f63f4c4538fad036e00dc00189b1018e2bd4133868300b101ce01b8d45014900de0188025034606dc4cf80a5006e017421388b91f5e4cec7e986a101b20fea01bc031004a06dc00189b0804b00c405d80a5006e029c07a805d00e60092053c03700ba265c15580a702fa02d48e8840b001a27ba05ac3cb06961cdc6a0837b170d) (q (ReplayFast.packedGroup 6 0x22bc3fb806303ba01d40bc927880eb014c06f806303ba0abc05e824f02e617241d5876d11621e8445787f70d6e0a5c159811b04e604cc0d3824b01ee073411b82e680c70abc05e824f02e617241d5876d115e1fdc35b807500a6037c15d829702ea0acc08d84a7079e0edc66a834501aa018a0bac2af017a093c0b985c907561db445787f724f205d40bcc2b304e505d602982af047e06da06fc2b3036e02f402982af01be071c0a281bb14d20cd415488af0102086c3fb8697090e173c05540df855e02f414b81730b9202a412381f2817b0abc05e80df0d4e059e159813e81bf0abc0a2817902e61724157817502ce1db445787f724f202441598053094e140406f80cd04fd02f60ba82af07aa051435384a702f20f540298359077e0abc0ba816702e6172414b876d114e22bc24b87fb0fee089c93c80910a02037c05e8cad050203d435e82ea82f30aa410d4175804e014a0b9c2b300a6075c4358691094d05be53486ab012a1f1a0b3c3ad075627820acc2550059055686a80c9071d0146157805082a7117c133415188c2099a095c45d04cd048e22d826682431604133411f88a6099a08ec45104cd0446227826681e7112c13340d78892099a068c44504cd031e2218266813f11a41334073874a027a025c2cb02b1008e1ea8072803b00740114013802610ca005c04b083e447429e8007001501ee1d5807a80cb0074095402984ce00a474b811c80bb115c1334017845a005a02dc243036a02aa01ec2d105bd005e95d805b002201741d08003007a06e4121821b066e0a740da906702ce02ac41381d71f5e005c18a81c680bb09ec0db405b84f606dc0a28065043600f40018299044e031c17e86a700b60684168805c818f00f410d80650532031c0f8818f066e0172063c003007a086c03282270532014c39783d10c2e0d3c06386a701a21fcc45381b320ca0b4c0dc40d18d7a0e843fd82b502aa1f0c0f58c6926360882032c27b02920d940af803d00a61cbc06881a90d5a0194198814e81a3034435681ba81a3086c14c836502be00f4029872f05fa019419881b880cb3b2c7688d8b00ca3b2474182191a3e2bf4133845f1d8d031e01e821b00ba068416c823c80bb000c13d80c107be209c7d7803d00ba06a40d280d7002e047a02ec27b01820f7c4138faf062a00f416c81b500ba278400b8140807b0d6c01e409b862a093c29281e2807b1cbc06382010bda1e0c1bc803d07060bd43a68cbd05e20e1495d822d0136323413d84a72326034401f869f03b21ada068c617087616540a98614818f00f4167409ba4de00f606892bb007901de0b982ac807b0484116827b094e00f4090850100ee1cbc124809d16121adc079407780ee1cbc818822d04ce09ec3c9809b02921adc1278edb1dea11846cb409b84f608b409084a7076e01dc0568be3058101de01e822d024209ec280808101b609b4397903104920444091809d116d00f6397816f045a048401e8267191a17b413d872f0ec21d3406387830c2e0e0c1bc8385070e462c04e8adf0136054414291fd168216dc6468adf013633e40a4868b00ee084c014869f09b21adc10b9182818f32340634121991a1cbc0908175018e17b43c192d107060de43398adf0192026a0bac72f02df1d6c8e68058824308b4008812104ce32342f6872f0a021e4c35b80f30eb61c4c0e28783070a1a7c01f843b03bd03ce64685ed0e5e031c3c1838306f20e1456f869f0981031e34681c4807b3234397803d05260e0c1bc81c515be1cea046c58704cd022e2878193032a127c108847b1f36012c23a84230eb615a4249832118b901c62668080809b01c4002804d091a031c235820501c901c6067807080ff0a94306817505ad01c613b807115220014026848d040a031c0bc8f9a80e300140268209091a0814063820704ee3e6c038848b08d6110427082b1054a18340c6816f00fd01c674182771f36122c002804d091a031c2358441040e08141048287011a01c427080f309720a94306818d02fe01fe106885300fd01c6026848d04ee3e6c00280c7040a01c4015808b02f102360268657000a03ac007808d063a0b848eb81e884ef0014026848d05ee09dc1038005009a1234063840f01dd03ce07984d885ef0014026848d018e103c103854101dd0a1e143831f1d0506366c88d950dba36620bac60d0dba1b8c77d4131838605d2077c19502ea020202bc0ef01e60634098405180ae01420b7c60f030e05bc723417382e6061c30f405980b21e420b9cdc902e635aa177c15704a63922176c15704a6392a175c501090217bc27580cd01921a8a173c34501aa0bda16fc18f06620682108c4790422099a11ac191039608d408c42db880a099a16cc6a705910a26008814484b305141d5825904360a6c1cb8ff906e606ec0e380f50b9a0b3211fc23f04360acc1e584da847f05141cb81bb053621ac0eb83ab0b920b3411f80f4833f2cd4040413186e20202081c13102fa068408181d282630a240cf8130858747f48e441538bda01b431380f302a509d628782c284e709cc0d640c187420eac09f408587a603040424249876e067415d910d0e7a185c70d867d0d3a18b403b82f2846b0c9c0f342118422092411a82751b790b0e161806101c906960d48a6903490aae1a383cb05560f941be836e85af3bd436c8ef681fb) (ReplayFast.packedGroup 6 0x172480d88ad10ae14d4299870508060bcc109805880eb153c000815f02ae0d6c1578053052e01d42eb802710d6424405486b7003a036c2e4924d0832065c0f940758742153c0af815713ce0cd409c82291cba1e144fa404f809e06d4000404f85660abc50e804f14c6178c7e988a71f5a2d64033c2a9145d013e15982af143a1a9c2a7800102be014c3c281c1009e055c148801d0af603fc03380750a121adc7364075803a014c2f482b3055e287435384ff0d6e296c3c982db1cc1019e02987850bd20acc1578a1d0d4e01d470c404f85ca014a000c053100a0002019c10d217201ba018c031018e04446dc40319b8e048c79b4001800200c40298081069a3f0c027805324de3eec339834d1f861ab40aa86d502ce05ca018c0530002070404080010062014c356922f006500c61a68053006248d402780528063014c1a6803100ce141c0b0403180a60d343568fbb246a3f5407786d5006205ca037c06f022e04742b18dd2822f370404f8f6080df37747c4811f1ed1019e02985d321de014a000c08106ca0004040806f00cd03c60788117031501be0c980ef00de006a0accde31eda035c7a9406780020204029819301de03ac0ae806702b2217a000c001010104ae0ba8dd31b6604ac6ee417582ea3d0c04f8f4c82eb05440a98f8882e71e4c0b6400182b200020b6c16d1b82374c0688db282db05b47a1811f1e6105b60a980d71ec1000615780530d6e03bc2f2854f055243ac30381c90c4e013c3c9816104261d1c3a68167025e00046e68f7502a63cf2000c16d02e6361c6be80011bbd05ce09182831e8505b66d281231e0d059e15780a882c303bc3c9805882b3141c029403185660abc0184147828e3d2c7bc81231bb5051e0a38f3f050636e20a3c05d02a6373a09ed1f701cd015602a8ed91dca048c6c9413b81ae36a209bc011094d049e12786b702923bfa043c4a70156021c5cd811b024e06b4099c391115e1fdc0088697027d049e0cd80530c05021e5cd84a7002e0d4402980a502c607bc0f58127010e0522093c00300a602ac10d82891fa6023c11388a7012a11bc3fd85010a3a09f207ec6b7049e3bfa07cc501213a03e406480e481f319cc07c813b01cd03e61a1818a809b0844026805881a73ebc7cb8794807b00f404581ae80e7057c1298073002e03d2039c1a301a6068c0af84a700a606ec1e283ad0ba2066407c81b901d20adc0e382a3114e22b445887c310061e84112807301fa0734048809522f600b207cc1a3094e3eac38a83570796462c10d81cd03b20562069c0ab02c205b40af84a701b20ebc00e81bb075a1744129813700a6005c1ab80f5253e0f1410d86c3024e00b406980f91172071c1518b590eea22b42cb871b10ae2dec16d8532824f0a6c16640f980a603e47d541039ff202b42b040ed98621952074c0d90372129c1b980f5064e00340e740d9894e03640dc80df803a102c0dd40d9820602640be818f03a606841e281990ba20e9415b81470e0e2c6445388ad11621f0c40187a1044a0b740d381cd0476024411e83b1054d035676e8ee301ae366a05ecdcf01ae3d72038c0710485029e11783cf10aa03b204cc0990137090c3c2819e813306244028080811f089c14d853e811700f40f38333032101ee267828e80ab0154141805d1b1901566c881531dad01466cd82831dd9013e347808a807348bc02940298b9200e437b808e804b0afc17a9183179500760eb8029009e288c14f805114f60f040128a430746075c353807b146a00741ef81f3104a16442e685e70a0e033c7d680d914dd00760128a43009e288c0288a7b00f628d400e89ef06620cdc52889ab09c6015203dc6a7053e0f0411382c9048a01ec45c859b16b101460eb8051097a28d2028c1d7093e005c3c280510d7a07b4396850701d101460288a5d03ae1e142f4849f09fe29bc010847e80a312bc0eb404f804a075c92489ef00a20cfc52e80170046013a028ca7b03ae49244f7801d005100960eb802500534a2c52e402583ae00a451186a7053e009451a82a900a229ec2f487851dfe01d627f86b680a3009451a81d7003a27bc2eb85650b0900960148a2303ae009453d801d13de175c01383b703620f8c537402583ae1e142f48029144613fc0128a6f0a0627ba014c1d724920abc4f7801d14f617a40e0878524d628d414e81b5093e13fc4d5813d1d0600a2012c1d7004a29ec2f484ff14de1a9492485d7076e06c451186b70c0a0a7c1a9402583ae007491689ee803b075c00e8a231fa622bc3fb85e70a0e49b45378697045628d200ec5d1034608e43b881d7036a26ac0288a3500ea294400e86ad004901d614e82af0742075c04d832f04ea01d47f880990f25026e1d083c103ae07cc19686a514ee0ba45374051855e049c0eb401d803a013e0da89aa803b0abc0eb83b505760d0c13a82c3009e00740ec92c500a101d60eb806314de49b42d580a680c7008493a4053855202f4157824f00c605cc2e4901b115e1fdc1ea80df00a6026c0ee80bd08de01d405586970435026e0b985c900c601d41ce83d500a6037c15d80bd0a3e0abc14b8081049e026c45688af10ae1fdc1a282a9051a09b40c28177038e086c1db81b3039a0bcc38287130e1a14d42c48597216203d203ac2af0289018e1578167055e02f4127805301be05cc2e483ab0eda)))) (q (q (ReplayFast.packedGroup 6 0x543a99288802b005400780010ea60064093814900420d9425340218002366c05780e701ba13442858ee3023e3bca00cc00f002a008409b8645042a0062010c001004202b410a826080430cbc00081650042000c237821b004b0a7401b40218156046c0d68133094d00560078001002a0854010807524fd00860a2800f002a000435380211dfe378c14f836506c23e3c0c181ae80431d4c00740158c8a000410a801507a6008457d81fd010a449c05882950ea61d4482040218002030c2a88084802b1914000801526361acc34c92ab0049005600a836100090056117836e801f005401080010432003c322868b006a096c1454035800232d466e85510d320214012c5530009005601080010432003c00a80050d1e009412d86fb0d6e009c07c84a6804b18943c6800101ce03742688a93017a045c06a811b0d86046200ac021001e00949308645002e0054358862900221624121803d02ae094c0548d64804b0084000800f0d6e052434782b9000212dc44280548043000410c800f004232d466e869925561adc7fc80ab0002090465a83ed0d421a1c3a6868f004a06fc27880e7110a018402a814b026205a2012c0010d6e09047fc85010c06039c44286fb00c201541d78efd057a04540a586e105ea106c03b402180020fb410c800f0022096c0ed81430d1e1d1c07380dd04f21344280808309a60204077805701d615bc0548066803300641198092801f000410c80010042059400740158f9a005c05284a6801f1a3c0108015004e192c000850101ce039402280a100c2033c066860302f6129c1f683af1dfa3eac3a383850e9a1a2c17a8025022a003c01f91fd23ca3e8c02a84e1013a052c046804e802b0084325800103d200543014021800200841f6805f049e1d1c09780ef01e61a3c163825f068239f405a803500a60c1c6c38ebd02a63aca029c14f0536080a01aceab1b2e014c452402180be093c00080210e8e1e34077801701e61a3c345821f1cfa05b48d58e8b1f82052417640218d0e017c1278001013e3b0c77f8de303fe06040d6813f0d1e29a473e8021115e3d4c3cf803515461baa02fc64b00021a2c347826503b639f402f8143002246841f68081015a1d1c3a680d901de028c8708065013a02a421f806784a605c46b380d11ad9017e345813700020ee40568b0901ce037406582630b3e13541198079007e00143938782809743d40254051804e071a025c1af021a072a018c13904d20512011c0890542008a002c78d0009001e10e8e83042100160188051000e129c0588501025a02e4025821707260014049404b8002094c0ab80c91cd61b843748e7b1ce6301c312400780ce04fc018811900a20004353805f094e04b40038f8d023605246954007819e00c40d785010002177405785bb1532001c02584ad0469019e028803101ae019c070c29f0289019e280800118fa31ec06484a70bba019a06bc051006200040a48c7d0192041c25340c98002094c3184067815e019a028c1bb036e01440188081028a071c2e680fa813f1adc1278f2480a306dc0e380310102014403dc29d094e43d40dd801d0436102c08481d903710146018808100a20cd40dd4051823a00de2e6815a806301ec028878d013e004400083650692088c58086770d1a032428080410062125c35380d71fda3c54603803681af378c7c181111ed9032635b824f1bc63db408f8f8e80f701440008e3680a31e3404f800101920d94110878d0022000434780510a021adc12781271cfa0564067807a80a31a3c00880010456052402840c9802202dc104804c816f14142808b010d6e093c73e8158813f0044000878d016e1adc127812706ca08dc7c78de303f2027c3478662813f027c0a98f991ea61a342588e96816f004428080d7029204ec12b80c9016d035e08784810a0217ac00080cf04de001c07080d7028d04ee0008050808f00040234139866e06e2079c2190442012495740a983060cf2028c0511de5017614180f300ba36aa018c0310151028e88b80a30a95048635b816c808f011c0734095828a02540e34079846601e470d411d84a206da08bcf0d02763c22027c171009e01dc088816b1b4504360e88101032103561ee80d4811b0234090820a81ff00740e78101037103de07b8ecb0306362a07bc181030a364a06dc02d0536086a06bc4bb0b5d034e00080e6817b3d547b780d71bc902d678c8f0702a63692054c0bd1e7d01d61bc921280a70614778403980723ce46d6811f1e5500e601c815301ae3d6201ccdbb01a23722014d18b0ca10006000802900a60acc01c8a5f036a27c2029c05321de0abc05486b700a648bc283807500020acc2d085d301a6036c05a802103c102d600080b51ee9036e02985070945034e0b380a985d2014a03ac0530bca01d427f80530c0e0004029850f015202d6046801c81530abc35b81671f1d01d602985d323b9019e54c84ac809f399473381111ad900a6014804f00020abc029803913c227943538b4f246a0072014c04f05660abc0298029143a27a42eb802721220eac52d80db249a298c2f190b100cd00a6163804f055e014c1ad8075057607041d080a913c227d435383c10bc60aa44f1822716b21fd445c8ffb1f5e034c0d9876d00524192054c001055e014c013886b016a0edc84880a9003a03dc06d857b0a22) (ReplayFast.packedGroup 5 0x4400086a705da08c435b4013a576004607083d50f1a000407e800f02be0f543c684a7015e1774000800b1df204b428092cb1dda431c36e8f00801f090c00a804106ca00540058001044600444358f9b001d0046000800b0446004457e800f8002002c110801900221adc03f824f002a004c00d849903ee001400783d301e21afc015810b1fe1006e00981490a0a008200cc0110d7a004c005800100320d9411182210036073402684f1049e1bbc4458ffb018204d40a081b302510066009800b0032052200dc0130016006624c86d30009004e00a8ff9076602040098b050022093c35b801b0031008600580011dea365c0a88eda803700547fc8081000202ca00cc00b083a04aa00ac00b000200541218351003200d418680110442088c05b804c803302ac35680110002137415580190175005600a801b013201c43b88004803702ac005800106ca088c0e6801b0022086c12a814480370004005836504460734055801b000a06dc0118145053e05bc118846e803706ec0e7800109ba004407a8af5003322e47d78fd3028900561218019001f005c00283630002004400581d50b163f0400780150446012408290bb0ad24a0c1388477006500663538288802b0d8c005800103aa3f0411180490acd003e00580010c41002e005801900e2006400d800f0412083c0058677000200847fc83b30226040c1f6900b0bfa093c35b806d0029008605580190042006c005800f03d606e41b981bb00e603d419980e9056e0f14151880d0621006600d80050016008401e800f041e1a3c00b8b0104a6055c00c8e52804300a400d8021000a003c104820f001600ec1db802701da020412786b70036002c00b801584a60052014c01b00420014007868d0cee00049358e83201601a406e80b104ca1ac42f781e48043003c104820f00020fb43a680288033359408f80188037003c0fa801b006e05240058001007e129c0108126807f003c107800b00021e3407b809a806f003c1048037003600ee00584a68037006c1cb800f03ea083c005800101ee050c06d401b8486002e00d83510d5a003c021868f16021a3403480011fe2018401d80e700221404269800b007d010e00d86ad001e000407280dd0f621a3c58080110a0200fe12781208037003c33b8001003600fc3a687471fe23f0434680eb00da057480583cb1fce0dec1be8593008a010c062807c808b003c33b8fc100da402c000828a807f3edc00dc00f008a07dc01f8fc100363fc2022c00f041e19dc362900a807f005c002403780020ee405687cd0ac100d6043878c8033395c3a98e6e802b39e46b787531cb2061c736400f801e)) (q (ReplayFast.packedGroup 4 0x6e40058003001e0b1418580de800b00240088003001e057c25387cd000a038c0db81c7043604e401240058006003c0af84a7077202b40d58b090b4a067487a8009000a042402480a6801700240088003001e03d40e781b902020c9c00e81bb0016050c0db400b8006003c0af90f500b500260088003001e00240928087002e43d407f400980060004760800324d6003c0af80170006002403d800b0022000c007815f0095002e007814d036d0026007815f0022022c0ab82530016000406482ef1c8a1d3c3a48e4d1c9e18d432f84a70002391c001800f001243d404640098002000c0568ded034608e46288d6310fe220c01787b30656025c00480be80230d6c000800300162e02001c00f02be000c350824f025a1a9c016400380061404115801080070044115800300220f2c35b80010016141400a801306fa4044037401586c2000a009d29f00230044001c003036d00460a2800104b202ac10d8fd3011e229c04880950ff60dcc07a81bd003d000e009800301c2003c0a2839d036a004405581bb04360cd41139067002a209a008c3d50022021c00b81450026000c070800f02be0004353821b044e00544138269006205dc0b181ef004e07ec35b90cb1c490056353839d1f5e09145c780510371004e0088b9b01c2003c0af8013028a) (q (ReplayFast.packedGroup 3 0x5c09e4003800a000400e800d0006006407280d300360054008800b0e8e1d4c2b781c301dd00760028058803300e402e8039003236bc0638dbc8037000403580e4803300e408881231e59000e0e48002802f49b40014015a1de000a009c6bb000500462f28002801f179c001400d8c0e000a005c5d5000500264028002800b141c001c009000a351400140098436000c0028011001e057c0048ff90016050c06c400b801a002a004c009049a000c00283b100160044007815f000203d40dc81c70d860e9c5c790b1114e3eb440387750e36004c0558d41037601cc06c82b70666148412e831104d6018a009c011000a) (ReplayFast.packedGroup 1 0x600147f98005008e0024001800f0026108c32491bd1f36000407280cf05aa0b8c0034003801e000c00280010026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33773 : (runProg 6 (evenMask 217) (s33773,get4 s33773 0) p33773).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 53] [12] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [12] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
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
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h56 h62 h64 h68 h72 h79 h80 h84 h103 h108 h124 h126
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s33773 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3564,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z980,Z5108,Z980,Z980⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6366,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z7030 u64 64),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3797,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1172,(R (R Z5306 u15 15) u79 79),Z1172,Z1172⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6496,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2616 113),Z7501,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z475,(R (R Z4203 u15 15) u79 79),Z475,Z475⟩,⟨Z1363,(R Z5974 u68 68),Z1363,Z1363⟩,⟨(R u103 (R u72 Z2060 72) 103),(R Z6628 u64 64),(R u103 (R u72 Z2060 72) 103),(R u103 (R u72 Z2060 72) 103)⟩,⟨(R u113 Z2939 113),(R Z7684 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u16 Z582 16),Z4602,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1488 93),Z6134,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2251,(R Z6808 u68 68),Z2251,Z2251⟩,⟨Z3261,Z7810,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3596,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 (R Z1040 u68 68) 84),(R (R Z5213 u15 15) u79 79),(R u84 (R Z1040 u68 68) 84),(R u84 (R Z1040 u68 68) 84)⟩,⟨Z1762,(R Z6400 u64 64),Z1762,Z1762⟩,⟨(R u113 Z2510 113),Z7227,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3861,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u84 Z1228 84),Z5502,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1948,Z6534,Z1948,Z1948⟩,⟨Z2734,Z7544,Z2734,Z2734⟩⟩,⟨⟨Z501,(R (R Z4231 u15 15) u79 79),Z501,Z501⟩,⟨Z1406,(R (R Z6004 u68 68) u108 108),Z1406,Z1406⟩,⟨Z2144,Z6664,Z2144,Z2144⟩,⟨(R Z3020 u60 60),Z7723,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4924 u15 15) u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6186,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2314 109),(R Z6831 u68 68),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3337,(R Z7848 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3665,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1111,(R (R Z5238 u15 15) u79 79),Z1111,Z1111⟩,⟨Z1818,Z6434,Z1818,Z1818⟩,⟨(R u49 Z2531 49),Z7327,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3886,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1292 93),Z5611,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1972,(R Z6566 u64 64),Z1972,Z1972⟩,⟨(R u56 Z2794 56),Z7625,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z536,Z4378,Z536,Z536⟩,⟨Z1440,Z6034,Z1440,Z1440⟩,⟨Z2180,Z6694,Z2180,Z2180⟩,⟨(R u124 Z3079 124),(R Z7748 u108 108),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4981,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1557 29),Z6222,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2331 45),(R Z6851 u68 68),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3732,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1144,(R (R Z5263 u15 15) u79 79),Z1144,Z1144⟩,⟨Z1834,(R Z6466 u108 108),Z1834,Z1834⟩,⟨(R u49 Z2578 49),Z7357,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u72 (R Z402 u68 68) 72),Z4100,(R u72 (R Z402 u68 68) 72),(R u72 (R Z402 u68 68) 72)⟩,⟨Z1341,Z5733,Z1341,Z1341⟩,⟨(R u103 Z2022 103),(R Z6598 u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u56 Z2850 56),Z7654,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u16 Z566 16),Z4476,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z6080,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨Z2230,(R Z6766 u68 68),Z2230,Z2230⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7777 u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z5058 u15 15) u79 79),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1645,Z6272,Z1645,Z1645⟩,⟨(R u45 Z2385 45),(R Z6876 u68 68),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3574,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1019 84),Z5122,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1734,(R Z6374 u108 108),Z1734,Z1734⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z7127 u64 64),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R u1 Z206 1),Z3826,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1193,Z5438,Z1193,Z1193⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6506 u108 108),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7522,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z485,(R (R Z4210 u15 15) u79 79),Z485,Z485⟩,⟨Z1370,(R Z5982 u68 68),Z1370,Z1370⟩,⟨Z2067,(R Z6636 u108 108),Z2067,Z2067⟩,⟨(R Z2970 u60 60),(R Z7696 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z594,Z4652,Z594,Z594⟩,⟨(R u93 Z1492 93),(R Z6144 u108 108),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2260,(R (R Z6817 u64 64) u68 68),Z2260,Z2260⟩,⟨Z3300,(R Z7818 u108 108),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3617,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u29 Z1051 29),(R (R Z5221 u15 15) u79 79),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1774,Z6410,Z1774,Z1774⟩,⟨(R u113 Z2515 113),(R Z7247 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3874,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u84 (R u72 Z1233 72) 84),Z5523,(R u84 (R u72 Z1233 72) 84),(R u84 (R u72 Z1233 72) 84)⟩,⟨Z1956,(R Z6542 u108 108),Z1956,Z1956⟩,⟨(R u56 Z2750 56),(R Z7560 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z505,(R (R Z4250 u15 15) u79 79),Z505,Z505⟩,⟨Z1410,(R Z6010 u68 68),Z1410,Z1410⟩,⟨Z2151,Z6673,Z2151,Z2151⟩,⟨(R u124 Z3028 124),(R Z7731 u64 64),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z715,(R (R Z4928 u15 15) u79 79),Z715,Z715⟩,⟨(R u29 Z1508 29),Z6194,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2318 109),(R (R Z6838 u64 64) u68 68),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3674,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1117,(R (R Z5246 u15 15) u79 79),Z1117,Z1117⟩,⟨Z1822,Z6442,Z1822,Z1822⟩,⟨(R u113 Z2551 113),Z7337,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R (R Z4054 u15 15) u79 79),(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1309,Z5637,Z1309,Z1309⟩,⟨Z1976,(R Z6574 u108 108),Z1976,Z1976⟩,⟨Z2828,Z7634,Z2828,Z2828⟩⟩,⟨⟨Z546,Z4388,Z546,Z546⟩,⟨Z1445,Z6050,Z1445,Z1445⟩,⟨(R Z2185 u108 108),Z6704,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3085 124),(R Z7752 u108 108),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5002,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1580 93),Z6238,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6856 u68 68) u108 108),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3738,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1148,(R (R Z5271 u15 15) u79 79),Z1148,Z1148⟩,⟨Z1838,Z6473,Z1838,Z1838⟩,⟨(R u49 Z2588 49),Z7372,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4124 u15 15) u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1349,Z5797,Z1349,Z1349⟩,⟨(R u103 Z2026 103),(R Z6604 u108 108),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u56 Z2859 56),Z7662,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u16 Z570 16),Z4518,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 Z1469 29),Z6088,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2235,(R Z6770 u68 68),Z2235,Z2235⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z7782,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z934,(R (R Z5062 u15 15) u79 79),Z934,Z934⟩,⟨(R Z1655 u80 80),Z6284,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 Z2411 109),(R Z6900 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3582,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1026 84),Z5160,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1751,Z6382,Z1751,Z1751⟩,⟨(R u49 Z2496 49),(R (R Z7157 u64 64) u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z247,Z3843,Z247,Z247⟩,⟨Z1198,Z5464,Z1198,Z1198⟩,⟨Z1934,Z6514,Z1934,Z1934⟩,⟨(R u49 Z2682 49),Z7531,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z491,(R (R Z4215 u15 15) u79 79),Z491,Z491⟩,⟨Z1381,(R Z5990 u68 68),Z1381,Z1381⟩,⟨(R u45 Z2084 45),(R Z6648 u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2986 124),Z7706,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z4672,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u93 Z1496 93),Z6154,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2297 45),(R Z6821 u68 68),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3319,(R (R Z7829 u64 64) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3633,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1076 93),(R (R Z5225 u15 15) u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1789,Z6418,Z1789,Z1789⟩,⟨Z2522,(R Z7265 u108 108),Z2522,Z2522⟩⟩,⟨⟨(R u72 Z289 72),Z3878,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u72 Z1241 72),Z5550,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z1963,Z6550,Z1963,Z1963⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z7590 u108 108),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z509,Z4322,Z509,Z509⟩,⟨Z1414,(R Z6018 u68 68),Z1414,Z1414⟩,⟨Z2157,Z6680,Z2157,Z2157⟩,⟨(R u124 Z3032 124),Z7736,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4936 u15 15) u79 79),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1528 93),(R Z6206 u108 108),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2322 109),(R Z6842 u68 68),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3372⟩⟩,⟨⟨⟨Z88,Z3689,Z88,Z88⟩,⟨Z1128,(R (R Z5251 u15 15) u79 79),Z1128,Z1128⟩,⟨Z1826,Z6450,Z1826,Z1826⟩,⟨(R u113 Z2555 113),(R Z7342 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u103 Z342 103),Z4072,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1321,Z5671,Z1321,Z1321⟩,⟨(R u103 Z2010 103),Z6582,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u103 Z2832 103),Z7641,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z558,Z4422,Z558,Z558⟩,⟨(R u124 Z1449 124),Z6060,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2197,(R (R Z6724 u68 68) u108 108),Z2197,Z2197⟩,⟨(R u124 Z3093 124),Z7761,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z904 u20 20),Z5011,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1592 93),Z6248,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z6863 u68 68) u108 108),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3759,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1158,(R (R Z5279 u15 15) u79 79),Z1158,Z1158⟩,⟨Z1856,Z6480,Z1856,Z1856⟩,⟨(R u113 Z2602 113),Z7383,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4152,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1354,Z5942,Z1354,Z1354⟩,⟨Z2030,Z6610,Z2030,Z2030⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z7668 u108 108),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z574,Z4532,Z574,Z574⟩,⟨(R u29 Z1474 29),(R Z6100 u64 64),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2239 u108 108),(R Z6775 u68 68),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3211,(R Z7795 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z5067 u15 15) u79 79),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1659,Z6350,Z1659,Z1659⟩,⟨Z2435,Z6951,Z2435,Z2435⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3587,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 (R Z1036 u68 68) 84),(R (R Z5209 u15 15) u79 79),(R u84 (R Z1036 u68 68) 84),(R u84 (R Z1036 u68 68) 84)⟩,⟨Z1757,Z6390,Z1757,Z1757⟩,⟨(R u113 Z2506 113),Z7183,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3852,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1203,Z5474,Z1203,Z1203⟩,⟨Z1940,Z6524,Z1940,Z1940⟩,⟨(R u113 Z2714 113),Z7540,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z497,(R (R Z4220 u15 15) u79 79),Z497,Z497⟩,⟨Z1395,(R Z5998 u68 68),Z1395,Z1395⟩,⟨(R u109 Z2121 109),Z6656,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2997 u126 126),(R Z7713 u108 108),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4910,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1500,(R Z6168 u64 64),Z1500,Z1500⟩,⟨(R u45 Z2303 45),(R Z6825 u68 68),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3328,(R Z7836 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3645,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1095,(R (R Z5230 u15 15) u79 79),Z1095,Z1095⟩,⟨Z1800,Z6426,Z1800,Z1800⟩,⟨(R u49 Z2526 49),(R Z7291 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z293,Z3882,Z293,Z293⟩,⟨(R u29 Z1266 29),Z5580,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1967,Z6558,Z1967,Z1967⟩,⟨(R Z2785 u126 126),(R Z7604 u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z522,Z4336,Z522,Z522⟩,⟨(R (R Z1435 u20 20) u60 60),(R (R Z6025 u64 64) u68 68),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2162,(R Z6685 u64 64),Z2162,Z2162⟩,⟨Z3038,(R Z7741 u108 108),Z3038,Z3038⟩⟩,⟨⟨(R u16 Z793 16),Z4961,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1534 93),Z6214,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2326 109),(R (R Z6847 u64 64) u68 68),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3716,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1139,(R (R Z5258 u15 15) u79 79),Z1139,Z1139⟩,⟨Z1830,Z6458,Z1830,Z1830⟩,⟨Z2574,Z7348,Z2574,Z2574⟩⟩,⟨⟨(R u72 Z389 72),Z4082,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1328,Z5712,Z1328,Z1328⟩,⟨(R u103 Z2016 103),Z6590,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u56 Z2843 56),(R Z7645 u108 108),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z562,Z4436,Z562,Z562⟩,⟨(R u84 Z1453 84),Z6070,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2209,(R Z6752 u68 68),Z2209,Z2209⟩,⟨(R u124 (R Z3101 u108 108) 124),(R Z7769 u108 108),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R u84 Z920 84),Z5022,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1617,Z6258,Z1617,Z1617⟩,⟨(R u109 Z2360 109),(R (R Z6867 u68 68) u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3488⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3767,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1166,(R (R Z5293 u15 15) u79 79),Z1166,Z1166⟩,⟨(R (R Z1869 u68 68) u108 108),Z6488,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u113 Z2612 113),(R Z7391 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z466,(R (R Z4196 u15 15) u79 79),Z466,Z466⟩,⟨Z1358,(R Z5960 u68 68),Z1358,Z1358⟩,⟨(R u56 Z2047 56),Z6618,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u49 Z2908 49),(R Z7677 u64 64),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u16 Z578 16),Z4568,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1484 93),Z6118,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2244,(R Z6798 u68 68),Z2244,Z2244⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7802 u64 64) u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u84 Z969 84),Z5097,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6358,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2456 u64 64),(R Z7008 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3566,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z988,Z5109,Z988,Z988⟩,⟨Z1712,Z6368,Z1712,Z1712⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z7035 u64 64),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z194,Z3799,Z194,Z194⟩,⟨Z1180,Z5426,Z1180,Z1180⟩,⟨(R u109 Z1905 109),Z6498,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2617 113),Z7504,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z478,(R (R Z4206 u15 15) u79 79),Z478,Z478⟩,⟨Z1364,(R Z5976 u68 68),Z1364,Z1364⟩,⟨(R u103 Z2061 103),(R Z6630 u108 108),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2942,Z7688,Z2942,Z2942⟩⟩,⟨⟨(R u16 Z583 16),Z4603,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u93 Z1489 93),Z6136,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2253,(R Z6809 u68 68),Z2253,Z2253⟩,⟨Z3263,(R Z7811 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3613,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 (R Z1041 u68 68) 84),(R (R Z5215 u15 15) u79 79),(R u84 (R Z1041 u68 68) 84),(R u84 (R Z1041 u68 68) 84)⟩,⟨Z1763,Z6402,Z1763,Z1763⟩,⟨(R u113 Z2511 113),(R Z7231 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z281,Z3866,Z281,Z281⟩,⟨Z1229,Z5514,Z1229,Z1229⟩,⟨Z1949,Z6536,Z1949,Z1949⟩,⟨(R u62 Z2743 62),(R Z7545 u64 64),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z502,(R (R Z4234 u15 15) u79 79),Z502,Z502⟩,⟨Z1407,(R Z6006 u68 68),Z1407,Z1407⟩,⟨Z2145,Z6666,Z2145,Z2145⟩,⟨(R Z3021 u60 60),Z7725,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z671,(R (R Z4925 u15 15) u79 79),Z671,Z671⟩,⟨(R u29 Z1505 29),Z6188,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2315 109),(R (R Z6832 u68 68) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3670,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1112,(R (R Z5240 u15 15) u79 79),Z1112,Z1112⟩,⟨Z1819,Z6436,Z1819,Z1819⟩,⟨(R u49 Z2532 49),(R Z7331 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R (R Z324 u8 8) u15 15) u39 39),Z3902,(R (R (R Z324 u8 8) u15 15) u39 39),(R (R (R Z324 u8 8) u15 15) u39 39)⟩,⟨(R u93 Z1293 93),Z5618,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1973,(R Z6568 u64 64),Z1973,Z1973⟩,⟨(R u56 Z2796 56),(R Z7626 u64 64),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z537 u15 15),Z4382,(R Z537 u15 15),(R Z537 u15 15)⟩,⟨Z1442,Z6036,Z1442,Z1442⟩,⟨Z2182,Z6696,Z2182,Z2182⟩,⟨(R u124 Z3080 124),(R Z7749 u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4984,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1564 29),Z6228,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6853 u68 68),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3733,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1145,(R (R Z5267 u15 15) u79 79),Z1145,Z1145⟩,⟨Z1835,(R Z6468 u108 108),Z1835,Z1835⟩,⟨(R u49 Z2579 49),(R Z7361 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z4102,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨Z1344,Z5738,Z1344,Z1344⟩,⟨(R u103 Z2023 103),(R Z6600 u64 64),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u56 Z2852 56),(R Z7659 u64 64),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z567,Z4480,Z567,Z567⟩,⟨(R u124 Z1458 124),Z6082,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2232,(R Z6767 u68 68),Z2232,Z2232⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7779 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u84 Z925 84),(R (R Z5059 u15 15) u79 79),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1650,Z6274,Z1650,Z1650⟩,⟨(R u45 Z2394 45),(R (R Z6877 u64 64) u68 68),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3575,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z1020 84),Z5133,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1735,(R Z6376 u108 108),Z1735,Z1735⟩,⟨(R u49 Z2490 49),(R Z7136 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3827,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1195,Z5449,Z1195,Z1195⟩,⟨Z1924,(R Z6508 u108 108),Z1924,Z1924⟩,⟨(R u124 (R u84 Z2663 84) 124),Z7523,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z486,(R (R Z4211 u15 15) u79 79),Z486,Z486⟩,⟨Z1375,(R Z5984 u68 68),Z1375,Z1375⟩,⟨(R u72 Z2069 72),(R Z6638 u108 108),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u124 Z2975 124),(R Z7698 u108 108),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z4654,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u93 Z1493 93),Z6146,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2266 u60 60),(R Z6818 u68 68),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3309 124),(R Z7824 u108 108),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3619,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1057 29),(R (R Z5222 u15 15) u79 79),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1786 u39 39),Z6412,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2516 113),(R Z7250 u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3875,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u72 Z1235 72),Z5526,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z1957,(R Z6544 u108 108),Z1957,Z1957⟩,⟨(R u62 Z2754 62),Z7573,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z506,(R (R Z4251 u15 15) u79 79),Z506,Z506⟩,⟨Z1411,(R Z6012 u68 68),Z1411,Z1411⟩,⟨Z2152,Z6674,Z2152,Z2152⟩,⟨(R u124 Z3029 124),Z7733,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4930 u15 15) u79 79),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6198,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2319 109),(R Z6839 u68 68),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3675,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1118,(R (R Z5247 u15 15) u79 79),Z1118,Z1118⟩,⟨Z1823,Z6444,Z1823,Z1823⟩,⟨(R u113 Z2552 113),Z7338,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z4055 u15 15) u79 79),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1310,Z5646,Z1310,Z1310⟩,⟨(R u103 Z2006 103),(R Z6576 u108 108),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u103 Z2829 103),(R Z7636 u108 108),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z547,Z4396,Z547,Z547⟩,⟨(R u124 Z1446 124),Z6052,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R Z2186 u108 108),(R Z6706 u64 64),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3087 124),(R (R Z7753 u64 64) u108 108),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5005,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1581 93),Z6242,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2336 45),(R Z6857 u68 68),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3739,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1149,(R (R Z5272 u15 15) u79 79),Z1149,Z1149⟩,⟨Z1845,Z6474,Z1845,Z1845⟩,⟨(R u49 Z2589 49),(R Z7376 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4134,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1350,Z5838,Z1350,Z1350⟩,⟨(R u103 Z2027 103),Z6606,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R (R u56 Z2861 56) u64 64),Z7663,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u16 Z571 16),Z4519,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1470 29),Z6092,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2236 u108 108),(R Z6771 u68 68),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7789,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z936,(R (R Z5063 u15 15) u79 79),Z936,Z936⟩,⟨(R Z1656 u80 80),Z6288,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6916 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3583,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1028 84),Z5173,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1753,Z6384,Z1753,Z1753⟩,⟨(R u49 Z2497 49),Z7165,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z266,Z3847,Z266,Z266⟩,⟨Z1199,Z5466,Z1199,Z1199⟩,⟨Z1935,Z6516,Z1935,Z1935⟩,⟨(R u49 Z2687 49),(R Z7532 u108 108),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z492,(R (R Z4216 u15 15) u79 79),Z492,Z492⟩,⟨Z1383,(R Z5992 u68 68),Z1383,Z1383⟩,⟨(R u109 Z2110 109),(R (R Z6650 u64 64) u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2987 124),Z7707,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),Z4676,(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1497 93),Z6156,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2299 45),(R (R Z6822 u68 68) u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3320,(R (R Z7831 u64 64) u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3639,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1077 93),(R (R Z5226 u15 15) u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1791 u39 39),Z6420,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2523 49),(R Z7271 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z290,Z3879,Z290,Z290⟩,⟨(R u84 (R u72 Z1244 72) 84),Z5554,(R u84 (R u72 Z1244 72) 84),(R u84 (R u72 Z1244 72) 84)⟩,⟨Z1964,Z6552,Z1964,Z1964⟩,⟨(R (R Z2782 u120 120) u126 126),Z7592,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z510,Z4326,Z510,Z510⟩,⟨Z1416,(R Z6020 u68 68),Z1416,Z1416⟩,⟨Z2158,Z6681,Z2158,Z2158⟩,⟨(R u124 Z3033 124),Z7738,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z722,Z4953,Z722,Z722⟩,⟨(R u93 Z1529 93),(R Z6208 u108 108),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2323 109),(R Z6843 u68 68),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3691,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1133,(R (R Z5252 u15 15) u79 79),Z1133,Z1133⟩,⟨Z1827,Z6452,Z1827,Z1827⟩,⟨(R u113 Z2556 113),Z7344,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4074,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1322,Z5679,Z1322,Z1322⟩,⟨(R u103 Z2012 103),Z6584,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u103 Z2833 103),(R Z7642 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z559 u79 79),Z4428,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u84 Z1450 84),Z6062,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2198,(R (R Z6730 u64 64) u68 68),Z2198,Z2198⟩,⟨(R u124 Z3096 124),(R Z7762 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R Z905 u20 20),Z5015,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1594 93),Z6252,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2356 109),(R (R Z6864 u68 68) u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3470⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3761,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1160,(R (R Z5280 u15 15) u79 79),Z1160,Z1160⟩,⟨(R (R Z1866 u68 68) u108 108),Z6482,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u113 Z2603 113),(R Z7387 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4170,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1355,Z5946,Z1355,Z1355⟩,⟨Z2041,Z6612,Z2041,Z2041⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R Z7672 u64 64) u108 108),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z575,Z4534,Z575,Z575⟩,⟨(R u29 Z1475 29),Z6104,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2240 u108 108),(R (R Z6778 u64 64) u68 68),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7797 u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z5068 u15 15) u79 79),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6352,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u16 Z2442 16),(R Z6958 u64 64),(R u16 Z2442 16),(R u16 Z2442 16)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1037 84),(R (R Z5210 u15 15) u79 79),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1759,Z6392,Z1759,Z1759⟩,⟨(R u113 Z2507 113),Z7207,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3854,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u56 Z1205 56),Z5476,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1943,Z6528,Z1943,Z1943⟩,⟨(R u113 Z2719 113),Z7541,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z498,(R (R Z4226 u15 15) u79 79),Z498,Z498⟩,⟨Z1396,(R Z6000 u68 68),Z1396,Z1396⟩,⟨(R u109 Z2122 109),Z6658,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2999,(R (R Z7717 u64 64) u108 108),Z2999,Z2999⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4916,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1501 29),Z6178,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2305 45),(R (R Z6828 u64 64) u68 68),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3331,Z7844,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3647,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1101,(R (R Z5234 u15 15) u79 79),Z1101,Z1101⟩,⟨(R u103 Z1808 103),Z6428,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2528 49),Z7312,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z298,Z3883,Z298,Z298⟩,⟨(R u93 Z1281 93),Z5588,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1968,Z6560,Z1968,Z1968⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z7611 u64 64),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R Z533 u15 15),Z4344,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z6026 u64 64) u68 68),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2170,(R Z6688 u64 64),Z2170,Z2170⟩,⟨Z3043,Z7742,Z3043,Z3043⟩⟩,⟨⟨(R u16 Z796 16),Z4966,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1553,Z6216,Z1553,Z1553⟩,⟨(R u109 Z2328 109),(R Z6848 u68 68),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3719,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1140,(R (R Z5259 u15 15) u79 79),Z1140,Z1140⟩,⟨Z1831,Z6460,Z1831,Z1831⟩,⟨Z2575,Z7349,Z2575,Z2575⟩⟩,⟨⟨(R u72 Z395 72),Z4087,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1330,Z5716,Z1330,Z1330⟩,⟨(R u103 Z2019 103),Z6592,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u56 Z2844 56),Z7647,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z563 u79 79),Z4451,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z6072,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨Z2211,(R Z6753 u68 68),Z2211,Z2211⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7770,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u84 Z921 84),Z5037,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u16 Z1618 16),Z6260,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u109 Z2362 109),(R (R (R Z6868 u64 64) u68 68) u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3489⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3769,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1167,(R (R Z5297 u15 15) u79 79),Z1167,Z1167⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z6490 u64 64),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u113 Z2613 113),(R Z7394 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z469,(R (R Z4198 u15 15) u79 79),Z469,Z469⟩,⟨Z1359,(R Z5962 u68 68),Z1359,Z1359⟩,⟨(R (R Z2052 u8 8) u39 39),Z6620,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u113 Z2921 113),Z7678,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z579,Z4588,Z579,Z579⟩,⟨(R u93 Z1485 93),Z6122,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2246,(R (R Z6799 u68 68) u108 108),Z2246,Z2246⟩,⟨Z3242,Z7803,Z3242,Z3242⟩⟩,⟨⟨(R u84 Z970 84),Z5103,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6360,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2469,(R Z7009 u108 108),Z2469,Z2469⟩,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3569,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1016 84),Z5110,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1723,Z6370,Z1723,Z1723⟩,⟨(R Z2485 u80 80),Z7087,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u1 Z195 1),Z3800,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1181,Z5433,Z1181,Z1181⟩,⟨(R u109 Z1906 109),Z6500,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2626,Z7514,Z2626,Z2626⟩⟩,⟨⟨Z482,(R (R Z4207 u15 15) u79 79),Z482,Z482⟩,⟨Z1368,(R Z5978 u68 68),Z1368,Z1368⟩,⟨(R u103 (R u72 Z2063 72) 103),(R Z6632 u108 108),(R u103 (R u72 Z2063 72) 103),(R u103 (R u72 Z2063 72) 103)⟩,⟨Z2946,(R Z7690 u108 108),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z584 16),Z4604,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u93 Z1490 93),Z6138,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2255,(R (R Z6811 u68 68) u108 108),Z2255,Z2255⟩,⟨(R u124 Z3296 124),(R Z7814 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3614,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1042,(R (R Z5216 u15 15) u79 79),Z1042,Z1042⟩,⟨Z1765,Z6404,Z1765,Z1765⟩,⟨(R u113 Z2513 113),Z7233,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z283,Z3868,Z283,Z283⟩,⟨(R u72 Z1230 72),Z5516,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z1950,Z6538,Z1950,Z1950⟩,⟨(R u62 (R u56 Z2748 56) 62),(R (R Z7551 u64 64) u108 108),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z503,(R (R Z4235 u15 15) u79 79),Z503,Z503⟩,⟨Z1408,(R Z6008 u68 68),Z1408,Z1408⟩,⟨Z2147,Z6668,Z2147,Z2147⟩,⟨(R Z3023 u60 60),(R Z7726 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4926 u15 15) u79 79),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1506 29),Z6190,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2316 109),(R Z6834 u68 68),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3671,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,(R (R Z5241 u15 15) u79 79),Z1114,Z1114⟩,⟨Z1820,Z6438,Z1820,Z1820⟩,⟨(R u113 Z2549 113),Z7332,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R (R Z325 u8 8) u15 15) u39 39),Z3922,(R (R (R Z325 u8 8) u15 15) u39 39),(R (R (R Z325 u8 8) u15 15) u39 39)⟩,⟨Z1304,Z5620,Z1304,Z1304⟩,⟨Z1974,Z6570,Z1974,Z1974⟩,⟨Z2802,(R Z7631 u64 64),Z2802,Z2802⟩⟩,⟨⟨Z541,Z4384,Z541,Z541⟩,⟨(R u124 Z1443 124),Z6038,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2183 u108 108),(R Z6698 u64 64),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3082 124),(R Z7750 u108 108),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4986,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1566 29),(R Z6230 u64 64),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2333 45),(R Z6854 u68 68),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3735,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1146,(R (R Z5268 u15 15) u79 79),Z1146,Z1146⟩,⟨Z1836,Z6470,Z1836,Z1836⟩,⟨(R u49 Z2586 49),(R Z7363 u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R u72 (R Z404 u68 68) 72) u80 80),(R (R Z4122 u15 15) u79 79),(R (R u72 (R Z404 u68 68) 72) u80 80),(R (R u72 (R Z404 u68 68) 72) u80 80)⟩,⟨Z1347,Z5746,Z1347,Z1347⟩,⟨(R u103 Z2024 103),(R Z6601 u108 108),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u56 Z2853 56),(R Z7660 u108 108),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z568,Z4488,Z568,Z568⟩,⟨(R u124 (R u84 Z1459 84) 124),Z6084,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨Z2233,(R Z6768 u68 68),Z2233,Z2233⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7780 u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z926,(R (R Z5060 u15 15) u79 79),Z926,Z926⟩,⟨(R Z1653 u80 80),Z6276,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u109 Z2409 109),(R (R Z6880 u64 64) u68 68),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3579,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z1022 84),Z5143,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1736,Z6378,Z1736,Z1736⟩,⟨(R u49 Z2492 49),(R Z7144 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3829,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1196,Z5455,Z1196,Z1196⟩,⟨Z1925,Z6510,Z1925,Z1925⟩,⟨(R u124 (R u84 Z2669 84) 124),(R Z7524 u108 108),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z488,(R (R Z4212 u15 15) u79 79),Z488,Z488⟩,⟨Z1378,(R Z5986 u68 68),Z1378,Z1378⟩,⟨(R u72 Z2071 72),(R Z6640 u108 108),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u124 Z2976 124),(R Z7704 u64 64),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),Z4655,(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1494 93),Z6148,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2267 u60 60),(R Z6819 u68 68),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R (R Z3314 u120 120) u126 126),(R Z7825 u108 108),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨Z35,Z3620,Z35,Z35⟩,⟨Z1065,(R (R Z5223 u15 15) u79 79),Z1065,Z1065⟩,⟨(R Z1787 u39 39),Z6414,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2517 113),(R Z7258 u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u72 Z287 72),Z3876,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u84 Z1238 84),Z5527,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1961,Z6546,Z1961,Z1961⟩,⟨Z2770,(R Z7587 u64 64),Z2770,Z2770⟩⟩,⟨⟨Z507,Z4314,Z507,Z507⟩,⟨Z1412,(R Z6014 u68 68),Z1412,Z1412⟩,⟨Z2153,Z6676,Z2153,Z2153⟩,⟨(R u124 Z3030 124),(R Z7734 u108 108),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4931 u15 15) u79 79),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6202,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2320 109),(R Z6840 u68 68),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3677,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1119,(R (R Z5248 u15 15) u79 79),Z1119,Z1119⟩,⟨Z1824,(R Z6446 u64 64),Z1824,Z1824⟩,⟨(R u113 Z2553 113),Z7340,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4062,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1311,Z5658,Z1311,Z1311⟩,⟨(R u103 Z2008 103),Z6578,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u103 Z2830 103),Z7638,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z548,Z4402,Z548,Z548⟩,⟨(R u84 Z1447 84),Z6054,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R Z2188 u108 108),(R Z6708 u64 64),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3089 124),Z7754,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z883,Z5006,Z883,Z883⟩,⟨(R u93 Z1583 93),Z6244,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6858 u68 68),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1154,(R (R Z5276 u15 15) u79 79),Z1154,Z1154⟩,⟨Z1847,Z6476,Z1847,Z1847⟩,⟨(R u49 Z2590 49),(R Z7378 u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4136,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1352,Z5906,Z1352,Z1352⟩,⟨(R u103 Z2028 103),Z6608,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R (R u56 Z2862 56) u64 64),(R Z7666 u64 64),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R u16 Z572 16),Z4527,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u29 Z1471 29),Z6094,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2237 u108 108),(R (R Z6772 u68 68) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z7790 u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z954,(R (R Z5064 u15 15) u79 79),Z954,Z954⟩,⟨(R Z1657 u80 80),(R Z6290 u64 64),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u109 Z2420 109),Z6920,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3585,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1030 84),Z5186,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1755,Z6386,Z1755,Z1755⟩,⟨(R u49 Z2499 49),(R Z7166 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z267,Z3849,Z267,Z267⟩,⟨Z1200,Z5468,Z1200,Z1200⟩,⟨Z1936,Z6518,Z1936,Z1936⟩,⟨(R u113 Z2708 113),(R Z7538 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z495,(R (R Z4218 u15 15) u79 79),Z495,Z495⟩,⟨Z1386,(R Z5994 u68 68),Z1386,Z1386⟩,⟨(R u109 Z2115 109),(R (R Z6652 u64 64) u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2988 124),Z7708,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),Z4708,(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1498 93),Z6160,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2301 45),(R Z6823 u68 68),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3323,Z7833,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1082 93),(R (R Z5228 u15 15) u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z1796 103),(R Z6422 u108 108),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2524 49),(R (R Z7277 u64 64) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z291,Z3880,Z291,Z291⟩,⟨Z1254,Z5558,Z1254,Z1254⟩,⟨Z1965,Z6554,Z1965,Z1965⟩,⟨(R Z2783 u120 120),(R Z7596 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z511,Z4327,Z511,Z511⟩,⟨Z1419,(R Z6022 u68 68),Z1419,Z1419⟩,⟨Z2159,Z6682,Z2159,Z2159⟩,⟨(R u124 Z3034 124),Z7739,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u16 Z789 16),Z4955,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1531 93),Z6210,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2324 109),(R Z6845 u68 68),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3708,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1134,(R (R Z5253 u15 15) u79 79),Z1134,Z1134⟩,⟨Z1828,Z6454,Z1828,Z1828⟩,⟨(R u113 Z2557 113),Z7345,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u72 Z382 72),Z4076,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1323,Z5697,Z1323,Z1323⟩,⟨(R u103 Z2013 103),Z6586,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2835 u120 120),Z7643,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z560 u79 79),Z4430,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1451,Z6065,Z1451,Z1451⟩,⟨Z2199,(R (R Z6747 u64 64) u68 68),Z2199,Z2199⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z7765 u64 64),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R Z906 u20 20),Z5016,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1606,Z6254,Z1606,Z1606⟩,⟨(R u109 Z2357 109),(R (R Z6865 u68 68) u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3471⟩⟩,⟨⟨⟨Z150,Z3762,Z150,Z150⟩,⟨Z1161,(R (R Z5284 u15 15) u79 79),Z1161,Z1161⟩,⟨(R Z1867 u68 68),Z6484,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2604 113),Z7389,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z455,(R (R Z4194 u15 15) u79 79),Z455,Z455⟩,⟨Z1356,(R Z5954 u68 68),Z1356,Z1356⟩,⟨(R u56 Z2042 56),Z6614,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u49 Z2895 49),Z7673,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u16 Z576 16),Z4536,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1477 29),Z6114,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2241,(R Z6796 u68 68),Z2241,Z2241⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7798 u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u84 Z967 84),(R (R Z5072 u15 15) u79 79),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6354,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u16 Z2444 16),(R Z6970 u64 64),(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 (R Z1038 u68 68) 84),(R (R Z5211 u15 15) u79 79),(R u84 (R Z1038 u68 68) 84),(R u84 (R Z1038 u68 68) 84)⟩,⟨Z1760,Z6396,Z1760,Z1760⟩,⟨(R u113 Z2508 113),(R Z7220 u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3855,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u56 Z1210 56),Z5489,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1945,(R Z6530 u64 64),Z1945,Z1945⟩,⟨(R u113 Z2720 113),Z7542,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z499,(R (R Z4227 u15 15) u79 79),Z499,Z499⟩,⟨Z1400,(R (R Z6001 u68 68) u108 108),Z1400,Z1400⟩,⟨Z2133,Z6660,Z2133,Z2133⟩,⟨Z3012,Z7718,Z3012,Z3012⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4922 u15 15) u79 79),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1502 29),Z6182,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6829 u68 68),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3333,(R Z7845 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3649,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1107,(R (R Z5236 u15 15) u79 79),Z1107,Z1107⟩,⟨(R u103 Z1809 103),Z6430,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2529 49),Z7315,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z300,Z3884,Z300,Z300⟩,⟨(R u93 Z1286 93),Z5593,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1969,Z6562,Z1969,Z1969⟩,⟨Z2787,(R Z7613 u108 108),Z2787,Z2787⟩⟩,⟨⟨(R Z534 u15 15),Z4352,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z6028 u64 64) u68 68),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2171,Z6690,Z2171,Z2171⟩,⟨Z3044,Z7743,Z3044,Z3044⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u15 15) 16),Z4974,(R u16 (R (R Z799 u8 8) u15 15) 16),(R u16 (R (R Z799 u8 8) u15 15) 16)⟩,⟨(R u29 Z1554 29),Z6218,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2329,(R (R Z6849 u68 68) u108 108),Z2329,Z2329⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3725,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1142,(R (R Z5261 u15 15) u79 79),Z1142,Z1142⟩,⟨Z1832,Z6462,Z1832,Z1832⟩,⟨(R u49 Z2576 49),(R Z7352 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R u72 (R Z400 u68 68) 72) u80 80),Z4094,(R (R u72 (R Z400 u68 68) 72) u80 80),(R (R u72 (R Z400 u68 68) 72) u80 80)⟩,⟨Z1332,Z5720,Z1332,Z1332⟩,⟨(R u103 Z2020 103),Z6594,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u56 Z2846 56),(R Z7651 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z564 u79 79),Z4452,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u124 Z1455 124),(R Z6074 u108 108),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2212,(R (R Z6757 u68 68) u108 108),Z2212,Z2212⟩,⟨(R u124 (R Z3103 u108 108) 124),(R Z7775 u64 64),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R u84 Z922 84),Z5041,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u16 Z1623 16),(R Z6268 u108 108),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u109 Z2364 109),(R Z6869 u68 68),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3491⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3793,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1169,(R (R Z5298 u15 15) u79 79),Z1169,Z1169⟩,⟨Z1871,(R Z6492 u64 64),Z1871,Z1871⟩,⟨(R u113 Z2614 113),Z7493,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z471,(R (R Z4199 u15 15) u79 79),Z471,Z471⟩,⟨Z1360,(R Z5966 u68 68),Z1360,Z1360⟩,⟨(R u103 Z2057 103),Z6624,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u113 Z2927 113),Z7680,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z580,Z4595,Z580,Z580⟩,⟨(R u93 Z1486 93),Z6130,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2247,(R Z6801 u68 68),Z2247,Z2247⟩,⟨Z3258,Z7804,Z3258,Z3258⟩⟩,⟨⟨(R u84 Z972 84),Z5105,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6362,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2475,(R (R Z7021 u64 64) u108 108),Z2475,Z2475⟩,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3572,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1017 84),Z5114,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1729,Z6372,Z1729,Z1729⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z7106 u64 64),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R u1 Z201 1),Z3823,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1191,Z5434,Z1191,Z1191⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6504,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2628,(R Z7521 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z483,(R (R Z4209 u15 15) u79 79),Z483,Z483⟩,⟨Z1369,(R Z5980 u68 68),Z1369,Z1369⟩,⟨(R u103 (R u72 Z2065 72) 103),(R Z6634 u108 108),(R u103 (R u72 Z2065 72) 103),(R u103 (R u72 Z2065 72) 103)⟩,⟨(R u62 Z2965 62),Z7692,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z585,Z4620,Z585,Z585⟩,⟨(R u93 Z1491 93),(R Z6142 u108 108),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2257,(R Z6813 u68 68),Z2257,Z2257⟩,⟨(R u124 Z3297 124),(R Z7816 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3615,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u29 Z1044 29),(R (R Z5217 u15 15) u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1773,Z6408,Z1773,Z1773⟩,⟨(R u113 Z2514 113),(R Z7241 u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u72 Z284 72),Z3873,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u84 Z1232 84),Z5522,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1951,Z6540,Z1951,Z1951⟩,⟨(R u62 (R u56 Z2749 56) 62),Z7559,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z504,(R (R Z4236 u15 15) u79 79),Z504,Z504⟩,⟨Z1409,(R Z6009 u68 68),Z1409,Z1409⟩,⟨Z2150,(R Z6672 u64 64),Z2150,Z2150⟩,⟨(R u124 Z3026 124),(R Z7729 u64 64),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z696,(R (R Z4927 u15 15) u79 79),Z696,Z696⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6192,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2317 109),(R Z6835 u68 68),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3672,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1116,(R (R Z5242 u15 15) u79 79),Z1116,Z1116⟩,⟨Z1821,Z6440,Z1821,Z1821⟩,⟨(R u113 Z2550 113),(R Z7336 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u72 Z329 72),Z4050,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1307,Z5633,Z1307,Z1307⟩,⟨Z1975,Z6572,Z1975,Z1975⟩,⟨(R u103 Z2827 103),Z7633,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z542,Z4386,Z542,Z542⟩,⟨(R u84 Z1444 84),Z6046,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R Z2184 u108 108),(R Z6700 u64 64),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3083 124),(R Z7751 u108 108),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4997,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1568 29),(R Z6232 u64 64),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2334 45),(R (R Z6855 u64 64) u68 68),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3737,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1147,(R (R Z5270 u15 15) u79 79),Z1147,Z1147⟩,⟨Z1837,Z6472,Z1837,Z1837⟩,⟨(R u49 Z2587 49),(R Z7370 u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R u72 (R Z405 u68 68) 72) u80 80),(R (R Z4123 u15 15) u79 79),(R (R u72 (R Z405 u68 68) 72) u80 80),(R (R u72 (R Z405 u68 68) 72) u80 80)⟩,⟨Z1348,Z5768,Z1348,Z1348⟩,⟨(R u103 Z2025 103),(R Z6602 u108 108),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u56 Z2856 56),Z7661,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z569,Z4496,Z569,Z569⟩,⟨(R u29 Z1468 29),Z6086,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2234,(R Z6769 u68 68),Z2234,Z2234⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R Z7781 u64 64) u108 108),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z927,(R (R Z5061 u15 15) u79 79),Z927,Z927⟩,⟨Z1654,Z6280,Z1654,Z1654⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6882 u64 64) u68 68),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3581,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1024 84),Z5150,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1749,Z6380,Z1749,Z1749⟩,⟨(R u49 Z2494 49),(R Z7151 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z244,Z3830,Z244,Z244⟩,⟨Z1197,Z5459,Z1197,Z1197⟩,⟨Z1931,Z6512,Z1931,Z1931⟩,⟨(R u124 (R u84 Z2674 84) 124),(R Z7530 u64 64),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z489,(R (R Z4214 u15 15) u79 79),Z489,Z489⟩,⟨Z1380,(R Z5988 u68 68),Z1380,Z1380⟩,⟨(R u72 Z2074 72),(R Z6644 u108 108),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2982,(R Z7705 u108 108),Z2982,Z2982⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4656,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1495 93),Z6150,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2268 u60 60),(R Z6820 u68 68),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3318,(R (R Z7826 u64 64) u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3632,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1070 93),(R (R Z5224 u15 15) u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1788 u39 39),Z6416,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2521 113),(R Z7264 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u72 Z288 72),Z3877,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u84 (R u72 Z1239 72) 84),Z5537,(R u84 (R u72 Z1239 72) 84),(R u84 (R u72 Z1239 72) 84)⟩,⟨Z1962,Z6548,Z1962,Z1962⟩,⟨Z2779,Z7588,Z2779,Z2779⟩⟩,⟨⟨Z508,Z4316,Z508,Z508⟩,⟨Z1413,(R Z6016 u68 68),Z1413,Z1413⟩,⟨Z2156,Z6678,Z2156,Z2156⟩,⟨(R u124 Z3031 124),Z7735,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4932 u15 15) u79 79),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1527 93),Z6204,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2321 109),(R (R Z6841 u68 68) u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3359⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3679,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1121,(R (R Z5249 u15 15) u79 79),Z1121,Z1121⟩,⟨Z1825,(R Z6448 u64 64),Z1825,Z1825⟩,⟨(R u113 Z2554 113),Z7341,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4071,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1316,Z5666,Z1316,Z1316⟩,⟨(R u103 Z2009 103),Z6580,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2831,Z7640,Z2831,Z2831⟩⟩,⟨⟨Z554,Z4404,Z554,Z554⟩,⟨(R u124 (R u84 Z1448 84) 124),Z6058,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨Z2189,(R Z6712 u64 64),Z2189,Z2189⟩,⟨(R u124 Z3091 124),Z7760,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z900,Z5007,Z900,Z900⟩,⟨(R u93 Z1590 93),Z6246,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2338 45),(R (R Z6862 u64 64) u68 68),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3758,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1155,(R (R Z5278 u15 15) u79 79),Z1155,Z1155⟩,⟨Z1850,Z6478,Z1850,Z1850⟩,⟨(R u49 Z2591 49),(R (R Z7382 u64 64) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4146,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1353,Z5938,Z1353,Z1353⟩,⟨(R u103 Z2029 103),Z6609,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7667 u108 108),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z573,Z4528,Z573,Z573⟩,⟨(R u29 Z1473 29),(R Z6098 u64 64),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2238 u108 108),(R Z6774 u68 68),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7793 u64 64),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z5066 u15 15) u79 79),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1658 u80 80),(R Z6292 u64 64),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6931 u64 64),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3586,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1033 84),(R (R Z5208 u15 15) u79 79),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1756,Z6388,Z1756,Z1756⟩,⟨(R u49 Z2505 49),(R Z7181 u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3850,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1201,Z5472,Z1201,Z1201⟩,⟨Z1937,Z6520,Z1937,Z1937⟩,⟨(R u113 Z2713 113),(R Z7539 u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z496,(R (R Z4219 u15 15) u79 79),Z496,Z496⟩,⟨Z1394,(R Z5996 u68 68),Z1394,Z1394⟩,⟨(R u109 Z2116 109),Z6654,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2992,(R Z7711 u64 64),Z2992,Z2992⟩⟩,⟨⟨Z618,(R (R Z4904 u15 15) u79 79),Z618,Z618⟩,⟨(R u93 Z1499 93),(R Z6166 u64 64),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2302 45),(R Z6824 u68 68),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3324,Z7835,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3642,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1083 93),(R (R Z5229 u15 15) u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z1798 103),(R Z6424 u108 108),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2525 49),Z7285,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z292,Z3881,Z292,Z292⟩,⟨(R u29 Z1255 29),Z5572,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1966,Z6556,Z1966,Z1966⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z7598 u108 108),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z512,Z4334,Z512,Z512⟩,⟨Z1425,(R Z6024 u68 68),Z1425,Z1425⟩,⟨Z2161,Z6684,Z2161,Z2161⟩,⟨(R u124 Z3035 124),(R Z7740 u64 64),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u16 Z790 16),Z4959,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1532 93),Z6212,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2325 109),(R Z6846 u68 68),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3710,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1137,(R (R Z5257 u15 15) u79 79),Z1137,Z1137⟩,⟨Z1829,Z6456,Z1829,Z1829⟩,⟨(R u113 Z2558 113),(R Z7346 u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z383 72),Z4080,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1327,Z5710,Z1327,Z1327⟩,⟨(R u103 Z2015 103),Z6588,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u56 Z2841 56),Z7644,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z561 u79 79),Z4432,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u124 Z1452 124),Z6066,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2206,(R Z6748 u68 68),Z2206,Z2206⟩,⟨(R u124 Z3100 124),(R Z7767 u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R Z907 u20 20),Z5020,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u16 Z1612 16),Z6256,(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u109 Z2359 109),(R (R Z6866 u68 68) u108 108),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3472⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3763,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1165,(R (R Z5292 u15 15) u79 79),Z1165,Z1165⟩,⟨(R (R Z1868 u68 68) u108 108),Z6486,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u113 Z2605 113),Z7390,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z459,(R (R Z4195 u15 15) u79 79),Z459,Z459⟩,⟨Z1357,(R Z5958 u68 68),Z1357,Z1357⟩,⟨(R u56 Z2044 56),Z6616,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u49 Z2902 49),Z7674,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u16 Z577 16),Z4564,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6116,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2243,(R Z6797 u68 68),Z2243,Z2243⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7801 u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u84 Z968 84),Z5093,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6356,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u16 Z2453 16),(R Z6991 u64 64),(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3594,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 (R Z1039 u68 68) 84),(R (R Z5212 u15 15) u79 79),(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨Z1761,(R Z6398 u64 64),Z1761,Z1761⟩,⟨(R u113 Z2509 113),(R Z7226 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3857,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u56 Z1216 56),Z5494,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1947,(R Z6532 u64 64),Z1947,Z1947⟩,⟨Z2731,Z7543,Z2731,Z2731⟩⟩,⟨⟨Z500,(R (R Z4230 u15 15) u79 79),Z500,Z500⟩,⟨Z1403,(R (R Z6002 u68 68) u108 108),Z1403,Z1403⟩,⟨Z2136,Z6662,Z2136,Z2136⟩,⟨Z3018,Z7719,Z3018,Z3018⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4923 u15 15) u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1503 29),Z6184,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2313 109),(R Z6830 u68 68),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3335,Z7846,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3651,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1108,(R (R Z5237 u15 15) u79 79),Z1108,Z1108⟩,⟨Z1815,Z6432,Z1815,Z1815⟩,⟨(R u49 Z2530 49),Z7323,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R (R Z322 u8 8) u15 15) u39 39),Z3885,(R (R (R Z322 u8 8) u15 15) u39 39),(R (R (R Z322 u8 8) u15 15) u39 39)⟩,⟨(R u93 Z1287 93),Z5603,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1971,Z6564,Z1971,Z1971⟩,⟨(R u56 Z2791 56),(R (R Z7617 u64 64) u108 108),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R Z535 u15 15),Z4374,(R Z535 u15 15),(R Z535 u15 15)⟩,⟨(R (R Z1439 u20 20) u60 60),Z6030,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2179,Z6692,Z2179,Z2179⟩,⟨Z3051,(R Z7747 u64 64),Z3051,Z3051⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4979,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1555 29),Z6220,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2330 45),(R Z6850 u68 68),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3729,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1143,(R (R Z5262 u15 15) u79 79),Z1143,Z1143⟩,⟨Z1833,Z6464,Z1833,Z1833⟩,⟨(R u49 Z2577 49),(R Z7355 u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R u72 (R Z401 u68 68) 72) u80 80),Z4096,(R (R u72 (R Z401 u68 68) 72) u80 80),(R (R u72 (R Z401 u68 68) 72) u80 80)⟩,⟨Z1335,Z5732,Z1335,Z1335⟩,⟨(R u103 Z2021 103),Z6596,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u56 Z2847 56),(R Z7653 u108 108),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z565,Z4474,Z565,Z565⟩,⟨(R u84 Z1456 84),Z6078,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2229,(R (R Z6763 u64 64) u68 68),Z2229,Z2229⟩,⟨(R u124 (R Z3104 u108 108) 124),(R Z7776 u108 108),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨(R u84 Z923 84),Z5050,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1628 u64 64),Z6270,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u45 Z2383 45),(R Z6875 u68 68),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3493⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3794,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1170,(R (R Z5302 u15 15) u79 79),Z1170,Z1170⟩,⟨(R Z1894 u39 39),Z6494,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2615 113),(R Z7500 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z472,(R (R Z4202 u15 15) u79 79),Z472,Z472⟩,⟨Z1362,(R Z5968 u68 68),Z1362,Z1362⟩,⟨(R u103 Z2058 103),(R Z6626 u64 64),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u113 Z2933 113),(R Z7681 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z581,Z4600,Z581,Z581⟩,⟨(R u93 Z1487 93),Z6132,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2249,(R (R Z6805 u64 64) u68 68),Z2249,Z2249⟩,⟨Z3260,Z7808,Z3260,Z3260⟩⟩,⟨⟨Z979,Z5106,Z979,Z979⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6364,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2482 u108 108),Z7029,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3540⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33773 ok33773)
