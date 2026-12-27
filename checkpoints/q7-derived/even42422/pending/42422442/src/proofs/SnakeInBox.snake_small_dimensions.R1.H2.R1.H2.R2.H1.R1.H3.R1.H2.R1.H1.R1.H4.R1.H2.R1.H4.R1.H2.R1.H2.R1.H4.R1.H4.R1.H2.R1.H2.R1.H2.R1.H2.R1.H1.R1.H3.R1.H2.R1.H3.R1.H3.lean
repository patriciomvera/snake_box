import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s35184 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3350935) (lf 90119) (lf 90119)) (node (lf 1400995) (lf 107215269298240) (lf 1400995) (lf 1400995)) (node (lf 4362575901) (lf 8264952088618760306734) (lf 4362575901) (lf 4362575901)) (node (lf 6510321693) (lf 9076861008551869251592) (lf 6510321693) (lf 6510321693))) (node (node (lf 40133852274697) (lf 3522875) (lf 40133852274697) (lf 40133852274697)) (node (lf 90673421238059478307651620) (lf 7084333429808762830864) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1026932878448541828) (lf 1062934733338279944) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449944167) (lf 1153030366190682132) (lf 7449944167) (lf 7449944167))) (node (node (lf 26939175854093) (lf 3482023) (lf 26939175854093) (lf 26939175854093)) (node (lf 7583703057) (lf 100066027552796) (lf 7583703057) (lf 7583703057)) (node (lf 13758931085) (lf 792723704772952100) (lf 13758931085) (lf 13758931085)) (node (lf 17114734831) (lf 8560081975002093977638) (lf 17114734831) (lf 17114734831))) (node (node (lf 963870385950048390) (lf 11544059948) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135802102669491) (lf 109963377180726) (lf 135802102669491) (lf 135802102669491)) (node (lf 122610110881943) (lf 1108015261108060268) (lf 122610110881943) (lf 122610110881943)) (node (lf 135805189939383) (lf 8707908139066776682552) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1597587) (lf 3244303) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 123151745450051) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362592303) (lf 9371954894725486215220) (lf 4362592303) (lf 4362592303)) (node (lf 1827031) (lf 8707691942095406694412) (lf 1827031) (lf 1827031))) (node (node (lf 900803498022609028) (lf 3211591) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 8707655931444491223180) (lf 8855301925681393827856) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 40136939708425) (lf 1044920335097200652) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 1153049058022850582) (lf 15503777959) (lf 15503777959))) (node (node (lf 792713258540826760) (lf 3359103) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 8855301943827497320592) (lf 8264952078723155656732) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1974477) (lf 891803996086911014) (lf 1974477) (lf 1974477)) (node (lf 1657386792662171696) (lf 8560262118987189125158) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 3825410057) (lf 13423108168) (lf 3825410057) (lf 3825410057)) (node (lf 9076653869361651826838) (lf 117661166649416) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603545) (lf 1153002877594271752) (lf 48934106603545) (lf 48934106603545)) (node (lf 1693418338862825528) (lf 1153056757691367492) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 10000375941) (lf 3227941) (lf 10000375941) (lf 10000375941)) (node (lf 3825524745) (lf 6346382602065745772560) (lf 3825524745) (lf 3825524745)) (node (lf 141300197744825) (lf 8855401031261475225664) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925349) (lf 8560027918612425900046) (lf 1925349) (lf 1925349))) (node (node (lf 95117487743115) (lf 3473749) (lf 95117487743115) (lf 95117487743115)) (node (lf 131403519221931) (lf 702645110390882328) (lf 131403519221931) (lf 131403519221931)) (node (lf 13490512009) (lf 972862741193359374) (lf 13490512009) (lf 13490512009)) (node (lf 7449976939) (lf 8781442902787499622436) (lf 7449976939) (lf 7449976939))) (node (node (lf 83418980840616371656237060) (lf 878297594512916496) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 64324987297813) (lf 9371954881531346681884) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174882961) (lf 1107982275759226928) (lf 16174882961) (lf 16174882961)) (node (lf 17248952553) (lf 7969876242132420296752) (lf 17248952553) (lf 17248952553))) (node (node (lf 972878684850667668) (lf 17046986878) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4362543129) (lf 131956428636256) (lf 4362543129) (lf 4362543129)) (node (lf 123709622509721) (lf 8707610875103090622472) (lf 123709622509721) (lf 123709622509721)) (node (lf 2089087) (lf 9076861061328427384936) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4764917767) (lf 3457327) (lf 4764917767) (lf 4764917767)) (node (lf 3154485291) (lf 9664364560) (lf 3154485291) (lf 3154485291)) (node (lf 680003) (lf 1144046255204073556) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 7969732111551181389844) (lf 7315693637) (lf 7315693637))) (node (node (lf 7527046286980976582788) (lf 3473761) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 26941189365777) (lf 7895981166252251250712) (lf 26941189365777) (lf 26941189365777)) (node (lf 1679563) (lf 1098963531162615828) (lf 1679563) (lf 1679563)) (node (lf 16175177933) (lf 7969885242734605287460) (lf 16175177933) (lf 16175177933))) (node (node (lf 10256632912558071889926) (lf 918817891968114712) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 6936804533563976614036) (lf 112161863598126) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974708232082422267924) (lf 972886381565771846) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13724904574675183108148) (lf 9003083061446384140336) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 4362313753) (lf 107214061338670) (lf 4362313753) (lf 4362313753)) (node (lf 516123) (lf 8265006130714777223212) (lf 516123) (lf 516123)) (node (lf 680011) (lf 8707691939896383438856) (lf 680011) (lf 680011)) (lf 17249067201)))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 1138821) (lf 1138821)) (node (lf 88255274414894044026257412) (lf 1080969471201927232) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953559221) (lf 8265042160611307880494) (lf 12953559221) (lf 12953559221)) (node (lf 1843421) (lf 6789068428839538032652) (lf 1843421) (lf 1843421))) (node (node (lf 84122371432583) (lf 3440961) (lf 84122371432583) (lf 84122371432583)) (node (lf 97318390292645) (lf 810727103401459728) (lf 97318390292645) (lf 97318390292645)) (node (lf 98531217821732469624815622) (lf 140747891343368) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927751) (lf 9076861015148939018260) (lf 7449927751) (lf 7449927751))) (node (node (lf 1140957193) (lf 3277173) (lf 1140957193) (lf 1140957193)) (node (lf 97318524526737) (lf 10469670940) (lf 97318524526737) (lf 97318524526737)) (node (lf 1663175) (lf 972867689868099620) (lf 1663175) (lf 1663175)) (node (lf 140203773485231) (lf 7969822193439333613606) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 31337759301653) (lf 11677491246) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717107859607) (lf 123157516910646) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 5460866824533992112136) (lf 118211661586583) (lf 118211661586583)) (node (lf 1112522164304265398) (lf 1153049060304551992) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1409359877) (lf 3195157) (lf 1409359877) (lf 1409359877)) (node (lf 819750800901554310) (lf 1144037459110920259) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8523341871) (lf 864791189650931766) (lf 8523341871) (lf 8523341871)) (node (lf 6510338137) (lf 8560172032700990390284) (lf 6510338137) (lf 6510338137))) (node (node (lf 13624254603) (lf 3408201) (lf 13624254603) (lf 13624254603)) (node (lf 1433647) (lf 8265060158517142978576) (lf 1433647) (lf 1433647)) (node (lf 57730333745221) (lf 1107970729880502284) (lf 57730333745221) (lf 57730333745221)) (node (lf 7584161865) (lf 7305658340891777351716) (lf 7584161865) (lf 7584161865))) (node (node (lf 14161191059) (lf 3473791) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 7379562406379015110684) (lf 3691421747) (lf 3691421747)) (node (lf 1646737) (lf 1071947981182058534) (lf 1646737) (lf 1646737)) (node (lf 16175194349) (lf 9003056034351061729318) (lf 16175194349) (lf 16175194349))) (node (node (lf 84122774184073) (lf 1335380) (lf 84122774184073) (lf 84122774184073)) (node (lf 3825655861) (lf 13690896460) (lf 3825655861) (lf 3825655861)) (node (lf 5973401673) (lf 6125057697579801018376) (lf 5973401673) (lf 5973401673)) (node (lf 1040507) (lf 1153049061244076102) (lf 1040507) (lf 1040507)))) (node (node (node (lf 13221666949) (lf 3309863) (lf 13221666949) (lf 13221666949)) (node (lf 3288637449) (lf 7084252365015470014480) (lf 3288637449) (lf 3288637449)) (node (lf 141300197728433) (lf 963880277192114248) (lf 141300197728433) (lf 141300197728433)) (node (lf 1925351) (lf 8560117990604973473806) (lf 1925351) (lf 1925351))) (node (node (lf 95117487743109) (lf 3424599) (lf 95117487743109) (lf 95117487743109)) (node (lf 105015240155279) (lf 94568200896536) (lf 105015240155279) (lf 105015240155279)) (node (lf 14564270277) (lf 1098963530759962638) (lf 14564270277) (lf 14564270277)) (node (lf 15906726059) (lf 7231952429390097743908) (lf 15906726059) (lf 15906726059))) (node (node (lf 86321931657349) (lf 878307490117713936) (lf 86321931657349) (lf 86321931657349)) (node (lf 93091568025198314593222676) (lf 105564659515436) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5839167571) (lf 972878684984377400) (lf 5839167571) (lf 5839167571)) (node (lf 1990771) (lf 8560181059691454447664) (lf 1990771) (lf 1990771))) (node (node (lf 1286299) (lf 878297596391964716) (lf 1286299) (lf 1286299)) (node (lf 106115288719513) (lf 7084333445201925619756) (lf 106115288719513) (lf 106115288719513)) (node (lf 123159866687640) (lf 7231916385199915925512) (lf 123159866687640) (lf 123159866687640)) (node (lf 14093884496544365527102) (lf 1153056760107286632) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 11208302727) (lf 3424565) (lf 11208302727) (lf 11208302727)) (node (lf 15772000427) (lf 139647641436176) (lf 15772000427) (lf 15772000427)) (node (lf 1728707) (lf 698134917183275016) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 8781442893991406600212) (lf 6778560549) (lf 6778560549))) (node (node (lf 1215997189231337478) (lf 3162467) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 7583703087) (lf 7084369463003828371480) (lf 7583703087) (lf 7583703087)) (node (lf 1679437) (lf 792718756635082774) (lf 1679437) (lf 1679437)) (node (lf 15906480301) (lf 8560262117887677497380) (lf 15906480301) (lf 15906480301))) (node (node (lf 100615582834835) (lf 10469531676) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002857884217955877012) (lf 131953073193006) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254343) (lf 1062968269717995608) (lf 65426915254343) (lf 65426915254343)) (node (lf 2023543) (lf 7305793459875714990136) (lf 2023543) (lf 2023543))) (node (node (lf 6510092317) (lf 878301994975412276) (lf 6510092317) (lf 6510092317)) (node (lf 1548467) (lf 8855337969871575646252) (lf 1548467) (lf 1548467)) (node (lf 1810635) (lf 7969876220142187741192) (lf 1810635) (lf 1810635)) (lf 17248952545)))) (node (node (node (node (lf 1138823) (lf 3326217) (lf 1138823) (lf 1138823)) (node (lf 125906229436549) (lf 109956800512067) (lf 125906229436549) (lf 125906229436549)) (node (lf 12685058221) (lf 9371954891426951331886) (lf 12685058221) (lf 12685058221)) (node (lf 1810589) (lf 7231862344203410636812) (lf 1810589) (lf 1810589))) (node (node (lf 110510650499205) (lf 3547567) (lf 110510650499205) (lf 110510650499205)) (node (lf 97318390243469) (lf 7084369458605781860368) (lf 97318390243469) (lf 97318390243469)) (node (lf 127008023060679) (lf 738675560435449868) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040927463) (lf 8560081966206000955414) (lf 16040927463) (lf 16040927463))) (node (node (lf 79724190736521) (lf 3424633) (lf 79724190736521) (lf 79724190736521)) (node (lf 132503030849681) (lf 139648446742556) (lf 132503030849681) (lf 132503030849681)) (node (lf 1630351) (lf 1071946881670430756) (lf 1630351) (lf 1630351)) (node (lf 16040911023) (lf 9076626837863919976486) (lf 16040911023) (lf 16040911023))) (node (node (lf 5972893719) (lf 13087703092) (lf 5972893719) (lf 5972893719)) (node (lf 135801968418983) (lf 112163071557696) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061571222) (lf 6789041405042750504968) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986815065) (lf 7969885260326791331908) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 2483134469) (lf 3277079) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 6346364587667236257808) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12819292335) (lf 8265105215404137693238) (lf 12819292335) (lf 12819292335)) (node (lf 15101305049) (lf 8560262104693537964044) (lf 15101305049) (lf 15101305049))) (node (node (lf 24740957921293) (lf 3391821) (lf 24740957921293) (lf 24740957921293)) (node (lf 25841409253391) (lf 1143993478645710864) (lf 25841409253391) (lf 25841409253391)) (node (lf 12101532535098123534404) (lf 698139315632504846) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 132506789404873) (lf 9076545771971115532324) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 29138736029715) (lf 878287698908119056) (lf 29138736029715) (lf 29138736029715)) (node (lf 16308936883) (lf 8855301932278463594524) (lf 16308936883) (lf 16308936883)) (node (lf 15101173961) (lf 828759098861748272) (lf 15101173961) (lf 15101173961)) (node (lf 17248952559) (lf 1153056755678101542) (lf 17248952559) (lf 17248952559))) (node (node (lf 119307280507017) (lf 14362001475) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362543159) (lf 139651667968076) (lf 4362543159) (lf 4362543159)) (node (lf 53332287332377) (lf 8560027915313891016712) (lf 53332287332377) (lf 53332287332377)) (node (lf 17248985277) (lf 8707908156658962727000) (lf 17248985277) (lf 17248985277)))) (node (node (node (lf 1006706695) (lf 3375405) (lf 1006706695) (lf 1006706695)) (node (lf 7046733833) (lf 9371648630159615164432) (lf 7046733833) (lf 7046733833)) (node (lf 1153027620231151800) (lf 963882476215369804) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990891) (lf 9076770939857856561166) (lf 1990891) (lf 1990891))) (node (node (lf 95118293049477) (lf 3277145) (lf 95118293049477) (lf 95118293049477)) (node (lf 8781505959783715651750) (lf 105563317338136) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119310502109321) (lf 792718756500865044) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129722712141) (lf 8707691955289546227748) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 6641530511650192507012) (lf 1080971122617221136) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702322573477) (lf 117659287601196) (lf 134702322573477) (lf 134702322573477)) (node (lf 1089988771729391762) (lf 891820488761327684) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443662515) (lf 9002983982254581809200) (lf 16443662515) (lf 16443662515))) (node (node (lf 1946329101) (lf 918828887084204067) (lf 1946329101) (lf 1946329101)) (node (lf 101717040857240) (lf 7527082324569524437036) (lf 101717040857240) (lf 101717040857240)) (node (lf 778333) (lf 8707655911099364409352) (lf 778333) (lf 778333)) (node (lf 141304358887647) (lf 1153056760375722092) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 13355835527) (lf 3359031) (lf 13355835527) (lf 13355835527)) (node (lf 1417261) (lf 7084324422609508073488) (lf 1417261) (lf 1417261)) (node (lf 97926090784102505085681668) (lf 738675560167014408) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638241445) (lf 7969822183543728963604) (lf 15638241445) (lf 15638241445))) (node (node (lf 9731956871) (lf 3309933) (lf 9731956871) (lf 9731956871)) (node (lf 4362477613) (lf 8265042148516679974936) (lf 4362477613) (lf 4362477613)) (node (lf 12249124496039062568972) (lf 972862741730230294) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 62129856897071) (lf 1153049058962374692) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 118209782161559) (lf 878297595318222876) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339772698647) (lf 109963242962996) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151174) (lf 1062977065811017832) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986667575) (lf 1153029269094957112) (lf 7986667575) (lf 7986667575))) (node (node (lf 6510092305) (lf 864791194952532022) (lf 6510092305) (lf 6510092305)) (node (lf 1564843) (lf 8855355984270085161004) (lf 1564843) (lf 1564843)) (node (lf 1826971) (lf 8560181037701221892104) (lf 1826971) (lf 1826971)) (lf 1157564758318907584)))) (node (node (node (node (lf 1204363) (lf 3260685) (lf 1204363) (lf 1204363)) (node (lf 1026919682161262724) (lf 1080976073842098252) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1548461) (lf 900818887158333492) (lf 1548461) (lf 1548461)) (node (lf 8523604055) (lf 6789194529629104635916) (lf 8523604055) (lf 8523604055))) (node (node (lf 7379382255801213173892) (lf 3260741) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 103915460010125) (lf 7379562399781945344016) (lf 103915460010125) (lf 103915460010125)) (node (lf 8486466154191170060422) (lf 828747552983023628) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577847527) (lf 1153030366324899862) (lf 16577847527) (lf 16577847527))) (node (node (lf 97316510998665) (lf 3539321) (lf 97316510998665) (lf 97316510998665)) (node (lf 132504104607889) (lf 8264916049926136627228) (lf 132504104607889) (lf 132504104607889)) (node (lf 16040648847) (lf 140748495216676) (lf 16040648847) (lf 16040648847)) (node (lf 62129856946225) (lf 8560172046994641551398) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3825410069) (lf 12885426211) (lf 3825410069) (lf 3825410069)) (node (lf 7010591510958326464662) (lf 131954281152576) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 8781289765007005958152) (lf 1777753) (lf 1777753)) (node (lf 7852597305) (lf 9076770969544670511172) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 9463472261) (lf 3473693) (lf 9463472261) (lf 9463472261)) (node (lf 7046750245) (lf 7895891089861657165840) (lf 7046750245) (lf 7046750245)) (node (lf 1581121) (lf 7896125303430559924288) (lf 1581121) (lf 1581121)) (node (lf 1153045214564942040) (lf 9076861010750892507148) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 80999653353768227677749252) (lf 3539277) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 91277957943850287122169894) (lf 85772107743256) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128106595147973) (lf 792718756098211854) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080992019110461640) (lf 7305703376888051138596) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 46732801187861) (lf 13087408144) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 8265060165114212745244) (lf 1482805) (lf 1482805)) (node (lf 15101173905) (lf 1044931880975925296) (lf 15101173905) (lf 15101173905)) (node (lf 132507057856689) (lf 8781478938181588418608) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 119309428007061) (lf 15033983072) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362543157) (lf 17046683732) (lf 4362543157) (lf 4362543157)) (node (lf 6510288921) (lf 6494001586253917896712) (lf 6510288921) (lf 6510288921)) (node (lf 140753864851644) (lf 9076861052532334362712) (lf 140753864851644) (lf 140753864851644)))) (node (node (node (lf 1543626759) (lf 3506477) (lf 1543626759) (lf 1543626759)) (node (lf 7046897673) (lf 100065222246416) (lf 7046897673) (lf 7046897673)) (node (lf 1597507) (lf 1008923970718318676) (lf 1597507) (lf 1597507)) (node (lf 1990819) (lf 1153003977911222292) (lf 1990819) (lf 1990819))) (node (node (lf 7526974222789667537028) (lf 3318163) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8781505959233624260750) (lf 117657945423896) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15638012041) (lf 972862741596012564) (lf 15638012041) (lf 15638012041)) (node (lf 16175177963) (lf 1153022670682914852) (lf 16175177963) (lf 16175177963))) (node (node (lf 810733704834072708) (lf 13087473688) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101716973625493) (lf 98967723868206) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135043605) (lf 1071964473856475204) (lf 64327135043605) (lf 64327135043605)) (node (lf 1108019665060905138) (lf 9003056039848619868208) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 990895282651873428) (lf 1080971124496269356) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 499763) (lf 9371756731943835041836) (lf 499763) (lf 499763)) (node (lf 778323) (lf 7231952413996934955016) (lf 778323) (lf 778323)) (lf 1153061708313116862))) (node (node (node (lf 7305658333200028598407) (lf 3359035) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 33538393350157) (lf 7895981161854204739600) (lf 33538393350157) (lf 33538393350157)) (node (lf 1026932878649893058) (lf 882790748243132424) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16443547845) (lf 7969876226739257507860) (lf 16443547845) (lf 16443547845))) (node (node (lf 783705509597364358) (lf 3375473) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 62126769446957) (lf 1143997876692221976) (lf 62126769446957) (lf 62126769446957)) (node (lf 13758980237) (lf 1107970730551590934) (lf 13758980237) (lf 13758980237)) (node (lf 16175194347) (lf 1153056755543883812) (lf 16175194347) (lf 16175194347))) (node (node (lf 963853893275631750) (lf 918820090991370268) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 65424633159703) (lf 123157382692916) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415315) (lf 140753058881640) (lf 135804250415315) (lf 135804250415315)) (node (lf 135805995245751) (lf 1153030368606601272) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 303139) (lf 900825489529700416) (lf 303139) (lf 303139)) (node (lf 1400987) (lf 8265105209906579554348) (lf 1400987) (lf 1400987)) (node (lf 999920077649821850) (lf 1153040260990173192) (lf 999920077649821850) (lf 999920077649821850)) (lf 3219847))))) (node (node (node (node (node (lf 155659) (lf 3449251) (lf 155659) (lf 155659)) (node (lf 1466531) (lf 963875884313002048) (lf 1466531) (lf 1466531)) (node (lf 4094074925) (lf 7896026214343152943150) (lf 4094074925) (lf 4094074925)) (node (lf 6241820749) (lf 1153056753664835592) (lf 6241820749) (lf 6241820749))) (node (node (lf 4899086345) (lf 3350935) (lf 4899086345) (lf 4899086345)) (node (lf 90673421184014633310388236) (lf 783705505637187600) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1630279) (lf 1071941932593037320) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 8560262109091584475156) (lf 7047274567) (lf 7047274567))) (node (node (lf 1140973577) (lf 3506545) (lf 1140973577) (lf 1140973577)) (node (lf 62126769446929) (lf 105563585773596) (lf 62126769446929) (lf 62126769446929)) (node (lf 15906480269) (lf 828752501791981604) (lf 15906480269) (lf 15906480269)) (node (lf 140203907735727) (lf 9076590809066900946982) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1253401) (lf 11543273516) (lf 1253401) (lf 1253401)) (node (lf 105015777091751) (lf 112162400469046) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415303) (lf 1108015258960576620) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144050111280365782) (lf 8781695115361749106744) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 7158066364012550996100) (lf 3260687) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 123158389325908) (lf 100617059360903) (lf 100617059360903)) (node (lf 8523358271) (lf 9372026952319524274228) (lf 8523358271) (lf 8523358271)) (node (lf 17114587351) (lf 9076626823570268815372) (lf 17114587351) (lf 17114587351))) (node (node (lf 1006739467) (lf 3227975) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488486540) (lf 9371810759746200797200) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57730333745223) (lf 1062934733606715404) (lf 57730333745223) (lf 57730333745223)) (node (lf 1908841) (lf 9076861016248450646038) (lf 1908841) (lf 1908841))) (node (node (lf 1543675923) (lf 3383707) (lf 1543675923) (lf 1543675923)) (node (lf 1080969475564880016) (lf 7084369465202851627036) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1679505) (lf 972868789379727398) (lf 1679505) (lf 1679505)) (node (lf 1657386792662138928) (lf 9076770953051996094502) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 5972893705) (lf 13422362691) (lf 5972893705) (lf 5972893705)) (node (lf 9076653868811560468630) (lf 123158724870216) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348809) (lf 6789077433839769534472) (lf 53332287348809) (lf 53332287348809)) (node (lf 1693418338862694456) (lf 8560262136579375169606) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 11074117765) (lf 3260709) (lf 11074117765) (lf 11074117765)) (node (lf 7046897703) (lf 6420169578360718196752) (lf 7046897703) (lf 7046897703)) (node (lf 141300197744817) (lf 8855446067257749012544) (lf 141300197744817) (lf 141300197744817)) (node (lf 1990885) (lf 7969786151448175050766) (lf 1990885) (lf 1990885))) (node (node (lf 95118293049483) (lf 3490133) (lf 95118293049483) (lf 95118293049483)) (node (lf 105015240155303) (lf 7895909108658213191704) (lf 105015240155303) (lf 105015240155303)) (node (lf 128107668906183) (lf 1044920335231418382) (lf 128107668906183) (lf 128107668906183)) (node (lf 109412288176133265261412394) (lf 9002803831672416895012) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 86321931657363) (lf 810737552788455440) (lf 86321931657363) (lf 86321931657363)) (node (lf 93089501971846011145191444) (lf 95669054717996) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16175079569) (lf 140749300785200) (lf 16175079569) (lf 16175079569)) (node (lf 141303419314353) (lf 8560172052492199690288) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 972878684850667656) (lf 17046683715) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 466969) (lf 139653010145376) (lf 466969) (lf 466969)) (node (lf 119311441666201) (lf 9002758780282980319240) (lf 119311441666201) (lf 119311441666201)) (node (lf 14093884496544902529118) (lf 9076870068527682142312) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 4765048839) (lf 3309873) (lf 4765048839) (lf 4765048839)) (node (lf 7181033515) (lf 117657408552976) (lf 7181033515) (lf 7181033515)) (node (lf 1614019) (lf 8855446079352376918102) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 8560027921910960783380) (lf 7315693605) (lf 7315693605))) (node (node (lf 1171471) (lf 3490145) (lf 1171471) (lf 1171471)) (node (lf 62125695688749) (lf 8264916047727113371672) (lf 62125695688749) (lf 62125695688749)) (node (lf 13758980235) (lf 1107970730417373204) (lf 13758980235) (lf 13758980235)) (node (lf 16175177901) (lf 8560181053094384680996) (lf 16175177901) (lf 16175177901))) (node (node (lf 10256777027746147745798) (lf 83568521404440) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9002857885867424759972) (lf 11677630510) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726246480931749908) (lf 1044943975603830854) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443662517) (lf 1153052358302613552) (lf 16443662517) (lf 16443662517))) (node (node (lf 6509797401) (lf 1008901984982138926) (lf 6509797401) (lf 6509797401)) (node (lf 417835) (lf 8855301941074556616748) (lf 417835) (lf 417835)) (node (lf 104576584825608356753915930) (lf 8781478916191355863048) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 141304358904033)))) (node (node (node (node (lf 1204357) (lf 3178761) (lf 1204357) (lf 1204357)) (node (lf 99517413499013) (lf 1144019869408149568) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953559213) (lf 8265060175009817395246) (lf 12953559213) (lf 12953559213)) (node (lf 15101304989) (lf 8559955859918876213260) (lf 15101304989) (lf 15101304989))) (node (node (lf 110510650499207) (lf 3473729) (lf 110510650499207) (lf 110510650499207)) (node (lf 97318390292621) (lf 8264952072126085890064) (lf 97318390292621) (lf 97318390292621)) (node (lf 12027736550504384708614) (lf 698136016963354636) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449927719) (lf 1153051256911921172) (lf 7449927719) (lf 7449927719))) (node (node (lf 26939175837705) (lf 3252619) (lf 26939175837705) (lf 26939175837705)) (node (lf 132503030849709) (lf 117658213859356) (lf 132503030849709) (lf 132503030849709)) (node (lf 1958091) (lf 1044925283906158628) (lf 1958091) (lf 1958091)) (node (lf 16040943791) (lf 8560118003799113007142) (lf 16040943791) (lf 16040943791))) (node (node (lf 48929945346069) (lf 13087653934) (lf 48929945346069) (lf 48929945346069)) (node (lf 135802102669479) (lf 131953610063926) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116066455) (lf 8559919828922833928200) (lf 135804116066455) (lf 135804116066455)) (node (lf 1144050110474928310) (lf 9076861034940148318264) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 2483101701) (lf 3277077) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981531652258) (lf 1144046259834699888) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12953575607) (lf 8265006136212335362102) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457348696) (lf 1153029266142167052) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 11476787339) (lf 3457353) (lf 11476787339) (lf 11476787339)) (node (lf 26941189316623) (lf 9371864802941729341456) (lf 26941189316623) (lf 26941189316623)) (node (lf 48933166948361) (lf 140746883817484) (lf 48933166948361) (lf 48933166948361)) (node (lf 925801) (lf 7969741127546529169444) (lf 925801) (lf 925801))) (node (node (lf 14161207443) (lf 3506559) (lf 14161207443) (lf 14161207443)) (node (lf 7717969971) (lf 7527136358968959959068) (lf 7717969971) (lf 7717969971)) (node (lf 1974497) (lf 1098969578946330662) (lf 1974497) (lf 1974497)) (node (lf 141303419363561) (lf 9076843010646034153510) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 101715094462613) (lf 688195) (lf 101715094462613) (lf 101715094462613)) (node (lf 31339772813337) (lf 117661435084876) (lf 31339772813337) (lf 31339772813337)) (node (lf 5973401625) (lf 6493992579054663139336) (lf 5973401625) (lf 5973401625)) (node (lf 1007731) (lf 9076861042636729712710) (lf 1007731) (lf 1007731)))) (node (node (node (lf 13221798021) (lf 3375401) (lf 13221798021) (lf 13221798021)) (node (lf 7046832165) (lf 702640712344371216) (lf 7046832165) (lf 7046832165)) (node (lf 141300197695665) (lf 1008916274136907848) (lf 141300197695665) (lf 141300197695665)) (node (lf 1990887) (lf 8781478919489890746382) (lf 1990887) (lf 1990887))) (node (node (lf 95118293082253) (lf 3490135) (lf 95118293082253) (lf 95118293082253)) (node (lf 96218744414351) (lf 95667712540696) (lf 96218744414351) (lf 96218744414351)) (node (lf 15638012101) (lf 698140415546802196) (lf 15638012101) (lf 15638012101)) (node (lf 16040943787) (lf 7305739405685070168100) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516339658901) (lf 963849490866135056) (lf 99516339658901) (lf 99516339658901)) (node (lf 101716973740197) (lf 109962706092076) (lf 101716973740197) (lf 101716973740197)) (node (lf 7718215763) (lf 1044936279022436408) (lf 7718215763) (lf 7718215763)) (node (lf 111830139851395719213236274) (lf 1153030368069730352) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1269907) (lf 878301994438541356) (lf 1269907) (lf 1269907)) (node (lf 106115288703129) (lf 7527055302971760164908) (lf 106115288703129) (lf 106115288703129)) (node (lf 119311374549144) (lf 7305703361494888349704) (lf 119311374549144) (lf 119311374549144)) (node (lf 141304358953199) (lf 9076870070726705397868) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 13355786375) (lf 3473717) (lf 13355786375) (lf 13355786375)) (node (lf 11745452171) (lf 6420241635954756255760) (lf 11745452171) (lf 11745452171)) (node (lf 1613893) (lf 698136016694919176) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 1153018271562596372) (lf 15906709733) (lf 15906709733))) (node (node (lf 96216999387275) (lf 3195235) (lf 96216999387275) (lf 96216999387275)) (node (lf 35737416622097) (lf 8264961083723387158552) (lf 35737416622097) (lf 35737416622097)) (node (lf 59928551661581) (lf 828747553654112278) (lf 59928551661581) (lf 59928551661581)) (node (lf 8855504637150434525356) (lf 1153040262869221412) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 118207768879251) (lf 13087506460) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857885867424645268) (lf 139649654702126) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106488855) (lf 1071975468972752984) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986896951) (lf 7969876246530466807864) (lf 7986896951) (lf 7986896951))) (node (node (lf 4362280977) (lf 864790095440904244) (lf 4362280977) (lf 4362280977)) (node (lf 1548459) (lf 918828887621337132) (lf 1548459) (lf 1548459)) (node (lf 1810587) (lf 8560172030501967134728) (lf 1810587) (lf 1810587)) (lf 17248952513)))) (node (node (node (node (lf 1204359) (lf 3178765) (lf 1204359) (lf 1204359)) (node (lf 810742502000967812) (lf 1080973872671359048) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12685058205) (lf 8264961099116549947444) (lf 12685058205) (lf 12685058205)) (node (lf 1826911) (lf 7969732107153134878732) (lf 1826911) (lf 1826911))) (node (node (lf 110511187370117) (lf 3178821) (lf 110511187370117) (lf 110511187370117)) (node (lf 130304007577765) (lf 819734302656217104) (lf 130304007577765) (lf 130304007577765)) (node (lf 118210990497927) (lf 738667312957390860) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577798375) (lf 1153018271696814102) (lf 16577798375) (lf 16577798375))) (node (node (lf 97316511015049) (lf 3449251) (lf 97316511015049) (lf 97316511015049)) (node (lf 106114751766673) (lf 7379472334386467536924) (lf 106114751766673) (lf 106114751766673)) (node (lf 1958111) (lf 1098968479434702884) (lf 1958111) (lf 1958111)) (node (lf 17114718383) (lf 1153022670817132582) (lf 17114718383) (lf 17114718383))) (node (node (lf 31337759301641) (lf 12215148598) (lf 31337759301641) (lf 31337759301641)) (node (lf 105015642742935) (lf 12885590080) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076770979996205891734) (lf 7969633025762309292040) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986815033) (lf 8560181070686570725444) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 4630618117) (lf 3375389) (lf 4630618117) (lf 4630618117)) (node (lf 3288653861) (lf 6420151563962208682000) (lf 3288653861) (lf 3288653861)) (node (lf 17114325175) (lf 9371954895824997842998) (lf 17114325175) (lf 17114325175)) (node (lf 141302345474265) (lf 8707836057283482812428) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 42333143965709) (lf 3440973) (lf 42333143965709) (lf 42333143965709)) (node (lf 61026049810471) (lf 8855446040869469945872) (lf 61026049810471) (lf 61026049810471)) (node (lf 12101460469257547055112) (lf 698140415144149006) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 132506789388489) (lf 1153012775078117412) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 29139004497941) (lf 9663963152) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282388627) (lf 9371810766343270563868) (lf 12282388627) (lf 12282388627)) (node (lf 16174915785) (lf 882802294390292528) (lf 16174915785) (lf 16174915785)) (node (lf 141303419363505) (lf 7969822198936891752496) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 119309428007063) (lf 14362894422) (lf 119309428007063) (lf 119309428007063)) (node (lf 466999) (lf 14362001492) (lf 466999) (lf 466999)) (node (lf 5973385289) (lf 9002749773083725561864) (lf 5973385289) (lf 5973385289)) (node (lf 17248919773) (lf 9003056061838852423768) (lf 17248919773) (lf 17248919773)))) (node (node (node (lf 1543577607) (lf 3391789) (lf 1543577607) (lf 1543577607)) (node (lf 3825606665) (lf 94567664025616) (lf 3825606665) (lf 3825606665)) (node (lf 1153027620231151792) (lf 1008918473160163404) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1925315) (lf 9003056021156922195982) (lf 1925315) (lf 1925315))) (node (node (lf 112710479093893) (lf 3391835) (lf 112710479093893) (lf 112710479093893)) (node (lf 8781442908838841073806) (lf 109961363914776) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128106595131529) (lf 828747553519894548) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129722662989) (lf 8781478931584518651940) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 702645114753925252) (lf 734172511369134104) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 134702322573461) (lf 123156845821996) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327403610181) (lf 972885282054144068) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880275) (lf 9076770958549554233392) (lf 16577880275) (lf 16577880275))) (node (node (lf 85837127663780156267462668) (lf 918828892922937388) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 105565532897432) (lf 810742496564248620) (lf 105565532897432) (lf 105565532897432)) (node (lf 761939) (lf 8781442887394336833544) (lf 761939) (lf 761939)) (node (lf 1153061708850118878) (lf 1153056760912593012) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 11208417415) (lf 3424567) (lf 11208417415) (lf 11208417415)) (node (lf 26941055131661) (lf 7379472327789397770256) (lf 26941055131661) (lf 26941055131661)) (node (lf 97926681079912863791333380) (lf 747682759421771784) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 8560117993903508357140) (lf 16443613413) (lf 16443613413))) (node (node (lf 11745239183) (lf 3342701) (lf 11745239183) (lf 11745239183)) (node (lf 3288702993) (lf 918817892505059352) (lf 3288702993) (lf 3288702993)) (node (lf 12249124504285601153036) (lf 1044920335768289302) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 69826572574767) (lf 9076861023945032040484) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118209782145171) (lf 864780749122306076) (lf 118209782145171) (lf 118209782145171)) (node (lf 65424767508519) (lf 112162266251316) (lf 65424767508519) (lf 65424767508519)) (node (lf 103366625961301253300994070) (lf 1071984265065775208) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 69826975031351) (lf 7969885253729721565240) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1297071878934036496) (lf 900819991971561526) (lf 1297071878934036496) (lf 1297071878934036496)) (node (lf 1564827) (lf 963864884029325356) (lf 1564827) (lf 1564827)) (node (lf 1728715) (lf 1153030365385375752) (lf 1728715) (lf 1728715)) (lf 3162371)))) (node (node (node (node (lf 1335435) (lf 3293453) (lf 1335435) (lf 1335435)) (node (lf 8412526040113556504708) (lf 117653516222499) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1548445) (lf 918833285667848244) (lf 1548445) (lf 1548445)) (node (lf 15101321431) (lf 7969786150348663422988) (lf 15101321431) (lf 15101321431))) (node (node (lf 900799099506311300) (lf 3293509) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130303739076749) (lf 7527136352371890192400) (lf 130303739076749) (lf 130303739076749)) (node (lf 1646665) (lf 882790748511567884) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 8560262110191096102934) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731940489) (lf 3187075) (lf 9731940489) (lf 9731940489)) (node (lf 864788446912544912) (lf 7084333436405832597532) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1071978770662473870) (lf 792724804284579878) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129856913457) (lf 7969885243834116915238) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5972893717) (lf 12886237248) (lf 5972893717) (lf 5972893717)) (node (lf 9076653869361651925158) (lf 139650862661696) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348821) (lf 5534689829625983565832) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852466233) (lf 1153040265016705092) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 10000343173) (lf 3490077) (lf 10000343173) (lf 10000343173)) (node (lf 3825606695) (lf 8264825971336519286800) (lf 3825606695) (lf 3825606695)) (node (lf 4362543153) (lf 1008911876090396736) (lf 4362543153) (lf 4362543153)) (node (lf 843811) (lf 1153056753933271052) (lf 843811) (lf 843811))) (node (node (lf 81000833945388945089052676) (lf 3375445) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 91277957880799342247591950) (lf 6346382606463792283672) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 110514274869385) (lf 828747553117241358) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108541542600) (lf 7969786163542802956324) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 83417800140907063963435012) (lf 774708755769425936) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339638579237) (lf 1008892084881096732) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174915729) (lf 1062946279485440048) (lf 16174915729) (lf 16174915729)) (node (lf 17248952557) (lf 9076626843361478115376) (lf 17248952557) (lf 17248952557))) (node (node (lf 119309428007049) (lf 16107462768) (lf 119309428007049) (lf 119309428007049)) (node (lf 466997) (lf 123159664394326) (lf 466997) (lf 466997)) (node (lf 5973286937) (lf 6789149491433807593480) (lf 5973286937) (lf 5973286937)) (node (lf 140753864720572) (lf 1153051261475323992) (lf 140753864720572) (lf 140753864720572)))) (node (node (node (lf 2617368583) (lf 3522861) (lf 2617368583) (lf 2617368583)) (node (lf 10920940896786848202788) (lf 105562780467216) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 565315) (lf 1144031961552699476) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 6493992585651732906004) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7527046280383705464964) (lf 3375457) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450033) (lf 123155503644696) (lf 1450033) (lf 1450033)) (node (lf 128107668906121) (lf 1044920335634071572) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726093) (lf 7305793448880598712356) (lf 15906726093) (lf 15906726093))) (node (node (lf 810733705035423876) (lf 864780748853870616) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 134702591025317) (lf 100067235512366) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726248130400632900) (lf 1098986071620747332) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007157) (lf 9076843016143592292400) (lf 2007157) (lf 2007157))) (node (node (lf 990895282651873420) (lf 1144021519279570988) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 499755) (lf 8264961094718503436332) (lf 499755) (lf 499755)) (node (lf 778315) (lf 7305739390291907379208) (lf 778315) (lf 778315)) (lf 1148553160883421374))) (node (node (node (lf 1122313) (lf 3391803) (lf 1122313) (lf 1122313)) (node (lf 59926672416781) (lf 8264916043329066860560) (lf 59926672416781) (lf 59926672416781)) (node (lf 918844288368394372) (lf 891797947497889800) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16443547813) (lf 8560172037099036901396) (lf 16443547813) (lf 16443547813))) (node (node (lf 1187857) (lf 3408241) (lf 1187857) (lf 1187857)) (node (lf 62125695672337) (lf 94568469331996) (lf 62125695672337) (lf 62125695672337)) (node (lf 130305886871693) (lf 140747891458070) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507192090799) (lf 6789194543922755797030) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 963870386017198226) (lf 918841536836894748) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 93696104730989123407855654) (lf 131953475846196) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441748119) (lf 1071986464089030764) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204310323415) (lf 8560262128882793775160) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 319523) (lf 900827140743299136) (lf 319523) (lf 319523)) (node (lf 855787295240175770) (lf 8855401020266358947884) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1810525) (lf 8707908112678497615880) (lf 1810525) (lf 1810525)) (lf 3227907))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 1008911880586788928) (lf 1351717) (lf 1351717)) (node (lf 4094074909) (lf 8264961095818015064110) (lf 4094074909) (lf 4094074909)) (node (lf 6241820701) (lf 8707502790911056789516) (lf 6241820701) (lf 6241820701))) (node (node (lf 4899151881) (lf 3375425) (lf 4899151881) (lf 4899151881)) (node (lf 90673421238059478307651596) (lf 8264925050528321617936) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12027664485213765386246) (lf 1098963530357309448) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7047274535) (lf 1153040261795479572) (lf 7047274535) (lf 7047274535))) (node (node (lf 26939175854089) (lf 3539313) (lf 26939175854089) (lf 26939175854089)) (node (lf 91882494649641645491191824) (lf 109961632350236) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 130305886822541) (lf 882795697320525860) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194287) (lf 1153018272770555942) (lf 16175194287) (lf 16175194287))) (node (node (lf 1677910037) (lf 13087637548) (lf 1677910037) (lf 1677910037)) (node (lf 105015777091735) (lf 12214501430) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441649815) (lf 1099009161364930670) (lf 119311441649815) (lf 119311441649815)) (node (lf 1144050111280365750) (lf 9003056044246666379320) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 1089541) (lf 3293455) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 131952334995540) (lf 127005875364007) (lf 127005875364007)) (node (lf 4228309039) (lf 7379562420672666271798) (lf 4228309039) (lf 4228309039)) (node (lf 2089183) (lf 1153022669072302092) (lf 2089183) (lf 2089183))) (node (node (lf 9597722763) (lf 3260743) (lf 9597722763) (lf 9597722763)) (node (lf 8707709974640019669132) (lf 8855337954478412857360) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933166964745) (lf 1071941932861472780) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584161895) (lf 6494001601647080685604) (lf 7584161895) (lf 7584161895))) (node (node (lf 10134659219) (lf 3408255) (lf 10134659219) (lf 10134659219)) (node (lf 1080969475564863632) (lf 819740899725983772) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1843401) (lf 1044926383417786406) (lf 1843401) (lf 1843401)) (node (lf 1657386792527921200) (lf 1153040263003439142) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 5973155865) (lf 13423370312) (lf 5973155865) (lf 5973155865)) (node (lf 1515577) (lf 131954818023496) (lf 1515577) (lf 1515577)) (node (lf 6510288983) (lf 7969669054559328321544) (lf 6510288983) (lf 6510288983)) (node (lf 1693418338057388088) (lf 9002983994349209714758) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 13221601413) (lf 3309861) (lf 13221601413) (lf 13221601413)) (node (lf 7046750217) (lf 6641530507245635469328) (lf 7046750217) (lf 7046750217)) (node (lf 106115557171377) (lf 9371954901322555981888) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876163) (lf 8781442890692871716878) (lf 1876163) (lf 1876163))) (node (node (lf 112710479093899) (lf 3539285) (lf 112710479093899) (lf 112710479093899)) (node (lf 97318524477583) (lf 8264843990133075312664) (lf 97318524477583) (lf 97318524477583)) (node (lf 119310502125705) (lf 1062934733740933134) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040960235) (lf 9076590807967389319204) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516071190675) (lf 864780748316999696) (lf 99516071190675) (lf 99516071190675)) (node (lf 93091568025198314593337380) (lf 98967589650476) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1080987069563076752) (lf 882806692436803640) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 16175145137) (lf 1153029268558086192) (lf 16175145137) (lf 16175145137))) (node (node (lf 972878684850651272) (lf 17047249022) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 106115288719541) (lf 139654083887216) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622395033) (lf 1153012773199069192) (lf 123709622395033) (lf 123709622395033)) (node (lf 14093884496544902529086) (lf 1153052362060709992) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 9597689991) (lf 3375413) (lf 9597689991) (lf 9597689991)) (node (lf 11745468587) (lf 123154966773776) (lf 11745468587) (lf 11745468587)) (node (lf 1630403) (lf 9371954913417183887446) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 8560081965106489327636) (lf 7852564549) (lf 7852564549))) (node (node (lf 9961448974183116652550) (lf 3514795) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 4362477615) (lf 8264925054926368129048) (lf 4362477615) (lf 4362477615)) (node (lf 1925323) (lf 738675561106538518) (lf 1925323) (lf 1925323)) (node (lf 15906676941) (lf 9002902910864219226148) (lf 15906676941) (lf 15906676941))) (node (node (lf 84023517546404981246148614) (lf 10469269532) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857885867424759956) (lf 117659421818926) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400518164) (lf 1062958374113345606) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16443547829) (lf 9076897059339120836656) (lf 16443547829) (lf 16443547829))) (node (node (lf 4362313745) (lf 1008913530592428078) (lf 4362313745) (lf 4362313745)) (node (lf 94905178124558540946620442) (lf 7527172396562072010796) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827037) (lf 1153022668803866632) (lf 1827037) (lf 1827037)) (lf 141304358904001)))) (node (node (node (node (lf 1335429) (lf 3211529) (lf 1335429) (lf 1335429)) (node (lf 125906229502117) (lf 1144019866924638272) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559197) (lf 1008901980485746734) (lf 12953559197) (lf 12953559197)) (node (lf 1810637) (lf 6493992581253686394892) (lf 1810637) (lf 1810637))) (node (node (lf 110511187370119) (lf 3506497) (lf 110511187370119) (lf 110511187370119)) (node (lf 130303739125901) (lf 8855247882485865283600) (lf 130303739125901) (lf 130303739125901)) (node (lf 14430052551) (lf 698139315498287116) (lf 14430052551) (lf 14430052551)) (node (lf 7986798663) (lf 6493992586751244533782) (lf 7986798663) (lf 7986798663))) (node (node (lf 3288473613) (lf 3375481) (lf 3288473613) (lf 3288473613)) (node (lf 106114751783057) (lf 123155772080156) (lf 106114751783057) (lf 106114751783057)) (node (lf 1827015) (lf 1062939682415673380) (lf 1827015) (lf 1827015)) (node (lf 17114718439) (lf 8707691956389057855526) (lf 17114718439) (lf 17114718439))) (node (node (lf 1677910025) (lf 12080930868) (lf 1677910025) (lf 1677910025)) (node (lf 135802102669463) (lf 139650191573046) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061571270) (lf 8707493781512778776584) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986913385) (lf 1153051259327840312) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 4630585349) (lf 3162391) (lf 4630585349) (lf 4630585349)) (node (lf 1035923583015338118) (lf 5756068777307456864272) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12953575599) (lf 9371810780636921724982) (lf 12953575599) (lf 12953575599)) (node (lf 15101321433) (lf 8560181039900245147660) (lf 15101321433) (lf 15101321433))) (node (node (lf 7453250302387237781643) (lf 3490121) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026184060967) (lf 963849490866536464) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729259970569) (lf 140747891376140) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584161865) (lf 8560036937906308562980) (lf 7584161865) (lf 7584161865))) (node (node (lf 7748434236364146507923) (lf 3539327) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282405043) (lf 864776895999770652) (lf 12282405043) (lf 12282405043)) (node (lf 1843345) (lf 140748629696550) (lf 1843345) (lf 1843345)) (node (lf 16175194345) (lf 1153049059096592422) (lf 16175194345) (lf 16175194345))) (node (node (lf 119307280507029) (lf 1597524) (lf 119307280507029) (lf 119307280507029)) (node (lf 3825655861) (lf 123158993305676) (lf 3825655861) (lf 3825655861)) (node (lf 53332287332425) (lf 6789140484234552836104) (lf 53332287332425) (lf 53332287332425)) (node (lf 1007723) (lf 1153051260267364422) (lf 1007723) (lf 1007723)))) (node (node (node (lf 7231862348606289805445) (lf 3424553) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3825508361) (lf 8264843985735028801552) (lf 3825508361) (lf 3825508361)) (node (lf 869299194305118384) (lf 8855446071655795523656) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892547) (lf 1153030365788028942) (lf 1892547) (lf 1892547))) (node (node (lf 112710479126669) (lf 3178841) (lf 112710479126669) (lf 112710479126669)) (node (lf 131403384938639) (lf 98966247473176) (lf 131403384938639) (lf 131403384938639)) (node (lf 13490495625) (lf 738675560972320788) (lf 13490495625) (lf 13490495625)) (node (lf 1071986469458493610) (lf 7969822192339821985828) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 99516071190661) (lf 1008895936393117712) (lf 99516071190661) (lf 99516071190661)) (node (lf 101716973740181) (lf 112161729380396) (lf 101716973740181) (lf 101716973740181)) (node (lf 16309215443) (lf 1062950677531951160) (lf 16309215443) (lf 16309215443)) (node (lf 16577896691) (lf 8560262124484747264048) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269899) (lf 864785697394393132) (lf 1269899) (lf 1269899)) (node (lf 105565532897460) (lf 7895990184446622285868) (lf 105565532897460) (lf 105565532897460)) (node (lf 1008925627905540248) (lf 7969786148149640167432) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 141304358953183) (lf 9076897092324469669996) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 10134610055) (lf 3506485) (lf 10134610055) (lf 10134610055)) (node (lf 15772016811) (lf 6641602564839673528336) (lf 15772016811) (lf 15772016811)) (node (lf 46734412161093) (lf 698139315229851656) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443580645) (lf 7231952420594004721684) (lf 16443580645) (lf 16443580645))) (node (node (lf 9731956875) (lf 3359083) (lf 9731956875) (lf 9731956875)) (node (lf 62126769446959) (lf 9371765728147973521432) (lf 62126769446959) (lf 62126769446959)) (node (lf 12249124504285601153092) (lf 882790749182656534) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1957999) (lf 9003056033251550101540) (lf 1957999) (lf 1957999))) (node (node (lf 100615582834823) (lf 878296495806578716) (lf 100615582834823) (lf 100615582834823)) (node (lf 1499191) (lf 100067638165556) (lf 1499191) (lf 1499191)) (node (lf 65426915254295) (lf 1098997066737025112) (lf 65426915254295) (lf 65426915254295)) (node (lf 8523800663) (lf 8560172056890246201400) (lf 8523800663) (lf 8523800663))) (node (node (lf 6509764625) (lf 1008905279020490804) (lf 6509764625) (lf 6509764625)) (node (lf 1548443) (lf 7896125292435443646508) (lf 1548443) (lf 1548443)) (node (lf 1827027) (lf 1153029265873731592) (lf 1827027) (lf 1827027)) (lf 17248821441)))) (node (node (node (node (lf 1335431) (lf 3195149) (lf 1335431) (lf 1335431)) (node (lf 1026919682631049378) (lf 112155823800387) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1548469) (lf 7527136372163099492404) (lf 1548469) (lf 1548469)) (node (lf 6510338135) (lf 8560027917512914272268) (lf 6510338135) (lf 6510338135))) (node (node (lf 110511187435657) (lf 3195205) (lf 110511187435657) (lf 110511187435657)) (node (lf 103915728511117) (lf 8264961079325340647440) (lf 103915728511117) (lf 103915728511117)) (node (lf 15503909063) (lf 747682759690207244) (lf 15503909063) (lf 15503909063)) (node (lf 15638257863) (lf 7969822184643240591382) (lf 15638257863) (lf 15638257863))) (node (node (lf 9731956873) (lf 3473785) (lf 9731956873) (lf 9731956873)) (node (lf 132504104607917) (lf 7527046286976412385308) (lf 132504104607917) (lf 132504104607917)) (node (lf 1958031) (lf 1107975678689460260) (lf 1958031) (lf 1958031)) (node (lf 9372026984762366017710) (lf 7305793449980110340134) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 48929945346057) (lf 12214362166) (lf 48929945346057) (lf 48929945346057)) (node (lf 135802505322663) (lf 117660629778496) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061472918) (lf 8559928836122088685576) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986683961) (lf 1153030369411907652) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 4630683653) (lf 3391773) (lf 4630683653) (lf 4630683653)) (node (lf 3825524773) (lf 6641512492847125954576) (lf 3825524773) (lf 3825524773)) (node (lf 17114325167) (lf 8855337980866691924032) (lf 17114325167) (lf 17114325167)) (node (lf 17248821469) (lf 1153040261258608652) (lf 17248821469) (lf 17248821469))) (node (node (lf 42334217707533) (lf 3457357) (lf 42334217707533) (lf 42334217707533)) (node (lf 34637770711055) (lf 9371954874934276915216) (lf 34637770711055) (lf 34637770711055)) (node (lf 12101532535098123517960) (lf 738675560569667598) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1080992019110461640) (lf 6789194542823244169252) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 46731190542357) (lf 10939924496) (lf 46731190542357) (lf 46731190542357)) (node (lf 16308953267) (lf 7896107269240841109532) (lf 16308953267) (lf 16308953267)) (node (lf 13758963857) (lf 891809493645049904) (lf 13758963857) (lf 13758963857)) (node (lf 141303419347177) (lf 8560118009296671146032) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 101715094446217) (lf 15033720928) (lf 101715094446217) (lf 101715094446217)) (node (lf 3825655833) (lf 15033172052) (lf 3825655833) (lf 3825655833)) (node (lf 5973385241) (lf 9076536749378697986056) (lf 5973385241) (lf 5973385241)) (node (lf 17248919741) (lf 9076843038133824847960) (lf 17248919741) (lf 17248919741)))) (node (node (node (lf 2617319431) (lf 3440941) (lf 2617319431) (lf 2617319431)) (node (lf 7046897713) (lf 95667175669776) (lf 7046897713) (lf 7046897713)) (node (lf 1153027620231119024) (lf 8265105227498765598796) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1925283) (lf 9076861011850404134926) (lf 1925283) (lf 1925283))) (node (node (lf 112711552966797) (lf 3440987) (lf 112711552966797) (lf 112711552966797)) (node (lf 8781505959783715651726) (lf 112160387203096) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15638143177) (lf 882790749048438804) (lf 15638143177) (lf 15638143177)) (node (lf 62129722466349) (lf 9002839860469435924516) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 810733705035423890) (lf 10939990040) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 103916265447589) (lf 131952938975276) (lf 103916265447589) (lf 103916265447589)) (node (lf 48933972254741) (lf 1044942876092203076) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880243) (lf 1153040263674527792) (lf 16577880243) (lf 16577880243))) (node (node (lf 846763051944411276) (lf 918841537910636588) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 105565532881048) (lf 7896017206044386557996) (lf 105565532881048) (lf 105565532881048)) (node (lf 761931) (lf 9002803816279254106120) (lf 761931) (lf 761931)) (lf 1153061708850118846))) (node (node (node (lf 13355901063) (lf 3473719) (lf 13355901063) (lf 13355901063)) (node (lf 26941055082509) (lf 7527046280379342618640) (lf 26941055082509) (lf 26941055082509)) (node (lf 97926681115941660810297348) (lf 792718755695558664) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 8707691946493453205524) (lf 15906676933) (lf 15906676933))) (node (node (lf 11745222795) (lf 3162479) (lf 11745222795) (lf 11745222795)) (node (lf 7583703085) (lf 963853888913047576) (lf 7583703085) (lf 7583703085)) (node (lf 12249124504285601103884) (lf 1062934734277804054) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 13503521126143666995246) (lf 1153051257985663012) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 118209782145159) (lf 878307490923020316) (lf 118209782145159) (lf 118209782145159)) (node (lf 30239992635415) (lf 12080283700) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151126) (lf 1099005862830047336) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204310421719) (lf 8560181064089500958776) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1297089471120080912) (lf 100066497560630) (lf 1297089471120080912) (lf 1297089471120080912)) (node (lf 1466539) (lf 1008900880974118956) (lf 1466539) (lf 1466539)) (node (lf 1728667) (lf 8560262102494514708488) (lf 1728667) (lf 1728667)) (lf 3187075)))) (node (node (node (node (lf 1597579) (lf 3162383) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 117660831105108) (lf 1368103) (lf 1368103)) (node (lf 1564735) (lf 8265060178308352278580) (lf 1564735) (lf 1564735)) (node (lf 1843423) (lf 8707655913298387664908) (lf 1843423) (lf 1843423))) (node (node (lf 900803497552822404) (lf 3342661) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 6936768500368374268044) (lf 864770298930003984) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48933166964805) (lf 891797947766325260) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781959) (lf 9076770944255903072278) (lf 16577781959) (lf 16577781959))) (node (node (lf 11879456909) (lf 3219847) (lf 11879456909) (lf 11879456909)) (node (lf 1080969475564880044) (lf 783712102706954268) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1679561) (lf 828753601303609382) (lf 1679561) (lf 1679561)) (node (lf 62129722695729) (lf 8560181054193896308774) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 48929945329673) (lf 12885450816) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076653869361651925142) (lf 112163608428616) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106603593) (lf 7969660047360073564168) (lf 48934106603593) (lf 48934106603593)) (node (lf 7047159865) (lf 1153049061109858372) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 11074084997) (lf 3522845) (lf 11074084997) (lf 11074084997)) (node (lf 3288653833) (lf 8855121781696298680336) (lf 3288653833) (lf 3288653833)) (node (lf 11806208975238779568176) (lf 1080969471202066496) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 106994141370981130044981282) (lf 6493992582353198022670) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 81000834017446539126980612) (lf 3391829) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91277957943850287122137102) (lf 6420169582758764707864) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14564270279) (lf 882790748645785614) (lf 14564270279) (lf 14564270279)) (node (lf 131957033582792) (lf 8560081973902582349860) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 83418980732527781374738436) (lf 774698305241579536) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 31339638464533) (lf 1144000075715477532) (lf 31339638464533) (lf 31339638464533)) (node (lf 16175079625) (lf 1071953478740197424) (lf 16175079625) (lf 16175079625)) (node (lf 141303419347121) (lf 1153022671488221232) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 828746454143238280) (lf 16107044931) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3825639449) (lf 131955757547606) (lf 3825639449) (lf 3825639449)) (node (lf 103971162662587912732344344) (lf 7969741112153366380552) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 140753327849660) (lf 1153055659521900632) (lf 140753327849660) (lf 140753327849660)))) (node (node (node (lf 4764852231) (lf 3359023) (lf 4764852231) (lf 4764852231)) (node (lf 10920940896786848202760) (lf 109960827043856) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 581699) (lf 1080987063388209236) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 7231862348601457147924) (lf 1876069) (lf 1876069))) (node (node (lf 7527046286980976582794) (lf 3408225) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288719405) (lf 131951596797976) (lf 3288719405) (lf 3288719405)) (node (lf 8560262138234951729288) (lf 1062934734143586324) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726061) (lf 7969876235535350530084) (lf 15906726061) (lf 15906726061))) (node (node (lf 1237015) (lf 878307490654584856) (lf 1237015) (lf 1237015)) (node (lf 134702591025301) (lf 105564793733166) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762089264516544363790356) (lf 1107993270875504708) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852679253) (lf 1153049059767681072) (lf 7852679253) (lf 7852679253))) (node (node (lf 8117414155484147122316) (lf 819750800632234030) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516147) (lf 864785692092792876) (lf 516147) (lf 516147)) (node (lf 1007711) (lf 7969822176946659196936) (lf 1007711) (lf 1007711)) (lf 17249067249))) (node (node (node (lf 4899020807) (lf 3440955) (lf 4899020807) (lf 4899020807)) (node (lf 59926403915789) (lf 9371720687753653223440) (lf 59926403915789) (lf 59926403915789)) (node (lf 8412634141899923931268) (lf 972862740790706184) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 1153029266679037972) (lf 15369543845) (lf 15369543845))) (node (node (lf 9346855575561) (lf 3441009) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362477585) (lf 95667980976156) (lf 4362477585) (lf 4362477585)) (node (lf 14832738501) (lf 747687708499165220) (lf 14832738501) (lf 14832738501)) (node (lf 140203907735783) (lf 7305703377987562766374) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7896026202252887867526) (lf 85767544659996) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104730989123407855638) (lf 139650057355316) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610110881991) (lf 1099008061853302892) (lf 122610110881991) (lf 122610110881991)) (node (lf 140204310323383) (lf 9076770962947600744504) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1351843) (lf 105564055699520) (lf 1351843) (lf 1351843)) (node (lf 4362575925) (lf 8855446056262632734764) (lf 4362575925) (lf 4362575925)) (node (lf 6510321749) (lf 9003056017858387312648) (lf 6510321749) (lf 6510321749)) (lf 3260675))))) (node (node (node (node (node (lf 1106053) (lf 3514795) (lf 1106053) (lf 1106053)) (node (lf 3557138469) (lf 1080969474624847936) (lf 3557138469) (lf 3557138469)) (node (lf 4094009373) (lf 8265006131814288850990) (lf 4094009373) (lf 4094009373)) (node (lf 6241755165) (lf 6493920523659648335884) (lf 6241755165) (lf 6241755165))) (node (node (lf 79791760533807327459983364) (lf 3408193) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90673421238059478307602444) (lf 7084360451406527102992) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12027736542807803314182) (lf 1107970729612066824) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986864231) (lf 1153049057888632852) (lf 7986864231) (lf 7986864231))) (node (node (lf 3288473615) (lf 3506547) (lf 3288473615) (lf 3288473615)) (node (lf 106114751783085) (lf 112160655638556) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707854107422429315212) (lf 891802896575283236) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718443) (lf 7305739406784581795878) (lf 17114718443) (lf 17114718443))) (node (node (lf 13745439023113) (lf 11678277678) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802505339063) (lf 117659958689846) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804250415255) (lf 1108016360619688046) (lf 135804250415255) (lf 135804250415255)) (node (lf 1144050111280234678) (lf 9076843020541638803512) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 872488965) (lf 3178773) (lf 872488965) (lf 872488965)) (node (lf 127005338427527) (lf 1008923977362178134) (lf 127005338427527) (lf 127005338427527)) (node (lf 8523341879) (lf 7527136373262611120182) (lf 8523341879) (lf 8523341879)) (node (lf 1843297) (lf 7969876222341210996748) (lf 1843297) (lf 1843297))) (node (node (lf 11476770955) (lf 3342663) (lf 11476770955) (lf 11476770955)) (node (lf 8707709976289488437388) (lf 918813494458548240) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729259986953) (lf 1098963530625744908) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584161893) (lf 6789149506826970382372) (lf 7584161893) (lf 7584161893))) (node (node (lf 12013707411) (lf 3441023) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 8264961085922410414108) (lf 1466419) (lf 1466419)) (node (lf 1974473) (lf 1062940781927301158) (lf 1974473) (lf 1974473)) (node (lf 132507192107241) (lf 8707908129171172032550) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 48932092846089) (lf 13690830915) (lf 48932092846089) (lf 48932092846089)) (node (lf 35737953558581) (lf 139651399532616) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348761) (lf 1153003977105915912) (lf 53332287348761) (lf 53332287348761)) (node (lf 1693417238545760312) (lf 1153040265150922822) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 11074183301) (lf 3326245) (lf 11074183301) (lf 11074183301)) (node (lf 3825606693) (lf 6715317483540607893520) (lf 3825606693) (lf 3825606693)) (node (lf 141300197728441) (lf 9372026958916594040896) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876131) (lf 1153018271159943182) (lf 1876131) (lf 1876131))) (node (node (lf 86321394720901) (lf 3359063) (lf 86321394720901) (lf 86321394720901)) (node (lf 131403519221927) (lf 8855139800492854706200) (lf 131403519221927) (lf 131403519221927)) (node (lf 128106595147913) (lf 1071941932995690510) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726091) (lf 1153018272636338212) (lf 15906726091) (lf 15906726091))) (node (node (lf 99516339626131) (lf 864770297789153296) (lf 99516339626131) (lf 99516339626131)) (node (lf 93091568025198314593337364) (lf 100067101294636) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728595) (lf 891813891691561016) (lf 1728595) (lf 1728595)) (node (lf 17248952497) (lf 7969885249331675054128) (lf 17248952497) (lf 17248952497))) (node (node (lf 237595) (lf 783720904101576748) (lf 237595) (lf 237595)) (node (lf 101717107974297) (lf 6641611587432091074604) (lf 101717107974297) (lf 101717107974297)) (node (lf 123159866687688) (lf 6789194527430081380360) (lf 123159866687688) (lf 123159866687688)) (node (lf 14093884496544902398014) (lf 1153055660595642472) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 10134560903) (lf 3391797) (lf 10134560903) (lf 10134560903)) (node (lf 11611234443) (lf 131951059927056) (lf 11611234443) (lf 11611234443)) (node (lf 1663171) (lf 9372026976508780085344) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 8707655917696434176020) (lf 7852564517) (lf 7852564517))) (node (node (lf 9961448974183116652550) (lf 3539297) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3288719377) (lf 8264952076524132401176) (lf 3288719377) (lf 3288719377)) (node (lf 1663115) (lf 747682760361295894) (lf 1663115) (lf 1663115)) (node (lf 15906676909) (lf 1153030367264423972) (lf 15906676909) (lf 15906676909))) (node (node (lf 10256777044238889312262) (lf 10940022812) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 9002839869819446395028) (lf 123156980039726) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 1044953871208480856) (lf 1761367) (lf 1761367)) (node (lf 134706416615604) (lf 1153056756349190192) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 6509797393) (lf 819754099167117364) (lf 6509797393) (lf 6509797393)) (node (lf 1564861) (lf 8265042159511796252716) (lf 1564861) (lf 1564861)) (node (lf 1810643) (lf 7305793433487435923464) (lf 1810643) (lf 1810643)) (lf 141304358772929)))) (node (node (node (node (lf 1597573) (lf 3227913) (lf 1597573) (lf 1597573)) (node (lf 125905692565637) (lf 918844280247222339) (lf 125905692565637) (lf 125905692565637)) (node (lf 1581245) (lf 8855446057362144362542) (lf 1581245) (lf 1581245)) (node (lf 14832738461) (lf 6789140486433576091660) (lf 14832738461) (lf 14832738461))) (node (node (lf 84122371432581) (lf 3522881) (lf 84122371432581) (lf 84122371432581)) (node (lf 103915728511141) (lf 9371756716550672252944) (lf 103915728511141) (lf 103915728511141)) (node (lf 13490512007) (lf 698140415009931276) (lf 13490512007) (lf 13490512007)) (node (lf 6912794663) (lf 8560036930209727168534) (lf 6912794663) (lf 6912794663))) (node (node (lf 3288473609) (lf 3408249) (lf 3288473609) (lf 3288473609)) (node (lf 132504104607919) (lf 131951865233436) (lf 132504104607919) (lf 132504104607919)) (node (lf 1958087) (lf 1062939680268189732) (lf 1958087) (lf 1958087)) (node (lf 140203773452463) (lf 8781478932684030279718) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3825410071) (lf 12080144436) (lf 3825410071) (lf 3825410071)) (node (lf 100617327796375) (lf 109964048269376) (lf 100617327796375) (lf 100617327796375)) (node (lf 8191327264458147414166) (lf 6051171642093026263048) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986913369) (lf 9076870042139403075640) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 1409392645) (lf 3211543) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981061849222) (lf 83572547584016) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 17114341567) (lf 8265060179407863906358) (lf 17114341567) (lf 17114341567)) (node (lf 17248821471) (lf 1153030365653811212) (lf 17248821471) (lf 17248821471))) (node (node (lf 1155085) (lf 3375437) (lf 1155085) (lf 1155085)) (node (lf 61026184060943) (lf 1080943082922999824) (lf 61026184060943) (lf 61026184060943)) (node (lf 57730333745161) (lf 140746884603916) (lf 57730333745161) (lf 57730333745161)) (node (lf 860233) (lf 9002758795676143108132) (lf 860233) (lf 860233))) (node (node (lf 1220629) (lf 734172510832263184) (lf 1220629) (lf 1220629)) (node (lf 12148170899) (lf 8265006121918684200988) (lf 12148170899) (lf 12148170899)) (node (lf 1974417) (lf 140748629434406) (lf 1974417) (lf 1974417)) (node (lf 132507192074417) (lf 9076861025044543668262) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 101715094462601) (lf 14362001443) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362543159) (lf 131955086458956) (lf 4362543159) (lf 4362543159)) (node (lf 6510288981) (lf 7969732104954111623176) (lf 6510288981) (lf 6510288981)) (node (lf 17248985325) (lf 1153056757825585222) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 1105927) (lf 3457321) (lf 1105927) (lf 1105927)) (node (lf 7046897701) (lf 8855139796094808195088) (lf 7046897701) (lf 7046897701)) (node (lf 9445602264933595545776) (lf 9371954905720602493000) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1892515) (lf 8560262105793049591822) (lf 1892515) (lf 1892515))) (node (node (lf 112711552868493) (lf 3211609) (lf 112711552868493) (lf 112711552868493)) (node (lf 7010555477762724118670) (lf 100065759117336) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128107668906181) (lf 747682760227078164) (lf 128107668906181) (lf 128107668906181)) (node (lf 1941613) (lf 8560118002699601379364) (lf 1941613) (lf 1941613))) (node (node (lf 99516339626117) (lf 1008885487811190800) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702591025331) (lf 11543412780) (lf 134702591025331) (lf 134702591025331)) (node (lf 14430134419) (lf 1071957876786708536) (lf 14430134419) (lf 14430134419)) (node (lf 16443662547) (lf 8707836077074692112432) (lf 16443662547) (lf 16443662547))) (node (node (lf 1286173) (lf 864785690951942188) (lf 1286173) (lf 1286173)) (node (lf 864792845495992472) (lf 8264925065921484406828) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 123159866572952) (lf 8560081958509419560968) (lf 123159866572952) (lf 123159866572952)) (node (lf 141304358953151) (lf 1153055660864077932) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 11208351879) (lf 3522869) (lf 11208351879) (lf 11208351879)) (node (lf 8633859947400709554314) (lf 6715389541134645952528) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 97926681115943860034904130) (lf 698140414741495816) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638241477) (lf 7305739396888977145876) (lf 15638241477) (lf 15638241477))) (node (node (lf 96216999387271) (lf 3178861) (lf 96216999387271) (lf 96216999387271)) (node (lf 62125695688721) (lf 864774696976515096) (lf 62125695688721) (lf 62125695688721)) (node (lf 12249052438445024641036) (lf 891797948437413910) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 62129856929839) (lf 9076843009546522525732) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 118207768879239) (lf 783715955829489692) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339772796951) (lf 105565196386356) (lf 31339772796951) (lf 31339772796951)) (node (lf 65426780905495) (lf 140751984590875) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523800631) (lf 9076680890955053170744) (lf 8523800631) (lf 8523800631))) (node (node (lf 6510092313) (lf 1144021519816441908) (lf 6510092313) (lf 6510092313)) (node (lf 1564851) (lf 8265060173910305767468) (lf 1564851) (lf 1564851)) (node (lf 1827019) (lf 7969885227341442498568) (lf 1827019) (lf 1827019)) (lf 141303419248833)))) (node (node (node (node (lf 1597575) (lf 3244301) (lf 1597575) (lf 1597575)) (node (lf 1026915284114751620) (lf 112163272949836) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12684992669) (lf 8265006135112823734324) (lf 12684992669) (lf 12684992669)) (node (lf 8523620447) (lf 6789149493632830849036) (lf 8523620447) (lf 8523620447))) (node (node (lf 684626317392527492) (lf 3227973) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 130304007577741) (lf 8855256889685120040976) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430036103) (lf 792718755963994124) (lf 14430036103) (lf 14430036103)) (node (lf 15638257831) (lf 1153029266813255702) (lf 15638257831) (lf 15638257831))) (node (node (lf 11879456911) (lf 3506553) (lf 11879456911) (lf 11879456911)) (node (lf 132503030833297) (lf 7895981168451274506268) (lf 132503030833297) (lf 132503030833297)) (node (lf 16040681615) (lf 140748495478820) (lf 16040681615) (lf 16040681615)) (node (lf 1974385) (lf 7969876236634862157862) (lf 1974385) (lf 1974385))) (node (node (lf 1677893641) (lf 13087719478) (lf 1677893641) (lf 1677893641)) (node (lf 135801968320663) (lf 123158187999296) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 8707502788712033533960) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852597337) (lf 8560262135479863541828) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 4630814725) (lf 3440925) (lf 4630814725) (lf 4630814725)) (node (lf 2617548809) (lf 684626313834856464) (lf 2617548809) (lf 2617548809)) (node (lf 1144019871287656622) (lf 918839882737614912) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 17248821465) (lf 8707908114877520871436) (lf 17248821465) (lf 17248821465))) (node (node (lf 42334217805837) (lf 3490125) (lf 42334217805837) (lf 42334217805837)) (node (lf 61026049777679) (lf 9372026932528314974224) (lf 61026049777679) (lf 61026049777679)) (node (lf 13490512069) (lf 747682759824424974) (lf 13490512069) (lf 13490512069)) (node (lf 131957033582820) (lf 7231916400593078714404) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 46732801155093) (lf 9664225296) (lf 46732801155093) (lf 46732801155093)) (node (lf 8929043885775664726162) (lf 918820091528314908) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16175079629) (lf 972874286937866288) (lf 16175079629) (lf 16175079629)) (node (lf 16175177961) (lf 8707691961886615994416) (lf 16175177961) (lf 16175177961))) (node (node (lf 119307280490633) (lf 15033172035) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362543157) (lf 16107044948) (lf 4362543157) (lf 4362543157)) (node (lf 6510288969) (lf 1153011673687425032) (lf 6510288969) (lf 6510288969)) (node (lf 140753864851676) (lf 1153049062452035672) (lf 140753864851676) (lf 140753864851676)))) (node (node (node (lf 4764803079) (lf 3457325) (lf 4764803079) (lf 4764803079)) (node (lf 7046832137) (lf 98965710602256) (lf 7046832137) (lf 7046832137)) (node (lf 1153027620096901296) (lf 9371954907919625748556) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1990851) (lf 7969669061156398088212) (lf 1990851) (lf 1990851))) (node (node (lf 6346382602072256233604) (lf 3539291) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8781505959783715618958) (lf 10201235480) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14564270217) (lf 891797948303196180) (lf 14564270217) (lf 14564270217)) (node (lf 110016382146554406048989228) (lf 9076626836764408348708) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 810731505810817156) (lf 10201096216) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916265447573) (lf 139649520484396) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327403610133) (lf 1062957274601717828) (lf 64327403610133) (lf 64327403610133)) (node (lf 16309182643) (lf 8707908134668730171440) (lf 16309182643) (lf 16309182643))) (node (node (lf 990878240020267148) (lf 1080958479508570156) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516157) (lf 8264952087519248678956) (lf 516157) (lf 516157)) (node (lf 761883) (lf 1153018270757289992) (lf 761883) (lf 761883)) (lf 1153061708849987774))) (node (node (node (lf 13356032135) (lf 3522871) (lf 13356032135) (lf 13356032135)) (node (lf 59926672416805) (lf 774698306382430224) (lf 59926672416805) (lf 59926672416805)) (node (lf 97926681115943859833552900) (lf 828747552714588168) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676901) (lf 9076626827968315326484) (lf 15906676901) (lf 15906676901))) (node (node (lf 11745222791) (lf 3285391) (lf 11745222791) (lf 11745222791)) (node (lf 35737416605713) (lf 1008889885857841176) (lf 35737416605713) (lf 35737416605713)) (node (lf 13758980293) (lf 1071941933532561430) (lf 13758980293) (lf 13758980293)) (node (lf 140203907735787) (lf 1153052357497307172) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 819738705199775878) (lf 900805692213452828) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 65424633258023) (lf 117659824472116) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441748167) (lf 1108013062084804712) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204310421687) (lf 9002902921859335503928) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1297089473536000016) (lf 1080971125167358006) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 1466523) (lf 1080958476085788716) (lf 1466523) (lf 1466523)) (node (lf 1663131) (lf 9076770936559321677832) (lf 1663131) (lf 1663131)) (lf 3195139)))) (node (node (node (node (lf 1335443) (lf 3211535) (lf 1335443) (lf 1335443)) (node (lf 3691372583) (lf 123156241842260) (lf 3691372583) (lf 3691372583)) (node (lf 4362592311) (lf 8265105214304626065460) (lf 4362592311) (lf 4362592311)) (node (lf 17114603743) (lf 8560117989505461846028) (lf 17114603743) (lf 17114603743))) (node (node (lf 900803498022609030) (lf 3162439) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 8707709976289488486564) (lf 8265006115321614434320) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729259987013) (lf 972862741059141644) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 1153040261929697302) (lf 16577781927) (lf 16577781927))) (node (node (lf 11879456905) (lf 3416479) (lf 11879456905) (lf 11879456905)) (node (lf 1080961229026328720) (lf 8264925057125391384604) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1843405) (lf 882796796832153638) (lf 1843405) (lf 1843405)) (node (lf 13577312605488510992432) (lf 1153030367398641702) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 48932092846101) (lf 13087801408) (lf 48932092846101) (lf 48932092846101)) (node (lf 9076626847213796245654) (lf 13422461000) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973401685) (lf 8707529810309797806088) (lf 5973401685) (lf 5973401685)) (node (lf 1693418338862825560) (lf 9076861041537218084932) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 13221568645) (lf 3277089) (lf 13221568645) (lf 13221568645)) (node (lf 7046832167) (lf 85771570872336) (lf 7046832167) (lf 7046832167)) (node (lf 106115691389105) (lf 8265105220901695832128) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892581) (lf 6789140487533087719438) (lf 1892581) (lf 1892581))) (node (node (lf 86321394720907) (lf 3424597) (lf 86321394720907) (lf 86321394720907)) (node (lf 97318524510375) (lf 7379400274593406222360) (lf 97318524510375) (lf 97318524510375)) (node (lf 15638012103) (lf 891797947900542990) (lf 15638012103) (lf 15638012103)) (node (lf 131957033566408) (lf 8707655926492527198244) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 83418980840614172431630340) (lf 783715955024183312) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64325255864341) (lf 8855446047466539712540) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101141137) (lf 1098975076504469552) (lf 15101141137) (lf 15101141137)) (node (lf 16175177905) (lf 7305793455477668479024) (lf 16175177905) (lf 16175177905))) (node (node (lf 972861642219094152) (lf 16107724912) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 532537) (lf 139652339056726) (lf 532537) (lf 532537)) (node (lf 123709622509769) (lf 8560036922513145774088) (lf 123709622509769) (lf 123709622509769)) (node (lf 134156258083004) (lf 1153056759033544792) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 2617434119) (lf 3440943) (lf 2617434119) (lf 2617434119)) (node (lf 1400875) (lf 112159850332176) (lf 1400875) (lf 1400875)) (node (lf 614467) (lf 1144037459110920276) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 7305649324896429572116) (lf 7047258181) (lf 7047258181))) (node (node (lf 7527046286980775231620) (lf 3440993) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 35737416622125) (lf 139648178307096) (lf 35737416622125) (lf 35737416622125)) (node (lf 7181279307) (lf 1071941933398343700) (lf 7181279307) (lf 7181279307)) (node (lf 16175177957) (lf 8560172045895129923620) (lf 16175177957) (lf 16175177957))) (node (node (lf 47832447000599) (lf 900827138058944536) (lf 47832447000599) (lf 47832447000599)) (node (lf 134702322458773) (lf 109962840309806) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632852) (lf 140750642962500) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852433461) (lf 9076861030542101807152) (lf 7852433461) (lf 7852433461))) (node (node (lf 1946361873) (lf 864786796906020910) (lf 1946361873) (lf 1946361873)) (node (lf 516139) (lf 7896071249239915102252) (lf 516139) (lf 516139)) (node (lf 778267) (lf 8560117987306438590472) (lf 778267) (lf 778267)) (lf 17249067233))) (node (node (node (lf 1677860873) (lf 3473723) (lf 1677860873) (lf 1677860873)) (node (lf 90671650296583557193433100) (lf 6715398548333900709904) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1026930679425286276) (lf 1044920334828765192) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892455) (lf 8560181044298291658772) (lf 1892455) (lf 1892455))) (node (node (lf 1140973581) (lf 3457393) (lf 1140973581) (lf 1140973581)) (node (lf 7583834161) (lf 98966515908636) (lf 7583834161) (lf 7583834161)) (node (lf 15906480325) (lf 747687706351681572) (lf 15906480325) (lf 15906480325)) (node (lf 16175194343) (lf 7969786164642314584102) (lf 16175194343) (lf 16175194343))) (node (node (lf 963870386017198214) (lf 1080971123422527516) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 101717107957927) (lf 105565330604086) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804653084887) (lf 1108015258624950299) (lf 135804653084887) (lf 135804653084887)) (node (lf 140204310192311) (lf 1153040264211398712) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1368227) (lf 105558753960000) (lf 1368227) (lf 1368227)) (node (lf 4362575917) (lf 9371954890327439704108) (lf 4362575917) (lf 4362575917)) (node (lf 6510321741) (lf 1153049057083326472) (lf 6510321741) (lf 6510321741)) (lf 3326211))))))
set_option maxRecDepth 524288 in
private def p35184 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x118c022912086af0d5c1a683faa2531b0436b438787020e1c87d50db8d2a119426190daa24f0b1482851258a9e1642891c64d0c9e008a890c50508f944463379110a23f1a2437a511d8d12121a88dc05721fd44663a883fa91d71ce435b439587220e541fd463d923a23ac31e508ba116021a88bc35d0ecd1d864508760a22b19ac35b51138d8a1baa888c4b90d69443e1c5822ea203118c880510d8e6a1ada885c66f0d75442613683faa117422c44a5107805a4212880c0492201441634b9056a20707fc1175101899e11fa87fc45d0d1a15a424450fd8376027a7f3c007002e3f9a87dc29505160fea87cc007002643de1ae8156a1eb1e1c3c4869909e9160632887148af716042bd85f8a10b116c332855308e9165623284bb2109164e2c985ed0b2943ce3a686790cb543c62aa8474a1d7116c030849f0ade43a48758164a1df19e484350ed88c63f9a0b1c45d0912058c875c3e9114943a6346856f0911439e0d8806701390e8634e806b09310e7e1cf83ef0741439601c81112161438e02c8162a1c319b435d50df9216208286ec6570c96436e2c28498a1b3002c003817687d323dc418436b89b6027a1b3c36b07d20d9a86bc621091a1632812c0772049435631287010fa540c621a9030a1a7132c33786b482ff179421987d682f705fc009817aa1a307f40218212a19f04940a850cd803203147f450cb89ae18e242bc90110ad216e448885aa19319f410d50c78d8a1c52862c38707020fea860d0c115b9430e4aa81eb133543060f58b98a17f10c41cc50bd824a05e285dc63f2173190438a50b7959607b45b350b5824a055a859c0a501f142c605280da8f171d343b347878f0e192c3c550af95ba42b60f68bc0a1572c3c0ef8adca143419485050a9925a22061f288911101429e1be892710e7244c4394aed8ee21db457650a58d321f2c3c250a388c619e424050a195b6077c586509fa13a427c0f88ad0a13f2b6c84ec1ed03d62e5a84dc29f054e099c06c41db8392076a84cd09903d6079455c509995a2077c5815097814a036282fc1cd0392036282ed05d20bd425610082670045424e642878f18f92426216844c9087005432d47618d1e121e22e848688f3118c23c46678cce08243b0884311ee2422848c32d07f5423e0ff869b0cb54236095857b0aa1422e48e880c913f227c48d880a9243248449188baa113099416748bf922622fa843c46309a2421601f847ea1071d5c2fc50818cb61d4c2fc507f8d221ada488c4210879200e4018910a0fb0ba410f8f0088e7116c239507b9236227a83ccafd03c62b2a83bc067013141d668582331a49332e6658c6f030a31b2665c197031a332a839c6910d693b761258edca0e30744560506f8336155457b40e18e9e17e206ec0dd00120382836c6230efe1f5a834c7a90eda1f0a2eac42f0c3e1f9c3eb8699081e18243de86c502b513d630f906889e313c42ea84f4a0d717f42d6862aa0d31f9c833c42f0fb141960f681e71571115e30687bc82b71eec3de874d0ce6196a0aac1550016056a22ac1fd007a19ec1ad82188143115c1f38454813f0284003809ea0c7019c04f47f9809211ea3fbc0050ff21fda27cc0a909f2036a830cfdf11b54036183900ca0bf3d3479a87951eb5417682e8f330f263d4a82ec79d0f223cea82dc4350fb541663378478a0af07fc82b503988ca40e282bc389045d415621987d4a0a71d1425f86bca0a307fc34b822ca09f19b435b504d871a1e22825c33507f5412623284bf0d2a1262791cf231e421e547954f238f3a1e4c7915047865a0e6a821c4632085411623181fd0096008a821c4810a3a11fa414c91d105123d648d88f4a0831424286c50d0b1217e2663ccc70bf140fe33e804b08f9226e46c889aa07b1d14191503b8e9a1e2281cc585097a1262423c12707f520064008846815b073405642c385860afc1fd48d191ee234281bc5110a1e0b5281ac69f045d08c60ff8230a06704940bb483b8c1620ea80fc1c9203d40c631287130fb140be0ff86a1046140b62068452a057225c40bc90b102d40a62078452a03b072480e486f913220ae47b882a901320244375027923a2252812c6a1045d231e49188c6a0470a0446e8853923e214a465c8e51195408640188c8a02f072480b501f8c1e407620681daa0371834283501988162fa2467c895123a233a06ac60f01a920de4348913106d405e308841b03b5405635582071d7923fe47f8720a02724844918864a0230994168500f8d261ad235fc63f0f091af635e863f0d7d23fe490892311f1201640288fea01b102c226500b87963f72804c3a3200f0fd416c4ff18402080c1fd4be984ca0a8a552cff1154a0bdc5f4500588321ba43df50038d561c8a800c1bf069a070a41ac91f10693ffe4438867923e219a7fec46708d217e27fdc59f0a92157a7fcc5490ae93fde1a58ff29feb0cb47f9c26508220fea7f8c2f9060629ca7f7cb0515a62dc47f6c413029607627f5c1e514b93fa60ed81d70826055a7f3c67908fd23a6496843d111f202444747f58fea23a431e4fe59252218648088609fc723e442ec92310b93f8609280229fbf248c4904fdd881211327edc411053d3f661ef828481ab072406a883b882e076a403c80710753f5e3288641083618440ec87bf02961d9a0ecc1c903b13f5636683f90bf1) (ReplayFast.packedGroup 6 0x44c0328d8123d23bcc01e91eb1f82090c79782a7058a18fc114821704320cb4147828907f610ac2938322a3d713648f24141828222628f2c11300ca027c04d8025007a00ec01c8ef31d1238e433491e523ce3e2c8f4c24f046a3f048938f2ea3cf06ec8318fb91d461554480886f08e947960328113013600f4779809f23ca3f048938f2f046a3e2c0dd8fb923b312748ec51e5849e12a47c581bb1f71050641581d10281439601f84d3013511c601a855508e211d4274866921ca0a4477951e38982026a8f0c065012d477e16280f8a3af029401c811300ca475c04b8ef30522434406d80d723bb052c20991db8c1e07628ebc065022608e48eb51d98a223eaa8ebcf2f058a42ca8eac79d036a3e2a8e9cfb90472090c8e8cef31f161154834c7971f990b3635080f304590626166906882c3048c0c48160a04b018481251cf879211328e6c3fb23870a3436491c2a263017488e82af2261472e196836090631a7c116416784da196a074c0e91062059a8e4c1b702a5471e76887af1da91e4e3c98eb4a38b1b2c8e1c0a704dd03a602c80e8a3831e7475a51bf8f2e3b0a815c661014600cc13d80bd205611ca8dec6910cd61c9e39386b6955b16942d78aaca377048c87151b98cda41fa8dbc56b0246058a8dac56b14c546ce397907ea3630aa418f51af8d2644528d6c1910ad628e28d5c43307f51cce2258733064546a62258324a34f10b422851a58b72169451c51a38cca11d28d0c1ef1745467e34986baa33b10340ec519b806a42128ccc0390135465e39586b4a32b01a404d51498d264522879d0f31d9e3a9c11f8eb4a32701a4874519187662e028c7c7430d794636035891aa31719bc23f44e389c602b28c3cd070bf1460e1f48004a01310c4804515b835e027289ac67508f944b605f8022a2531fbc05050f78c16075a879d0f30486095475250f39d7a08ec75650e9858e41a634d822c9fd3090c77447938f263b1209dc13b124720ac002491f8cd61ad248ec6a10931246e34a84989227062c896416380c2058a333c1f90ccd241e0e48fe89203066c89a48f788c6462a476c039230d23ae0dc90f691cb1a448ad48e38e3244a246cc66b11d5235e23190f291a7117487445d58baa13d2461c61920d108260fc820883a7071c0e9446f88b611ba238c45b08e111de22d8476844307ec110448988ba12223e2c7a90f891f1e3d487c68f871ea43e1448b88ba122a3e4c7a90f912246254918290ef224443b483d912220f245bc8e511c522d647288c2915b239445b488391ca22b23ffc8830ffd20464418810904b2364412481b91b2206a458c901116922ae48088aa909f24044274869922621a2426c913109921f648f887c8ffb247c3fe487f923e22c2361c9230d8521c64918870907f23dc41f4815923a20523f9c91b0fe51d2e483874a8d8723b436145e391ae178a43ec8d30bc50f9643e83e490f721fc1f247fd90f60f92002c7fd00091fee3fd80048fe71fcc00247ff8ffe001288ec05d223943e60dc90f8a1bb01d486e436b83760daa1d0c4650741446e252911aa19307f4864508d88d242323fcc4630ff14036216900ca0b3118c82c505780e6415a81cc075207120ee0e4883a825b072c096426f840209ba116c1ff045908ae0ff822a83ab07240ea41d78392075a0eec1c903b9086e0fe821a843307f410c421583fa085210bc1fd042d08a60ff822888f7118c23d448188c6120224cc46509310cde10183368aa311a42a8421383fa084a23ec46308f940d60399034a2c718948b1515f8d3a457a882c0732209449e0379126a0db10cc836502f80ee40ba81fc463207d40163069004a317140423e51898046193411651878232025a831c1af20c50a9e03481ff058a08b2150c2a107d60a9a2cac6790b29461609781c0906320c447b8822a1e312a48785183806a43c28c0c4c508ca160c1d051218cea44827fac4311fe945fe034910ea2fb0dfc1fd40bb83a202ea3c1c6990f0540d60ff8397206945ee3fb88a0a2f317cc2cb51778c4216428bac2a901cd45ce1c48073206545c60ff838b0d3e08aa117c1ff045e08b41bf82c2a19b183c866510f83fe443a8b7c8dd117b247c45e50f188b6197c878502588ba40928b6c1290bf145ae2ac847588b611d28b4c41507f51e0e3e58782a2cb07fc8b2516781ea008a812c56b091123560ff838b204923262b885e31192244c46a516587124092887c69f221d458e389905aa2c3048c0c58164a2ab06d48aa50db80ea436a8afc46500ea162c24c515d893643828adc72f0d71456627085f8a2af039c40ec91b103944a613d866109d644a28aac03b0139440633791008007000c0b0515381e6027a8a8c49b0d7521e6491887907c920860c88820a29f10bc3f28452a29b048c0c58555006a04fa8a5c6490d6d45263a68782a28f106c0ec5145a262447289fd13f010d450e33586c50e4e1baa8a0c36d02c144fe4088883114e121622e8484a27b07fc812513b8076025a89cc66d226f1cac83f51358066048c2aa81d10279242e00180e49043017422e856b0912058c451800312162084072447f88c611fa899c4872263039c86f88a2a25f19b444ac6930d6d1bee35b865b04da1bec16a4761912a24740318760a217134c885512d806a1554091847502ca224c416c91b105944ae1c6817ca243)) (q (ReplayFast.packedGroup 6 0xb2e03380351ebe360402f8ef3007a24047c5825504760dba02fc24b0466091c7e08f2f220a3e2a002c0051c7200e402f8fab00d604ec4148fc085330a64109413b82763ee202fcea300be39540028e3900723ee4165882b232a3cba415c56b00b200e401a8f5f0d1e08fc7e0882b114a0fa411d8f8b013e060c0da91bb1d1120ae2b58489093a1fee7cf866f11ed0b2e01a8f5f09b23f04165823f1e5d0b2e24d8ea30ad6395402c84d91f821a0c24488a1204e01a42668f9f11223a243fd809680bf001471c80391d463ee401a8f5f00ca026c04b849b05963cbc02f882b1f5615ac34784891142409c11d8f8b036a3a24119813b1de63f0422a84d31f9a466c7cf482b806a3d7c263823f1f810b2e03280051c7200e404d882b00ca06247e580051c7200e404d849b014a3a8c7dc80351b0201842b5868909122284813813b1f82134c3b086971f3e3bcc1168669006e11cc16584e901b6425c20b829e827b1a448cb40059f72001472a813d00ca02bc01a8f5f013600fc01e8f9f1de60a8413a91d9021a29ca415c4c11f5504f67dc84d91f8204ee01a8f5f04aa092c8e8400582763a8c7dc813d012602343fd8e89024600bc00247fb806a3d7c6c081b51f16091c12a823b1de60dbe7e087611e5d00160468183006a3d7c08080a300b202bc1b78e8903a224cc49b8a3f000a43dc1f48a6514c2166c87147618d2e19c432ed103045a08647fa821686df060c02c80351ebe06d47c58933126e095411d87f71f823cbc41786972282440a09ec13b006a3d7c0808ea31f7213047d58593235904ee01a8f5f020202bc7518fb9027604f42c9806b013200f401d8ef305423a2413a818b146104f652e85bb0b5228e209dc0351ebe0404057813b1d1200ec0da8f8b0876296c09e827988161134139c3f1054504f601a8f5f02023a8c21d8a5b027a3bcc6bf8d8314a609e4139836f2016084a1b7c41d085a10ac2178a5514b229a4157836f21521f1209ec101015e081413a82a114a504ee0c180351ebe04040518ea300b202bc091802f230a074409d8ef3054207e413a893d0172205c3fd413b9d46048c7dc803d08aa026c7e6806b0aae3eac2c9813d08ba15ac4a58922806b00d479780690cba047c3b08f9f02763ee4254849d1f8211c68298faa827711c472a865d093600d47978069023e026c01c8e39014600f477981f90ec23e7c22d809f030600944158e8921fa06c47c58ea3067a074402c8123027519768728e3908e2395408f865d1f72135c07f8a5c8cbb00d47978069023e1d847cf882b1d12439471c802f08e239548c98fcb20c63eac88e88a1204e155487884751f82197434b917b89b21d1435c50e588e2395401a8f2f23263f2c8318fab223a2284813806910563a2401c81190136136426b84cd1f823ee44488f9ea10f19f410b5063806a3cbc03490631c7200e408c91e2a0c700d4797913d06da01a44158e8908e23954051802f023e130448e809b013e159c01f803d030605c47cf8ef31d46116c0fc80590246460c0b24035823e00d255fc03f08f500d655f8fc109b200d202dc291042d00d601a80670136418c01e8f8b046a3bca01acabf1f8200d44158e891d46016c7d5806b098e439404f809b1f3e009401e80391de638e433491e723a9016e4158e8900b63ee40c58123006a1a3c2b58162957f016c8e941618246028c01781609203019c0d7809682c311748bd902480b7135c01a882b1d12016c08c81611f1606ec4808fc1157e061475190e7007a08e47794abf9d1238e40e88abf04720754779841708261ffe01e821282c324041218fc080b700d410e90fd1f16027c0d88ea3073e0dc45c04035806a475c779403590563a248438f9f006a116c24d811f0ffe43f47c584711caa016c0fd803d0136439c0358ea31f56048c1b8849f02c23f0441786710fee085c05182911c71421e3ff91d71de619f484351d78936047c3ff90fd23ab08d47c547ff823e126c7dc87ff1f82128c2548fab1f3e01ac01f809a8fff3ee408f849b08e2395402d81fb10563a243a287ff1f3e12742aa8fab00d61a5404d86b9007a00e43368ef31c723f341a080a312263a8c831836701fe2a22489c03508b6048c491914c8fff1d1408f849b08e2395402d81fb10563a2401f866f21ca23dc35c806b00ce38e433f8fab1d46028c017845d024615ac3ff88a7091524068c78fd09057047c4158fb9036e027c41584d71f7120ae01d882b1d46019c0d4811f012d20ae0ae85990076047c4158fab0b2615ac4808fc109b2465404f8f2f036a3e2c1cf8371170d24064158fab0ad616640ae85930322475456c482b823e00ec03591e29053131c04d447180ca044c2388f9f0ec300fc266809a88e3044c03291e5093647a47c589131e5e1d8404b81b5037606bc7448fb91d4611c44508829113220ac4808e3923ae3f042638fab0d1e4092414d1e91f1601940898761012e06d474481bb1f7222448f58fc088e347a47c5806502261d8404b81af1d4606ec7dc81b51d12479424d9027105211c44808e388ec3244c79791e50936009401e803b1de63a2433482391f82136c2638fb91f5615543b08474922747a47c591e50936044c0329127054e0b147e086a10452197c7d5836d07123a8c4898097001203e2489c06108b606d40dd8e891f7215ac48951e9a3ca) (q (ReplayFast.packedGroup 6 0x154164808690431a5426186ba8ff700147008187033a3a8c86d8fb88593202c40e82c9070b144472a42c9800a380402a80a3056e039a147c0051c02449c8288e550552014405180fd228a3eac147808722ae202a147c0051c020e140028e01220a436c7c581a71f71064e012800700120014700824504b2095c1288f2f1f163d7c779804b008e010c7cf8e891c7212b40c98fab00ae0a3c751838904520aa41628e55014603f48a2428f800a38040c382991caa0b1408b80f88327197c0028e01095a094477982571ebe09647c582451e5e36043fd91650d423954751822f00a203f40c3828f06aa021c10a880d0cf6409c8b58fcc80073f2c0028e011b02000c71c819305923bcc2388fc1048a096412b84a71e5e3e2c7af882b1f5511c61648ef30ce2126c0028e0108e23d7c11e8f2f0ec31a5c35d447189360c6e3a286bc859300147008251046e09247e08f2f1ebe1a5c23880051c0212847cf874521a5064e0028e0105920c6c7e081931de608dc1268f2f1f1644141c2c18d1d45064e0028e011b0219c410c82170822064c75187611e5e090411e8f8b1ebe0a241c2476180e61d821c2c1931d46060c6c0834b07f610fc1c283d2832700147008193030e3e2c1ac8e888637001470082c900fe060c0138d81048a096412b82511e5e3e2c7af8ef30636004c03b807300de3eac7518e55030e028c88e8e8911420d6440a821302a209c40e780b886372094117863f0432085c1a5828905860fec1c182288593001470080271b020c6c7d582c91caa014407e8087101620744108fc1048a096412b82511e5e3e2c7af8ef3105701dc350822f104b0a3c1aa82129043001470080fd014601444108ef3046e3cbc03b917520a1208634a80051c02360433884bf0d721d147af823d1e5e01dc3b042c98ff60b247e047fb80e20014700824504ae3cbc7af82c50d671a84116431b800a38046c082991caa0b247e0824504b2095c1288f2f1f163d7c779806f058a08a4116837f070618fc182c219042e0d54165c28907f50b260028e011b020b2c7af8117224e3cbc11b82411de63e2c3388219042e0a3c144834b07f60b2421f903c859700147008d81047a09247978ef300de1d8214cc02701fa088202fc035090d000e7e580051c02360402f8ef304a208dc124824d00563f047978f5f1f16449c88286971caa3a8c0018295045e01dc7d582990596040c1104299800a380424d84a10ff50886028822080070014700805f1de608dc79782491ebe09447e091271caa09347c591051d4600ac0018103031a04740028e0104a23f043378f9f049a3e2c1248f5f046e3cbc5178a53040e295c1e583c7064a44f43598fab09422972001c0051c02449c72a8051220a3a8c34b8103031a0c14154829922060db4001880b22a2021a182d1051d460014700818d224e395408186970456047418d83c9145d0b2e002818d1c010a667e591271caa01dc7d58689220a3a8c34b82a9000a38043a286b9093613547dc81031041017e0028e0105963e2c02f8f2f048a08f414c42cb800a3804129825905333d7c7e082911201017e0028e011b02017c7af82571f8219c434b86b70a4e1aea02fc05f0522085c868863f0c820d2c11782c3002208ac137838307f5088688e8035913e021a002c00509ae00d202fc355053100d601a800505963e2c0dd811b013d00d602f8ea31c7200141658f8b037600d47af84d7013e03ec08a8e5501460164415800700d601a47d58f2f05561a3c0728825046608fc42488631de63f0411086710d7a0db410b871707a609c421c8304905700141658f8b0376135c04f81151caa03ec02f8ea31c7200d47af9155013a3a2401e818500623bca02fc00509ae001401a8f5f21ce00f402f8ef2903306c483b42cb806a3d7c16582471de50b2e16580351ebe3604499823b1e5d0b2e7e0803504aa3d7a0f9c67b043104b61968431073900166c08fb903e63bcc01e800500d604b47e082cb1e5e44f440c86a1045a3fd44174819825a3f040f98ef3007a3ee440c8218859704b48e98fc0827710445f4412d800a07cc7798671098e1a5435d403382d604b2002c13b00663eac0f98ef3000a3ee4165849d1f3e148c81f42cb9b0207cc77989331e5e00f433882190066001401a8f5f129639540328111013a20ac71c82cb082200cc7d581f31de63ee41ac81af1d120754751859303a215ac59a494b9f5636040f98ef312663cbc347803d0066001407d8fb9006a3d7c155882104763a8c7c5893d80ce456a499c03d00d21d82480c671042d0b2e0f98ef3007a3ee410b86710cf641a47e040339f5607cc779803d000a3ee424d80950596045408d84d91caa38e47e080a3006620be10b88198cf641a2019c6831f3e38e401981f31de600f400280fb1f7209c440c82190cf63f348428893112e41ec40b902501723a8c0e781d1219e3a2240cce391f3e07cc7798fb9006a1044417845506b23f3474481d50ab22062417cf5f04aa3e2a415c23b1f1520660cd90708597134c09dc13b1f8107ce0028115006a3d7c0f9805f1d4507ce72a8205000a03ec7dc80351ebe046c71c82a104ea06440188e89159206d41238f8a8063028c13a803100b2074405c88131032207441f80e505ca07ca001c059103a20b400180e4800b0b2c00248298aaa11d21b7c067012d) (ReplayFast.packedGroup 6 0x1af435591aca407109c1d283cb23da2dc28fdcb8f070e2c148788ba724762e8c0f18ad303ce297418987170c2e102c8e78b81084e1dbc3e3892710e624943d481c7089a402c1d28b710d7a101419486ab0ffa0dec8fd825f043a480a8e7c42b239d48ee8788ba7070e2c145c7840b0fda48243048ba50f7a1eec367875b24762e042158fb908a62b4c18981df14b948ee86d8b5f0de645ac3b787c5124e24a4401880524760e948f4523b81420b6c390520381e60b3a8fdcb5f05d2087c7ad91711e0146b61b6821f07663c2c90b8f82a1e30e1c5828b8f081610bc8d68ba321e21f9c30f831506260c1c22887d7174a29745af917103be2b4c7dc8b810d7a47ea8d6cb8f085e0e1c582840b03ce29741899202870f2e3c30891ad15a6102c81e8a5d03da2e8c29583870fda2e9c86d8b5f174a1bcc205903d14ba0bbc0ec91f50f7a1eec0508f630dba1b9c1ae87150c961d9a8c6d1970e42176c8c688faa35b03548d690170c22032c920923b23ee2e9c8d6861124822e8c30b840b1f72436c8fa87bd0f762e048b580a10dc61d6c1d28ba50d564852920c7ed23b148fe3558724a47b3f7c91cc617210946b68d680d5081618440ec81b9247202843f6923b8fd6151291cc0d508160c548fa87ed0a8948de18a914ea46b22dc2af85d90c5546b620591aca46715242cf876d0abe24843e352138c12106430f87df08661ef43eb87d90dba484a918c4192411489e0649226a45f099418480f30e2610d416a522d876e0bfc21e522b877e10f2914c6f30f91489e060802281db03b40565225865a0d92911c67508fd48861a3921f9012231290ec6ab0f4948663059218a437187c3ef8638a43320ec0ec80410186050c01152098c12482290bc69b045548563b787c721ca1e82902c4172409484e34c815aa42322d448b520f846e3c02906c8c510120d2241ec83d1189482e4478918a4131fa48e952078eda1f1a902c60b2079480e3f08452a403032c0ea82a3053a05248fe51ff853a47f633b8218a3f71aac10f8f2c870f102c87881c91f96182c1c381d8a3f31aac1808724a3ef10bc20587e108a647d680b8611052e1ef286dc40b060e436a8f9c0cb202d47c63af87a2a3df087c1bd51ed86521dbc10f837b10e6249c84251eb8c36170431c51e98d561e828f3c06f004547963799196a3c7170424b816f0b2547568ea860b0816076405081b923b14756305840b23aa3f2a8ecc61d0c71475e1dd875f0d563e128eac29723350e1e205842f0c3e1f9c87d87d708a21d54093834d070e0cda8e9c6e30f7947468739084a377033c15151b38fda02828d6c6112079468e40186ab0f4d466e3f687bca32f23fc3e451958fda114a8c6c87f09e5461656981eb14b9460e5828b8f03c22b4a43dc329043e21ec43082b8a2d710a45af5169971e456e20790e2a2af03843b35141815e0a82878c42f0fce114a873c7a321cb200c49350e3861a436e2168452a19f182c8ce50bd8ee61f1a842c42720ef1dbc3e35071865221e2834c4030c0602dc831c13903a5414e34b822a9197232c49550498cf6085281ec0cb03b53f7621583c51fb93f8602382129fa32d5405b8b0e9f9b19c410a4fcb8c1640727e0c60b03b53ee621583c908a13eae218917d05b13e7e0d490bc9f1700f410b4f5f898e46320d6c125035a01040ab4f2f80da3f82779c767065a45a2751c127066d0c1618283fa9d1315648d1418980de062271cc6510ecd380601484ab10510b2e0218216800b110c1fd4003800a38041658f2f000609147e04003800a38041658f2f000608dc7794d838e5a434a261c4c30d79000e00186711b0646cc7af4d83800a3804165823d1e5d1cbe023882e8597360c7e0872f000a38041658f5f000638e41248ef29cab1d4419b4e398ce241fa6c1c0051c020b2c12b8f5e9aff19f40258480904b10ac805472f85963d7c001872f1f821cac7e8472f800a095c70046cb866e190c10c42cb80061a6c0028e011b020b1c116822b0022001c165872f1f8209641288f8b1de60e0c1bf882507f60a24182c6cb04dd0b2e00182c70d3608ac0028e01060a190438a862508661f5c1658fc10ce23bcc1268f8b0e662cd629486bc8597000c163869b045a001c11580051c02360412c82511f163bcc1bf844b104a0b2c18e430580060b1c34d822d000e08ac0028e011b022cd47e0825904a23e2c779838306fe0c1259ad07f000528e632886410ecd0a5616282949297132423f4933808e0d7c0f948f786b6086244fc67d009611fa2bec5090aef15f42bb85f8909319bc265884890c701248764849808a23da417c67110570d6410c468b8cda1ad2238c4cb0d710e1634a86b885930cb41ce4295822e0c7a0c9c49b0d79017e26786ba80073f2c0028e011b02000c00381931f8211c402f8e3900863bcc11b8249049a3cbc7af8f8b0d2e08bc2228295023a1d14192428f8d2e19c435d405f83263f040128007000a380402f8f5f047a094c124810b1e5e3e2c7798697220a011c33891031d463a241b68053030e048c043880b105a05942b390491f5615ac7dc84d50d75017e0c98fc1004a001c0028e01051e3cbc11b8ef3008e3a241c2828f1e5e0b247d5868b000a380402a87450ff63ee40ce805e8ff7135435e4385800a042470042c9800a380416480fd07090b263fd80051c02)))) (q (q (ReplayFast.packedGroup 6 0x18948334a5d88060ca41d482070686493414349a18cee0852435c4f30bb618aa1a2c3e306890e1e37987c4826b0e1c5a58135080e2c142018b710c223fac5c7840f03b221ac5d287eb0f7a1eec1ae873f014121ae1c38b4b026a101c582840316e218447f58b8f081e07640a58b9f1fde1c5c17a89a1174616c443585cf0d7a49724d0c40f0fda1eec1ae91a7134121ae1c38b4b026a101c58284030c223fbc80b81ed023a297209acfeb171e103c1c38b4b026a183443587ed0fd61f845d18ba5174e45a430b8ad317022dc47f783cb03ce461452e86bd0d5646441868b5f22d61bcc3e48929100a1c8a8c8cfdd23223cd25c0c1351fd62e3c43587ed174645a4569860d070e2e02904c5fd24b5461616d82e3089a10b45af4b8186721fac5d287e1081e2d2c35e82f507761aac1038b811d9e41de10a867b0cee1efa5c0cba708960f2475e8b81042a1dbc321863f0f0a3d6a435c1351fd62e3c20783871696115c37086e5174a21ac5d1916915a641dc5d3842f08a20f2c35e821516e21aac1038ef0a0ef3fac5c7840f026a21ac5d1916915a63ee45c0860d0f761d6c3b7842720ee249c4018b9f0b5e46443d151699fd62e3c0f181ed160a29744d2c0cd203d21ae09a8feb171e103c22b86e10c1a1b3c1c3886b070e26865d28b4b16be0b8c35e86ab1eba14b418f486b971e2e9420787bb0eb62d2c8b4842d14ba114435e86ab10d6219c9048ad3013e01fc6ff486b91f647e209acfeb070e2d2c5ce8135124a243c92c8ba3171e1fb420786090f761d6c5ce924b134226942ea8ba7230a21ac5cf5183885a0c3c229486ba4c22e04213876f10d6460c229486ba4c22e043b7842710d611448c1c42d16be1f14379918290d70b6c9308b810ede0e9493183cb24122dc4435820710ae0a1a931cad30b6a1e8a930c42b1f72114c2288ad305b60e941e28b71026e081c92fc287249a0d2292cc13511ba17fc5cf9259174e185c92dc5af0c5549667f58b8f081e1f84217845305b611445cf83871696461492c83cb16e21d7c103920910d621b442b8807050e41a43678b050c221ef292ccb9f0b5e3fac5c7840f0fc210bc22884530c4e0e1c5a58ad30b9e078c0f68b0514ba184480b81d906321eec1ae86bd21a22e945b882070d563ba283bc61720ed04d61c38b4b230a3fac5c7883510a604d43f687eb174a1b545d08b5f24b63fac5c78ba51746103c1c38b4b173e16bc92c875f160a2dc430881d91fde052c0f685cf14ba0c3435e82f524bb1aac7a6525b870e2d2c8c288bd026a3fac5c787ed174617fc3f58ba50daa21fc27985e110a62e845af8835081e2e7c903812f24b22c1430881d8a4b33fac5c7842d070e2d2c0f381e320d229745698b7124a70c3480552078b5e157a5d0c26105c60a1209ac8671fd62e3c2078387169604d436786d50f7a1ee45d286090c221d6c5d18b0503ce078c52e8ad306324824050413590a620d41c38b4b230a3fac5c7840f240e04d43dd86090c222e8c5828b9f03c641a456983cb16e104d61c38b4b1fd62e3c2078853230a481c433875b24122b4c09a86090c222e8c0f18b04826b0e1c5a591851fd62e3c207813517422e8a8c2c0af016e405c5824ba18eb6219c4298feb171e0e1c5a59207074a482456981e3160a0764097835d230a2dc209ac75b10ce214c41a840f0fda492c5d08b05016e181c0e9920724122b4c09a8b9ea4130e947dc83cb17022dc419482070689481e050845105b610b490482849743103c92587ed0eb622f443f901703b202bc0978b9f0c06481c2af85990b3e18e430d8ba0a40f180c2f084f2a30b46841a382db0652114c2158b809fd70e1c903918514ba3fac0c181f1160a2e8c3058fef0772494a92bc41b0f7922e644788b8a4a72d2c52e82f724aa494c28f8b9ca4ab02bc80b52538c16106c0ec812f173e492c928c75f2489492e36786d50f7a1fa45d2524587fe4942903c38716960ffc90381830a5a2e8c0f48b05173e16bc308841b202e3fbc0ec80af019a0ee43af812f173a49149259251a342221c21e83df07ba493e1428347249b21a442a51a190a6219c8d0524b8bfa0ffc36786d50f7a2e943ee8ba70846185c21e888d248f22dc315524585f214bc5d2523b825e1572904c26116bd15d62a4859f0ae9481e56981ef2489468614283e3068d460e2958ba4870f0e1c21c92072306461456992052341481e1c389a51342060c903924714ba3fac0f88b051746105c3059219173e3fbc1fe8a5d074a482491d8ba5060610f4444875f10061aac3d387a10b3e1da48f18ba0a48f491c1c3524990122462903c387240e491e8f98b0503d249162968ba281db139c076520788320e1c9038ba5030626944d08a5d1fd60c0c0f88b051746182c90c8b9f1fde07641fe83b90ebe04bc91d843d110a221c7ef885d10ce0d1c1f1832706522e04909816d174e490c5af86f305721f1410e8769073d490e11190bea47726944d08423083e2e9c9098b80a40f0e1c20c9209174607a40f88b0523e62972901c42323f7186490350f18eda108c3e34387a1e22e9c5c7840b070e2c1491d8ba303c62b4c0f38a5d0626473c5c0861723f62e94920920316be1fac87152418fd602828fdd23b174643c45d38b8f08160e1c58281e315a6079c52e8313239e2e0430b871723f610b45af86f32406) (ReplayFast.packedGroup 6 0x17d40258d0b0dea340a23bc3f907e6261416885eb0be217dc2fa8fd5055e003400783f708ee1b5c23590510496091c63f8c770deb1a5c337910f0cb61d6426590e08daf11dc63483ed07f20a8c1578985194a1c6436082a918f2238c47788f5223e4aea23bc3f907e6261416a80f3055e00f466385eb0bee00fc28383ed07f20a8c1f9898505a232940e485f10bea11dc8288c9b0496091c6aa8d4522fe44141b58d5d19da354c2c8856d162e2fb40598a7888ef0fe41f98985055e00f466385eb0bee00fc283803b0e321b0416882a9004a0fb415185f10bea11dc64888e311de23d437a8689206e461a23bc71907da0fdc125824708ee13ac6508c8d09b21a5c870867f994e0da42ac834117a511de33086c103922c5436b88ef11e223cc47a889b10021bd423b82090cfe1a1c09c910319a60e2c6714ca58bee07242f58ca5190609ec01f803b0a0e356466f84eb1abd4aee1fc83f3206e31ea828d051009600fc638505198f200f46824cb7871243624e9c5111aa126164c289d3196e414295ccd050942341a828cc71226e095c11686971a1532de4e98985226e0924125822d0d2e31fa656c1d11481274e4c289d31922092c1198ca120a232524ecc1cd1959274e2f585f7055e00fc28383ed07f20a8c4c28cb7198e00fc38c89d313b234124e9c03f049608cc4e984eb1aaa414468f49d38e32274a65bcd11049608cc65b51898392357a4c2c2af07da0fe415185f7039607242f581cd208a011c28389851ab2329466f84eb04f6357e0e88b14996f34a48288d72930b17ac2fb81cd0396411428382af007a0fb41fc82a3130a31a411e8c95045a1a5c12b8ca0930b1c6413d898513b313ac4e9cbcb17e20b9c2978a74930b31e411e8d1f045a1a5c12b8d5488e3160c1ce42af87da0fe415192b708e20fb41fc82a303960fcc0e692bb1abe331c15782d103fe261401149c984923202157ccc7039607344e482af13a635ec1568d2713af07fc8c449d39392274c27589d70bee072c2f881cd196e07fc01184650a35275e0e581cd01f214bc29489d90046191c4eb847d2571276623189d925731c646ac42af9392072c0e68ca3194a1c6415682af192a322c0ff80f9004614bc4ec4cc7998e4ae46514d5fa57611c41f683f9054617dc0e583f30bd607342838463004607fc168871d196e27246638d5f1945331e13a827b1a1932de65b82af055634a265bc5f70be217ac2fa8cb7055a331a38ec1cd0e394aee23883ed07f20a8c2fb81cb07e617ac0e68d3b192e34f468092bf04fa141c231802303fe0b4468d89c9056e32e438ec52301f111c61f683f9054617dc0e585eb039a1c7469d8c972576340495f850708c6008c0ff8d1b0c9e191c11c8d390e5a11c295fcd0104fa072c0e689d309d634cc231802303fe191c68d847d099a4af611b8c74a5770fb41fc82a3256d357e64a8c8b19220aac13b89c88e3b0fb41fc82a31abe14541f9871d059e1c740e581cd257609ec4e482e9256e41d495e80230e5a275a95ec72d13b14ade0e581cd256d4aee64a8233047e32444808ca0a56f085c0fe86450045274e0e581cd13a627540115137a26e08cc1248c72a26f33f411e8c70a0eb41d4125823f19f9357e1f683f905461c740e581cd1a4e44dc01181fd1abd44de1f683f905461c7469392b71abf08cc6864cad822a03e238ec1cb039a07fc01186450e3a32b410b8d0c995b191434d824b1ae21cb412486b909b2320238ec5eb0bee118c28392bb04ee275438e8cad04963282656c5eb0bee118c283827713aa1c74322913719591c76322846309d61c746aa91371abd1c7613b84630e3a27643988d5ea577191423192bb04f6275427582171a094aee10b8c909393072c0e689c9138e008a95cc27719214ade3228216a54b07c495252b586b60852959d0170082451a43ec6170f52071c300887ca5630d7c94f52af84d60b52956c6df0db2196a955c7630eca196a23fc64b0c7e1d9a1edc67910c611fc06981dc850f17cc2f7859085070a1c1ed8282a2f318848bc851aa553185c5cd52a794b64a960f38b02a2271ca488952a388361eea950c5790bf1495e3089256a28f18448a352518772494294dc3ff05be4a6a923c5ff248d4a7e33d821aa53b18447f642d78c42125c28d42d385ae0fc416952538826494a94dc26105094a664338348a52f1f8c947c703251d498e3bf9262a52b05bc0e152938f8e43948f8c3b923e14a463b68574a51f10d43ec528d8c163fb2945c0cd202d4a2620d90170a06115a943c60502724a163af92838b3e15242af88c510120d228cdc60923354a06376821d085a0b4293fc69f045549f6216831ea4f7081c1dd86ab202a112c767527388060bd493952798076026a93bc40f0fda3ee293ac85d10a149ce1038286a4e3103c3de526f8c361704936c7ed0c1218e2935c40907961142934c06f0451499e17182610daa02dc1424fc58d563f12932c2e304c21bcc10f82b8a4c705c41ce5261a4921e9a92ec42f0fc211421a4c403040e0eec1a4525b90fe22f427985e1240d02b627380aca4b310b4186844ca4a7052c0ea524d8cee085a925c42d24a5469e3f687bb0f7a38e63398e390dd546462bb851a8b03192c2c0501585ea40528c2c22307a145ae09487538ea615428b4c2e323c93fbe3aa8ea29fd721e442882809703)) (q (ReplayFast.packedGroup 6 0x1a5c34a8d3d1a360b4469a805502621c7465c80a3056e451202fc05f0d6d0b3610480008423013400082111a6e136c157c7370d790846699803b19a215542cc866b0be217d439b84d90d721a543498d351a82163424e85691891082639b87fa83f319ac39b84d50d690136000866b009600fc0248d0118ea01346684131839a03ec07e80f91971017e39a8d42809b17c42fa824d046e34c468d910f220a1a5c8818d4119d20db4029805f1a6e16442b6916107d2229488d8d350972246a000c3f907da0a8c15781311a76325c0008d33009600fc6808c75009a094411b8d391a3602ee33784cf0ec1013601f8c750092334469b819d0096340413e81c90be217d4128824d046e34e46988d1b221e441434b8d410b2233a4881856d162e2b845f98139078e2f52000c131192e34ec157802507da0fe415185f7039217ac235866109d6141c026827d1a0200f40238c7519a2000469b84ab033a38042aa889d166e20440588087154e015c02a80511a6a346c1668cb88003011c668803d18ea00940e480bb03f211cc44b889d102e204410a867b1a7e156460d8b37016204cc00041f9895a3f3469c40bb807a31d410880bb095a128469c88211a6902ee0238cd1007a31d40128473112e227440b881103f20424000c087000202ea0fcc04719a200f40cb8c74809b17ac2fb846b0a0e04c464b8d3b09d60abc1f683f90546013401e804718ea07e41048d3104b2090469c8d1b0d2e45745f284d519a2238c69b420983f233441ad880117a107e666888f11a7d01362f585f708d6141c0988c971a7613ac157802507da0fe415181f918ea013423b82090cc70d743df447798ea34041268d30841313ac3308209030606e40d58d3719d212ac0298109211611ca104c1c902a907e60e48b15007607446684131855e0fb41fc82a30bee17ac23b8ca30cc6141c6ab867f190200f46638d0d0dea04c426c824b1ae104c66b2803d026233140e4811503f229cc58980b317c907e6686849d093e35a46b8836b048e3532098cd65007a343433481f90076337422d80250392028c080805d03a2290405c808f1026206c55d87f3108a04c410446f58a1e11dc157867f190200f437a8d0c8df70434018c18500611bd61fc85f107e617d411982470496349c6a68d710d2e4594116917f098e3d7c16a85910376454a33fc47707da0fe415182af001a003c33f82571ae119fe1248d0d0ce217dc1fc83f3047a094c6938d4d0d2e08b436b865b0d9a062437d4663809600fc4e48d0c88ef0abc1f683f9054617dc2f584770dea19fc44d8663007e141c420809111de414426c824b1aa923be13d84eb14ea0b9c1808bcb0e0a2fc2420c5eb007e00ec2fb85070cfe09ec42084eb231233644e9850f19ad210601f90510496355439686bc8cc70fb41fc82a3055e11dc37a867f0cc613ac8288c7911e62612331c6f508ee0abc1f683f9054619fc44d88ef0a1e31ec63e827b004a274c8288c79009231b43318841102e02f428a8c6a817b028c08080bc93a717dc2f5846b093a141c5f248ef855e11dc37a83ed07f20a8c33f85f70bd6274c23584eb0a0e23ba4e9d05118f2132c4c2c24b18fd23be15784770dea0fb41fc82a30cfe09ec28a8c6b0202048453a489b8dea0fb41fc82a3055e11dc33f827b0bee17ac44d846b09d6141c5a6489b87da0fe415182af08ee1bd444d867f04f6072463c804918da04340e888ef148123d612588f518fd198e331820504f6082489b824b06821a6c63f90e1190923be28a8120913719fc13d81c9007e00ec44d905119aa04340e88a41011e2aec11982470496061468f8d451aaa4414676489b8bd617dc01f8507007609ec275918909d617ac2fb850709ae143c5f28cd7093e23d466d467f98d200fc01e803b198e32441258ca1113619fa471c55517d5226e34884d90e5a1a2a33fcc8d1922326c1f683f70cfd1bd637a847711c6095c650869119420abc006800f07da0fe415183f3047a09241298c951922226c116867111dd238e11e818919291bd623b82af0dea261447182570a2a330a471c25711c6355402589d18492342a471c10b0942238a4c2c50f04ae358a37ac2490de923d639687fa91e71a446c1480183922c5409c8bea8deb1bd403d913704f60abc1f683f9054617dc0e585eb039a411402386710a0e094c40092b5047a347c6678d2b09d623c62ac8bea900308f468e46f584a611dc348810b055e003400783ed07f20a8c1f98189045a200433886f511df194437d48e389d640aa400cd03221e345439687fb237234243c78d128deb0624348800f039607348228671211e1b5c65d8d4509d6454481546d787ee17d4887880088ef0abc006800f07da0fe415185f70be20fcc2f583f70bea3f544c282d108ee092412b825311361b5c6888d730dea353a44dc3f70bea32446508c990deb19c434b910f11e51b5e2f585f7055e17c42fa8fd507f20fcc4c282d108ee092412b82530dae141c16a8025001a003c1f682a302161bd444d84eb13a5226e13d80f314e91bd637a8d550cc2238c27584a111e2226c23946f58d12117413d86c10d2e1bd46818d450ce2198447184eb0cb623bc4e887490fe91bd634b83f70bea441488786f50ce223ce32d8801a56a1d6237ac5f1090617d42cb8d0519ca3454275856f17d91b5e006800f07ee) (q (ReplayFast.packedGroup 6 0x113463b843b14b525d644d8c7e92e3038c085812114a920be0718c6918ea042c01a800707f207241f98121021a01cc63982cf0556290c89b823f0476074463f8c77105e31b2086c599090617c42fa8c6f0b1e46d2085c0350216325c08480ff18ea019465c410b821e04340838c6900ca322a01ac0010216040401a496da54e2a7a4a4cc9b1942127c64e4931895204d2409c13508fb204c23e849f09523582409cd511aaa128c6a9447d93c2358a080c675007e133423e403595c200d44a4810b12da00ec01e810115c200d41258c91199a204c1f683f9021600f414e8035021a074409a80911261204e83a881313b124c601a800107da07241f9893114821cec1788453149125b6570810b006a072c0e680230c8a25b404b893905fa25fc4cf496d820200d40e681cb00460954322846515c2042c00083f907da0fcc08a897509ae25b42a0853f012a0a7410c8971143229d4226895903c2078c5cb4a7588aa0d6453a81d1193e15544d64a7599b21e5c6704a19993635140e8835919a925d611f82550262027409a89d90432286424f8d1f12ea351250ccd2112ea351a4ecc24b14ea127c683497f82620fb41f9900b239e0864881907492eb0f1c881496d8ca619142a085350dd50406085896d139204024b6cae1006a25260fe81ff20e904065708ca1021600d400083f903960fb40e481cd13b21ca428a8cc3129225c414e8d0b020209d466d896d0076008a4b8c3f9039607241f981cd0cee00f410c8131004625fc17482ff12e225d41678fdd2205040608090751a161a6c12380311a96415c6794931821600d41fc81cb07da07240e68a4f12620bd40118a41007a0a724a4c5151986040439481cb07da0fcc0e681d119b600ec01184651ac628644a8809705fe06d42268948943300ec6aa81cb0392054c04a81b7026a278624e8d6693b32b8408580350002278450c83f907e60b544ec4a1995c232840858035039607240e68115162a008c04d851d0a4e24e4180897f0166286258ac10b022a2b84650803507f20fb401e803b053a342c66d8275021a072465649d9821617dc2f889d90d66146a4f0cd731aaa0fe40e583f3039a349416882ad20ea08ec33b803d0432352c011845506b235d466d855913c12c4e0e88cda95c3042c00085f707f217c41f9866b0e6e136435c86910d2e1a5416889d90a3529d66aa824b1a09274e01e92b69393072c0e68463007e008a40dc4db0d75064e0fe803d004506268cf8590821700d440d819318fe042c1fc818907e6144416a823d0d663492085c81b032631fc01a8ca103120fe40e583f3039a358c4e982d1139235cc6b1868918fe042c0138d55094229d253cc1cb0392011c1ac81b902a129d602b848704a6229c6a58811010e060c0cb818d19b645cc6794a7384a6352a4e9c81b032631fc0c48d73194200d44e98d550942210466188d30269274e01a81cb039a272682289d0930b132423c4193832606242fb85f1130a1a5428d49858326062400087370cd623cc25f86b89237351c2508d448327000439b819307f2000439b866b03120fcc09a88d308e60b42479c5f70be2146a478ce89220e3362471c66b22961baa469c1cd0a5203e236bc66b0dd6192435a44738d2e1ada0c4c0010e52062436b866b22261a4423946d78002062440d80350dae31fa346c4a10d191c9e02392b08daf1b1411e824904a634946858d4b03fe1a6c33b92b70dae003c32d41898002206c01a83f907da0a7439388e319421ca433b88d3031123be26e81348d1b143c6b1418983121a6c11e8d248313143c6b18057021623c46bb868d047a34940c4822d19860aa447748f1847a094c692910f1a9523be051913291c71a44000872907da0fe414e86770d6d1c9e40d800107da0fe414e8c7f0d2219dc39348d3839a072c822849b0a1e234c8398c7e91a7126c46984a120e6358a469c49b20e6355244dcc7b093e31e2400c6751001206e01a82571035225e26488009037322401a8001047e206c63948458a5204d240dc81b04aa31da40dd10f1035210605181012261206e643878d0f5e321202ec05d2265205e1258c708deb1ebc644467f86be0562166c6c5211d01360e581c902a500d601a804d1a7200043cb867e806b013469c8c971a6e0b3440b8d35006a31d401f8d33093e1bd201ac02504a20964253824500ae34046988d1b008e443c6688d411036060c0d98ce9021200d4469481b80ae00940848cb719d2234c0c38034902f013469c8817103631d240bc2cd009a34e401e8d010472205a40dc245102f346c409c6a1045a0fe41f99036900313fc23c4761839616140bc471d84160a7233fc67f1a7d015602b805500a634d468d916519d112e612c82511a6220ac68042cd9a6e013469c8001099e34cc0e681cb0972008c2328d35093e1bd463a867f1a7e09641228d311a36443c16644b9809a12e469c46f589ae04d233fc7af1a85133e33a84c908fb13fc23e44b983fa07fc1f4cd010472346a166c78d1a810136026813108ee0002108c7370d7104c60e581cd22450136000866b192e0fe41f683f3004a0134699821118ea0b3469b84ab0e6e0fa423b86490d221a5c34a86930dd6346c1688d351a820a7402a81312236011c4538cd11022067404344778e6e44521f4c7370cd60fa4239c51d0d710fa61fc83f30d22) (ReplayFast.packedGroup 6 0x33741488d65097a12fc6b48d71033a224433f889d102209140438d2700a21acc1628cc4852300b401e8c8100e2355c0188057052235a426a8d710d0620841b8880a904300c41488d6909aa35c433f802d007a320402b804719ba009424d808712da09640c181871a9a32dc67a467f805a00f464080070086000465180fb01fa271c6624291805a00f46408057008e33740218ca3004a00c424d819d052204240434291805a001c0218001006200f424180710b3213743a286711902202c83d911b112a3602016c031052235c426a8d69005a17ac33883ed04320d6c6a687951b021a4c35b87410f7900b601882911ae2136464084bf1aca015c0388d57005a13546b48671093607240e68d7d220e224c44e907b1022446c6c086930cfe33740ce808701f61adc3a2853301b2042a33fc03109aa35a46be872f0f363532148c0310cfe320426b8d69052200c433f8c8109ae35a422a80ba8cff1a8c33f8d6508ca2fb44b6467f80e2355c016807b0d4600c424d848309ba25b412b82591a76353453c8cdd0cfe35ec4108d7d1d12224c83d911d198a01bc16288d2904319ec47b467f80e2355c874869b058e01cc115917119ea0db40018123030e43aa1b8d07b189101c601884cb099a35c4640807119462a2408e82571a7501c601884b71aca13346408057099635c434184c91ad2126c0e585f10bea07340388d0d208a012c33e837119ba25b412c806f00e635346628cf50b1e23dc2b581611afa155c50d437180e234340258031099235a42658d71039607243cb867f1af90a463cb8d7c81771e746a640718062133464084cb17a500c614880070062355c09a80bb198a01c40328d651902129c8c58d70817702ec69381350062355c148800707f20fb41f983f701c60dc467a806700ea32046b284a7094a35c46b4884922023f9c66e8d7d1042343415283690682300c69d82cf0556331c5e3482190920fe41f6908718060a8a1b8c0e30176349c0188d570522001c1fc83ed07e62084640896f06e2046c08f8d3b059e0a8c1559087198e2d0a1b8c15d0176349c0188d5703920fcc1fb8a89013e328c51f81d119ba06d46a6839906e229624b7c0311aae03ec54480ff1945208605d815d0522038c03d80790062355c410896d0d2a1d14888482181762f5469340bb826a00c46ab829100ee01a46b28c81094e12946b880bb1ad100c609a8031190212b425084ab1ae235946b488210522005c0038bed1a4e08dc68640318522001c2fb83f907da17c4032806900d6019c6628d271aca127c24e8d711ad200c4338890112de0a8c472851a92df046c5f2836b1a7608ec6a6403199ea349c68680311946046c1b582351a9900c668681cb039200c48e48cdc806303fc0e4803103a234ec08f8a3e85230fb40e483f7052235c45f58ca3000230646418d5712de271c6628135095a12a46408d69007600f487e8cdd1a1a35341b081d101fe0cf452249c7839a03e41628d27048a08e4640803d1a1925be60c8beb00020a446b881cd12de03e41628d27048a026c640496f9906355c60c8beb19460a446b883f903960fb40e68135093e12b46b28c8108ca143c0118193054a33140ff8d2707f207241f98d7b05b20adc49f896f0162271a641c2911ae207340e590451a1a118c641802303fe08e46934c83839a072c8228d0d052235c401f8251190130665f58001052235c40e581cd023e320409a84ad1aae41141288d0c930b19e44c24beb852235c41fc81cb07da07240e68c19023604746408135095a355c82280450a022faa60cc2911ae22a246ab8c190072320460dc4ad026930661488d711832359423281cb039a2fb40118d2703fa08e46864c19852235c460c8134951301145444c19894e127c6408d5700722a26280905e8523306c1488bf119010a4660d8a891a4e08f411b8d3b1a1a010c14892b69513306c4248d5707f20fb41f983f70d2e08b46418465206e2fb43a2811d0086010435c8d0d19ba19b46be83690682156460c80831511320e60d88491aae2fcc6b24c498942121a60dc31b0001300e3a287fa97e7128409a4bf1823646625f6c1cb039a07fc03b802297d70a7c06f4be5808607240e682910232035a5eac23d1a752086338882097a709446b84193839607340c9496d9a4e09146b849238392248c0e4896c97a334e42538d34962f1cfc39b873b0a4e04d42978035000e2f2c1568b171af12f2e080806b013e06ec23e4b17895a12bc12b8d33099e34da58ac4ad095e354a570cd25056e35ca53ac1e112a9290603b86b293c3215c445497f9a2209446b94923947e07a453248f591ea346c12b8d2491eb08f41228d38905f094c68e42ad806a001c4178c6b00de25fc1f683f9055a0a8c47a8c74855b25fc01a882f18d601c4037806d0cd631cc63a83f907e646f464182d1055a248c34989d98e6e1ada4bfc035105e31ac0378c7318ea08fc63f497198f6128c44d84cf18f9248e6378c7318f617c41f983f70bea321c1d185970ade0de4601413f924604fa47ac901226d20be01a882f18f631d403b8c7305560fcc07183f9059e25c2417c8f5105e31f40718c6918ea042c1fc83ed03920fcc0908a3f05ba0b940e88a5314b631b414e8a79089923d64178c7d01c631a463a810b07f20fb40e483f312e20b540908a3f11ea07446388c6d14f2))))) (q (q (q (ReplayFast.packedGroup 6 0x7440e4810119d6061451684c581261af21f4c4d901350406032811102020744669803b032706a404b410180ca04440e48a3e81c702ec04588290226352c68e83f9039607241f981cd01c6064c033811f07d20a5c64c80ff02020b646a782b71282290c49f81d1004600ec66941018cd604021f4c73907f20fcc18f91bd05b1064e045811f01760fdc1f9839901c6022c0e481cd032603fc64c803905570a5c06b4193811602ec41481131a9619ac68e83f907e6296410f8a5505b2040626c88e4811702ec1fc83f307d2019403482cf011602240808d311976347408382ab14a904061f4808b011202ec1fb83f3098a01a41cc800707da113408081630215040652d83af14b1022e1f4806b00ca17dc2f8851b07e602ec1f6844d039242641f4872901160404348891e82030fcc05d83ed089a0fa40e490990116027c2968135020201ac03484c50d66064c0c78adb157207a4568408b8116149449146b39a96351c24f8d448d0b19dc14d821687d300d401c896d03960734342802303fe19fc1f44685806a0fcc05d83ed089a062408d8938831307240c444c587e602ec1f6844d039607340338035007225b434283e903fe40d44e4802308ca13143598162898b119403381cb0be217d40bc809d0b1a16fc26246b383620254409468580ce00d433fc4d917e113160e48371933e25ac0f489b8855f1a5c46c419399ce08ec11a8ce9105233920b0cd0b046a3492089c113049e090c67e41139a0608e468e40bb8be217d40b081bb035e131405d81ff221e27242c8811303262474409419383fe072c0e481cd012a024c098802322060f2449c8189933e07944b541638a06417a089c66b0d2e276205dc161035e06ec2f885f50176044c33584c703123d7a089c4c5017611940c98161037606d41fc83f307d2058c0808113023e13045f88511026a143c25482d91ae6349466d8ca119860adc2aa80ff1505058e3598d0882270dc468f41118222044c01a40bb8176136415740bb898a05840d781bb036a060c410849b0126040405d807112da00d205dc5f70be217ac2fa80bb19ca342c8c38ccd1a1233f4091856b0d0a058a05dc5f50be2163c35980bb1a4a339c6908ccf0d0646da05dc67f017608e41b88cf30aaa15ac5d9482182c206ec09a810108f913160b0808d026a0584046806500d613140448bca8d0f128c09a44c58be217dc34341618bee17c40b084c5138e0194034806b00ce339c674823f1041271e26280350072046c04b496d8536274a262c161039620a42628ce500ce05e40bb838d0be217d408f809f0982135c2c644c592da1cfc262496d82c217dc2f8806500d201ac0338ce7047220866798687a37a146a262c1610be217d4410868712da13141c689c70b1a135c46949c782c22084343896d098a0e343b085f521ae234a262c5f10bea33cc11c8ce7221e165c2c884c511a525b60e585f10bea05dc679823919ce443c89e85968d0f23b40e5817919e6323c11c8ce703fe464c88789c919ee33e4676868712de33bc4b6849f04520aa4162805d196525be260891c92db07fc4e48ced232633bc24f813512da0a9c1168cb30552017605180ff00b925b62fb85f1039a04c4112809101f2146a410c1cb07e60fdc3358895104205e435b896d0d2e0e8a4b6c3d3089633ea414c03d00e1208635e85f10bea131c26d858c82c305840038039006a00ec0e485f10bd6047c04f882909ae432c410844b11ef426451748d3823e027a44ec7390d790e1639c866b070920a601d8091101a135c410c191030a3362406c1c9214228ba359cd670472348a1f4d07507d234e20b0c10102c2046c08f8035011601a4035880d0cee08641ac86b2901b0abc83a81351a72346c1b8849f0cfd1ace0b0811b023e00d403580690116045408083a50cee0864359880d199e334411f820919b520360ae81c90be217d42e58597233e04d40c2894903a22ae2359c3f307f20b3c01a804f02ba07242f885f50b1e00c40fd86b319b234dc6608c9f055607440c28abc8d670ce43598cbf1aa2335c64e80a312251ace0168cd50317127409a402d8ad607240c5802d14322b0a0b0c10102ba17c42fa809f012e126c26b84d90982013c03280690b1e013401886b30cee01c410b829b02c2355466d8d63005a359a0b0c1fb0d0a08fc65c8c971a6e34d40b08cd08d6717d42f8815d0b1e02ec1b8867f005a342411c8d668cff358c11c8d0686e3341411c8d548177336c11c8ccc80e30a4c92640318bea17c40ae858f1a46348468f8ccf005b15ac2aa818b15e90006018802d190213046b284d91ae21a0c26b8d690936072c000889320f640943c88cf51b021e740338d4d071a06bc0bb4001806200b464084d91ae2135c6b480711aae00046868669006e126c0e581c91052337401d8153036a02ea016c0011a1a00c40168d6909aa2f4a016c02d1aca015c03d80711aae000468680370062126c2f885f50b3213741b88cf50b1e065433f8087046e09246938d3b224e040c662467f806201ec01680710b3213746b28d5709360fb42f5880d1016409c83d9107223640946be8d810d1245246bd87cb0f790dc6018807b005a01c42cc84dd0002343411b824d1a4e44146a642918a3a0372016c0011a1a00c425f8bd2800301c46ab8031093600b40038025008600f402380011902) (ReplayFast.packedGroup 6 0xa463f8053026231f2029c08b00ba02ec0148c7f00a60434003807712e22112086c05d00fa02e463e816500ee043463d416580ba01f463e80b918de17c42fa910f190e16442b68a6281c701bc0cf405380ba03ec0298c6b00de038a029c05d00fa31f40298131a21e1e44643405381f6001c15580ff18d100a603e808b00ba02ec05c8385005204c4003806f098a014c07d80fd05563282029c07d0116017405d80b9070a00a46b3813100ee358c2b584a51a1600ac0ca8053227d04c603e808b00ba02ec05c83850052342c0158d67032a014c2f885f5221e35dc2c8813102ca202c043849b094a24746b141658ada0654029907b103a20b488d8d63148244f415482c506da13144858164826301f4045805d017602e41c28029039203ec07184c501fa328414b850301b902e60e585f10bea01cc81a838922ca16340c0402980fa0944684805d0176022c05c8131199a067425785f10bea05740148007008a443c8748c910b2225fc0d38d07096e24720d3c299196a067e08b80e28053014c03e82511a12017405d808b017204c4666819d0052118c25781ff0bee072c2f885eb0bea07345f68023230e01bc34184c5204a229c408808701f603f41558c90826319d402484ff090102e61288d09095e02ec4778077221e1e4468a408b80ba04c405c808b0e7902e663b80b918fd04c602e813100fa081433b80710526011c0218007004a012c10a90e906721cfc14a81a720a231dc6368c6918fe31f40cf8891044315540a041a780ba04c416383e900a211c46b38d4b1942355425581a7014603f404382211016358c40e9175148111c60288b1504b2334c64c8d451a92067444880fd211504c60988c7f18e6090c63b43e99a9e09646b942c79986096465d4101820231c4639823518ed0aae0e481cd05550a9e69482371a2103a668b82371a590136024804c81771ca42388c7e80fb02ec29482c7054e02ec08b811d01f61cfc267867700e20a4c02387fb042a07340e59045039204d4042807d048a096435684ad094e347c6a28a191aa244f41e38ac680fb04d4042807d039a072c82283f903920fcc6aa8ca119b6330c34684a103a2358c1f48d4b256a03a46ba8ae105b2156458e44cf858e0a9c05d811701f601742fb85f11806022c394873d21d204d403e808502ee03a428d42c7854e001c03884cf0b0a300c3948077026a0b1c25084a71aa9161629480ba898b330c1288cb4870b33cc1288ce4858f358c1288d06854f02ec294858482ef1abc09a41639fa22eba098c13109890406080824d048233f2080cd1d046e340a05dc73f00ba0fb405d84d5097a05dc1538101000e01bc039816300e20e14045873d102609444798ce5058e485c399818d06463ee45174813870a07246798ca1031a28bc51f81b916250406153810101751cf66a582511a05022e12c808a870b040c0848c8a854f05dc05d84d50e7e1ca40388293008e0c941c284d50e5219dc10a83ed07e60fdc15347298e52349411b8d0a8e5309141288cfc898b352c1228d1c870b0a4c192867707da17ac95a844b0f7505de05d84c909aa1cfc02e81cb039231fc63c838518e6090c11c8c7718e219dc038829314f24ad40218007042a0c946368c8518d20f141e581d10ab205dc6658ac0870b02ec26a805d18fe1cfc080800700de058c6358c6901fe1aac5334101897a17dc2f880e321d2146a05dc0bb02020e12238cc73047231c21c2c135070a0174262410181760e141f4880102010fa61f983f7074a09641208d250d4244f403b903908e21262080c1350d5e04d4042808300fa0e1439f83f907e6352c6aa80e91a4a08dc6858293063e1a3428882d881d3459452086a1227a01dc67982a9058a12641b68cc30ace03a205dc13500ba04041f48585100202ec1288c030d67358c2508d548d0319d423c4585826a017460184c58d5e31fa1f4c73f00ba19dc03882930096011c0218215064a0fa4601897487d3072404180851236300c1e58949145a1abc58941018e7e0fb41f983f7074a040433b80710526011c10a8325054f0d943d78450826309641208d2482031cfc02e80b90d7a022a05dd2b918e102e6127825918e1022e63f824d1a1501762fb85f101160174034919301721a8408f80e30a3502e604580bb00ba01a4080813502620fa48c985f70be20a9c881851b00d20fcc1fb80b912dd0fa60ff8069139211f4232913d12de2fb401d88d302c305c40e041318e721a5c48f405d8202017404588290176044c44e81608203017404588290176040408984d902c10406260808b232601a408f88f301c707348ef4091998603fc650405d811602ec0718101026204d404884c11a8e464c6a78d4b0d02047c39f8323064a0aa416282971976017464c41319a9601a40ff89c91a8a0fcc1fb86b3095244f44b78d490173161423840918982024424d83f307da114439e91930bee17c46a380b9058a146a05cc8291a0601a40ff89c91a8a00dc8c98d4f039a08b407c831f026232ec13882970076447464c8cd31142028c07f81d1102a02e2048c06907da496404881310459040633587390d2e136435c40e3811620a405d83ed07e6044c6a5873901c632ec032811102020c9422884d9231d04060328111039a03e439c81c9052e40341f48101098a4262080cc9900ca04441f4803b19a6)) (q (ReplayFast.packedGroup 6 0x94c12b823d1e1529ce38982d8948b1db46184a1b8e26458c34f872894330cb41cc49d99fbe06724e9c5e50bd2146a4e8c6930fb5272610f83b31df523ce4798dc4938f363c6c8824f1b2926be35b907f0d261f524bfc4d90d7925c6354872286df43641b7496f8dda2e024b6c42923f5252632186b682fb019c0be493f8d3216043c24923a42e49fc3ea491f80d2440a48ec8ad122d1c3e21a870e9237302c10f8c2e922718641fb45a18b423fe2485c07322f123d693f902f045201cc2c948f39b6e08e46ff48f18efe1f6a472c5df0f8d236620083ff16310e1e3b7838685670acc3e2474b878e0582387c70f0e121d2a283c4e10a0e147444f48d389ca1c1c36648a79ffa056a451c75b0f412276102836291371da48b148978f5e0d9a437d0531e69210e219881d8e022072420c7dd206120be3708456905b1abc3d2482982de124c2c9482788da13c209fc13f05712086032809a903f0ec479e481d8c4a1f62159c3e305660dea40bc0f722cd20560e5832f1fe5204e2e181c29023082c0a68366901f42cc00390b0901701cc11647f7828e053c01147f387ea0fac1b147ad828a008a3d5c36306ca011c10b476189ca1b323acc32f00451d2e2088ff31fe20cc432d456d8efa15b2394c2d10e520b520b3c41303920cb421a877d0eee3fc40b383fa8e7b107c5c4473385d60bdc5e7472f80de443a394c06f22051bfe0ed81d9008242c237cc33107f51bd6321863f0f11141628283688b3710442cd46db843e3c12361c06904511a361328411004a3fdc14e468587c60ae2332c30305ee2ff231dc20b0541166e14f834b86960fea2c2c70f0cb515b63bb865a80b7010c02d450587ea0a92267c2a1054a099419144c58df21bfc32d41dd8296104c0ee44b98826076225bc42922d1121e213921488ef17f49034471801243320cac67903290fde21492288263185409843e98866498a05ec0bd11350f6e20c91f487471eb436143858f561d2a0cec4270339039e03580e686ef01d43b043538cf64ad21a2c40f24b90b1e2559106855f019c7cf42ad882e40f2155c609243503f633b80fc81d30d4c07442a78cf2038a14cc40f23350a5630892a2844301dc48e421b80964322104c1c908361efc37286db0bf2153432d41f9868a09fa0d3d03f22420a720cfc1db2566036a0cec6192179065623c860f07b5062620b9218827f3f7c3e487c50bbe0ddc43c402f814600bc09f418785da24420b2c31308a505063f590288263166c7fc411188461bcc1769196821b0b4416a80a523cd042e30781da820b1ba422b4101886a1c0c3ea40fd80860a6c10d40e9824e3952073c4c117e1038e0248480817b129c2568d50810f19d444b405f80ca044202ec1891271015600b8842806307a455c402d8cea01142828480804f1dfc2cb402580020094016803111ea0154045803500ee00b40188055011600d447a806f004d015602a8d3904a2340202ac25713a1009e01885f70be2009c28d4031805a01741568c7518fe022c40b40278d8a00b41fb85f511ea1a6c018905700aa095c1248d63198633cc685845d00ae041433b808b006a328400b8007004e028c8478219042e0d641ad827119b61d640c3812322e20aa4073881f21be20543fb88a3101e02f431d8c49010e13a46aa849b207d0156016803117a233a469a8d3900aa09443418d01090e19dc04588a7006a042c64b8811000e009c04384b9030e3342018c03104b2095c698403194e634e2016d1bd00be022c01a805d055a00b4071806f00ee23ca016c02d0cd6017c0458b17112900b6016805f011646f401a80750bee17c4036851a805b017402f808b055a00d40168ce9191e08f467391bd0d2e01dc0378cf703f233bc6598cf1094a2102016c20908ee0fdc1f98697074617c402f866b011600d4003821900ba0ab4071835b0e5e0e942fa86950b2e240407483cb200a35fc018823d1a6a33440168d3681d306fc1e940e381c620bc68d40e3847a0904698408b80861a1202fc05d00521a5c02f807d1911017e02e802900be1a5c68b807d8cd6443202fc6970cd6092402f4029a26e346c95e8d00804b00040128029055e038c07482af01c6017439c81010d7a0fcc2f8808b00fa1bb43ed844b0a4a1fc2071c66b05261ce446c86490dd602e628e86bc81171ce48d7407da37a0abc014866b00fa34a41538d6b1b0e09041498d4f256a1e3c6c2405381ee0b62028c04700e100a6014805d0de900a602e807d0e7219ac44a9093190d0096000807d00ba022c014867700e20a4c0238043256a00940258215067201440298c7f18fa1e5c642405380a602e466d8ca11aea35540ce85550cca050470040b9848a2c5464a8ccf1a56347c883819d0441014e6b382451a45014600080290cee0a4c10a833901164ad403e80710096011c01280070086081402e85f10bea02e4071910f0b22014c07e8051198633046588cc9197a2c54098910681fb33cc678879119f10146028810d1ace354c64f8cd91ada2c5407e8187211623c2086c10d0ada35dc6ae8ce30cbe3804098c86f229904364d7813119c60434654413182621e4466d4131821a1e44650410d80a2028c4898d550f2e356a029c5f10bea1644012905118fa31b46348c6f18d6321c22d914d0aaa048c05180590ada209c50d87f28053022c03e805d0176) (q (ReplayFast.packedGroup 6 0xebe83f869121710aee1d782bb1a4e4a7484f4665a2e2485c3e943af9a4e19946458433075e03ec21a83231795322e15d841b191534b60b68223073d322e15d866503923fc431287d919161f5a5e5c3cd1a4e2f2c79e4d2ba1a23f840ea4d2987f60dfc167439187220b0a693c6650c4a0aec206842f03923fc43eb906719171c1c38688a78392229a43ac8751711229e30888a698571aa409a496f8de230ac32d487599162b6a182c01906660c12361c0d10292075215dcd150d861994217840b08a2436c22983a505b62d9c8508bc10d563ee49358b8916f20ca4212821f12de0aec43a837b0ed21dc43eb862317750aee427886104ba040c15d496f92de19920f9c1f3043219dc3dc4cd3885e334a0becca702f9348e00c801301f11e2e3c587d69857015400e80f8938f271c12c8c2a9a4338fc7248251138d1b0e3618d149a3f081c75a4cefa09226843db46c38cca03ec207842f0d86114a666c42f081e26bc336866b0f7131ee3aa83369507214c13f46c3a0620c7a332cbc319de31ec541829524ae4acc8a390170d9e050c0578665020a0f6c06190a317820c0c7a289b513722ed45d6802308da180c09a8bd1011a2d9c6eb88170206391a332ca83202e02bc63d9147025e495c36782950eb64a7467786c30cca2d4c5bc8ccd248923fe20288fe99df1b0c5cb4c7b8d86427a541c6c31a2923fe30290628d87103c5e088ff1f7231ec86d8cbb21b62a0c2078fb916ce2e24379876f070e249c494887310c21a1610f83b30d0a47ba039c2290d8601cc0de4c7b881e23fc7dc8bc117122d4c63d8cef085a49ac6838b79040e1dbc3558ef11df246bc77a4cef881e2d4c63d8fb9171233bc5b34d1b838e2c3263dc6cf0daa115c5d648ff9782103c47f90db2142495c1ed86cf08a62d9c2158cef171123fe63d8bc111fe0e94850829524ae451c80b8bd30eb61b3c09780af16a62de41038d1a9a3b0c7c22948ff881e028422882db085610b45b390a117121bcc92b86cf11fd346e201925e963b3d8c10f8b1c9a2f0eec60b4cfd8c1e052467e4d15972e07945864d1391d20672688d0e50f4934360b780650385342e1d4842923d92bde8de907f0cda1ee2562cb3b15ee2b1259dc1331675342693e84509a0f41244d087b89a0b1bcc681c26110f534061fe834699fb034c0eb4cf987fa0ffc5eb4cf7852e0c82159cfdf0f5223941594cf5892e01e2679c045216133467ef8cd10bbe421234ec69d210133c628480e099df1bcc17788ff91fe0e1a676c4e50dd532663108c9899d7451c95981568b0316043b3410588320412674c41907f5339e33c87668de3006c00a80f88d4b1bc4352872299cb1dc42cf87a299c71b74373856c99c310948384cdf8c4a196c2b6870d0fb51d5e3ab854f066d337620c86e9194a401266dc6e3194a1ee21cdc335073529163b78a4499b3006400580d899af404c1a14cd18652334259dc137167532e61f18327197132a609c8ca8996b057c65a4cd586660e723fec0af040a24943fe829c99a7102c2294cd18f521dbc1594ccf8efe458a666c3b9172d332e3a6878499931d443b34cc78d9e49c2478c43311e1331609c875f068d33062a4855c997f167c8f84af7826604e457b4cbd8e9a11fc3c2486990d20f9265dcc31180a109c6084cb98736087415c4cb787c60cec13f4cb5884e1dcc853819c857b19dc15e4cb386660fea658c67104310af601e821885770af41ef82ba8ffb097c3fe4cad900a400a615c24d1c810ebe1d78c13076e30aa1d7c3a9075e305a654c837068d329e0058013012d3296151829f0087010c0f94ca3808601041b04ca1882a2f4c2284c6598ca29146194c658ede1dc46324c9f8fc240c264ec42d061e0502384c3ff05011616384858499371dbc8734c998a3612342a24c9787fe0a1264ac85305091b1e363851a992310543d587be991f0d940238362991b004400380da9897320401e836095e32bc42dd85b518952bc657b85b315e1138e13580c509c519963328be105f6310a645c15f177521de43b8918990f1a7c3c440ad84d602b2642c20103fe0b4263fc81718fd320e79b8eb504fa3862640c361180e085a42dc85b12091c2e38587110cb531fe16992af0446008a63ec76f1c4531ee179830117f92c4e58982d498f3139c0cf4bd397a60a5263bc8cb0ae131d62a785f898e7200c3cf4c71816a1b543018bd08597301c1658360913b1d6c44e4c0786c219ec1b247338e6631c460347ab86c619dc3d54c6f8c1a31ba638c2eb05c22f82637c6e10f7d04fe214885d027d0ace2128fdf10e20acc43c4bd5885e2f52636c26104fd31ae21787e524d531a63f5845098931aa43924c31884a10a46194abd8fc22af45c04c198d3e1e12601c80712552fb61278f0097d710a45e14be59b7636a41278dbe97ab1f9440e49d18d2227425e9c35d228d2f4617784290de6463255ec70715792f2e17e83011885198e3088663228d2b0e5618ebd241e373a561cac3048a09447524bc78f42155c3d24b1da42e3c1258bc611202e0a5c3df4b1580ca01a41674b138e22440c1674aeb82da490a570c3f506a20a7a2cdc4110b360a7c2f5835b0f7d0e1e2128386958f375c78282371d8d2b0e6d582391b712b061d983c315d52af638692aa92931a4c4a4878495132cfc3798b1e95070b9c1808c0e94f3) (ReplayFast.packedGroup 6 0x32d61948cb4a0a7103c8ca50518d560ecc3d35045900a238281ec2f9087940e620787eb105d40de1d3843ca05710d43ea5027877221ea6ebc7e120d934863d4826121520fda4e3c9c71a412c5e6eb84ad094e3cfa10ac213042a001c31f910288e3106458b40f5839211c2056c0f501590fe61fc80250d9e0fb415142098c220822809c609234d0436642810c83f3100c0fc4ff98c3248ca7fbc40323413f9e15491ac9f3f105c9004f9188464a4a7c5c96b03c625627b1cb1103c62b7a7afc42913153cce56781e316013bde2dc8ac89deb07bc4aa4ead960206745884eab96fe06745cd4d5b9ab6266a50ec011000e037a2d1c5a30b5a2872744c1fd17c9391e2d78b08806705140194e41933e07a44b54e3fa4722e1a70cc6170c2a2efa700c61714d110de21b83fa95eb18842c745ed8bda2bd26f7c011000e035a6edcc8d03b50d7e308914706be36ba6eccdd9093e376a6ebcf4309423d226decf6d09423dd2129c2531e9a373412c8f328a0b141423d4db99b0a361e6f48d871be936c66e78dc9093e372a24cc63f093136be20a87be8033006400580da9b5304a40a94d9183fa36426c1c6110f7d36060378d80921310244844d639ac6360a6cac7f703b135ee6bd8cba95c31044105881115c20d826c2cd851f2e12847d14d9184020a7a6c7cd851bd2361e24f8dee9b0b129c2568f909abb17fc2fe8c369a7f34fc17e8d5c9b073ccc6e6824d1d75353636780248067153c0194a7994f235326c0d26910620b226bec5ff0bfa2a9a6bdd29d123528660b88a1884ab40fc23c87f90cf20d9a129cd7b04a609546fa4d7b9bba095c7bd4d798c221bfa338c66d0ce20d8a69ecd3d026935de20a8662966f18042ff85fd166d141602585049aeb189c8508a2f03c628fa6b8c5a50b5e2eca6b6c3b3159d35ae40187a495c310445704a178bfe17f450b4c5b8b4a16bc62d4d69882a4aac3df4d67945e16c45304a7994f2359c11f82551b75359e53c8dbf0476377a525c6010bfa292a640c1531901352e6b18d4a9acb43943d34d639ac636f41198dae9ac7092411e8eaa9ac302cc57d432f8cee3e2a019c32f0065357e68181e90b4a2c2a6aeca5305e234fa004c009000e03e26adc1e912cd35665c881e9160d00c60188ad103c62c0a018c1ef00611eb601d87ad013934de1df8d36873710cc3bb839a9aaf16e45354d53816a02c45834a6b8b4a29aa1aaca5f016e28fa1a5c3550695354619691aa97cb35446aa8d53047209445f24d559aa209641218be49aa736b41228ea69aa335446a98235049a2f926a9cf0b046e377a6a8cecf1d5a09046d84d4f9a9e354411c82511b7935466d782451d55353e7748df5046e3c82282c411008a01242824d4d9a9a3bec78082591b7135366a68dcf0486371a6a6c24504823cd2556caad03e2340a6a5ceff1b9a08dc75d4d498932192c2a84d47828a053440b406d80da01bc50c491ba54a296c0f48a3e85cb0b9448d4bc9882607243accff10eb20fea48dc91b17920bcc54042e585fa0b92085c5b90b5e2b5a066c0cd021535167a78e1b04fa3aea6a1c5b7026935062d78a609a7f2d241798a5a9a7b3d346e684a71e8d34ee20f837a95df16e45774d3787662dfa5a5cb4b0b662d3a69ac42523dd2f762d98bdc9a0716945ca4cff8b5e2ea265dc627213e28bc0f78a5a95df16bc5774af58be6146a535c5af15e90b9617282f114d52b1640189e58b721e924f1c6150ae11e2632b864d0f11246e17382dd14e123a6009800702b121ee21188e923f5212e32b86450ecd1a462118bc287030e045bc4165885e05921c0c84b0c4a419c383870d085e1f5c1c081c9081a3fc44534381909610bc3488165081e212c8188625085e1f5c83387070e1a2f041c0892308a60b6c43d8b1f13ca278c6028bcf040e1aac6838ccd02b63ab43068c0d123604e405b86d514b921ee425842f20621894833845305b60e0437689231a0e346c5868b53171210141038261084a087c67f887a8703212c818862520ce1c1c348842f0fae2b140e4840d205a3ee4228831307020c141fd91c504de07540048156958b212c348842f02ca103c5624c8b9c3e07447394ac590962f048368fb91a0e33340aa8ac50b921aac7318e83040e2fe42cf8bf482cb102c0b24af785ba2bda425cb791786212c20682bb1916340c5324c8b99162f04425840d0d2226948718cbb16a60bd45a98b6717122eb4103840324ca098436a8d349a0b109c17a84030f523412681c0cb0626075481683f1053a2c76151804723f9212e4258b7895ef098415c484b97862f044258c8b1a06102c86d8b67163a30143558af6963b0ba43798b1c9a072f04425840f1a0e349c5a94a8985d20bd45e7484b99161a4468d82db06260c3465d8bc115122d045ff8c1118661014103826107520ca410f840f1a0e1aac12d884b1a3221e2544c69119160b6c189830d1976346c3d48d37164e2c6458f8a890806340a69bc691061a2d9c202869119160b6c189830d19762f043d48d1b0de62d4c6818b889917322c5bc4d35a4ea0a02699c3c9014134c63b485470b2d331e2f58cc70049322e2078c8a9a4f081c17a8ec695ef1bcc1748f6315ee3d72645cc8b0856114a645cbc30d220c4c5e0830d081e341c5a98b67040e1bcc3558ef7075e3bc25e5c6d5016e0a0a348c2bb14c9)))) (q (q (ReplayFast.packedGroup 6 0x334c22687cb0fa24472231c52d00b902f6513896a80bb25d4883910d00ba1f9c312842f0fae102c3228657112a02f42e08fb921e902f62328017001e118c04b85250c6204d458b80bd0d65017602e8631162d400e1749002a247182458b5121804a3ff288fc2fb0e41429687089b892eb19343298715220e191428990a5223e18dc318851f1ffa0fb43de911321b60172359c6b312e9447e85285131372351486f50a58a2614b48528d4506e1429632686530e2a0c3488385130a5214b4232865708d2103c2e790e324b2473c852911d8366165c2e351118c2e2712887c7d11a89441e88385131a89424e849899e8cbb0c1c32e510da1be26e2883c2111372048c29490dfa1be25aa882c40d089944064ac81ef133d43ae329801d08a60fec189826ea1c325640f68938a1bf079c49c509383e224e2844c49b0b9e00ba40ec7dd1039210e3ee88428e03212c79040278c4611942348171004d03e62978465002e119c00e86250e02146c42080f88dc31b8492b47898c461e22843c1c90c1e3ff282bc3c508a1254630085ff12f52506561905712820ba44a85057860226fa821c7eb052a495c37190390c22106c3228657003a451c821819e9d371034308929d10960a543df87eb1d35410e18c9117014140663028f4f8ebe3fea76ec6110836495c4178edc9e43106437187b89e2f10648e94ee9840e0bc475a4edd8dc6067a6dec01d033d36366c68dbd1bbd3a6e3298645134a47cc3754e838fc20e02721c7eb1c371b8c938486990d20d0a702c3bb1bd31aac7c14dd98c9a191400b800f24b21134116831906261adc10b8be49b270c648a74d8d9bb2129c2568f689b0f1fc415d40cf88ce118c37480cf203535160e486111ff90e6619683c508560e62513c99f03c22562511c6ab13c928063e389d5a0c218aa2d1c1eb133d156607f81031b19150e6cb81091c09128e0e4860b162d11f6183901884231494091c135005f1564108812309361934322802f22f6150c2d1402f805e118c2ac846508fa390c2514211842200bc2d98a00927b0f2c484465d885a42222d1d1290d69116618c80a0842311642328463042211f42d142118936084422c45a39c86156601785b70b66288a22cc02f0246003c00b849b0136128c2a1855908b1150e24d8123002e003c49e809b005e193432284650d72467c2a185930b45128e231865d093a128c7ce465d88ca118c7ca84a91f511566091846508c6047c21d909288b31194231908686b325ac0f289388477182c31c42118c9a19146c940599f1626e2017c49b0c9a191435d821100b2003c00b864d0c8a1194231847d0cba00bc7cb823f1e2d00be091800f002e126c04d846313aa04545f880590c8a1934232847d0cba084404e82190672060c22c849f1e4238c472781fb00c608ec7bd81af08aa0d6474d8fb31d06156401749d5801e016400b86450c9a118c232847d0cba08447d1823f1e35084600780170936048c04d846508c608444ea811f1e8d08460078645002e048c24d809b0c9a14bc35c405989361934322846500b2084435d8fa28423119402c8ee1001e005c091849b0136047c1258f4680b3003c00b849b0246026c23180590422275608f8f4d093e3d02108c059144e126c322864d0d72003c00b81230136118c5f8811f042214ec1508e1b1e8227547a74a27893619143268059001e005c091809b17e2047c1088d4480b3126c32686450d760162109c40b246d0166091800f002e126c04d8463022a2fc416d80fb013a19345138ee91c6208cc1238f211ef6440c11681af07920aa41098e4100b1275627589d4944f127c76e412388c611945138d850936193432286b508c611945138d850e82048a6c2cd85094a12bc2558f92944f289c82187411bd2361a821c46308ca048a6f5c6230bf137a6232846320ae363e24e84a31bd5361e23284631b0d289e322864d0936289c23184651b1e1ad46fa4a278c8a193424d8465144e12748214a2788c6119424d864d0c8a379c6f484a30d6a37aa2d1c5a3144e167451150579bce37c62548df0a08712a435a8df09f3f18742fc4e4388ce11a43178db18c6a17e26c9c7410d6928661e38a18989b0c347ee4b178c3e3ff241fc4d906350e0e1c1917c90471b1436482d48df718fc32486ea83ef10348c141f583ea043c0838d9283eb390c0818dcc81cb2c5c6d840a3881e113202cc1831c9e028c74d805901ca208c41f81f503ee074421d8e83036a3dea109c0691c9e084c04e803b189a0f9c0ea42139c623d34929808f20863e7c1098ee9048e3dec8aa81af1d061bec74d504387d609940ea8d2b036a3ba41238f7a989b01a47188e4f1e9a00f401d8ee91d06075412386fb07d63dec74d8389162511d635586af189900de01b84748cfb182482b404b809619f4821419380ce064a653cca702ad20ae023882aa19b42846ba8a64a19332ec84f8a648d3b119434e50bd9236345453250b980622b6c5cb90b383c22c3282bc40f20ad42c620681d4a11f102c18a845280870d6c02141238246423c6f950939eaa3d2c24e8f44a11f3e542558fa68247048c6fc84a11f35048e24e84a51bd900be091802ea11708d478250879ef212747b847f58d121fd26d1cddd0322368a842c1e7161d420647492789bdf37bc8cc5073819e0c4c1505063881e1ee282bc7ed0f75) (ReplayFast.packedGroup 6 0x1b32693c56d20a91196218826505aa072420b83fb06660cd423280c301a2008a54acab50ede2a52166c2d5059a0b3a673d13d13dd338e6c78de699bf004400380d8998f0cb492145e189de17842ae4c7f88da180c2b24bed87fa409a5e4c2df12212af63af8ff894574a6446e4a278cd21f5a4fdc77b0eea196a4ebc48d15e9119613284649397099402c830908cb0b3c5f484650539271630f87e7085e1f5a4dfc46d09d926e631187d29367187c30487d70cd21f6234cc093011a008a007c0a50082003a334c6990f7a1b140ad40378cd2155401b49ad808a00b424086790f7d003e0078f2e933f003c6ca4997801e35a24c8c00f1a8d1d6600787589317003c5e447ad801e1eb23fbc00f0fed25ee0078ce292eb003c66f496f801e31fa385c00f0e1516160078584898b003c262495f801e2af240bc00f102d1c3e007870e8adb003c2b64167801e059a086c00f02190b3600782cc8313003c0c44209801e08224aec00f2559256600792aa9283003c9134939801e484a418c00f2129175600785d482b7003c0ad465b801e196a011c00f00451fd622e87f490430c441694115822a20821cec831073a08a248fc697123d033e0678b52909712bc09a4789930e0b744c047018e821af232bc4a70269026601d806703520262329ccc707f519361fa83eb06c108461088b528c8b081c14145a3801e031c89644a3805a339c3df4465801e19dc16643599ab22eb2108cafb03d22d22067cafb03c62b2200bc3fd2459003e00782110b320d6400b928d0946170406789ad136627144a0899086e31db47c8400f93720d6400b800f0a46194c322852f253a184420d91f308c9003e007909286b3033c1ac852d001e0dc2232c6eb13950ab691d9146824722fc45940cf801e267a00bc0171272003c06785a312b9033e0f58958817b0c0c392405984ca0c2416a402f93aa0fda013c61f0fa5005e00b89b90422003c05e862d1a89005e3139089001e005c4fd81ef12bd005e007853f220226e2007c02f00b21194189840b085e113401387010c9a19140078789002e402c4c589bf04321adc1748ac3012a06ec091402f804e25d44dc9111005d009e02c8975004e27bc00b8656805f1c044df82ad12ea26e423280cf0a5200ba3c4c9750caf26e47c5846523e60162156c8db1fbe27141fb898a819f119402c8975137217ec30085ff055a033c4bd446785de10a48f24465944e28ac3c484650bca3fb4425805912ea26e42388dbf132e2712232c02700b2005c4f786530c8a009c326846508ce195c4b7851a8e5310ac5f64021878a411a00ec61707ed005e02c80270c9a005c216830704ca25ac39440178042005c007801d13ad27be21683072021265e4cb923920c227ba690c0cb053934264ea92388e03016418a800f20861b8c81c87eb20c61c04297840b21360d6c0504337878a0d12118c7e120cd0166118833712ea01625f6c3c5059108c6329864d0c8a005c20690430c222fb437587bf109634248a3835d202e496408e811b1fba08c435b8a789a1310343088dbd17db25d419b89b9134a4382515c9752149285e479823704a23cb2231d0f308c6091c12582331e15118e231823517d927de91c89dba0c2482219bc9db066d27be4e289ad0c2e482219bc337144d27a668480a08f130d143f083c90f11276e2068337001e007480b8611253a036c28189cb90961efa4a8c4291a410cde4a883370896110c224811f1bb10cde00b8021001e00744a8830d13ae0c6408f8645042e193435b80210cae2f9405d83c907960cdc50b4789804e10bc3ec87890fab10bc3ea49518a5e254469980a10796272c32686450d6e003c10b8657081e114c21787851d361dbc4ed8a2b1a4e27ba4e5c00f0c8a085c4fb89cb1a4e27a274dcfc91df2092c7b3495192ea26e474d85291ebe3ff430b9239125622dc017852312a13ff63f089c49ebf103c8e789969d4f0bd45614e41885a0c3c2264dbf881a473a58bc6d5096d289e8868975842218c44ba4a17887e111418690ea92eb0a6436782110c5a44824a0c76d0c323e4207cc2490466092c6df4027804e03e429589b88e0b3a9c75a823d1b59118e77d82391e6903e64a08463142e009c38280f90c2e1bb44ba892b116e150401749759ebe1f22017c62b026a1664017496b879240324a0c02721be410c84947d18796116207cc02701f22712319cec71de208fc759446985e6081c706434f9bda0d3c6f944638a42009a02ec7e12051009e4ba802700ba118c234925706e111a6304912307da1ef2231c02712ea441c3e884630c66443c1b844639ffa07243ef837080bb017432986450dd6009c28f86530c8a1bac281901706e10d3e24f8dfe804f25d4231802708d2103c3dd884b081e10bc1a2915b069e331c875446980ba11a432986450d67183437544698bd625d40138463085e103c1a2915b20c643ac1a7884a804f01743298645004e0a6428f86ea804f009c88644638fc225d2013c975081a0724217805d220e194c32686450042005c007801d0c4a1c4c843826f07f6085c35b89d7004e14a426b831f1281009e251840d085e008432b85450b9e171c2318027023a494c19b44638042195c8e7900b066d01764ba805d0c4a351202ec46300ba11a4189837088d30174294846312ea26e4883846508d2390402c840b085e)) (q (ReplayFast.packedGroup 6 0x191c40d4ac785e22602539c3bf022526d608b81ff03fa2b1c0ff89b5046609246e249b583fe07f46db468f822e00a44a282f11275131e0ff81fd1db208cc78943d3801a080400a801b07a60f54218898b0cc500de08b8e6b03fe045c0fe8ac71bb218cc7828ec70c9e191c00a801f0d76442c24d84db098e3d147aa8f4b006e018c347889320f6409424490ff1d26159c7b381af2255266e4da899a8ca7045c3298d32925f02444974935812224d250fcd6913351d0e3a1873924ad26d677a89b4942f104c06647d98c02181450f46b99da6378c11b8f0e8d671b5400143f38d661eea18ec3f30be21f6208bc6f1023e3be450b86f10c9e191c0ff81fd022e14b429486b917ca112c6ce87f114e63bec70d831c9df71bc42218f3706393be650b86f10c9e191c0ff81fd023e14a435c88f29d3708d47964e959f123c4c11c8ed8942f14bc37848f3942e23cc75982451de129ce0ff8201086a29ca70dc1c9082e3fc26e3c4111aa11c1647d87208d9b104c0a586cd24a5044e0ff81fd0e0a044c6e34dbd8c1a1efa3e9d21724fe1f4a1c9c76d23f616ac688438f87260e3c1fd4dbb8ca21baa6c8c51105a5363e30281390abd360e20d8d828b9b18dc26a85cc9967072c4a083f8859f10c413282cf044610646c78941039632ca6c7c419086209941fc89cba096272a4b7c43112dd044e16d81129ae7185c8784d55827240626a6c4a51b1d32d61d58cb48bd31f742f441938076064a010c42b004134a62188d288d0b10943424cb987ba32e26a2c40f20250c160e5830492df32144b74a1b886a286a570c14d15c114163408504933f104c4cf4d25884a49924bac43312e932de1ec8cb69a430e946aa4d15a54a3452661c62313f61f5a53ac42b0281289e31189e7881e10bc4eec7e1144e08c2417c7dd105d27061998169217d26ce3ef89b29377106437491ba93030b6c4c089a992aa10646a689a892ab10644aa49a98402080c3298ce8817702ec1fd4987886a0fea4b3c4171a41198e4cd8a7512cd194e32786470ca6195635b863383fe18cc32a8f0504723d7232ac23304963cb2329c3e70de2195432386591d2a194c30891f3019a1bac3df86630ecd194e329805f0fe214b4378465380be0ade3ef8d9c822707fc0fe8705046609246dd405f8c9e191c0ff81fd0ca61adc02f844301771104231405f8c9e194c32386b70fc2103c378865503fe080410181fd07f6264c05d830d0896017c38a81131ae6330c69282b7130d264e6de80288ca7103c10082030ca626ec378915b085e2704217842b0caa193c38a864703fe19640fe87850d6e264c3b78ef91e6208e47e4499393ba1bcc7e2494d83d2253249acefb125d1bc649a80918de2024407d8f5e85671dbc159498d874e0ca468049558dc636424a9c1ff04023a6a378c09101f6006c4a986f10fd640e420786111c36067a4a9c09112a634cc4da842d085e1074308840f0c8e19640f689c1130e26ec4aa86170de60bbc94e91970d9e1d9c3df495381221bc64da81e712cd024607d801b0c12024420d86f124621fa4417819e8de3254c378843921851bc6048928d131a254c04886f11c0e264c21c86550c9e1c5407d89bb130e0bfc4e089a90de61d7c1918f6093270244699843101224a344c689a912a6024494689e70cb2106c3788e070c9e1e1430487bf0d9e451c0979017015e1d7c4dd899313820c0c3b78f65248a11c44c0495392a61fb44cd49539a8a254a1e7c35d079d3516048841b0c1203ec00d83db0a3e067a4a9c091052a1824006801f12a6433c05088eb23b1254e048895305291bc632386590de1254e323865921861bc694687668ab342342fc409181221fb42ac40918ab20244327852b0c8e149435a80fb03fe003400a865903fa19f43b3809b07962f92048c52501f6193c29586470d6a147c7c586550402080c4a9840f05323ff437589bb026a436c35486f101220fec21f8d449ffb08040fe840f053a00a27c5c0fb001a006c28f80d89ebf266c49a81f113693cde221852d23e63672797c3bf10f53a6e21a8e9a93cf0ee41d889e69df7079449a4d4d9a9a3642768c61f252d3a6e38182d08f93185c3e4413f8f520984379813e9c0f1f7c14a47899cb6381c13e8e6681bf18440eb4029805210bc4e08659005210bc215864f0f0a037c21687890ede07fc781821f130d037e06f80289bb307fc0fe8ec721163cf206fc42b1325027610382dd1d8d00a60068201002a080c00d840f1a660fec01a8dd901be3a6c014844d0a6a0f2c04e4e9b8402080c20783fb0bd6009436787bf0c8e19643b34e9583fa07fc2318e898c9e191c35b4db79b6e08f4759402983fa07fc0144d6383fe07f46b14e5783fe07f472b8ec28c6707fc0fe86329caf3bb411f8eae84eb3b4479b82751c41379e04a86ba9b8f371c11b8efa9bb3003400a801b0392035c01a4dbd8402080c2058d911a9a0fea6cecd5b1369366e6cd8d9d031a065c72b4d9d9b3636740c28da49b37066c0d181911b3536560d0818d1d29254e6ca895312b536560f581df12e5254e0f289528ab3266c0f289668a8715642a14d69884627026a3c50f0b2535163278647001a005404d86b903fe3a22699c1c908363fc2366c00d0036035c8ed80da8bdf05640de45e98db217a43ec85e50bde1ef41f586cc8bd30f9c1f887bd0bd2) (q (ReplayFast.packedGroup 6 0x24dc29c89a6902f1fb425945d38c06048e27781230ab9020625988830b82166422d851f114e205c50a8961010222a445e85d30c1219f44bc919d0eb604bc2534817914e12cc44185c10b32116c3d68963010222a443f88d712fa3f2c057881709e1235e22d845f0166181c27748a78a3e14945078a110f5b180c25988830b32116c230845f053219f4367875b0f59174e30284b31106166422d84610ba6156a259c4b313391ede40089850f6d220e259899d1037186c93648178d9e0a623fbc7e90dc112ce28f84b3134d1f663ef92888eb316cc09a44b38a561d62040c45b08ba020425947598eb226f23e7c58521a9126623d8479000e12623dac6cf0f631d6c6c147ad89da048c2ad47598f5a24dc181875912d214944d1845b08ba1aa43d884b111061aa4481891718921b3c6c1875b077e1e9a3d8c5b313551eb63ac8969083614944d1860b08b648140ed8983015e1b5417c84f1189222b4481475983ca14b449b470b88c21174385472b8eda31dc8fd470b8eda47ec30c8c7687d30cb41e383e88de30bac48846cd8fde423a263c41b098d0036184800c8ba71d6c33e456188124242253c5610ba61592250c4a71f3a12847d444a7895a129c7ca46c78dc61f7492b45718ba617443b685708d5b18243df469d82861312269c03f09a6462a34cc3ff20791a3e30b8bb88cd3106c6bc4653885e103c30686528cc7105c0ed465b84ca0b6232cc3ef200d0b3e36286c6801b00341674655801a32ca329c00d13b9193e00689e68c8f00345134633801a330a007c00d001d17560068d268b47003434c4585801a27ea2b6c00d0cd1131e00689b288cb003423244c5801a168a231c00d133d0f4e006899686f300344c84361801a1eb2168c00d0fed092e00688a6847f003434e4233801a25ea104c00d12e9080e006870a840300342c241ff801a13120fec00d12bd0626006881682b700342b64153801a082208bc00d12b9044e006895881af00344a04091801a24e202fc00d031100de00688d6805300342ea4023801a056a00fc00d0cb5006e0068022802b44643dd400d803e006c3f48653002a003402f86628037003400a805f1335005608b81ff03fa118c3278647003e1d0435b400d80520efc006811703fe07f400a84630c9e191c6f38112801b024401b801f00522b1c00a8117001a07f400d87b50836105420c894301ae24ec1db8c82806f02440fe8201022e07fc00a8463003e193c32386b70e6a0a7c0a9803700522b1c4a1893b077e347a0a9c037003e00a408b81ff03fa0054231864f0c8e080c1b0814b125e1adc04887e9129900de014811703fe07f400a84630c9e191c35d809514e500a608b802902a608cc01b811703fe07f400a8463003e193c323820306c20d8c097814b0eb61adc35d87eb0fd21f7404a897313fa281450f8a0b0fb23fe42d78a030b86358a119c41507ce045c4c9815393d600dc08b81ff03fa0054231864f0c8e1aec04a83bb022500de01b8091128900de08b8029935200a200ac0150496007c744805f02a5005601b811703fe07f41198ac71586005404a82d0802b00540fe81ff022e08cc5638ac3035e06ec01b83c70c66092c11f8ebb04723bfa125d29d006d08fe01b83c703fa045c0ff8233158e2b0c0dd83d300be06bc00a86330c9e196411f83790f0a092a1bcc01f0fc6367211fc01f022e193c32c81fd04723a341bc84c7047d18ce0ff8117003e193c32c8f011e9a3a441e983791eb6131e3ee8784802b07f40ff811704662b1c56181af037600dc1e382d1012a005450986af1e9a16cc51242d1822e26a4168401583fe045c00f8ac70c9e003410080150cb2006c3558f011a723d3474883d306f23d6c3c287cf082a1d621e9c9f30b6627d2168c6cd126908ce02f83d3140e08cc17a89808467017c01b83c70466007c4f883d3140e1aac26389df086a045c0ff820105a21f2c0fe8ac31e023d6c0d783791d21131e08b81ff20f90f4e02f8037078e08cc4f88117003e0034100801500361f8c4a989df043e0f4c12587cf131636721e9c2dd1301092e08b81ff03fa2b0c7818f0103761e4477f423393e2045c32781ff0cb2282c3c2876f047e08cc7ad82391e0508ce11f81ff0466092c795423f822e07fc0fe8ec51dde08fc758403783fa07fc02f8037003e2b1c4c082f5140e0b744ef83d320ea27ac10383cd08623fc43d889eb022e395c3af89fc87a7017c00f81170e560f342188c8480bf007c08b8441132500de01b811703fe07f41e98e89158626a4378805f139a025450389eb040e27e43568ebc87a70f4c01b801f0fd61fa450291471ab50f4e00f81170c9e07fc0fe81b515863a2403e87eb07a500de00f81170c9e07fc0fe8439006e2b0c744807d07a7007c32386590fd236743b38d82856f081c0fc4037836a10e400f9147006e054e3f48d9c806f10e40da9147003e0adc3788439003e14b43f8401f803e045c32786470ca9007e08b89550052007c0488945139a26d432786470c661aec04a895b078600dc16e84c707a6277a01bc01f022e255401489b50122251432786470c661aec04a895b10363d542da89fc803f26d408b89550122003400a801f012e1a3c6ec81b5006d007e3278647022e18cc35d89b512aa00a4006801f012a2b1c6ec803707aa0d7414a81529037045c4da86330c9e) (ReplayFast.packedGroup 6 0x38e2160c63d14c6235c02991d501f90a5e1ed80a10c3a06e493640fd852a184493886731fda1d9c3a69147081e3ee4074901d03920aec07e842d08a6005416087d50ea103f68e183fb085e251a029c8d70c7a451c0a18611203a25ec21583c912fa03f4069816d248634b411183f5066a1e0c02940fd8c7a103c46b86111fda40743f687eb052e25ec21583c91b7e0b6c95980fd228e050c09780af0392067c05380a9209615442fc861312b2318c60f8bf918b231541dd82070ebe1b548e3495992b22ef45a88d7116ee2ecc5d5862b07761d7c36a8ff711b925f646b863d12f636fc14b87eb063d25ee31e87e10fda251a4bcc19f014e0fec4bbc0e91d46360c4b9c6431b75251e5dd87519c32251c4ed8bb2852f18f43f587e111ae451c0a192b30c2240747f681c90186006c4b9842b079225ac6df8471052e43ec23f8fd70ea21c5402a87ad177a2efc5b28b770de638124b9c63d11ae4acc8a381430c224074061801b01aa12043f587e10fda3fb40e4840f12e610b4183900d04ca0fec0868b15037203a46c191bd0312197403b84dd0a8925ce5dd8e19177e2e1c5b28d0b16ed25a6215904b222e114246bc96914c6235c2958bba92d3184431e901d081e25cc4b49271052a19cc4f48bd307a210ac229831f251218440e48669033e1bac05386c51f5525d6830801c92e718f4207896907b6114c050842b17a60f424b4c63d14c61fb446b8bba929f056c08049479c7e2efa4a0c03b194d03f694f80fd1b0518f6531863d128e2e5231ec9410a5618f480b80af228e04bc4a08a63129e2e540f58bbd16a22b649468b7717661d7c1dc92450daa147c5d5463d9282298c9188b9503d62ef456c8303251a2ddc5d983fd077225a431e843d1112200c29281350d52258a4b4d1470fbe0aac1ed81b91e79258e2d9875f0f4d2586111900892bf1b5494d495d90a632da4adc0d1003525662fe85ff18a1254e05a86d505091b4e37386dd003d1a9e35386d30e49253e4a9894e92af300c3e3495594c624de0f38b0a8eab099449b4395872a1d54643495385ee0bec620494f97be0c0c5fd494d80ee2f924a3c1e51615251644789438762061a4a0cbbb172a07c453146c3882e1b0a49ec7690b32280249dc61713ed1d4e27091630c4a1d4c2fc4939860e24f249bc713143627ba49ac6ab07761e9a464c8c9177d24be0a480d1216118f62118bbe8103020431e49118d521e9246bc1ed15b123263b78b8691030b9c1798bcc90fb1dbc10f8f308def02dc71d46338d560d241dd926089c7138c00d45e9a19e182c0e4861f09ea2714285916b0bf1003e8a3800f202d0176217805c8bc7184472144ed8fd62f4c05044618fde07da22fc7dd1e2d065633c84788103020427681e312ae07a44ce81951386118422f887d124a48e44ca83c90856079c49b840f08a249643f58989003a26f20cac08109da078c0f4899d12ae10bc2f1861513621f846eb926b135626540ca898e8bc717a404084ed0c02071c230845f0bc617a404084ed03d2267421781e7126e078c4ab81c70fc2103c935915b08a63ee44c789890626265420283291306109413088808bd3020427681e9133a10bc0f3893703c6255c3f0840f22b63ee44918989132a087c69745638e0e18ca0cac0810c0a1014194875f075a04e4910819488b71bdc2f441958102116c23081390ac502060408195136d231e7ff898c8b3b1a4c253c7ad0d6d0ab62808480832b1674156402d8836129c0ca802d01bd22ce0b788b291770234459c0d3202d205e0e4861109c217e42a7854d0836123424a849702a6065406980df2036052c339876681a70314069801a8f9f1f2c2b647ad8cda19ac6c1464f892e2bd22cec5af1355129e02488632446360a156c2ad09da25a430b9147025e129a2b9c5c3026900b60168d82855b0ab427643e18fba495c36c86df0f9d0ab61f08969055a184432389c2855b25a44ce81f1126e4a2c4d382ad13550f861f089b08abb1844259455b885e1f942b842ad8bfe116c22f859d08b6118445988bf05590f861f089688967189432743e187c226ac8a39017025e02bc25989a687c34a2c2b9855b2072183c7f69147025e0f8430a84a788b611844d585fd0aba117645e88dd24110f86040845b08ba253c15d8a2113da1f84514875f094e0f822adc4ed0f5a251c4ff85fd0ab60f84506455b8bfa185420d845b08c211744178a090c56236c46e88e1118e22f440289e30ab61d6c6c190050d9e273c17d878d0e491eb60f889368ae7255c2b989aa8e1718943294481883618444d680df00920a9c24086751b05174e8b7862a8ae7020422d845f136e25a40f6861503de17f449b899d134a269c2b9859da4aa13ba2b9c45b08c2117445788b3118e22fc2b981850ab915c618c902c89db02044db44b388b6118422f85d281030204259802913850206292813509da02044d58605038e16743d644ed8a3e15c404089ab0a4a13b42ce813489db12cc33e875b05321b3c4d5845b08c2117c2ad88c1116213b44d34571810212cc4d5845b08ba17ec301870b0a3e25e48ce867d025e1d6c253c4a71176231c2b8470b9356180c40b85250b3a25dc9448a0e810302044d843e18b3e1eb41f0870a914f187493648838d521e7a3d6c7a908c2117422f86190eda232229cc3131fb902064d587ad0102)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fc8f9861124ae0a5433989b90dd613943838a3908c603c416b49b9a1aa1dd44dc4a0385c61c824fdcd5d140227ec5744a0196fe27fe2dc89fd8c2e34224fdc617247224ac45b8aef0c5527e6310915693a327444f54519885a0c1c132864f15ea146458946cb885a0c1c132840b053e1b2c1fd47578eae37aa4f6c42713d927de21590568fa7188c83687d293db10a453f41a7a07e069c14f49eb8f5a1ad21a8c5cf15e9083e4f5859283e7102c149828903e61ee41fd820f041633220f9c29305120d440f949b389221ada1a8c3510f71113e21583c9089d158e21785628cbb11fc3dc45178c42145c4d94465860e19741118464844b08944f649f586960a724f1c17113c5124624886930b2527ce31188f093e30f4422646bf8c861afa4f7d0b5228d27b63c0839e93d715343c249e7a26a218c3df49e38c4223c43bf8d4693bf0fec3ab8c7b0b21277601f90a293b73a544ed8243049e3aca1a8c35107f5276e74d8ef088fb0c1c132840b23fe11f24e7c5f50ead146628c8ce6908f072c423490ba05e49a490b822924fe242a4e6c50b0bf1270e691800902ad1d5e3ab83fa800b102c14480049373116c2c2801f0dfa26e24dec5c313ad26de6148c2708da30924dac623251d26ce4cf81888e1f188c36e86e70e1e161482d450588f219e428249b18846107c5c649ab8d2a164a4d4c60d07a5264620c85e70a9a1eec4c887bc8b632e7c2d88ad2934f00fc89a49a38c4e15124cfc1cb18e9267601f8049037d261e1328986894305bc0b584a093371b7451c8d8282eb1c3c086417382ea05cc00d44a192b6405a02ac7810ef201521a7c4a1069d265e3698d82932b17b457a49938a9a435a4bdc16f12f5256e061895a93231b9c3b3498f8b5e16e457c4333866633a2331c4170bce153c33181d901a2055a4a3c2951b061b8c3f8493f8b5e2e4a414c5fd0bfe2ea2404c5c310511d561e583448ae70c5492044878ede1a1223bc62708ee42f486684870ae60c1c4b587548ae715cc3138477217a121c311842f219a20245338a550fc20d146eb926b0fae29841d28a5914ae1da42d78876890f15cc3138477217a43344048a671c0229a449f900d127225ac1d28a5714b21aac243875f14c124fe2b98a690c4e11dc85e880914ce295400e8929100a1bcc8018a548ccb24fc79c457383ce189c23b90bd219a15cc183900d127225ac1d28aff1602199458786ab00ba2c4430b84870ebe2c22332c4770c4e42f464e857383ce11dc31390bd219a2bf440485731622188c1a287e11bae194c5848665160216bc10f893d1e4921de3af832920a221dc69a457383ce2bf44048b0f0c2e007449588b70ae52026205831502821b8c3f58f2107e20a7c050835b194915ce9048b088acb46140c4865c88ef15cc23b8cbb0a8f403421682650392451c9598ce9024e0d5c0ab44778ae615942a3898f0d8615cc13280d50392296c52f8a61228e405c94e812f028602bc0618a5700360ee43af899114d2188c21a847719d2231419388091a01151e2b985470acb25ac49c900d085a1b0c13281c9228e405c6748143035606e47f780c30036125c2c9454783e2263c2b9826501aa07245c98b91228e405c94e812f015e2dbc3af8991173610d46749163199e3fba23bc16f0b5e17f423b85650a8e11b44a38134932317f431387c10c2e1fc4904925711ba1b3c92d498f882e15cc1858265253a1b8c6528d8292f705ac00d48818b7227522b9c8810ae625ea4c5d20911be0eec8d149898ebe260e91c876f075a439a4bdc0d51afa298452a85af0bc647dc533893b9c0200bc53445739102035431381ed0ae64a745658ad515ae042c49d90af23ee25ec56f493b862a084c7ee8adf12762b3a2b9c1ed1102189c2b98acb0bc647dc8578adf0c2e260600e892b116e25f69048ad68ae7220406a892f202e12042f191f7018615cc5b08bb111af2ea44be8bae8ae715cc5dc8bb716c61bcc00e82ef195a24a22b9d1470286006c0b7812f11ae15cc5be8b5912fb185c4acc9db003915ce8a381430ae6006a458c5c312b115ce2ff816f202e02bc8a38143025e1d7c24b8573118222f445888dd2412176c27984ef0d9e11b46c181350b86168c414912f09b915ce2d785ff08ee15942a3846d0ae62bd24bdc617003a491c49548d7978a2da45bd842911ad256600d85a32529220665d929d01aa22046be895914c2295452b83fd0b5e0ee43af897b228e1b1c0978a67030e221c44688bd246925ee65d888112b229842d78a550842295c3618e0114d23e443b78a5902e2451c80b812f0286030c00d88d78c42235a4acc88114b5251e2e184930b1d220665d929d03e232ec4408b9b0c4603545c885ff17261b0c3138b6f228e405c36381430186006c0b785af0ebe125c1dd812f127a163c2c985470ed2157c90887a2927b170c2a2488181aa07c45c885ff17262d7436184290c4222045b79147202e04bc0a180c3003605bc46bc4970c2e48243af88db11ba3f7c45e87c71a6211da440c6210c2e1b0c7f6803324a6179c061801b02de125c2cb893d15e91f561e891048ea31dbc8539238858318f43f68bbb01fb2554029c63d081e298c30888d71fda40748a380af025e014c9388fb90d9e03f464e8e4311022e1c5a88a5d16ed03f602982950c7a184493888d71fda298c07e82c10a3e) (ReplayFast.packedGroup 6 0x26d2118c1111396188c38982309397044410085ff15be26d423b8a2f03ce2ae42068611033e09ac0858a0713fa2b3a4dac201022214bc4da820115922b745009017015e272a500c20115922ae405b89cb821626e636a886b12061a324dacadf0c2e17fc4dc88db1fbe48e42798ace80fb1bec03e4763822214bc3b1499f8cea19e483148f1933e33aa100c20111e2288465d48f1840211dc0f68d75197629a42ff811113fe296480b92b301b609ac5034763993a32ea387c431212108060f782008b6314a42d8435188da2dc2100c20106a22dfc4da85ff022216e41da870f173228045cd922f22c614a45a490170ed204d436a80af0d5221ac48b87a48e1f04441a882010bfe28044208b9a87bb0f741a1420183de26d41a8870f0e2e044431382008e1f0d4447843f981d603bc00d40cb8862072420b82650196272a100c431039203cc667800d140505d630892570df6044a09dc419086a0c241328815027617ac01283f90d9e03247ed87bf021a08343b18200827710d418482650e1e04ec7ed80c9041a05d24dac35100611f563ee89b486a30444216830d14fe44142ff852f158e0d4480b8a11015e042c3ea8d770d9e2bbc435890314361a345ab4a1b8d1a286a577ca110bfe2e2c4ff8bc48fab044453f8351085a0c343ea43518c4e04441868fdd2566451c3088ceb216a0d42574c8050d190d462a78621133e14a4284835092cf0c347ee826512cd2b1e186826512ce032c4fa48218e62208253fc111061a14bc0f18b0f14e601745884a738b7217fc30b89ff0c562c04470880501e6003457d86f98daa1a3617a923e8b3720542cd86cf0dce009434686f901ae03bc16644f381e6003214fc1e316210446088829f142213cc512cad503c62c1a279c111053e13cc510ca111ae913ce14f811109e62b2c0f18a1115f913ce14f81110c4e13cc323805d144a184418980cf15722b740858a0f880e02dc278c6d509e1279e47d88d7989204d2440c2e9247d13ce14f86230222078c323805d144a08c46eb861106262c3c3768b0115f613cc7f182b289e321ac42c8ba085671094278429f853e22041598b6091030a7c5d842b3853e0acc2b8ca5f03da2b52278c21f15ed0ace159829f15a90ace14f82b311ad0d1e30b920917510ace14f81e3160e044418c87eb0bc6451c0a0829501422d34097842b0eb60e945e98b8316e60ca420183470566219214fc57116d615c44b4857115960a7c2b88b6903c62bf48f98b430daa405c05786170bfe279c31588dd10fe13c42948a0e8ae3220456f861711020a7c2b8847715922c5c4c7c627115b42bc53345718c2e15c42ff91f31442220414f8adc910322040f68a69053e2f142b891f316ae0b8c36a9017015e263c435890318922112435c5ff116e22b443548818c2e07b414f888108ee299c58b8a529103185c2b885ff23e62204510c01d0de624a44958805116e13cc77b862a910304442b891f3202e0a7c2ff8880940f451c20681c9085615844238cea91032d5420689ff171614a408e811b174a3f746958b7b05ba081c0428daa8ae30a7c2b88adf0c2e17fc56e8a07003915c60f185ff161e2c4400e861711010a7e088829f159641e48a3812f0fd60a543ad85e303da29545a18b6b063215c4050842b074a2f4c5ad8b5908060ca41a3923d10c925a656581ed14a91b6e0f18afc853f04443f58627053e1b6c6ba8477101a19a476e861124ae0a5480b80a90dbe1b640ffc62113f203842fc811303fe12542f640979aea405c3f58edd014e00449599257081e10ac0a08451012e1ce41c188f28db70a7c08887eb0c4e28843f58319014205041f880430c4e033c18c814108561fac36d8ace853f04443f581ed053e35d45348d67052a1d6c4b48a59076a28a664d923892d31fac6ba92570dbe405c76e80a7228e0a540e4840f12d10a7e08887eb0c4e28842ff81e3063205042158b0113fe2c42021c3190fd6103c79086e30546010c14f46db92160b7436d4a2785ba3d9a3e1c61713aa1f0a512c40f1b25259e20680cb12ce2c748584a21852a184431085710632149c8ce842b01424acc2e7835d02ae42d465e9124943f0fc40a04a118c22191a3f2c7e51421286e4fe8b46942b02d46b04a1383c62c3a508c31919a5202e4fe8b5a8b6316dc2d8469b8d36202a507cb5f08da2d8a506cc791931279e2dc8aca82cb1f840b249538092279a3a8c4270ea122ce17d89528ac7158c5c0416b82d622ca2b0c42b0ac1282e183890893eb4034132842d060e0fe420589f485671094159424b8836092a089c41502261eea504c5ff0bfa2bca501c7f124ae0a5433986eb0ca21b247794765882a1d943dc44f38daa280a182c6a908da12d2088c4f303de32ec0188ad5159647cc564830515be185c088852f15b9281e49588b71373042c31541118daa0442182cacb060a2b3c8f98ac905be09841ff9017015e2b544dc83b10fba281456e88870daa32524bac97520d528161ff8bc893f7223c0c344f389e600c465d830525522bbc5ae8b91173617fc31588db1fbe0fdc478c52f17310c168f99017083618840e4843311e20c148e28d5119d513ce4fd8cbb0c4e2b4485c901723e62d745c88b9b015e2d242dc85ff13721f745cc86d505c6281c31585db09e621fc47d8a04940f23844028a05989214a45c749b9a02e)) (q (ReplayFast.packedGroup 6 0x214c44384210d69137e58680910c22405c7f680af16a62d9c5bc83ff0daa4a6c429888707470ee40c342cf828a053400d428d90a622f4384889d0abd099e3af898c84c718447f6823ba4ae38e414a40ed84ce03b20bac4e51fa9055e26f86ef0da2098c1d1409195b6024442d852b15aa055c3f68ad70fce0a642928801026a1aa423686bd1f39055e32887ed02ae186c305823b0bd2433c7e581c9053219f41ed857d051a02845038bd321f240cc65e89910b2d055e30590cf1f96010420686ff0032055c30d823b0c16072414c81750afa0b3a40fc6f3090d1f9e8558a3c8ca3187493685250b9508be7e5867d053219cc3f68609081e067c37d86eb014e02a432886c5045d082e105801a8ecb11b47154091812214ac56d46b585e248aa048cadb01221d9209ec6031ff502465688ad50a5a253c0488adf084628bc18188f70c16105c0ec8525026a254c56b86a90c16105c0ec812f0c0616cc236858d0c7a245c1ed8637027a3e5a2c6d1fb12421f9a048ca2f060623dc305841703b202443ef8e07159e0f3c1ed881e827b18743d686b5201e04f424a858d0b26003c2f645658aca2e823b2cad515b6216c3b2894fa18228f23b2cad10eca23dc80b80af15921b542928135189223ec43f882715ad245e23685b31e8a18dc7a0485b8a5a2b6a423c60315790fae1fe83b907d515964f08a04824f4034132842d19d2405c9599147024e0d342b2895a890f24a4430892710e6121a1f5c9fb125909ae1f5826b033d076e20984b9028e13140ed480f8ed247c2322c2fb23f2216c32247e78b3e3302117c22f1f96072430e852d0bf208ec00c880f23221542117c1c9085a438c2298451191a1bfc11782d888cf119c2e88bd08ecb0be41818a308d6b106435a868b0dce1ab2199c26508620cca38dcdb91b0a338a37ecdcf1e8612ac7a6468585d21a122f4c7e7138a187c27a81c90c1617a411d850b254117560e48417130d168604b85a10b6313b42ae85b082271f7422d81130c7e1752326c7691971045e3bb815b022e1d922eac6fd0ba913b604b8bb1012e13b42d0c1ef172113b604b811109da2eac30b80970b4113b627685b10c9a025c5d78571202e47cc0578b4d0eda0bd41e186ab072627941ef83d70852243c5b08853061a09fc7ee820716e5193604b8111175516865c1819d02be1dcc49390210b422ea2276c097176216c404b81ef0c9a15c45c8831909d919360888097175607bc04b857117222dcc18c8cb5028210ac5c145cd84d6006a2d8c0971449119616e8c6c87c7116c3ee894f0dbe1ef204bc1ef03da0f8c0888097006232ec5a48b950b4e405c057852f13722e6204bc097022210bc2d885cd03c628fc1e1805d068a0c641e284648b63044404b85b10b4e18542ae81e30bfe189c51f80cf15fe100c20787e100ba438c16d831915fa2c3c13086d5040e408c31545cd8fc232822d8c55d13dd15861248eea87c70f8c01891f314b50f8e1f1809688cb078c2ff89ef16022c3c30a85a70ee21aac2d8862a87c747dc0f18165147d0a26144864c87bb09ac387429f87fe0ff45ec409783de025a065c3e30685025e0f680cb012e296a142d0b519aa055a04bc0cb012e07b453440978196025c14f4179885634a4051409783da044402985a707ba04440298097202e1844206819f014e02bc2d381c914ce294c36a886b1256245c42c819d14b215841428a56812f405c00c8c8d228e044402981c90c4e1fac14a85c90e4e1fac2d38179012e3a7c0af8a5887bb044402985e32566451c20686170bfe299c31588db1fbe067400e8a5914aa10ac1328465108e062214fcd75019714bc14f80cb022247cc5e28e190bfe2efc2d3862b11c2201437c8b5682632ba447040cb822204c406586170bfe2e542d3862b16fe276446d40cb82620a7c29781110c2e17fc5cc8b950b4e18ac46d88e11fbe201400e8b5d01e6032c5a486d501e6032c3468b4882630a7c29783dd0c2e17fc08881310b9a169c31588db11c23f7c402801d033a2d6c5638b470daa286a2e6c1110bfe27fa098cb8b177a06743b9815f124e40840988bb687bb0a7c297811123e6103430b85ff07ba17342d3862b11b6237c7ef8803003a288492c83a50e3528862ff862b11c2201437c8b428b9b103430b8b510daa0bd425b8b65061a438c7ee8b771a56081c80a85b90b9a3aea1eed1f3081a185c2ff8bbd16aa169c510830d24b23f741d28b7b228e100c103876d025e18ac46d88dd1fbe219c1ee87c694432ef42d38b5516d20b7421481c90eda47ec1e18925124e214c40187a3202e1d6c0578d830d9e470c322856116f527fe4ff8b868e371db4511428588061db48fd88c3077a27941ef871b05090a7e14f81111c3214bc4f785ff0b4e078c587862b11b63f7c00e8a7315f9280e2e48e9c8ec706743b149ef83c62c2a4dad2b313dd1ed63b88b8c8ec725b45ad411184022b540f7811104022e42088c11104022b52088c2010ae2044418682010ec601745d84763822208043b18a03158e2d341868baf228e04bc41486170b7218ac4da88dd11c23f74433880516e60d243da868c9407080451249b593fe2e0a2d8cac511bd08c61ff83fd14d908061188cbb046200c410089b515ba2b4480b91f3015e2b2436a82f90b6214a44358ad31403240c62449cb8dda27ca4dac1110faa) (q (ReplayFast.packedGroup 6 0x103c2b18d1b138a101c5d6898d10a204fc5c445638392451c488901688eb199423a445796a6047416d845718022c7c10385630a46302a2b1cbcb10b2201c8348c0c88af03342078345023a10ac1da82db08ae183483b85630ccb0eec5bc45638de611d65bc82070d561c1222bc2610de610a468d843f961a101c3268851131a2eb21dac0cd068a2f0a0fecc01075a30120bcc0cf0daa2f3c41b8bda819f302c41b8c2e80fb05e406681fd061a456c02e8fdd076a148c5e180cf175a2e2436a86ab05ea1dbc21f807d1292000a21fcf571eb61bec4b98784876b03340fe842d061a05e47ee805d081e496430889a5228e076c6bb835d01de1bec41184a70dd6190c3c286ab076a0bd45a943b59eb23d6c3c78f4d0a52173a0fec0cd13c211d406781fd00ba2f0c17a866483fb11d406689e1076a103c16d844b087e19945e1892317122d9c355821f03fa183422b86470dca05ec43a89af1d1d07f623a80cd13c205e41da844b05b619945e18b671712087c355843f1246103c38381fd0ac61ee43358f2c876b033c1a28bc30cca0b6c17183b515c919965c4883d16cd11d60bc80cd081e07248a3901708ea2f4c6bb8441069a473223ac9e10a5211d435e85cf15e22b047bd43b597120ed43b78b6705c61bcc3328f3a93c305e4066840f078a0d144d489e115c62f3c0678bff0de6405c50391c513cd278629180cd081e05e44d483c5065a10ac228869b13c22b6a4f3c3c31bd127865d686d507861aac7c049a9878a0cb433886b708e61a4c0104179819a05e44d280cf019a26a4186817916f218342079077202a14d435e49a9819a05e44d289a9019d1f9e1d587e6935303340bc860d081e41dc5bc89a900ba2f0c17a8207202a0ebc4f08ec0935318341c084b308962f0c4d483bd040e1aac76783af1da627863798b6693532b9410386ab07761bcc382cecf075e3b4a0bccb53019a26a4207925907a203344d4840f175a1b545bc86ab01e60c34012817904be0bd492c83a50806081c38286ed05a60a0410e8855109a096a382c30d004a05e412f870493b31eb483f49d1a02a2de24d4c9a916a62de45b38bad1786100c17182610daa1bcc10387058502214c38249c5963e2c845a08d05164d1c7e42988fb0e3d26a674180cc932304e43af920d1aa926362039266819b03345cb49538786253e35583928b5716ac47b4943989606f2488c977017e0fec137c26f23863f5a08ec11d202d217679a8fcd1d6919363d48fdf10ba21e432687c48fcf0ef4609473d88960e02383c42f0fc210543128b8103fa1f5c38387b90dea1baa364c013000e3202101c5f90a9a080a066c6c9019a42ca387cd55243e1412364c4390acb148c01541198b522442066c41b019a04645d641678dca26a208ccbc116a610e4274802b05f21b541ff818302322b0439e87e7087904665a98bc10daa046421c87f109d200ac0c183c121720be40e4841b24ae0a548a390170eb619cc09780af0dd6159492286c916ce1c3c5bc411997822d4c36a843909d200ac0c181e1161a0724308841b228e405c95983c1015e15945b391630e26333c2ce8bbb12861c3c3be81670b56076c0a3826d07a619dc2e4822312de04646a74943a02e02bc8a3812f16f219445da456587fe15923e7c7cf0fad248620d8d2a9027025440948ff82b609c433d914091ef1db4873896c91b314bc01547ab837a161c0e2410188b6040494785e50045045e7ff83488227116c3ee811302fe1df408b46678dbe1d9a015cbad00562e5a15ec30904ca2fa414e82bd024100ae01580911782199c3d587c106121fc435582ff166a3d723d5c3bf0cce47cc3d548d3963e2c9c41ec6f3106f121c1c347ab85fe108c5b38b0d0de6100421e888b0ddf201480146d18846344a333cbc10f82199c46c83bf05fe108c21e888b100a2d4c36a86ee8d371ebc3d54667a53a08ee3f8823a805700ac5cb4505880a331216ac40511fe1d7c654427191fe20f46aa4037a25e00dc7b6426984d2234a133c1b91a9d00ae5e082d5178648bc015418784ce20dc47f402b96ce024434d88f7030e100413882ed17122de41d88943110a222c4448871109e200c355821f04b6097401586671776242c5da85290a0a1b445d1491781e233d2333c3b10ee234ec3d287a10656167c333418796ce18942008b79077e1aac1e383e90592061c5da8bbb0ed222242cf8d6a91ef23dc5b384010746221c4338b89176a099e09c826691ef2d9c20083a3110e222c45e8805176a355480189cb1775227628286d18d7a11b478c469ba3e62c32164c433208e0b2434d87da85ab0b545e046b5911e137e1dc869885ab137c04882d51786073c10886d5016e100430390310da22de420a889d077e1ad434c81d30e7a04bc1e39225065a0b2c3d78e20913b1b5417c87e791162014377cc490a522e8a368c6d5016e0ee435a906917691ad617c8839106a215c4438c9707be1a6216ac2d516822ffc3089017228e3fb436a80af025e308462f865185f2494216ac4350c4a0b5458c8611228e3fb42408bd717ea14a41dc8be713a21aa423685b31eda06e47cb42d585aa2c32272c3ff0d690b5636a82f922c61c4c079843505aa214c29489e685ab07243089017228e3fb420d80af0286325c12f82d507f60b641c88c7a89bf137c20081cf04222d9c05b86d52536) (ReplayFast.packedGroup 6 0x15c24543858eba152c3b5832b070919c61f48b108cab4a7450b81108aff15fc17682df16a915fe5cc82e3169115e60ba8b58873b21ac49541758caa19c494e817505660d8e57e81e714a905d61e58345253a10243658afd16d618040f38a5502ea10fc4054175a53a2bf45a183cb068a2dac30b860116d210241b18b5b065a20947dc869b05b61aac0ba8b650eda18ac47088df100a200c392879f0daa1d6c6de8b6082eb102494e8afd03ce29541e58fb9065a1a6c2158601068a2dac0b88a190e523604520839d0d3e1da404481c30afe15e43e186ed13a605d41e9436396d618044fe4269865a189416487690f3e1d6c1b18269041a056a36dc32d02e2250a338c65516ba07a433846cb8b5e2d8a350c12f23951a161e381710f020e7c35085928ce34a7457e466b89c21884478465596b2195456589690b62269436d4665873a0e622b2c42f0fc2159232accbb0c761684565463b8c4e17c650b90b88bd716944fe459b876648722b2c4091a39158e10f80ce86eb0dd415c447585c611d229cc5af1659144e10f8f2480b34014374831300b241ca1adc76d06b5121e2d2876d0f8511d630b86f30daa465a1b2c3b114510d6e37987c286871d6c47b431d8652109443442d382d23352122c6bd1f1108de11b8db31dda091475741818016001c0c042a7854e06fa166cde1032e39d211bc237047209446e142379e5208dc6fe424d849a0a6e14d824304b2370214dcf27048237ea126cf811bc20914786415596a6081c5bc41339db23e244ed8251045a01a46f2402b8a4600aa03ec0c90c7500ae015807d08320a6c189813304ca282c216859a826704cc14d82cd00fa0c4c1268154859b059403e415596ce2f0c5c48457178104ce015807d0a720a6a006c309001a3fd40778654808717ac2f887cf063900ae099829b008610b403e83130056060c20c89f08267010c279807c80870a6c169813316f21fac03e8f210056060c3f28cbd23e605543f3802b00fa47cc5e18b3b06262e243b780431ced04ce5bc82cd05a601f414d91f3062600ac20c835b0fce2c345b38c310266101468d87a917122eb41948cd10c0e2f044198865070e074c3fe834286b70b345e142d380fa0a6c21582d30fd6423a169cb7900fa0a6c8f982cd062600ac0c18bc316ce2c340998bc10de61aac17481551cd20ebc73242cd80fa059414dc02b03060b4c85c427983a604bc0e081bd012a171a0a2c1c306ba06fa015c52f005501661ad80a2805701f42b2831310b600ac05083cb070100ae2b2885b005601641e5807d0626402c1f78939083210fc3e080f104f22b8406b8a450f0e000c3e08787148a2e245e086ab07663cec7c38719075e3e3a06bc033028a022406b41fd9252218449388730d090516060803312f6242c48b80d681e310643d7881106c60d9414d814501da006c04480f10241016603e81fd019210642b2885b087e0c4c2438265085a03cc02c8b130026142c28982cd08ea1b2c2f587be859b099436786e70f660b34012908319d1121e5e0856500fa106442d843f00562e245b38457870e0af6174881e83fb01f420c82bd1782216c2b2802b00fa47cc2948419087e115c58f8c0503fa300460483290d520ed4606445780fa106421f86f317120e1c17484868057148c297802a849b1fac22c8043943e010a089c2a1054619ec1f8878a8057044c42d807d00560c4c02e8c6708ae24e4126445780fa0c4c02e8457015e47cc5a08c3318420ca41d682d518bd11d6189845b84ca329222bc07d06260174633845700ba27d4126c3cb18220ba412642bd81e60af222bc07d062601746198c21075a0ca403e831300ba308463391f3168214a462786a918be0ed6282817fa492258a089c07d10b647cc1da8419087e31140158b2f08b6044c37183170fba30ec60b8f211e2e41b40bf88ff187d10fe18991ce876b148c21c88d885a747cc03e42b38fd61f42140c1010d3e0b4a12dcfe5056504fe07592ae819f3c1493f8f66819b045c502407d8a5e2f045a980cd019e0c3403e924b01e604fc59a89d082f31d6c6de413fa1a21ffc09040cf80fa0334207813f07960d140bc8825089a0fbc22b80cf180a304454486ab07661dbc79a8f3b0ce22252067c0cd00fa04fc1e5834502f22094171824d0de64a744698523019d093661986ab13920ecc437417996ce033409f807d07960d140bc86f3178505e612680cd00fa04fc1e58b3504b5033e35580cf02f21c7c4c6425b8d563f9c5c4424d96ce2d4c12686f304c201f409f80cd07960d1416d842b17d64a7468d8523087d093603e813f019a0f2c1a282db081e3ee4196869b13524a745a086ab049a096c20382610502214c47d8880849b0ed4126825b023e37ea1dacf8104b71b542918c56827f01f4066813f07920ed402e845716ce03341da805d00fa04fc1e482e304b6304c41e8c2084b7033409f83b500ba0b8c1d28475043e096c6928bc284b7081c42f884d0d56096a23ac0cd00fa04fc1e48b88876b033439e813f80fa03342078345027e473c1da8457979e2ffc1748474876b115c60081fd040e2a241da445785c6158c3798457106e304a2b1cc2108af0eec10383b58d56217209fc3b505b6115c09f8475979e20f45ed413f96ce03341c0844308ae0ed416d8345081e1bcc09f860d20ee11d209fc07d019a)))) (q (q (ReplayFast.packedGroup 6 0x18540ba8bb908520fdc379892910c20ae410f8b8482c70ce492581570c2a159c0ba83cb0c4e096c5878bc5080e25b44928927106a4084948815d04f2148c0b1425b84b6209416d83392496055c30a817504c20d6c58882a305950d6e21483f70de6249c494902110c24a4415c815d043a0e62165c5231761096e12d8bc513fa2e2a12dc339249605d41658b0104b62c42165c339249605d40ab83cb141e0b2c0b3835b06eb159c3c38b8d0d560ecc10f87711f0e11cc78842cb97622e0c12dc6f304b501f636d83cb08120ce41a2807d0b1e1fac81c81571f7203742b38787018e079c5348a5f0eda1bda063c0c7160d01f603e812d94c2079c584407d8dca0f2c1a28513067216bc03e8955025a05d4165831f1fb90b2e17182610b5e1c0c51f8a6914b227b40e384070eda1f1c3798951124e24a4810886106ea15d2096c3cb068a1b942d78513081210e44f481310e0e169c19684ed2396183434d82cb0a0d01f619c856700fa04b438345138c2e152c700412d8796102428984ed02e21eac09647078d561c0c5348a590ede48e41d98d108e07079c375cb0113fa2c422d3c5a703ce2c1a36dc3cb06722bec1c2834503ce2d5c529924b056605d40ab835b16a917362e692088d4b148c6ac469f867210bc1a287e107963284018915b1ae9190620a83c70c81080e310820305ad1906276833102e206f2098c6d5026218aa2e6d0450e49169e5c8924b14bd0a0638187dd050240aa2c7c415079639022b0c73f0e8e495a198c32d078e0cc2289c3cb08120cb4198c4ed1895089e89e83d3044e164c04b8c19199617941988c9087a744f41e9910289db0cb457582cf07bb07341ee44e388123902129c7470e82094a25bc7bb0e761efa231c771159d0cae08885a506550f4e34f859282cf18fc320816681eb183c07a846286870b1411184e280e301c410b863f07a50cde6dc871b1b0a35346f841fd83fa3d52107c5670f0e2bb431385c91aae3efa0fec5611bf1078e2e68b1282f70cb420482c30731025e107858e80b30c2413284110e3900c60ab85790062016456f842923f624ac45b861512f900c602c80310b4a159c21786270fc20cdc49185c90a262b3a018c5a50c2a159c3138cbb00622b442f8882915aa172404b8add02f6210c567417b87621f745e98f7e812f18ac46e901723e6214c057895f1591016604b84b709da40e425b84ed012e169c0f1817b08560cb41e2860d03fa269402c8c9116220f0c1a141fd896e025c0bd84ed03da35d41748a07203e451c2148a61238604bc2fe87b11ff105ee276809703c6057c4d28b0f16222c0421491fb0eda1bcc0fe415f8ace1e1c0bd85a703da189c1748a590eda057c50144b7812e1c2c2d0409783de189c65d85f1012e2e4223ac40913ed0806312915882af055c03e80d704020acc94e8954868f27bc56c4201a0720caa06bc07d02ae035c2bc40f1934a014a06bcbbd01fa03c45d585ff0d4a08045a88313201610bc06b420187961b5494e8b0b141e18a425b8345177d03c65de80fd134a2c2c0f18ad901fa269458583cb0c020d1406bcd711c3200bc5df407d82ae15e41a3807d09d20804159847709d2080463583cb08124a743f580dd1f72031c0f38a5314b202dc1d98e24818f17fc5888e4713fa2c0203ec0f109d208041e58409018e10fc18980d700fa1132063c4e904020f2c1a280c70aca0a8c30b847516aa25645a7447589d208041e58345018e159415184290c2e17fc2048475016e101c5db85af0dd62e2c0b886db0e5204bc3b4895703a51bae2ff89fc85472f145ab8bb90b5e283a078c4e904020f2c23b80f1068a0a8a2a5c1e716210a8e372856503ce38045298b1714d103c6274929d0401035e2a5847680fb0fbc1f880f100fa035c151456595f62c44587842908e9031e019814b24a602fc06384c512f602240de454b862602821a3c1570af2152c2b2852305662ebc3aa8bb1003a24ac45b83471761096e214825b0f9115962b28a5f03ce4a745834565a07247742b286e506b2147409a85b70dd6079c49d46eb96222c2430b89748acb11dc2b246e5a10a299a2a5c1570af2152c81c81108a971a9c2a546cb94262b72353c5230221152e2a58d748ce32b240f68a528a97284417486170a96299c4ac8a608a97185c31381ed130242ba174ca6903da2b7a0abc4b105d2152c33886a503d2055a352c09715b119c62588b948a9712c41748baa8a7716dc59444b185d2020425886270a5e42f2258d29d02210ba61748080891707a458543858b5e2d3a174c53b05d10d6630085fd16110cae2d08ad8860b41ac09a42e99976477448d40818af235ec17481ef03d2020456c8157a53a2c2a040c2e903d207bc0408b0f253a2b72040c2e905da07a431386550062259458485fd0b5e148c1ac83050c5617742ef861716220fa45808081070a2bea040c3b105da108413083ff140a2214445815710f222ac402832b01010c162d7896511b60c147ef8b01003a19c2174cb99172a24fc32a80310c4e2c0c5c982e92552148c1f4835916fe283c5a4838592161aac10f8529113a04d2182c8db11c222dc0ab88ab100a0e1404042e98caa00c45c98b030c022664313852306b218ac46d88e1116e3f7c0ab88ab100a00745cd83e916fe0e1417480818d4e1a9404088a1108a1aa423683050962) (ReplayFast.packedGroup 6 0xc16297806f002e00c4313823a82e7106c417406f8a4601bc1518b4880df14840b983470a460c8400b9017228e050c0698b93006224845cc8a5b05f62dbc182806500de02e47534347802e451c0a18173172600c44908b990a46296c17d8b6f19fa0624182c325040e38f428e8103026a36ac2d681b71d7505ce291801703e2451c018892114ae07c453382f9064a081c1db8ee9037205cc75d42cb8a6a0c12146c5390c5508465bd8b7d003a15e2090c3a3111a22dc090862a802f246c29780310502189c1088017068e1a920f1c3b71dd1005e090852f0a46356415c83590c4e08441ff81e900620a04146813f0daa005c57e856504c210841b0862b0bb617742ef86150a52078c09a89e3137e0b8c83888ae802f04fc31382110daa00c414080170c56176c122852906b5005e018828111be239c401888f059603ac2118016851b0a3429180310c4e08441408d590a5e0d1e58182b9027e02dc83486d51072215c939428d8a5e0ae401882810c4e084420185231ab207a459b8599027e1b54146834715fa0d8431585db0c2a078c2e18135074622e44df436188420a0435a88e6868f356409f86d505720a0459b8599068e18ac2ed861503c6170c1adc135059624744df434785720a042cc88df10060b2e4079162851b00c4140859906b20914075813f0c56108c473888f002d0a061408b6e82b305640e5916c850307a457f41db875a0ca43a840ef87fa03ba0bcc4291579023e3af808e821702dc19483ad05a903be1d386d0811f0eb4672407186520eb43874031806217f42ff8071011e03bc50b80f395ae07b453040ef86b200c2047c5a115e501c601885fb1fda0d62018c071011e32ec19c808f006201c431380f30b420444085831115a22b2456c90b9082618440ed80ef05022b7c2118d73125a223c272410b811e03cc08885a115922b7456c832b06622b52079c08f00e218ea047d29d068e03cc219881d0672023c0ab8071021603cc313821102ea089c09f857f0d4a0f1c196861504c2283c36a8b030c56105446e82b910a61524384828d040a1a82079c0f300e20b8c19c808f02ae089c30a81750c4e084409f857f059604d431588e111be1054402880306b6356435487710f3e05e439242cb821601c419c808f02ea04fc1718157044e1854313821105960d6e5078b030c560ffc4a288e6868f01c419c808f02ae185411380eb02ea27544b642cb8a6a3562113c5671abd023e0478841044e0b2c31380710422042c291813f1ab21b546ac81350b6e04fc35482b908da1af47d886811f2d0cc630a81308597023c21a881d05950b8e5bf81e916010b2e31380710422042c09f82cb0a4604fc09a85991ab21b54098868d0bb623ec43f89bf05710b2e2cc85c303c6185409886a482f31b3c0bc40eb81d62e6a15ccb0903d22e4a159ceab03d23ab2047c08f0a46042a129c76d0f69023e0858071048a189c1088d59011e0e941e382b3027e150409a85b704a50ace12281210261094e357862b11be239c401888f0f4a094c5cd876f16fd094e4d884e4848b185c95480eb83d22c42047c0eb011e105427683310389023e038808f03c6357c075810b0f0e09141888541026a09541298f7f1f7e3d547cd8771087626da129cd5f1a6e1abc3a08f7a811f190408580eb048a150409a85b7062201c46ac8255011e3dfc7aa8f9b087611b45c9408f821603ac1228541026a16dc0478a1d17e2094a122c0711ab2189c10887f1027e1b5411381350b6e1aa47dd86d71f6d089e294810a8243391c0f4893e81d701c46ac810b0c4e08442cc80eb1c3204c4090813f961e07a45cc41218a82171a075c0eb01e714bc08540eb8c82189c03887f10b86091409a408f806610540388d590c4e084408580f305660c44047814d0242022404a81a906c234dc11380eb10423dfa090c1c3024203ac4bd408f82160c4403881c50112023c69b8c4b00363dfc1f78731027d0ace31387f11c6a02dc37541e389162e52079c5c3026a0ae418880f3036e0acc09040f3862200cc0798089011e312c00d83ef01d6078a079c31101e6048215cc5c30fe20912159c0ef01d60b3a122cd370d5e0912157cb9103e2297a151c1f114a5096e0a680930389042e94e810a82e735040f8893e82bf2e6c0f88a68821701c448d407d80fa29440f48aa280fb079c0f88b3280e30ce403e8031193a1a7c03e807102be4a2c32a810b0b622b5470c8ac902622b720afc33900fa00c4204807124b20e9462686cb1ec63ccc3538347033a1dcc49388030b4a4872038c07d067200c464e807d0ce2189c45682f500e21a7c1e28d750216189c0b985c900a61e1c0af84631ea6112c10741739aea189c08880f5203e125c28e81350b9e027c35e8501066d01c619c807d006210b42048451121235d40e48345228e1844959825b065a26a41ee817b22120b0c0b982af00e22f9212dc6271aea042c12d85c905821e1c0af84631ada3df212dd147028e4acc30881c9067200c408880f502ce13840c4820282c72bec0f38a5280fb4a7403e82b30d3e01f419c924b02ae096c0b186da84b7159c6b8416382c62edc0b18339249605d413c83392496055c30a81750796102412d832d1f722ee45d4869b0eda0fdc3558dbd124e1d6c639425b8672492c0ba82e304c2096a13cca0f0ac9096e19c924b02ae)) (q (ReplayFast.packedGroup 6 0x13140ed83c9035611044bb83fb04de0fe424784dd00f21a5c25341dba28e050c80b84c5090202540e1807509ba129c471847f1b05071e6a18070821707f40e381f90216100c03880170062103c11d8bb70b6e2e7c04a81db1772188c6eb87e100ba194c5c2915b1a0e1f4c16d8cff06522d8c47986d5040e098421288e31a1e3faa0edc5b7173e0254201859903b6204c0df83a5079204bc5c283292472081c66b41db82ba05c40ed8b84847716bc03841fd9c8e01c20fccd7100e1042e03880310b5e2dd2067cb7b0df22dca04ec3bb12c501c600b8031081e01c481c8319193a1fac8a791cf08b2341c0fe80cf03f2042c30b83310ebe260c04e8b5a83f32ec45d489891705033e2bc8b6d16fa1dbc10f82dd019d01c600b8071006208ec4d2855d228e405c41481f9025e02bc15782a30596048c5d28ba70c2e0d92165cbb70d1e0d92151cba902fe2e7211dc071002e00c411d8623085e0d146eb87e10ca61f5c1d2915b0ed20a8c16583110ebe1e8c4878915106a201483486f9161d0b2e5c18baf175221dc5b042a395fe2dec5b98a0f0af108ee1ac8017081e01c401881f9059608ec08582a30c2e1d7c4c183651715042e5888bb902162e32165c359079205c492c8813063a0b2c5db836116c50b2e1a48361161e0b2c5d243618c2e00ba1a4cafd05962d7a18ecb1117722e9c165c13902fd08ee018801706b207e411d82a3177108ee3af823b16022e3409c8617145618aa11dc75f075a0ca44c18bb11622141443688b5116e363c2ec82ca83f3103c5bd8b7d03f227f45b641f98c2e0f2492c802f0af101c600b8031081e01c418c8c9d0fd6453c8e784591a0e0e940fc81fda28e06e40da81fc83f300c418e8e1906621d7c11d81f886632ee45b18d0b170908ee3af823b162223dc57e431d8f0e15e45b68b770ee2289a038c01700e200c418e9147025e157470c85ff06620d945de9285176d0cc62ff8360863b01c4018831d06622c2c5de80b713710cc62ff8615066204c45db433186623f441388b0e866318541b2431d8bfe2dec1988b7686232c245db8a0f16c501c600b8071228e04bc2ae8311134a20a45d48bab17621d7c7fc898308522e0c5b0830d1b7d0c460188017134a2dca0afc3bb040e1aac76a8fcd1f0901c600b803100e240e45b98b0717564a1c5d440cb87761aac6b2801c80e3032c00b840f00620d640af8071079210ac8e7834524b20b6c1888bb717522ee45b1860d0776081c35586f320ee1c12188c1c7080604e43af9287177a2efc5b2834904c210a4379864d10c901c600b80711752183415184b317710a8e4fe8b8480e3071c2018017081e00c409c8071068a1f841d2915b1a0e08ec5c38b65040e098468c831c8477100c103899080e31d7c70c807103f32e1c4c18bbe80e31d7c20780711aaa2e3445e876d13aa243c3d18763074a49620afc40f16162c24583875f0c1a057c58083c9068a49645888afd077623da0afc75f130612cc58840cb8062148c5b940178196005c5a4406f8776081c17981f8802f032c5c985af00de032c0af8017228e04bc5c88031054608ec1d38b93025e17fc31588dd06222dba1d3c3e125510c463af9298847700c4308841b202e451c097819f01520a8c05380af17220724313823b16de296c5cc84030daa0bec278886b16ba240c21a872113961d5a151cb93172218f41518d030bfe2dbc182c5d31e9d057e1888305019601bc00b9147202e0abc0af43658bfe04c2188c305019601bc00b8031182a451c1578c37025e04d40bfc75f07761abc0bf8348860b14a418240cd8bfe0a8c5b78b95019a2e4a182c031002e01bc0658305228e405c0afc12f015e057a182cc151872451c6ae8c37025e4a12151c6151729057e5c98123171d032e06582a30196057c5a8801700de2d348a39017055e2d3c09780af024604d20afc0cb00de2d3400b86150bfe00c45a29147169e04bc066c45d1e9d032e18281f10062295c06680170c22106c8a3901714c204bc057875f07de299c01881f114ae0ffc69f80cb06b610842118a5914aa0f8c0af40cb87fe34fc10383b7087a221c4298867019609fa182c01700de0c140669017228e0abc057812f026a048c2db852f176e0be436a886b14010abe8a390170d3a022424085c310121504249859d09b9048e2ff846d0b5a099c46e862b0bb61764091426790fe22f42f040cd80de0abc037803116e6005c8a38ba9025e0ee43af8267019a2d82133c06f00622dcc00b8ba9060a451c09790170d3a02243af8cff015e106c490861107fe0c443ea8baf04c60be432886cf0f7e0d6c5c189f30efe088c696913904cd0d6e463834686232dcc5d4875f19fe405c8a3869d011224843138bb10476185c7c8836506221da45c18d2d044606e46a543058062005c037830506b635c41d3863d17662ddc8a39017025e02bc1f7852f17790fbe36a8650874f07c40378829002e00c48a3812f074e295c5308f4f0772231445e888f121e281465f889b14a90e9e8a39017015e04bc30a862b11ba0e9c29786150c56239c44788dd117a214c1ff8f4f176e0be436a8fd909bd0e9e45e9147025e18545ba8ffb0eb60a543ee836182622dea1adcb7317522eac414875f228e04bc9414347883e40da182c1f1060a18f470c8031155a057c52b837114c10c865be8f4f1771) (q (ReplayFast.packedGroup 6 0xed415c4089801a073c352813f050207a42db802f057204e406380cd01122302060c00d03d200bc4218b7f0b6e180406081330c2a1dc431588df100634dc41640c1801a073c0f4884316fe005c18b8281075a0ca40e784190dc61f7422f8f210bca0ae408980af05a900be09a852f001a005c01780d701d605d449c8bc5171a03045be40eb81d6035e01780d7002e099418489bb127205d430b800d0c0216dc4fe862b17062db446e88bd018e2e1206bc02f0b6e003430089fd002e00340f484f316fd00be297801701da0c4c0ba802f001a2dac5e28b8d01822df406b900b07960dd41f8820d0dce3f6a060c6a9075a0ca41da8bb8805f03b4297801702ea16dc0068601005e2e2c0608523175d03b6075852f001a16dc07640eb801a073c07540ed8c0207a45cc836116b9031e09c875f18fd0036297800c818317fc2db89fc801b005c8f98b0f002e00348f9831300ba05d406080c716222c0457e86171a15031e8f9831300ba05d413289bb018d03068f9831300ba05d457f8b11160224e407682bd0039003600b91f3001902264f988050dda400a006c00d160501661e3862508220b24355823304d10036006813f00b22c2c04480c115fa0bb4064888b100a04844f986ed12e214a4582412184e235642ff813f001a016404480c115fa2c2c090862907720ce417183cd1216087c3558f0b0ff63c22090c3fd02410306137800c81132c2c00b8aff027612c202cc13f001a005c1388d59245e2bf431286150bfe089c31588e111be20144019003077e1aac37687a50ed21dc43ed8433160100361388d590bfe003459892a91666016458d801d125622dc14640598bfe005c294853b13fa13cc591400d84e2356409f8b11048a003402c8afd07d6007202cce47002e108c2ff862b11b63f7c27987c70ede0b8a006c017018204fc1388d5915fe10440068b0b096200cc184826500b2006c17f80890a52125c09a81a70d7a0392006c245162217fc00b82270c56236c7ef82b307ee003457e4271802e13a406a86a484df48bc00b423b8b3e0dc2115c3c709d907e620489a883ef1b945e041db87fa0d1a0e3c619252104063ee810081930ff41d14059819201620bfca090121010e1f6804282eb102c21f4163830616c20abc1cb066504ce19c815681db0ce40ba40c1818203b2096c1830b41048e20c8cda819f0fd41ca40cb89921eda037c6ab00dd01c619b8134805f185c017880a80df081c93d8ef0802f01bc5a7806f00e2033c0188b450ebe005c206806f070a00c45a28921228e1fac92b8295193a032c7dc873908fe0eec1158133036a23ca067c06f00622d14038875f070a005c0b18319019700c45a28017081e01748e78b5713062d1a038c06f002e2d540388385019615745ab40cb80622d143af812280e301bc0b1806f15f60e140188b450ebe005c207807116ae1f841a28fb9074a2d1c49a8329121e219c2824071802e00c45a28983168e0f2492c80cb168501be0968017019e10340e4806f00e200c43089147202e1fac64e87bd02860a547dc8edd0ce6470c72a80a90ece0fec070842f0c260cc45ba412d819e005c018892102fe01bc5db8b75202e02bc32286cf1b06495c23f812c82ff01bc0388a60825b129c93d40cf80e201bc09640bf82861d4a04ac4e7193101be0388017081e01bc3f59039012a07248a3901703ee3b7414a8fb90cd204bc6468229014e02a407483fb085e072414a86110062495c36f8cbd0db202fc2d7809d03fe014a05fc57916da21f45be409580e2025403780bf002e40e406e87eb019e354c6558caf0b5e38d42e184030fd6103c0f38937193a3ee457e8b0104c20ca4047842510060f92067c071012a01bc05f8017207203743f58a3f06aa350471a82710b86298a05fc03100f101be04a8017006202fc0ed8921202e1574067817f015e2f1430b875f24122374429886700dd05fe0188017012a076c49081c7019f15742d791470286405c95985fd16fa185c4fe920916da236c4708dbf07923f7c402821102fe033a0edc0710dca02fc018801700e2025403c840f0b5e079c0ed8afd03f210bc0fec7e11a3907e60f382790a3a2c1a0edcc9f0b5e079c3af8b110247185c4c540bf80e200c405f9147025e048a0e3c5af228e04bc085417f81a622ec1a18d2d0b3a2f92091cd4114ae299c085c75f0c6502fe03880311a82295c5338a3f0ebe04e43194095812a04d204ec5fd0c2a0c1204ac017012a451c0979017015e048c018809d207205fc5b9409d802e025404e8071017e005c8a3812f006205fc8a3812f202e02bc09181430b5a17f45bd8b7d16e60bec354861706c227f406985cd0c5615e45b686cf11be088c1e4816d1b06200c1cf875b0ed2220a04ec135012a01c40189147025e05fc52b40958b5e04d400b8071012a1fac81c80dd021602740f38d530eca2c1a04ec017207200c404e8a56821740e43f5899f08f1027651f835514be04e4091409580e2005c04a80bf00e200c40f380790bfa2c4458786170d5202743154095802e01c40188627012a042c323860d0a89042e70080790dca4824354809d91be200c04e4095812a298a05fc70b1345025630a8a57147e11746aa407994ae079c57f407180e215040e3407180e2166400b80310216071c04a840d134a07248a392b3202e12041318143017e) (ReplayFast.packedGroup 6 0x180c20182611166215445f8f4e80871f841314031802e2e6c01787df04c500be0068b96802f005c8a391f7003a1fb414b401d801a2f0a00bc00d067212045cb8b9b0a4a2e3c30e85250c22451c0e487df0556381c92b81b708fe1a2c3698cf1069d003607e800d003a07bc0f88a2e801b007400681f1002e10e431390bd14c2010c534847714c6185494e823b02b50076017801d01fa073c6ba401d805e005c00e803103ce003400b847714c618040e780430c4e15e485e807914d20f2c2b986e50de6121a00ec02f002e0074018c03112d6079c006801708ee298c300804314d217ac52c4031805e00340e7891a803b00bc018800d002e073c1b1809d0086079c0068a69039e1b9400e8925117a005c23b8a631aaa2982018c017001a00bc0f38a81039e010c03e847714c625b449288bd1aaa2a72017c175005e00c403790650062005c060809d8fd60462040c26b1a5101be0f680fb202e02bc040809d207232743f5806f24ae014c367832b0ae22b2c1ce896c813b03ec65d8081a28e04bc07d8017253a178c23b8d0300a62e4c04e8b6e806300bc0ba80c10062419407d801708ee1b94585808106c625ac1328939060e2c0466e8b370bd5020607d801708ee2c2c3798359090d00c6060802f02ea03340808031010204c40f6810100622b348a380fb025e014c2d2809d01e5020608081ed01f6185c0378053131e15c404080ec8203072409380fb08ee014c06a80fb03da263c2b88acb0de617fc24340cda28e405c07d8017028611dc4ad80cd085a099480683071ae22c540dc80f703e903368a38133253a04bc07d801708ee014c30b8043105235c431588db1fbe08444b6809d16c5030601780fb1236030407d8cba8183451c09780fb002e4a7406a801708ee03345c8402f82ea0404060817f20721fac096802f145a005c08cc119034f0f2c2b9417f82ea04040bf80c18f52189c06081a70bc640e464e87eb0062005c490812d00de0a545198a351462014c3ad85c9234a10a4201826111ee3bac6b7896d067642a20d3c0c114b504060ba8101034e03f46ba8a4b002e11dc53181e912d617ac52341e99486293c379801708ee298c5258486834f05d4080817f8c4e292400690b8820303040808a6308ee00c40bf898f228e04bc52b8a2f14a616e4319875f01e50406060817f034e0354018898f202e02bc3b686ab14ae28bc52983bd0202279420182f50726243c1ef8a82834f04b4517419d866e23ba0bfc017018211dc02985a5228e4a740978a61013a295a0bac043162205d407d804302fe014c037813305d105fe0ba81ed00862b7c8a3812f253a159c0218c5b177202745be417582ea003402180c11ec505d60218a6882cb0c1c6df4163877a16aa098c60d0cd5010e09880430c4e058c00685f1005d058e09880431af504c60b1800d026205940f78acc82cb04c40218b6e82c704c40218b6f02b707c452b415788220f1c1ee822b065a472c575820a819f0624067413f839218348b1916b0401033e8b18713019d04ee17b830316a904ce06a80168263010c099800d0c4e04c485c41338262010c48d41318182010c65d801708ee18f420d861103b204bc09881f10b4a02745304131883618440ec812f008632ec49f8b93002e11dc04e863c81a3458c3bb877d0e26106c0e4899b130e055c119899702b6033c0c4867b01a2133a090c2f914dd04460888aaf05ee2fda088c30305f229da07ec523005d03b600b8ac880df044423b80168087327c09880430fc22f5434f805d00f20f6c18f40438266017407683390fc2103c5ea8043001a157418986cb15763334683806e8087157402e83450fc210bc021840f17aa189c86680171f7211dc0f98923199a03f4479862517021c340dd81b50fae169481d812081db03b4099c70b02c503b607681318e1600ba076c70b026203b400b847701f904c60e787e1085e010c2078bd50c4e07dc6ba834500ba3ee400b85a503e6248c66688f30d5606ec7db4123865a301c8e5828904120a4c3b041219dd63ef41a08e84819f033c32c411d8c42265438880968233423c18a83f10245044e05884688203081c52940ed82222b62075c76d0ee230b206bc46d0269031e7f7914681834a2c0174089894e01ba040c5ff011100be040811d001a04b4040802f061a0c641898ad515722b2c56e8ac90656283a044c5a5026102060068111025a05fc017808915aa2b645358615010214bc56e862b11b63f7c0608acf033a017456f40c1801a259c0988ac881030034096811115b21854535817f1596020456e862b11b615747ef801d15bd0206006812d02222b642ad800d01010226017800d025a05fc0888ad515b22b5c5358ab90c2a022456e862b11b6237402e8fdf106a2b7c0ce83f7159e2b2c7ee84f3159a41a45644089801a04b40888ad9005e0174040c1410fd610ac107402f801a04b40bf81110c4e2b6485c8ad714d618542a4862b11ba451c8f988bd025e00c42af875f159900362948135005e005c917800c80b3106437187dd0cba0402006c02f001a059400b400d8182022419c808100b2185400686010b6e073c09f862b11be200c17187711a6e046202cc0c1001a073c04483390102185430085b7002e04fc31588df100601640174089801a07a40608b5d001a073c09f86a90502022417183ad0652))))) (q (q (q (ReplayFast.packedGroup 6 0x4d4357803707762dba01bcf7b006e12747ba4017802a014c005805f02de105c30581d9107617040e480271336478c327854d002e038465e91c30d59005e00a80530b82017c0b7860b082e0354918883b135a193c2f9849723c6149402a87ad21760b5c0328070801703f4006801704ca105c03c8017002a014c2508265082e072421a86c7130e333c8b189cf0ef61dd463d89bd132e1d9c00580130d1619ec04d83cd22062f9203ccd87128e0c2c3718ca4802f003401780fd228e405c057812f01aa005c5b3800d1b0e149c093813507fa2eb45da85b308da0ee43018267110e1bc200bc00d16ce003407e802f05d6451c09780d50902405c0938079176a005c5c440798d8e0054029814312b6125c25089f30efe1c342c98809036e04d44f5832301c9010e0068078802f0ff43af835a802b4a7400b804300fa0304021808f01aa005401387f701922df45a2813b07fe3cba064c043004e00545478a8d046229b417c8f2e818300545b7408f811e0304021860b0ace072420d9147202e19a40cf8143191a02a430e85f91a9215442f686430e9e444c35640c1811e0054021860b082e076409780cf16de2df45b98b7516e2108c23686030b19023e2928042802b005400b804300fb11843f682990cfa436c9448e38802b005403e80c1002e010c768808f0c322fb411d80c905ee48c45a7408f802e3b445348ed124622d5c5c682f7011d005600b804300fa3b448a387f7002a2e6c5c9812f1722107442340c1802e010c03e8431002b182c0e4841b24621fdc3f4826b002a0a54333925680fb030403e80d101d6032404783030199023e077808f177103ae5c58a5902622e32060c0d100fa03ac5cd8b93025a2dfa047c08f2416076a03ec0c101a201f4066cbb701da2f1203ec0c101a2010c0669147025e34fc5f68b5700fa2ee2066c0170862182c0e4841704ca076409780cd021a2ee4098c30317d903361dc875f019a243c4338d01064e33a2086cab105fe2fb2060c1310182043461e40c182622e4c0608b48821b167c80b8043228e050c49092b30836005c218860b0ace0c9409980d3044604fc5758d2d027a0fd42b6810c827f06e40da8d4a827b10c45758d2d07ea0cd43c1810c8267010c8a381430836005c218860b0ace0724135819f209602a42a88f9e82630344021860b1732105c0ec812f01aa2e6c5c98b910eda1d7c30183bb23d248447a740d1804e010a067c043002e159c0e4841700be1b0c4c38013019d016600687e10575010e093801700b232740688043001a159c0188b8917862ed4096c3ad0ebe167c30c91d0820300345a940bf8202451a021c01700b2159c0e480430c1e02fc8ce40d1801a016400b8dbf061e25ac8a3812f17822d4c03e8bb4818303048a340c7816a1b5414140799e2e0aea02cc059005e003430c823b176901660068059178601e400b84350ace451c420813f020101e64908017083618441f19163001a2d4c5e083250b3a405202cc00d1786016400b85d5018e458a02cc0170ace01640684017802e04b49468b59026204b494687ed0a56147c03c4131826204b400b8133027a056c096928d002e2d145be8b750a56147c5bd8c7116e5056e09680170c16105c0ec812f01aa10849468b7316fa2dd4301858d0a4a0d4209ed28d16dd04ce096928d002e295a098c12d251a009a096c017253a049e0068b7882170eb46684101a02e106c30881c912f103b630c823a819303b45344031801a319200bc03101e6005c018c52b0191005e064801701fa0bac5f6800d17861b1c0b987dd16a62eb414a9257016a1d6c367929b10aa22fc006914700622ed207ec00d14c9032600b8339019203cc0138b6b0c3208ec5b140278fbe009a079c00d16cd032600b80c901da0bac5f640ed8c3208ec53040c9802e03b48a38143025e4acc20d8fc108720ce407982eb01920a5492b802719ee2ee41dc859f1e7a23ac7aa40c986721f7c5dc8bc50192221c45e83210c06147c5d840f3867229a401387df156e2ac48a3812f0192221c45e8f4f0c06147c55540ed801a005c5e080c91112200c5da80cd8ebe167c49a4017819a005c2069017228e1fac2f180af025e495c7dc86cf01da14ac0068a85179e30141798a5c81db14ac0069147081a1fac7dc90170bc6495c367812f015e29945a98b8905ce297200bc0ed0a3e03340768017001a183c8ce812f01aa03cc6078c0d00fa2f3a079c00d0852183c8ce812f203e02bc06a8619176a29945e08b5305de0fdc2cf875f157a100c49288f70bae25744a840ed819a03b419c87ed00f103b600b800d16ce00348a3812f08522eb44238bb4819b033428f802e819b005c8a3812f019903867518436819b2e445c98b5d0c0605e200bc017019a038428f801c81c30354206842f207207f2066c017019a003428f8c44819b00340b980d50fb2451c61d8be118860306097807d8b3e042a03cd14702864acc14a861123b223ac6a283db014101be0068380804f0a5492b86730c22072430f847f14721d9c12580e10a16009a021d1f7008500c6097813c802f005c018806f081a072480b914725661fac06d82951f72029c07483fb085e14ac00e406f8a5600ba018c5e3001a48c43638c44802f0ce400b803100de00340218d4518bd01be19c9147025e010c6a2800d156a319c62b8c1117fe) (ReplayFast.packedGroup 6 0x3c30d860b0016405c95984f90bf21534295841b00261eb43b386ad0a061bec29289ea802700b4011805f001e405c305841b0016005402980190d5a140c0cf80a70c36170429586fb0cd21b3c00983a503924acc27c85f90a9a128c8a3812f004e005c3c2801f05b62a9408885b303e9007e4d8801f171604d40668c2318c21d7c061401f91ae24144478699087a0ff45a24017a18a0c9469482e5002e04d400f86fc805b008c02f800f202e182c20d800b002a014c00c86ad0a06067c053861b0b8214ac37d86690d9e004c0e492b309f217e42a684a3015e2484013802d0f0a01f4017813505b60bec5ee81f4805f04d462486a911f621fc0178b930ebe209c60a402f9bfa040c729402d87060c94694808e8047017c00a8053001e186c2e0852b08360064356800b202e182c28186fb0d9e004c1d281c9256613e42fc854d094602bc8a38143025e2484013802f046200b421180810f0a008c21e888b100a04d46248b8b01922aba040c60b0a061bec06086c5017500be54c8a8715422a7435485b30ebe3eca00fc7970f1a39440818df68033003c8a380130356106c80b860b002a014c0e4861b00164acc27c85f90a9a128c09789210b8214ac01386390eb61ebc23f8a3900be006400f8785012e1444287802f05b607d409a810f020e16cc6cb8d9902221c6461e402f810200bc5c58135018603360648bb681870a7c1ad8c22805f04d435480c30b662d2c5ba802f1709030e6fa81031c9d02068d4808081531b545c84081810201f65c58c47186a032461e401fa28e182c00a80532566050c295841b064a01f428f83252566405c20d80a88033017c0078a3908fe005402985c10c36182c31c87af0eb6451c00981ab074a106c80b81c900164acc27c85f90a9a128c0a1812f124214ac01380c10f0a147c0578019003e1074118802d004610f40618889100604d435487a70f4216cc3b78a9280472a940118111019316cc3b78df71f6a12b47cc40c397160d6c5464081810204d2060c60b002a014c192807d0a3e02ee19280a98392067c053896f0706023e1728ac281031aa437e407d8c16072438a851f0a2e020202fc525001d00be201835a805b29f45558ab7151e0fbc558401f94e22a8454d801f0d65008e0908a96803f2a8c3b78a908027003c20d90170c16005402981c90c36002c95984f90bf2153425185c10386033c2c48070801f004c007801500a6451c0db81a901861eb400f873500fa360a00fc7ad1366023a007c0130016005402981c90c22405c3d6800f003e0a5423f8a39019227aa00fc00f0026405c005801f1b061cd44f585030df5007e009800f08fe1eb435d400f80261eb420d8611002a014c2e1800f052a11fc51c8022801f005402985c300261eb400787f10e6a1ac47eb8d83003e15343a690d6801f005402985c3228e004c3d690170016188c3ee802d1b06003c0d58491005e360c27d8152805f360c20d86110cd2450c506400f802a014c2e1914702864acc80b81c3116205ac00780a922863262016c5c314721d9c2c28992802f02ec09a4013802a014c0e486110836451c00b81b90356004c14a925708fe28e433980c0802700b400985210fe1004e01687f1228e005c0da90170016248420d8611039219a40cf80a7079a0e0c39887471f56004c561402d801a451c00b81b50372017c016801500a6188c3ee8545174600540298817066d005e8a3801500a600bc14a92570ce6005c0db81a900f9032637080379dba19a405481fe805f003402f9017015e451c09792b30016106c00b80c90fe2026c0178c8d0d2200dc63740c9801624843ee80c8802f017c0168611002a014c0e48017038604d48208336802f0054029800b228e050c02f802d2566248480b86110392005c09a8d8d0aee02a44a6801a80bf106c308801500a6170c02f829524ae11fc51c86730047008c4c9876680bf003406687f1202e02bc8a3812f0016106c308802f0d2212dc01bc00d006e005c3ad812700be0bf421e811716a5017e0068a7b00be221c27240cfa02e4acc8a38143116202a42e186110392070c28680ce819b005402985c3228e405c3ee80cd036a1234067c2ad09b9033600589210193005c19280c9019a0bf403c8eb4819b003454581e314f503260068be1182e405462140c38f5a0a5420d8611002a014c0e4847f14720306011828713f102ee7ac8dd5095e3d4202fc00d14f60bc402f408f93d6403c4d5407d8ece15343a691768027004c00687328033006406d80a713bd01e6006815480bf0034433885315160adc53d4037801a33e200bc00d077e345a009c00d153e29ec16f8a848017002c497801500a6105c0098265085a05944e7847d018625ec28c800b002640340dc91468027005402980130b82206c0054013802600dc00b800b125e005402984170392178c2509147202e266c2ce81430186006c02f8cbd11ea1afc7f78d8308e20a5410c91c30175017e1e487810386343438a806b1329015620b883112b60a7201bc00b0bc6035400a893d00a5005e00a80530016405c8a3814312b620242f180d50a89004e00580151422014a005c00b00be1b0c00980170312005c005801500a6170402f816f004e48c429291e3092e04743c08779132e04d44f5841704ca0724862899b00aa1abc1df803680ab105c13281c9218a)) (q (ReplayFast.packedGroup 6 0x48413084070222049c13f8ce110a1033607d929d019a1fac08c8c9d079631ac05080dd0122000400e8111043e0ecc70b927f18f9033694e8d14818f02ec07d810d2072016c08680bb20723452048c0fb012101ce1e584e3062a069c03989c8818b3bbc12b8db48187007c07e80c32139024650a809101b5030e08687eb0186043205ac0b5022d030e00f80fd0186060c062840f230640e40ef81010242049c088811701e6098417080b50806495c14a914706520eac367875b025e493a061c183018a02ec0ef80c2818b007c2f190cc8187103c8c1801f02420a5476e914717a6004439380a1227608a43a18be48177007c07e40b98fd6043205bd1b1000102b6304801e805700ac64140a781f6004c68a4091812204fc05b80c2812302d405880cc8117065c0c68e5880df36840c28da680cb2c943b78b3c80b74a7400940518aaa06e2019cd7f06d219d40714003800647ea018c59f0a921caa001c8cb038d0006079805b011600c4019806500060c3c0bc844900020eec028812680cb00cc018830f02f211240018001061a0c1c1dd80eb03f20cb4037880d05861b240a08d20806700c418781790892000c0008307085a0434019815500ca451c959806f01d649ec2ce828480df0c3c0fc806e80cb0c348664033861e05e4224800300020c1c028803300ca02ec0008003061e05e42248051060e1af4048809300f236b40848e0e81230c3c0bc86bd085a000c224809100020144056801b8036168c0b685ee8123072c4e0839105a5019618781790002000c224805100660c1c05d830f061a0c1c05c80dc8067000c000830f061a0c1c00a805302e2089425380ba80630c3c086815b0d560c1c187800302f2029c3f0830d00ca0404019878700623e1c35e80910522388a048c0b1016a14740664033860e0c3c000800302f20c3405386ab00ca04040488033026a1af40418ecf1bbe37bc70f80ff04fa39247c08379112d00ce01985c30a3a096c06e80ad116102463558101024e05e4048811101620ca4060c2d5026102ee35580791d9d01960bc87e1085a451c94e80bf002a052480b8143018a03c40b580d3116204d435e80831bbe039c0db80650239029e1d98110811703cc187805b0006000418382db011642b40c1817902e61f8421681df0d560244355807f0306428400e8111228e051c0a784270ede04bc09885b50b360624486890f122a3f7c45e884f0f8e1f1412e85d10bb21bb410e855f05b21d6c3f940918fc2048403c801d02223b3c3b7859d1dad022e02d81df01e6016c045830f000600041868307030601fc1e1812102f2451c9598101215e01e40938dad24f6064c89d91e113b216744b0408b861e05e40ef8003061e07e42248001024201be1ee91cb065a0724168817b0586019c5f2405b81e60c3407e40518456472a001c30d061e112c216806f079632848664001861e0c34183842d0002112c222835302f2000c0129063134219dc1a5826d07e5000e367805080030c3c183800321a23f347f087ff000205e42248d2b00b6022c06880bb16f602c40488139014d022e8248fcd0116041c8eb80ce8117268482486d5011502467058e0904b23622045cdbd01de04cc3af815e80b7000418380030ffe3f3486889a1049a0b142a14001860e000c82489a1061e0c34000805183d2103c6de400180060c34076830720921ffc7f08fcd1342093410a82bf00023e34745833f1f9d000600082db0892079c1c781bd0181000e0288307061e0c34001835f03ee081416d805b02021b54063885311f648fa02dc05b022d000e1868051061e0c1c00181e900b7059c306805b0a0d000e216840908a20144186830f02a61aac18380e50fc20d7c06180031202085c0b3813f01ba02dc71b400380a20004186830f02a61aac20482db007a011c0f380c100060cb40fc82c305363e02001c1bd02fe06043d5800280a31024183830f061a10b4367808b249a014422881d50fc21ecc048802501fa0cbc9268677214206f40e281810af6138467641e9853204fc07286d502a5050689d8c4a806f1fbc8c14017881a18443f580170f7a0f44215873f0281005e20686110fd61ef436c87bb0ce6005c81c81c9002a405c01b805283cf079c2258e67032e37420f3c2cd034206646cf41d9803e0c1c0ec893903c7035486641d9a00a1ba4205845a801f003c85e41a7803e052c0d390bc839f0d3c09a411f823e02620dcc4a91122233c09e4091882a0cb43d787f1078a323a006c00d012105fe0068a9482f3003415d4175801a346a0b9c00d158105be0068bea82cb0034837415b801a2b6a0aac00d15c5054e0068ab2827f0034554413d801a16f2099c00d18a504c60068bb4825b00345dd4121801a2c3208bc00d175904460068b88821b00345e04107801a2f5a077c00d183903b60068a8a81d7003457340e5801a29ea070c00d17b5036e0068bee81a300345fe40cf801a2fd2066c00d167103260068b208187003452640c1801a28ea05dc00d167d029e0068c5c811f267423d40819ef608e4784407d94d22c440f28b9a80bf337c5f8402f8c163fb4009402d87ce09ca015c2db04ea09dc13d8e0e804f182c25c40239f361a047dd401f801a00aa00cc00d0a5a00aa00bc00d0a5600aa009c00f0a3e002c0078013202e323495985250135004e00a80530392) (q (ReplayFast.packedGroup 6 0x9843d48127080611944288ce1022210ac1e480a680f314ac18a800700f1005e18a852b000e005c07140c782ee036a044c60b011102ce2958116811300548f58052806f006453080370262022456b80eb0123050c5844089806e006453081eb172500de00c8131006e2d3c207867d0fda04f45db8091219e24cc4f48bd316ea11fc04440918032298404880c715ad00de01b80b3176d031e0ef8b088167006453081310c1200a414c87ed020a2ee436790db17522d8c23380af01664074584403782620c543f7840b0032298410986cd006e2ee42158b63170a0b9c063409181222edc09ec52b0261024609880190e2e1aac0488b4f027a04fc5ba82070c1200a433e829919de49dc5dc847f197a2e1488a876f1ddd04fe20483cb13d104f63f68130812304c43f6813121b602445b18b8508ae00a45dc40f78daa235a05cc4310171036e06b80f701b622a2048c40b1f71001604880050376229a09ccc2b14cd04d658180b3172104ce20c86d3099d024604885250009024609a8133012206ec0da805f157e05dc09e80ed027e2c2409c814714be052606b8f9a828f2c0c58382fd01ae20fc7a0413f8282050c06b813f0eb239e209fc1d10eb2389a09ec13d027e050406b8143824629820a0ca5f03ca2e4209fce7b03a238a209ec1391f2e2c2406b8b0682731d6458441358a5a0012099c51f000904ae1808b98824707945c9411b9e863d240c58f4c81573d043438f3e8123001401781b5023643da002c005001f0f2400f83c7001d001605d8005079a0244180809c81230f2c00480fb025604cc09180ab026a00243ff8e0d0a420242055c0fb015504d66f7853301b904ce0da914682570f2c004807882470f2c00487ff01fa04340bc844b00f21aac4bf8ebc823b126c09e4119893611ba085c49b091103fe24d848481ef12d409a40f5895604d2041c083026903ce2dd813481e316a409a40ef894a04d2045c49f026901be045806e8063108c01840d383ba034a001c423000503b626c870081d703ec01740e781f6004a002c01f000901ce0398dae81cb006419140e182f203f2061c1270222007407280090202100c06180e081cb1fc4071c717013903864868111024e0eb400e876f013a47a43af81308187109c3b78fdf11ca030a06dc60304cd034628f822e8183147c006400781f6001a00dd0990036296a056c129025601b60df806c810b007c0034073815a18240034011810a04d2003c0fd0022027400290c9219a07248a38007055210b400080a3069a3fcc0684007a16e027438b81790fc2001c00e4011800a0cb486490cd08563f7423a81c9202e00043f590fb2361001607e929d0182038407990bd068a001400e80db00220b84088809d0de60e1c494880512e201cc09a851d022d03861e58d1481830aa485e83cb0181036e2158fdd014e0c7a06cc0132191034e80e801281a3034400080f3085a4414805815b074a3f7408881c90c22451c80b801f00ba35dc1ab801d04d6109c4a7816701ea13ec09680f70405034638b82a901a2044400f831f00ba115c00e40d19fba0aa438b801f063d005e2158017014d0336057901f01690306000890901e502ae004800105520c7c3a3800900020aa418f8717015502e640a81568157103c7dc809c814b02ac7e380a51fa502ae055878d0f2e3efa055cfc90f1e3eda052c7911f7901ce36a911e80db366c006401b83c228fa008c0fb02024334004c0d10242033405c801f01fa001409383bb001203cc4b581d90222045c19480b30181002606680090de60082004c01f01a203f4002812707761c5c35582a9002204441e4840b239e10ac180840502ea0334004806d0206400c47c88fd109a097415a82b10fc2193400e40098d561c5c09383bb1a46002400d85151f05006e89386bd1962006c05580a5054a46f441f86b880db392472587e1075d004622b80da800b0334002810d002200863f0801c800b007c07e893901e60b9c00280730221004649c80f3000a001e22b8110800b008420591cf02da000418a8729021a1da4002801d02de1bcc3e286ef1251001620580d1003e03f48e78315021a24e4010816d0e5203341e5839900d2070c35581f9148210ac036832d000e00441f487cd0f96171c28e851b01b217dc00289c7020603fc6c54021803e24e41e580cd0816039406991cf01c2000418a817102d204341608913003a07e4071802107361f2c091814d059e20c40e68dc681b7036c00e40e5924e408400f89390796033406980e102ba05c416087e1003a071c09840e38d5608b41cb90e90c9618fc3248209003a1db43798fc281c30cb4215866481a703343f080d281b71f8406640d3803a007c07e893904520f2c07982e70222272422b83150219034600f80cfa53a002a066c0bb02f2102c18a844f0426460c00e80f305ce0444063c76f0ac5030e3b784270f520eb41948fdf10e2042c43c87c506f603cc000825f2501029e2078c68813b043406180bb013a003481c909e813b02ec08680c7014e027408680bb018e029c06680fb00163452053c0cd014e034406680d30122036c07081070752041c0698afb01c20ca416a80ce81b7033406880d3012203ec06e87eb081e341c17980791c19034e3f58017014103462b080cd01f6037404880a705b61fac20780011a0e04040ba80791926) (ReplayFast.packedGroup 6 0x3e5460d8fa901ce1af2022c053020604247a58e4d1c5e01147ca8c1b06363ea207ecf79001a02660d08199031e37cc74080991d31039e07381011f2a14dc3a28f4b01fa0dac6f98249047a3b9c1478f1e81fb44a407e8a9b01ae2a72073c1011f2a3e9c07389311f5203cc3ac8a370112147c55381050e6e3eb42758e2f19be19fa082cf951f4e24c435e8fa8820304047d4851f20b1040644f8ee7020200fc1288df2820311ec29b81388037006c00640ff9f123dc40458f7881fb10ec7bc40ed8fda00ba05bd28d0015028e05b80a281b3063c6ee407f810a036485e402780fe0214946800d14be00dc2098fc1015e009c0978525018f16d400880c680ff0214013812f08263f04057928d001a00dc0f58b9100fe16d429280c681d71d6404840e781ce03bc07a8f9481cf37cc0c58dec819b15f42e540b583a6181401b40b38eda47ec872879e81532d240548b988163426452d4079800e29d2000c079010a0004093810d0202021449080b280f3021403c800b219101e6042800b01fa42dc92b8d8304ca02140008078805703ec010c007016d004e19c810105f61c5c0bc8013088e03240108e1d0daa045c3069017024241dc08940218162033409040138042040417d840f1b7a032419c84e10a3a406c431821b0f1200ac19e80128043040417d871702f2045c05a86d51c3a039c233802081cf0004064c1010672434405940c18182056a055c11b0156022c4988f4681670bd41038012814f2cb406b8b2a80f737fc4988dec80c737e46ff86871be501563ac803680a703ec02a85c50b86005485e80550b8a014a02ac05500c6014e00482f30201005600a805280c7015416d8063037646ca031c52b021e1af40bb86371bfd013e0278b98808b0114280909680ab01540318d150296039a02ac05501f648c469f407988321ebc6524063a28e3452030c1231611015e17e830105e62f8a02ac05501ce03ac042405582560c0c027c1e5161d004e03c8ebb009e36ac009884b01de03d475e8eb91d6e1a5402a90d28027013c6d580791d76068c00980791d76018c762878f1d863b1c0308ebd0e8202ca009c0611d7a015c0278dab00260302031cec700c6018475e84cb1d72013c6d58eb70e82041a031c061097e3af2030c04f00f23aec351879d0f223ad4762807b00f23aec3c88ec50f2e3b0c351804f1b563ae426e8013014e0322027c0791d7603b426c8ebd238203b403c8ebb000a013c298853f001a018c72d819300c1018e0768005009e14c4006807903363aea027c01f01da0014027800d09b23af403c8ebb00c61e44762838d00c1018e002804f001a01e475d836f00c30644746404f89d203b426c8ebd09823ae434180ff112641ec0278105021601840318e8d07123a92082c0791d7615a42b581251d89013e07684c11d7201e475d804f0ace15ac0be8e8c809f03b426c8ebd09823ae434184cd1d6e01e475d810b009e44ec0b28e5a81ff03b426c8ebd099a3adc32f80791d76046444885531cb63b0c1ae894081db01e475d80ff1d721a1c07640ff81fe03b675e80ed1d8d03fe03c8ebb12623adc2ca91be80f72354561401380f23aec00980ee80af12fc75c401380f601e475d81051d6e04c4009856b1d1a40d47528ac3048219bc75a8895071a1c5c29e809c802704c40828eb700f601e475d801300ae3af456187970a6240d41538ec280af04142658eb68027007c0c18057020a3adc09880c91d8601e475d80fd01fe155c72d80490212040c7068e3d0a0233cc84b80090296004a07fc0791d760474466907b01fd032633c874d019104c60828eb700f23aec762879109963af2082c483030601e475d81050a7e04c47628569223622943ca8ec711a23ad4160811d0b2615540d58e5a8263041429e8183020f01e4241807b08d613743498ebb225e1adc7618553058e22644688130820b01e4241807b08d613740c18ebb020a224c44c907b11a2446c7628693020e1adc8278ec30aa604c608e879b0ace15ac75a86f5024b0e34746410780f2120c03d846b09ba3aec83d911b1d8a1a4c02b872d0e6e3b0475f86890cc21b0408585670ad63a3481a8ea503f609043fa8eb50e924132082c079090601ec23584dd1d760b1c7618055016503260428766816719b435b808508fd029e298800c80f33b1c05984d71b56029c03f80fb00f23af412c8eb5158612f475c86370d560434299800d0b8606cc1608e8d020615bc71e872f1d89029e0598529014e03f2059c0a7020e3adc08284ff0a020a8470684fd024a01e475e81311d72195c6d581bb036e43bc75a8e5b03ae3b0c1b380b3067e0322098c105020e3adc2808e0d026236ac084852301f904c60838eb7007e01ac00f809a820f049403c8ebd1836022c6d58eb9037604c2082c125020e36ac0dd80791d7a041475b808b1d7204c68c08792820b04940838dab03763ad403c81051d79041e03c8ebd0cae306c75c8eb7130a3b0c24c8583020d049605385ce820f1e347624105a1de1e64761407980f236ac26d80550d7902ce75a8e5b1d860d9c19f8107016202ea03cc0a700f23ae426a8bf31d6e212470681090175029e31b8ec680f3130c02ac7411d8d005e01d812500ce06a402a8150800f0c64003852b01f9001e81c852b00022f5418a80b3002e01e40ba8a1506324334080801d000e)))) (q (q (ReplayFast.packedGroup 6 0x17440086bd00a2033c017401d8d7a012c02e8801033a1424028805900861b3c0128107003a014c3d786dd0dce08fc02281c314f241041104045815a1af40ce804500ea41046a440458d7a01b44158045044201dc00f83d280a701e402b401d803a3d0c7a680f51b9d01460bb804b0d7a017400680f3002237d2025c019013e269c35e805d00f2016c017403f86060bb452a402f812200bc01080eb1856035c7cb403d9856036a01dc021012203ac0a4402d805a024201cc039007e001405180b700ce01ac046806915ea007c2f3805f0076021402a8fa2807700ec01e893104863c5201ec2431e3500ee7b489311ee500e601f8005014600642b381830096024c01c803d0076007c0e08071010201940298ec900a23b32040ce6d1ce2025c4988e7280a7159c03286a300a644f42c580811ed61e447b740818d460144040406580ca162c7b480c51ee5019603280971ed901962b3809701be014c7bd8f870a1e1554645809101760192038c0a3000a012c01d81c10072024c00f803d007e01c489e858b012e026c11a8f228137037c07c809b1cba398c4988e6081373c8c0e8809a81f3384c70a89311c21026e7f4809b04863b7a04dc9310aaa3bbc1b98b24812f005435e40718076024c00f803d007e028c038891f012e026c7708e5f018b155401b409b8126007c038891f046a091c41f8efc812f3b6c11a8f1480e300ec01c80df0126007c01e803f014601c43ce824f1dc101c67c98fa31cfe38b42aa81d107662c92029cf691ee63dd40288e6e80970064005809a807f012c2698019012e00fc00280531dc63b2c038809b00d2090c75440718146006404b84d300a63b8c770807113ba1e5c77240538146006404b846b000a03147b9805301f201c44ee87971eed03e62358019012e0014029803f013601a411c8f06818b134c00c8097007e0314266809b00d208d478e40c58f3a134c0518019012e00fc7d184cd21da1e647d24097807e01ac25d809a810b1af42c98693016e021404b40a78122029c06b8140808b353c56180f9046e1e3c0624001808a0002076c0ed0001041e6d88000811302240004105914e0002081d26f00010406263800081f747ac00040e9a4da0002071c6ad000103863ec800081b3381c00040d5a0a60002069d2770001034614c80008193476400040c38556000205fd0cb000100a60148000817713d400040b78c360002059c62d0001028e2e08000814316fc000409d8c3a000204ac5c5000102163f1800080ff1f7c00040798fda0002038c5310001017e31c800080bb18dc00040598c6a0002023c6310001010e317800080831824000402b838200140df401d803a3d0460d8dcc803b212c4988dc8802f147c00040158a560002005c525000100262878d90800f002c0038008801706940038da2800302ec00580010e2e01e404e401390963d22007c0f1016500060058001002a004c007811080270004009833902f20db4061401580b2002a000c0010181004e0428126801703ec03f400183be0484000909c801303646d2400783463652000c00101f60024003800b01a20382004d2b3202e451c308840d00021eec07d81c9014201742298bd30856004c04480088027038c070400b8002184420687bb01f607240218fcb219e17a405b92b307b602848298bd30856002630e86390a4a06b406688eb0b9632f40948596800303ec00080470fda0214005854680031fb43f5810d002a1ebc04280130fda03ec0048000802b1fb407d8001081a18443df800901f60004308840d202e140c37f4009a28e021400589c2800307240048d83002a00ac0008443228e405c87d828b140e03a2000c0fb0fda1fac004800100be021409387e1021a0aa401580411b061d6c00e8163025a035437983bd05de01c479c8c990be6040c2a291471ba6115426b801713ad01c604290bb0b01017e3f687e1010a1fac08680fb00120004154802b0082360c3ad82ef0c220724093801d0de6058c096805f1c8a42ec28589f880bf1fb43f080850fd6043407d8009000200540158041024e360c3ad801d02c604b431086f3077a18440e4844b0cc62734725402b8fda1fac004810d010a004e093802b002500563f680850fc201c2004c7ed010a1f843f5861101f6017c00a800901a6140c007840d0df6067c05f8095085a431a007c00901f610ac00780a280e300240158dbf0185017e36787ed0fd604343f0804701aa007480b8547022e02bc23390b6808f405c3f687eb021a0214093802b0191010607d800b001a002c0f14035985600be0278a66805b035c010c141160d007e00f85c10a3e00840b8802f078e0fa494686850e9609540e1852b007649e402f81150d7a125c0348cc7132a0e6450c80e5218e00b417280aa805f007c2e0851f004205c401a81c302c2420493c860b005e02dc2068dda806b007c2e0851f004218840b883c9000a06fc3fc852b0d7a01c42878511006a0c94072826508620b641c5837f0b2217d467440358b82147c3fc80710a1212540178035012205dc3ac8f4c806b14ac01788e90c4218248f58159008e010401a8db10a9a04cc02bc05714a60bd453340218a5a007e00f83c90856103c226801f0012008200fc01f00fd039e42580f51f3901ee03d8df880a73dd42698f688043006401040458a5a37cc04480450202) (ReplayFast.packedGroup 6 0x2e443038007000200fc20c80e30eb6003c02f83d70852109c4878b5d16fe20d405c81d316de04bc0158009012e004c0b683bb009a38c40028f7a803b002c00e40038022009c00c8063006a005c00680470002019c0279203004a249c5f6880315fe018402084150062000c2cf80c909060574017802d00aa012c1d2807300661e94351805c8033002c00880270032005c0068047009e00940338423006a000400f817716020ec401b890d122a24644388805111e016c0ed843d0d9e2bfc1ec807300a60df200cc0170022009c5688b9b0016007c5bf842700421f1c2ed8018806f009c023806b0f490066008802715a2007c5bf803f008e0064035859a803300440138ad1008e2c0c00c8607000e243c43f806d09dd0086008802715a2007c01f89271252200c402804101f6007401088d7002a34dc20c803b23d10086008802715a200fc023804101f600744938803185600a420c8020804f0144008c01100f2009a008c00b002200dc04b81771bfd00de0138037008201e4024403783060112014c0650051009e00b8037004e016201bc18300ae00e401b8b6f026e005c5c8803f0b6a405c057800b002200f202cc18300ad00a60148b488047008c064801d012e3ec2011c069000201b402c80228043038c3ad806b0f3d004e0098f4c80330064010406d8032029a035c01901d5001e09a8006809b01340034069803202c200ac0150151009e00c802680c30184003404f800e00540274067803201f2032c0150276001a031c0190c79016e05e800680af42640034049813a02fa022c019013d010e00c80dc807f00545cc403983d6001a01ac1e5000d00a617d8006804b0c0c003c00b013a0064003806d005201e406880e9010e009402480350b0e00e486c881900861dbc52c4039813a001c03c80e9004a01240688087002e01b4006842b01aa025c01c4035813a001c01a80e8805300645348029000f00640038a5a803701140064007806e001c00c843900b6006c51f403b8eb6038a00dc019077e00fc21c80450076015c000806514a6006c16d80170016010420c80c9003a2fa200dc015003210e4022803b00c60efc0328a530802299c21e887b1116222431e88051006002c20c8c2b003e006c52c80e30ede228a032c0150032299c00b8a5f05f21a644458805001603da031c0190872016c022807c807f005400c8439008a016c533807d14aa00fc00580150032299c379843918561c8c47c8fdf24060e1c31e801f14b1015e00a8019000210e4022805b00fa00ec02b8a57147e005c06e80af14ce002c02084191856032400e80e30eb6003c31e801f14b2061c0484057802a006403180af0872016c0008a67012228fc52c8401083e0ec417f86ab087a221c44480c3106a200c03e80570ede2f1a031c019002e10e402d80dd0822336466f832d078e0244651802d20be20c40ae81711b8e298c001807c80a7057402a401b8032005453386cf0e49001e00a8019000e006c00b800d0782299c21c810101b201fc2198435007e005400c9257202e451c67b83cf1e79001e00a80190036005c0068a67087200ec534800712a6298a003c019228e04bc80b80af002e003421c8a5f004e0f544a08053018e0284003401b8032005c21c801a80bb01740ce405f985603c43cf4057880202d202ac02f028900c630c803080a7011c4da404b805e4002024c0010095001600288ec805b00040164047803203b4044403b8032296c2118a68805b00bc0e140098032144400a82210862143c02f8008804b0064012803b013e00960128047002a000401686bd0092073c060818d19120332024c0250002012403780c0804b025c01280571f6e014c6fc865700aa3e9a02bc09700ae0194031884b01de3ea2032c0550049015e04b802500a7015c052405180da0302016c017001600b475080671d3e014474c808b0cae0192028c047000233ec02980510afa01a40358d4880cf00b475089311096019674b8abf1b4d01466d3800b1096306c74f8e9700ca005c037805080cb000425e804918363a5a022c001018500e602e80010032073c87e80ff00ce066401c811f002e019201cce7d01163a1a01ac0010b95004e01a86a30002002c00940358016005c55f8035000200b405583a1005e06bc82e4035805a000401c8abf090602aa016c00b012d000604a80150d7a00640168095000100b60d880448003028c036801500b600d402e8017005a3e7424c805d002e011c0658000805f002c04b803b008a005c00c806d002a2afc076802e808b017401dc00b002e0064038803b008a02240368015006a00b47ce403b811e0224036803a80e300544bf406d820a02540368177020600a406980710f0e01e47e4407184a62322036c105012a025a034c54f0b95013604181771be90126026804880cf02647bc4065801a03fc07e818f1d2e022c750404b86ee012a02fc3250cb60392024c04701661fe4024850109ee252c2fc864300be04a4051855080bf012409489071b51015e00b819480ab005c8af87f900d9014e04e85090bf1014600680a30931012e02380b321ba14242ac404589a22afa021cfa11f5e2fcc70140139a7a010c07780128087372c3438dce804b01ec0738fb718363e6a000c001004a022c32b8dec804b37fc5f98f9c803b1cec00c801d004a01e4192402580f2)) (q (ReplayFast.packedGroup 2 0x19a002c0110181000e00b80270032018c0018b9b000a002c013803f005203c400386cf0e32106446180e3124e1d6c401805e800f00440138ad1008e05dc0008022800b0044013800315a2011c00380011736006403180410192007400580f102ee001402180151c650016008802700c603c456880471606) (q (ReplayFast.packedGroup 1 0x440018007008e03840064007802e2c1a002c011000613a400d4003804e000c00280470016001c3b7876d00c6007c5bf80351601001e0138005008e) (ReplayFast.packedGroup 0 0x11004e001456880010186000a002c005006a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35184 : (runProg 6 (evenMask 217) (s35184,get4 s35184 0) p35184).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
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
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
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
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [12] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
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
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h60 h64 h79 h80 h84 h103 h104 h106 h124 h126
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s35184 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3328,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4528 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1503 29),Z5516,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2333 45),Z6876,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z159,Z3596,Z159,Z159⟩,⟨Z1117,Z4815,Z1117,Z1117⟩,⟨(R Z1763 u106 106),Z6010,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2576 49),(R Z7264 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z356,Z3830,Z356,Z356⟩,⟨(R u20 Z1220 20),(R (R Z5061 u15 15) u79 79),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R u104 Z1963 104),Z6354,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u103 Z2821 103),Z7572,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z4194 u15 15) u79 79),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1390,(R (R Z5248 u15 15) u79 79),Z1390,Z1390⟩,⟨Z2222,Z6682,Z2222,Z2222⟩,⟨Z3045,Z7718,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3385,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z962,(R Z4655 u106 106),Z962,Z962⟩,⟨(R u29 Z1555 29),Z5646,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6987,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R Z193 u84 84),Z3644,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1144,Z4855,Z1144,Z1144⟩,⟨Z1822,Z6078,Z1822,Z1822⟩,⟨(R u113 Z2617 113),(R Z7387 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3880,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1251,Z5122,Z1251,Z1251⟩,⟨(R u104 (R u103 Z2059 103) 104),Z6414,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨(R (R Z2864 u40 40) u64 64),Z7612,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4214 u15 15) u79 79),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1411,(R (R Z5271 u15 15) u79 79),Z1411,Z1411⟩,⟨Z2246,(R Z6763 u64 64),Z2246,Z2246⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7768 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3491,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z997 20),Z4753,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1639,Z5739,Z1639,Z1639⟩,⟨(R u113 Z2507 113),Z7089,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z276,Z3712,Z276,Z276⟩,⟨Z1178,(R Z4914 u106 106),Z1178,Z1178⟩,⟨(R u104 Z1851 104),Z6142,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u49 Z2682 49),Z7508,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z485,Z3996,Z485,Z485⟩,⟨Z1327,Z5186,Z1327,Z1327⟩,⟨(R u104 Z2075 104),Z6486,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u104 Z2883 104),Z7645,(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4250 u15 15) u79 79),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u60 Z1432 60),(R (R Z5303 u15 15) u79 79),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2275,Z6813,Z2275,Z2275⟩,⟨Z3211,Z7835,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3540,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1044 29),(R (R (R Z4777 u15 15) u79 79) u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5849 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2528 49),Z7208,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z299,Z3761,Z299,Z299⟩,⟨Z1204,Z4960,Z1204,Z1204⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6222,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u126 Z2774 126),Z7532,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R Z533 u15 15),Z4087,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨Z1354,(R (R Z5226 u15 15) u79 79),Z1354,Z1354⟩,⟨Z2160,Z6574,Z2160,Z2160⟩,⟨(R Z2971 u62 62),Z7682,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R u16 Z789 16),(R Z4396 u106 106),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1475 29),Z5459,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2306 45),Z6834,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3339,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z908,Z4539,Z908,Z908⟩,⟨(R u93 Z1527 93),Z5546,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6906,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z172,Z3616,Z172,Z172⟩,⟨Z1122,(R Z4831 u106 106),Z1122,Z1122⟩,⟨Z1789,(R Z6026 u64 64),Z1789,Z1789⟩,⟨(R u49 Z2587 49),Z7285,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u16 Z364 16),Z3847,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1230,(R (R (R Z5066 u15 15) u79 79) u106 106),Z1230,Z1230⟩,⟨(R u104 (R u103 Z2004 103) 104),Z6374,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2828,Z7581,Z2828,Z2828⟩⟩,⟨⟨Z568,(R (R Z4199 u15 15) u79 79),Z568,Z568⟩,⟨Z1394,(R (R Z5253 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2230,Z6714,Z2230,Z2230⟩,⟨(R Z3049 u124 124),(R Z7722 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3413,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z983 u84 84),Z4707,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u29 Z1568 29),(R Z5656 u106 106),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u16 Z2442 16),Z6995,(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨(R u65 Z227 65),Z3653,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1148,Z4871,Z1148,Z1148⟩,⟨Z1832,Z6094,Z1832,Z1832⟩,⟨(R u60 Z2645 60),Z7492,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u65 Z441 65),Z3884,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1255 29),Z5138,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u104 (R u103 Z2063 103) 104),Z6434,(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨(R u104 Z2869 104),Z7620,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨Z593,(R (R (R Z4226 u15 15) u79 79) u106 106),Z593,Z593⟩,⟨(R u20 Z1415 20),(R (R (R Z5278 u15 15) u79 79) u106 106),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u60 Z2250 60),Z6793,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7786 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3505,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z1001 20),Z4757,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1647,(R Z5768 u106 106),Z1647,Z1647⟩,⟨(R u113 Z2511 113),Z7122,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z285,Z3719,Z285,Z285⟩,⟨Z1182,(R (R Z4922 u15 15) u79 79),Z1182,Z1182⟩,⟨(R u104 Z1855 104),Z6158,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u113 Z2714 113),Z7512,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z496,Z4008,Z496,Z496⟩,⟨Z1333,(R (R Z5211 u15 15) u79 79),Z1333,Z1333⟩,⟨(R u45 Z2084 45),Z6506,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2893,Z7654,Z2893,Z2893⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4316,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1445,Z5420,Z1445,Z1445⟩,⟨(R (R Z2291 u106 106) u124 124),Z6819,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R Z3235 u64 64),(R Z7842 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3566,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1077 93),(R (R Z4783 u15 15) u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5954,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2532 49),Z7234,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z3765,(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨(R u20 Z1208 20),Z4991,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1924,Z6246,Z1924,Z1924⟩,⟨(R u126 Z2780 126),Z7546,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z541,(R (R Z4123 u15 15) u79 79),Z541,Z541⟩,⟨Z1358,(R (R Z5231 u15 15) u79 79),Z1358,Z1358⟩,⟨Z2197,Z6634,Z2197,Z2197⟩,⟨Z2999,Z7688,Z2999,Z2999⟩⟩,⟨⟨(R u16 Z793 16),Z4424,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1485 93),Z5469,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2315 109),Z6841,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3359,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z929,(R Z4563 u106 106),Z929,Z929⟩,⟨(R u93 Z1531 93),Z5580,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6949,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z180,Z3620,Z180,Z180⟩,⟨Z1133,Z4838,Z1133,Z1133⟩,⟨Z1799,Z6046,Z1799,Z1799⟩,⟨(R u113 Z2602 113),Z7337,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z380,Z3860,Z380,Z380⟩,⟨Z1237,(R (R Z5072 u15 15) u79 79),Z1237,Z1237⟩,⟨(R u104 (R u103 Z2010 103) 104),Z6386,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u103 Z2832 103),Z7586,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u16 Z572 16),(R (R Z4204 u15 15) u79 79),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1401,(R (R Z5259 u15 15) u79 79),Z1401,Z1401⟩,⟨Z2238,Z6737,Z2238,Z2238⟩,⟨(R u60 Z3060 60),Z7734,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3427,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z988,Z4736,Z988,Z988⟩,⟨(R u93 Z1590 93),Z5693,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u104 Z2472 104),Z7016,(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨Z261,Z3672,Z261,Z261⟩,⟨Z1160,(R Z4888 u106 106),Z1160,Z1160⟩,⟨(R Z1839 u40 40),Z6102,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2660,Z7499,Z2660,Z2660⟩⟩,⟨⟨Z462,Z3980,Z462,Z462⟩,⟨(R u93 Z1287 93),Z5144,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u104 Z2067 104),Z6450,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u104 Z2874 104),(R Z7632 u64 64),(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨Z600,(R (R Z4231 u15 15) u79 79),Z600,Z600⟩,⟨(R u60 Z1420 60),(R (R Z5284 u15 15) u79 79),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2255,Z6800,Z2255,Z2255⟩,⟨(R u126 Z3197 126),Z7818,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3527,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u20 Z1005 20),Z4767,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1655 u80 80),(R Z5796 u106 106),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2515 113),Z7156,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z290,Z3729,Z290,Z290⟩,⟨Z1196,(R (R Z4926 u15 15) u79 79),Z1196,Z1196⟩,⟨Z1859,Z6186,Z1859,Z1859⟩,⟨Z2737,Z7517,Z2737,Z2737⟩⟩,⟨⟨Z506,Z4036,Z506,Z506⟩,⟨Z1342,(R (R Z5216 u15 15) u79 79),Z1342,Z1342⟩,⟨(R Z2133 u106 106),Z6534,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2928 113),Z7670,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z682 16),Z4333,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R (R Z1463 u84 84) u124 124),Z5434,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 Z2297 45),Z6824,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3245,(R Z7848 u64 64),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3572,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1095,Z4802,Z1095,Z1095⟩,⟨Z1734,Z5974,Z1734,Z1734⟩,⟨(R u113 Z2552 113),Z7241,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3816,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u20 Z1212 20),Z5016,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R Z1947 u40 40),Z6266,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2794,(R Z7556 u64 64),Z2794,Z2794⟩⟩,⟨⟨Z548,Z4136,Z548,Z548⟩,⟨Z1368,(R (R Z5237 u15 15) u79 79),Z1368,Z1368⟩,⟨Z2210,Z6654,Z2210,Z2210⟩,⟨(R u60 Z3009 60),(R Z7696 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u16 Z797 16),Z4470,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1490 93),Z5477,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2321 109),Z6850,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3376,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z933 u84 84),Z4608,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5610 u106 106),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u45 Z2394 45),Z6971,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z189,Z3637,Z189,Z189⟩,⟨Z1138,Z4849,Z1138,Z1138⟩,⟨Z1815,Z6058,Z1815,Z1815⟩,⟨(R u113 Z2612 113),(R Z7369 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z391,Z3864,Z391,Z391⟩,⟨Z1247,Z5097,Z1247,Z1247⟩,⟨(R u103 Z2022 103),(R Z6399 u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2844,Z7591,Z2844,Z2844⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4209 u15 15) u79 79),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1407,(R (R Z5264 u15 15) u79 79),Z1407,Z1407⟩,⟨Z2242,Z6744,Z2242,Z2242⟩,⟨(R u60 Z3067 60),Z7752,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3455,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z993 20),Z4745,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1606,Z5719,Z1606,Z1606⟩,⟨(R Z2484 u80 80),Z7029,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z268,Z3679,Z268,Z268⟩,⟨Z1170,(R (R Z4904 u15 15) u79 79),Z1170,Z1170⟩,⟨Z1847,Z6122,Z1847,Z1847⟩,⟨(R Z2677 u84 84),Z7503,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z478,(R (R Z3984 u15 15) u79 79),Z478,Z478⟩,⟨Z1307,Z5160,Z1307,Z1307⟩,⟨(R u104 Z2071 104),Z6470,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z2879,Z7639,Z2879,Z2879⟩⟩,⟨⟨Z607,(R (R Z4236 u15 15) u79 79),Z607,Z607⟩,⟨(R u60 Z1426 60),(R (R (R Z5297 u15 15) u79 79) u106 106),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2261 60),Z6806,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u126 (R Z3206 u125 125) 126),Z7825,(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3533,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u20 Z1009 20),(R (R Z4772 u15 15) u79 79),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1659,(R Z5838 u106 106),Z1659,Z1659⟩,⟨(R u113 Z2519 113),(R Z7187 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z295,Z3756,Z295,Z295⟩,⟨Z1200,(R (R Z4931 u15 15) u79 79),Z1200,Z1200⟩,⟨(R u104 Z1863 104),Z6206,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u126 Z2762 126),(R Z7521 u64 64),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4056 u15 15) u79 79),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1347,(R (R Z5222 u15 15) u79 79),Z1347,Z1347⟩,⟨Z2156,Z6554,Z2156,Z2156⟩,⟨(R Z2942 u125 125),Z7675,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R Z720 u80 80),Z4356,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1469 29),Z5442,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2302 45),Z6829,(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R Z3261 u125 125)⟩⟩,⟨⟨⟨Z139,Z3589,Z139,Z139⟩,⟨Z1109,Z4807,Z1109,Z1109⟩,⟨(R Z1759 u106 106),Z5990,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2556 113),Z7250,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z347 u79 79),Z3826,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1216,(R Z5041 u106 106),Z1216,Z1216⟩,⟨(R u104 Z1954 104),Z6286,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u103 Z2816 103),(R Z7566 u64 64),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z560 u79 79),Z4155,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1380,(R (R Z5242 u15 15) u79 79),Z1380,Z1380⟩,⟨Z2218,(R Z6670 u64 64),Z2218,Z2218⟩,⟨Z3041,(R Z7704 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4514,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1496 93),Z5494,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z6868 u64 64),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3333,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4530,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1505 29),Z5526,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2334 45),(R Z6883 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u20 Z160 20),Z3613,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1118,(R Z4819 u106 106),Z1118,Z1118⟩,⟨Z1765,Z6014,Z1765,Z1765⟩,⟨(R u49 Z2578 49),Z7272,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u16 Z358 16),Z3831,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1221,(R (R Z5062 u15 15) u79 79),Z1221,Z1221⟩,⟨(R u104 Z1966 104),Z6358,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2822,Z7576,Z2822,Z2822⟩⟩,⟨⟨Z565,(R (R Z4195 u15 15) u79 79),Z565,Z565⟩,⟨Z1391,(R (R Z5249 u15 15) u79 79),Z1391,Z1391⟩,⟨Z2223,Z6683,Z2223,Z2223⟩,⟨(R Z3046 u124 124),Z7719,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3386,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z979,(R Z4656 u106 106),Z979,Z979⟩,⟨(R u29 Z1557 29),Z5649,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2420 109),Z6990,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3645,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1145,Z4858,Z1145,Z1145⟩,⟨Z1826,Z6082,Z1826,Z1826⟩,⟨Z2628,Z7390,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z408 1),Z3881,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1252 u84 84),Z5127,(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨(R u104 (R u103 Z2060 103) 104),Z6422,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨(R (R Z2865 u40 40) u64 64),Z7616,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u16 Z583 16),(R (R Z4215 u15 15) u79 79),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1412,(R (R Z5272 u15 15) u79 79),Z1412,Z1412⟩,⟨Z2247,Z6768,Z2247,Z2247⟩,⟨(R (R u60 Z3075 60) u64 64),Z7776,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3493,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z998 20),Z4754,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1641,Z5743,Z1641,Z1641⟩,⟨(R u113 Z2508 113),Z7111,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z281,Z3713,Z281,Z281⟩,⟨Z1179,Z4915,Z1179,Z1179⟩,⟨Z1852,Z6146,Z1852,Z1852⟩,⟨Z2705,Z7509,Z2705,Z2705⟩⟩,⟨⟨Z486,Z3998,Z486,Z486⟩,⟨Z1328,(R (R Z5208 u15 15) u79 79),Z1328,Z1328⟩,⟨(R u104 Z2076 104),(R Z6490 u64 64),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2884,Z7646,Z2884,Z2884⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4251 u15 15) u79 79),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u60 (R u20 Z1433 20) 60),(R (R Z5306 u15 15) u79 79),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨Z2277,Z6815,Z2277,Z2277⟩,⟨(R Z3232 u64 64),Z7838,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3550,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1057 29),(R (R Z4778 u15 15) u79 79),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5853,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2529 49),Z7209,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z300,Z3762,Z300,Z300⟩,⟨Z1205,Z4961,Z1205,Z1205⟩,⟨(R u109 Z1906 109),Z6226,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u126 Z2775 126),Z7533,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R Z534 u15 15),(R Z4095 u106 106),(R Z534 u15 15),(R Z534 u15 15)⟩,⟨Z1355,(R (R (R Z5228 u15 15) u79 79) u106 106),Z1355,Z1355⟩,⟨Z2161,Z6578,Z2161,Z2161⟩,⟨(R u126 Z2979 126),(R Z7684 u64 64),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R u16 Z790 16),Z4402,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1477 29),Z5460,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2312 45),Z6835,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3351,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,Z4550,Z926,Z926⟩,⟨(R u93 Z1528 93),Z5554,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2359 109),Z6911,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z174,Z3617,Z174,Z174⟩,⟨Z1124,Z4833,Z1124,Z1124⟩,⟨(R Z1791 u39 39),Z6030,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2588 49),(R Z7286 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z365,Z3854,Z365,Z365⟩,⟨Z1231,(R (R Z5067 u15 15) u79 79),Z1231,Z1231⟩,⟨(R u104 (R u103 Z2006 103) 104),Z6378,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R u103 Z2829 103),Z7582,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z569,(R (R Z4200 u15 15) u79 79),Z569,Z569⟩,⟨Z1395,(R (R Z5254 u15 15) u79 79),Z1395,Z1395⟩,⟨Z2235,Z6725,Z2235,Z2235⟩,⟨(R Z3050 u124 124),Z7725,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3417,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z984 u84 84),Z4720,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u93 Z1580 93),Z5658,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z7000 u64 64),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),Z3656,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1154,Z4875,Z1154,Z1154⟩,⟨Z1833,(R Z6097 u64 64),Z1833,Z1833⟩,⟨(R u60 (R u20 Z2646 20) 60),Z7494,(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨(R u65 Z447 65),Z3885,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1267 29),Z5139,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u104 (R u103 Z2064 103) 104),Z6438,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨Z2871,Z7621,Z2871,Z2871⟩⟩,⟨⟨Z594,(R (R (R Z4227 u15 15) u79 79) u106 106),Z594,Z594⟩,⟨Z1416,(R (R Z5279 u15 15) u79 79),Z1416,Z1416⟩,⟨(R u60 Z2252 60),Z6794,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7789,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3508,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z1002 20),(R Z4761 u106 106),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1650,(R Z5769 u106 106),Z1650,Z1650⟩,⟨(R u113 Z2512 113),Z7124,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z287,Z3722,Z287,Z287⟩,⟨Z1186,(R (R Z4923 u15 15) u79 79),Z1186,Z1186⟩,⟨(R u104 Z1856 104),Z6170,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2720 113),Z7513,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z497,Z4025,Z497,Z497⟩,⟨Z1335,(R (R Z5212 u15 15) u79 79),Z1335,Z1335⟩,⟨(R u45 Z2089 45),Z6510,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2916,(R Z7659 u64 64),Z2916,Z2916⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4324,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1451,Z5422,Z1451,Z1451⟩,⟨(R (R Z2292 u106 106) u124 124),Z6820,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3242,Z7844,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3568,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1082 93),Z4799,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1712,Z5958,Z1712,Z1712⟩,⟨(R u113 Z2549 113),(R Z7237 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z329,Z3767,Z329,Z329⟩,⟨Z1209,Z4997,Z1209,Z1209⟩,⟨Z1943,Z6250,Z1943,Z1943⟩,⟨Z2783,(R Z7551 u64 64),Z2783,Z2783⟩⟩,⟨⟨Z542,(R (R Z4124 u15 15) u79 79),Z542,Z542⟩,⟨Z1359,(R (R Z5234 u15 15) u79 79),Z1359,Z1359⟩,⟨Z2198,Z6638,Z2198,Z2198⟩,⟨(R u60 Z3003 60),Z7690,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u16 Z794 16),Z4426,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u93 Z1486 93),(R Z5474 u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2317 109),Z6842,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3372,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z930 u84 84),Z4574,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1532 93),Z5593,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2382,Z6952,Z2382,Z2382⟩⟩,⟨⟨Z182,Z3632,Z182,Z182⟩,⟨Z1134,(R Z4842 u106 106),Z1134,Z1134⟩,⟨Z1800,Z6047,Z1800,Z1800⟩,⟨(R u113 Z2603 113),(R Z7342 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z385,Z3861,Z385,Z385⟩,⟨Z1241,Z5092,Z1241,Z1241⟩,⟨(R u104 (R u103 Z2011 103) 104),Z6390,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R u103 Z2833 103),(R Z7587 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z573,(R (R Z4206 u15 15) u79 79),Z573,Z573⟩,⟨Z1403,(R (R (R Z5261 u15 15) u79 79) u106 106),Z1403,Z1403⟩,⟨Z2239,Z6741,Z2239,Z2239⟩,⟨(R u60 Z3061 60),Z7735,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3451,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z990 20),Z4737,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u93 Z1592 93),Z5701,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2473,Z7017,Z2473,Z2473⟩⟩,⟨⟨Z262,Z3674,Z262,Z262⟩,⟨Z1161,Z4894,Z1161,Z1161⟩,⟨(R Z1840 u40 40),Z6106,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2666,(R Z7500 u64 64),Z2666,Z2666⟩⟩,⟨⟨Z471,(R (R Z3981 u15 15) u79 79),Z471,Z471⟩,⟨(R u93 Z1292 93),Z5147,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u104 Z2068 104),Z6454,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z2875,Z7636,Z2875,Z2875⟩⟩,⟨⟨Z601,(R (R Z4232 u15 15) u79 79),Z601,Z601⟩,⟨(R u60 (R u20 Z1422 20) 60),(R (R (R Z5292 u15 15) u79 79) u106 106),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u60 Z2256 60),Z6803,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u126 Z3198 126),Z7820,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3528,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u20 Z1006 20),(R (R Z4769 u15 15) u79 79),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1656 u80 80),(R Z5797 u106 106),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2516 113),Z7160,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z291,Z3735,Z291,Z291⟩,⟨Z1197,(R (R Z4927 u15 15) u79 79),Z1197,Z1197⟩,⟨Z1860,Z6190,Z1860,Z1860⟩,⟨Z2746,Z7518,Z2746,Z2746⟩⟩,⟨⟨(R Z507 u106 106),Z4050,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1343,(R (R Z5217 u15 15) u79 79),Z1343,Z1343⟩,⟨Z2150,Z6542,Z2150,Z2150⟩,⟨(R u113 Z2933 113),Z7671,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z696,Z4334,Z696,Z696⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5436 u106 106),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u45 Z2298 45),Z6825,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3258 u125 125),(R Z7852 u64 64),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3575,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1098,Z4803,Z1098,Z1098⟩,⟨Z1735,Z5978,Z1735,Z1735⟩,⟨(R u113 Z2553 113),Z7242,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3817,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u20 Z1213 20),(R Z5022 u106 106),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R Z1948 u40 40),Z6270,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2796,Z7559,Z2796,Z2796⟩⟩,⟨⟨Z554,Z4146,Z554,Z554⟩,⟨Z1369,(R (R Z5238 u15 15) u79 79),Z1369,Z1369⟩,⟨Z2211,Z6658,Z2211,Z2211⟩,⟨Z3018,Z7698,Z3018,Z3018⟩⟩,⟨⟨(R u16 (R Z798 u15 15) 16),Z4474,(R u16 (R Z798 u15 15) 16),(R u16 (R Z798 u15 15) 16)⟩,⟨(R u93 Z1491 93),(R Z5488 u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2322 109),(R Z6855 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3378,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z934,(R Z4649 u106 106),Z934,Z934⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5618 u106 106),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u109 Z2409 109),Z6975,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3639,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1140,Z4850,Z1140,Z1140⟩,⟨Z1818,Z6062,Z1818,Z1818⟩,⟨(R u113 Z2614 113),Z7377,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u104 Z392 104),Z3866,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1248 u84 84),Z5104,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u103 Z2029 103),Z6402,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2847,Z7598,Z2847,Z2847⟩⟩,⟨⟨(R u16 Z578 16),(R (R Z4210 u15 15) u79 79),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1408,(R (R Z5267 u15 15) u79 79),Z1408,Z1408⟩,⟨Z2243,Z6748,Z2243,Z2243⟩,⟨(R u60 Z3068 60),(R Z7753 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3456,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z994 20),Z4746,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u16 Z1623 16),(R Z5733 u106 106),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2498 49),(R Z7036 u64 64),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z269,Z3707,Z269,Z269⟩,⟨Z1171,Z4906,Z1171,Z1171⟩,⟨Z1848,Z6126,Z1848,Z1848⟩,⟨(R (R Z2678 u84 84) u124 124),Z7505,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z480,Z3990,Z480,Z480⟩,⟨Z1309,(R Z5173 u106 106),Z1309,Z1309⟩,⟨(R u104 Z2072 104),Z6474,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u104 Z2880 104),Z7641,(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨Z611,(R (R Z4238 u15 15) u79 79),Z611,Z611⟩,⟨(R u60 (R u20 Z1428 20) 60),(R (R Z5298 u15 15) u79 79),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u60 Z2262 60),Z6807,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u126 (R Z3207 u125 125) 126),(R Z7826 u64 64),(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3534,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u20 Z1011 20),(R (R Z4773 u15 15) u79 79),(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5842 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2521 113),Z7203,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z296,Z3758,Z296,Z296⟩,⟨Z1201,(R (R Z4932 u15 15) u79 79),Z1201,Z1201⟩,⟨Z1864,Z6210,Z1864,Z1864⟩,⟨(R u126 Z2768 126),Z7522,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R Z511 u106 106),Z4078,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1348,(R (R Z5223 u15 15) u79 79),Z1348,Z1348⟩,⟨Z2157,Z6558,Z2157,Z2157⟩,⟨Z2946,Z7676,Z2946,Z2946⟩⟩,⟨⟨(R Z721 u80 80),Z4368,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1470 29),Z5449,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2303 45),Z6830,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R Z3263 u125 125)⟩⟩,⟨⟨⟨Z141,Z3591,Z141,Z141⟩,⟨Z1111,Z4808,Z1111,Z1111⟩,⟨(R Z1760 u106 106),Z5994,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2557 113),Z7251,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z353,Z3827,Z353,Z353⟩,⟨Z1217,(R (R Z5058 u15 15) u79 79),Z1217,Z1217⟩,⟨Z1960,(R Z6290 u64 64),Z1960,Z1960⟩,⟨Z2817,Z7567,Z2817,Z2817⟩⟩,⟨⟨(R Z561 u79 79),Z4156,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1382,(R (R Z5243 u15 15) u79 79),Z1382,Z1382⟩,⟨Z2219,Z6674,Z2219,Z2219⟩,⟨Z3042,Z7712,Z3042,Z3042⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4516,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5495,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2329,Z6869,Z2329,Z2329⟩,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3335,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z883,Z4534,Z883,Z883⟩,⟨(R u29 Z1506 29),Z5527,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2336 45),Z6896,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u20 Z161 20),Z3614,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1119,Z4821,Z1119,Z1119⟩,⟨(R Z1787 u39 39),Z6018,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2579 49),(R Z7277 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z359,Z3832,Z359,Z359⟩,⟨Z1225,(R (R Z5063 u15 15) u79 79),Z1225,Z1225⟩,⟨Z1969,Z6362,Z1969,Z1969⟩,⟨(R u103 Z2823 103),(R Z7577 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4196 u15 15) u79 79),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1392,(R (R (R Z5251 u15 15) u79 79) u106 106),Z1392,Z1392⟩,⟨Z2224,Z6690,Z2224,Z2224⟩,⟨(R Z3047 u124 124),Z7720,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z3388,Z35,Z35⟩,⟨Z980,(R Z4658 u106 106),Z980,Z980⟩,⟨(R u29 Z1564 29),Z5653,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6991 u64 64),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3647,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1146,Z4864,Z1146,Z1146⟩,⟨Z1827,Z6086,Z1827,Z1827⟩,⟨(R u60 Z2633 60),Z7489,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u65 Z434 65),Z3882,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1253 u84 84),(R Z5131 u106 106),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u104 (R u103 Z2061 103) 104),Z6426,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R (R Z2866 u40 40) u64 64),(R Z7617 u64 64),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u16 Z584 16),(R (R Z4216 u15 15) u79 79),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1413,(R (R Z5273 u15 15) u79 79),Z1413,Z1413⟩,⟨(R u60 Z2248 60),Z6772,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7779,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3495,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z999 20),Z4755,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1643,Z5746,Z1643,Z1643⟩,⟨(R u113 Z2509 113),Z7114,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z282,Z3715,Z282,Z282⟩,⟨Z1180,Z4916,Z1180,Z1180⟩,⟨Z1853,Z6150,Z1853,Z1853⟩,⟨(R u113 Z2708 113),Z7510,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z488,Z4006,Z488,Z488⟩,⟨Z1329,(R (R Z5209 u15 15) u79 79),Z1329,Z1329⟩,⟨(R u104 Z2082 104),Z6494,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u104 Z2885 104),(R Z7651 u64 64),(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4252 u15 15) u79 79),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1440,(R (R Z5309 u15 15) u79 79),Z1440,Z1440⟩,⟨Z2286,(R Z6817 u64 64),Z2286,Z2286⟩,⟨(R Z3233 u64 64),(R Z7839 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3563,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1070 93),(R (R Z4779 u15 15) u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5856,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2530 49),Z7232,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z321 u15 15),Z3763,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨(R u20 Z1206 20),Z4974,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6238,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u126 Z2777 126),Z7536,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z536,(R (R Z4121 u15 15) u79 79),Z536,Z536⟩,⟨Z1356,(R (R Z5229 u15 15) u79 79),Z1356,Z1356⟩,⟨Z2162,Z6582,Z2162,Z2162⟩,⟨(R u126 Z2990 126),Z7685,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R u16 Z791 16),Z4404,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u29 Z1483 29),Z5464,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2313 109),(R Z6838 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3299⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3352,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z927,Z4551,Z927,Z927⟩,⟨(R u93 Z1529 93),(R Z5567 u106 106),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6947,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z176,Z3618,Z176,Z176⟩,⟨Z1131,Z4834,Z1131,Z1131⟩,⟨(R u103 Z1796 103),Z6034,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2589 49),Z7308,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u16 Z367 16),Z3858,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1235,(R (R Z5068 u15 15) u79 79),Z1235,Z1235⟩,⟨(R u104 (R u103 Z2008 103) 104),Z6382,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u103 Z2830 103),Z7583,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4202 u15 15) u79 79),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1396,(R (R Z5257 u15 15) u79 79),Z1396,Z1396⟩,⟨Z2236,Z6726,Z2236,Z2236⟩,⟨(R u60 Z3054 60),(R Z7726 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3422,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z985 u84 84),Z4733,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u93 Z1581 93),Z5662,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u104 Z2466 104),Z7003,(R u104 Z2466 104),(R u104 Z2466 104)⟩⟩,⟨⟨Z244,Z3658,Z244,Z244⟩,⟨Z1155,(R Z4883 u106 106),Z1155,Z1155⟩,⟨Z1834,(R Z6098 u64 64),Z1834,Z1834⟩,⟨(R u20 Z2647 20),Z7495,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z455,Z3886,Z455,Z455⟩,⟨(R u93 Z1281 93),(R Z5141 u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u104 (R u103 Z2065 103) 104),(R Z6446 u64 64),(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨(R u104 Z2872 104),(R Z7622 u64 64),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨Z595,(R (R (R Z4228 u15 15) u79 79) u106 106),Z595,Z595⟩,⟨(R u60 Z1417 60),(R (R Z5280 u15 15) u79 79),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2253,Z6795,Z2253,Z2253⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7790 u64 64),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨Z87,Z3510,Z87,Z87⟩,⟨(R u20 Z1003 20),Z4763,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1653 u80 80),Z5779,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2513 113),(R Z7144 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z288,Z3725,Z288,Z288⟩,⟨Z1193,(R (R Z4924 u15 15) u79 79),Z1193,Z1193⟩,⟨(R u104 Z1857 104),Z6178,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2731 u125 125),Z7515,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z499,Z4030,Z499,Z499⟩,⟨Z1336,(R (R Z5213 u15 15) u79 79),Z1336,Z1336⟩,⟨(R u109 Z2121 109),Z6514,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2921 113),Z7667,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4326,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1461 u84 84) u124 124),Z5425,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R Z2293 u124 124),Z6822,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3243,Z7846,Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3569,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1083 93),Z4800,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1723,Z5962,Z1723,Z1723⟩,⟨(R u113 Z2550 113),Z7238,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3801,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1210,Z5001,Z1210,Z1210⟩,⟨(R Z1945 u40 40),Z6254,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2787,Z7554,Z2787,Z2787⟩⟩,⟨⟨Z546,Z4132,Z546,Z546⟩,⟨Z1360,(R (R Z5235 u15 15) u79 79),Z1360,Z1360⟩,⟨Z2199,Z6642,Z2199,Z2199⟩,⟨(R u60 Z3005 60),Z7691,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u16 Z795 16),Z4451,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u93 Z1487 93),Z5475,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2318 109),(R Z6847 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3373,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z931 u84 84),(R Z4595 u106 106),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5599,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u45 Z2383 45),Z6953,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z185,Z3633,Z185,Z185⟩,⟨Z1135,Z4844,Z1135,Z1135⟩,⟨(R u103 Z1808 103),Z6050,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2604 113),Z7346,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u104 Z386 104),Z3862,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1242,Z5093,Z1242,Z1242⟩,⟨(R u104 (R u103 Z2013 103) 104),Z6394,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z2835,Z7588,Z2835,Z2835⟩⟩,⟨⟨Z574,(R (R Z4207 u15 15) u79 79),Z574,Z574⟩,⟨Z1404,(R (R Z5262 u15 15) u79 79),Z1404,Z1404⟩,⟨Z2240,Z6742,Z2240,Z2240⟩,⟨(R u60 Z3062 60),(R Z7740 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3452,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z991 20),Z4738,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u93 Z1594 93),Z5713,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u104 Z2475 104),(R Z7021 u64 64),(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨Z263,Z3675,Z263,Z263⟩,⟨Z1165,Z4897,Z1165,Z1165⟩,⟨(R Z1844 u40 40),Z6114,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R Z2675 u124 124),Z7501,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z472,(R (R Z3982 u15 15) u79 79),Z472,Z472⟩,⟨(R u93 Z1293 93),Z5151,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u104 Z2069 104),Z6458,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z2877,Z7637,Z2877,Z2877⟩⟩,⟨⟨Z605,(R (R Z4234 u15 15) u79 79),Z605,Z605⟩,⟨(R u60 Z1423 60),(R (R (R Z5293 u15 15) u79 79) u106 106),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 Z2258 60),Z6804,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u126 Z3199 126),Z7821,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3530,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u20 Z1007 20),(R (R Z4770 u15 15) u79 79),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z1657 u80 80),Z5802,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2517 113),Z7165,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z293,Z3737,Z293,Z293⟩,⟨Z1198,(R (R Z4928 u15 15) u79 79),Z1198,Z1198⟩,⟨(R u104 Z1861 104),Z6194,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2750,Z7519,Z2750,Z2750⟩⟩,⟨⟨(R Z508 u106 106),(R (R Z4054 u15 15) u79 79),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1344,(R (R Z5218 u15 15) u79 79),Z1344,Z1344⟩,⟨Z2151,Z6546,Z2151,Z2151⟩,⟨(R u113 Z2934 113),(R Z7672 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z718 u80 80),Z4336,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1465 u84 84) u124 124),Z5437,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2299 45),Z6826,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3259 u125 125)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3577,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1107,Z4804,Z1107,Z1107⟩,⟨Z1736,Z5982,Z1736,Z1736⟩,⟨(R u113 Z2554 113),Z7243,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3818,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u20 Z1214 20),(R Z5036 u106 106),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R Z1950 u40 40),Z6274,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2810 u39 39),(R Z7560 u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z558,Z4148,Z558,Z558⟩,⟨Z1374,(R (R (R Z5240 u15 15) u79 79) u106 106),Z1374,Z1374⟩,⟨Z2212,Z6662,Z2212,Z2212⟩,⟨Z3037,Z7699,Z3037,Z3037⟩⟩,⟨⟨(R u16 (R Z799 u15 15) 16),(R Z4486 u106 106),(R u16 (R Z799 u15 15) 16),(R u16 (R Z799 u15 15) 16)⟩,⟨(R u93 Z1493 93),(R Z5489 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2324 109),Z6863,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3382,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z936,(R Z4652 u106 106),Z936,Z936⟩,⟨Z1553,Z5620,Z1553,Z1553⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6977,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3641,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1142,(R Z4852 u106 106),Z1142,Z1142⟩,⟨Z1820,Z6066,Z1820,Z1820⟩,⟨(R u113 Z2615 113),Z7381,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u104 Z395 104),Z3868,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R Z1249 u84 84),(R Z5108 u106 106),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u104 (R u103 Z2057 103) 104),Z6406,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨Z2853,Z7599,Z2853,Z2853⟩⟩,⟨⟨Z580,(R (R Z4211 u15 15) u79 79),Z580,Z580⟩,⟨Z1409,(R (R Z5268 u15 15) u79 79),Z1409,Z1409⟩,⟨Z2244,Z6757,Z2244,Z2244⟩,⟨(R u60 Z3072 60),(R Z7758 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3458,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z995 20),Z4747,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1628 u64 64),(R Z5734 u106 106),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2505 49),Z7083,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z270,Z3708,Z270,Z270⟩,⟨Z1173,Z4907,Z1173,Z1173⟩,⟨(R u104 Z1849 104),Z6130,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R (R Z2679 u84 84) u124 124),Z7506,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z481,Z3991,Z481,Z481⟩,⟨Z1321,(R Z5177 u106 106),Z1321,Z1321⟩,⟨(R u104 Z2073 104),Z6478,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2881,(R Z7642 u64 64),Z2881,Z2881⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4239 u15 15) u79 79),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u60 Z1429 60),(R (R Z5299 u15 15) u79 79),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2264,Z6811,Z2264,Z2264⟩,⟨(R u126 (R Z3208 u125 125) 126),(R Z7831 u64 64),(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3536,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z1014 20),(R (R Z4774 u15 15) u79 79),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5843 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2522,Z7205,Z2522,Z2522⟩⟩,⟨⟨Z297,Z3759,Z297,Z297⟩,⟨(R u20 Z1202 20),(R (R Z4933 u15 15) u79 79),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1868,Z6214,Z1868,Z1868⟩,⟨(R u126 Z2769 126),Z7524,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z512,Z4080,Z512,Z512⟩,⟨Z1349,(R (R Z5224 u15 15) u79 79),Z1349,Z1349⟩,⟨Z2158,Z6562,Z2158,Z2158⟩,⟨(R u60 Z2949 60),(R Z7677 u64 64),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z722,Z4374,Z722,Z722⟩,⟨(R u29 Z1473 29),(R Z5457 u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2304 45),Z6832,(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R u126 Z3292 126)⟩⟩,⟨⟨⟨(R u20 Z151 20),Z3593,(R u20 Z151 20),(R u20 Z151 20)⟩,⟨Z1114,Z4812,Z1114,Z1114⟩,⟨Z1761,Z6002,Z1761,Z1761⟩,⟨(R u113 Z2558 113),(R Z7256 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z354,Z3828,Z354,Z354⟩,⟨(R u20 Z1218 20),(R (R Z5059 u15 15) u79 79),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u104 Z1961 104),Z6350,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2818,Z7569,Z2818,Z2818⟩⟩,⟨⟨Z562,(R Z4163 u106 106),Z562,Z562⟩,⟨Z1383,(R (R Z5246 u15 15) u79 79),Z1383,Z1383⟩,⟨Z2220,Z6678,Z2220,Z2220⟩,⟨Z3043,Z7716,Z3043,Z3043⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4526 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1501 29),Z5499,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2330 45),Z6871,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3337,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z894 20),Z4538,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 Z1508 29),Z5537,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2338 45),Z6905,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z163,Z3615,Z163,Z163⟩,⟨Z1121,Z4827,Z1121,Z1121⟩,⟨(R Z1788 u39 39),Z6022,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2586 49),(R Z7282 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u16 Z361 16),Z3840,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1229,(R (R Z5064 u15 15) u79 79),Z1229,Z1229⟩,⟨Z1975,Z6366,Z1975,Z1975⟩,⟨(R u103 Z2827 103),Z7579,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z567,(R (R Z4198 u15 15) u79 79),Z567,Z567⟩,⟨Z1393,(R (R Z5252 u15 15) u79 79),Z1393,Z1393⟩,⟨Z2225,Z6694,Z2225,Z2225⟩,⟨(R Z3048 u124 124),Z7721,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3412,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z981,Z4676,Z981,Z981⟩,⟨(R u29 Z1566 29),Z5654,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2435,Z6994,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z226 65),Z3651,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1147,(R Z4869 u106 106),Z1147,Z1147⟩,⟨Z1828,Z6090,Z1828,Z1828⟩,⟨(R u60 Z2639 60),Z7490,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u65 Z440 65),Z3883,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1254,Z5133,Z1254,Z1254⟩,⟨(R u104 (R u103 Z2062 103) 104),Z6430,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨Z2867,Z7618,Z2867,Z2867⟩⟩,⟨⟨Z585,(R (R Z4219 u15 15) u79 79),Z585,Z585⟩,⟨Z1414,(R (R Z5276 u15 15) u79 79),Z1414,Z1414⟩,⟨Z2249,(R Z6778 u64 64),Z2249,Z2249⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7781 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3496,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z1000 20),Z4756,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1645,Z5749,Z1645,Z1645⟩,⟨(R u113 Z2510 113),(R Z7117 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z284,Z3716,Z284,Z284⟩,⟨Z1181,Z4917,Z1181,Z1181⟩,⟨Z1854,Z6154,Z1854,Z1854⟩,⟨(R u113 Z2713 113),(R Z7511 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z491,Z4007,Z491,Z491⟩,⟨Z1330,(R (R Z5210 u15 15) u79 79),Z1330,Z1330⟩,⟨Z2083,Z6498,Z2083,Z2083⟩,⟨(R u104 Z2886 104),Z7653,(R u104 Z2886 104),(R u104 Z2886 104)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4314,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1442,Z5418,Z1442,Z1442⟩,⟨(R (R Z2289 u106 106) u124 124),Z6818,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R Z3234 u64 64),(R Z7841 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3564,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1076 93),(R (R Z4780 u15 15) u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5865,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2531 49),Z7233,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3764,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u20 Z1207 20),Z4986,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6242,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u126 Z2778 126),(R Z7538 u64 64),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R Z537 u15 15),(R (R Z4122 u15 15) u79 79),(R Z537 u15 15),(R Z537 u15 15)⟩,⟨Z1357,(R (R Z5230 u15 15) u79 79),Z1357,Z1357⟩,⟨Z2189,Z6630,Z2189,Z2189⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7687 u64 64),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u16 Z792 16),Z4422,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u93 Z1484 93),Z5468,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2314 109),Z6839,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3353,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z928,Z4555,Z928,Z928⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5577,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u109 Z2364 109),Z6948,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z178,Z3619,Z178,Z178⟩,⟨Z1132,Z4837,Z1132,Z1132⟩,⟨(R u103 Z1798 103),Z6038,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2591 49),Z7326,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u16 Z370 16),Z3859,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1236,(R (R Z5069 u15 15) u79 79),Z1236,Z1236⟩,⟨(R u104 (R u103 Z2009 103) 104),Z6383,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z2831,Z7584,Z2831,Z2831⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4203 u15 15) u79 79),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1400,(R (R Z5258 u15 15) u79 79),Z1400,Z1400⟩,⟨Z2237,Z6734,Z2237,Z2237⟩,⟨(R u60 Z3055 60),Z7728,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3424,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z986 u84 84),(R (R Z4734 u15 15) u79 79),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u93 Z1583 93),Z5675,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u104 Z2469 104),(R Z7008 u64 64),(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨Z247,Z3671,Z247,Z247⟩,⟨Z1158,(R Z4885 u106 106),Z1158,Z1158⟩,⟨Z1838,(R Z6099 u64 64),Z1838,Z1838⟩,⟨(R u60 (R u20 Z2648 20) 60),Z7498,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨Z459,Z3978,Z459,Z459⟩,⟨(R u93 Z1286 93),Z5143,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u104 (R u103 Z2066 103) 104),(R Z6447 u64 64),(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨Z2873,Z7625,Z2873,Z2873⟩⟩,⟨⟨Z599,(R (R Z4229 u15 15) u79 79),Z599,Z599⟩,⟨(R u20 Z1418 20),(R (R Z5281 u15 15) u79 79),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u60 Z2254 60),Z6799,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u126 Z3195 126),(R Z7796 u64 64),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨Z88,Z3512,Z88,Z88⟩,⟨(R u20 Z1004 20),Z4764,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1654,Z5782,Z1654,Z1654⟩,⟨(R u113 Z2514 113),Z7152,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z289,Z3726,Z289,Z289⟩,⟨Z1195,(R (R Z4925 u15 15) u79 79),Z1195,Z1195⟩,⟨Z1858,Z6182,Z1858,Z1858⟩,⟨Z2734,Z7516,Z2734,Z2734⟩⟩,⟨⟨Z502,Z4031,Z502,Z502⟩,⟨Z1337,(R (R (R Z5215 u15 15) u79 79) u106 106),Z1337,Z1337⟩,⟨(R u109 Z2122 109),Z6518,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2927 113),Z7668,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z671,Z4327,Z671,Z671⟩,⟨(R Z1462 u124 124),Z5426,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R (R Z2294 u106 106) u124 124),Z6823,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3244,(R Z7847 u64 64),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3570,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1091,Z4801,Z1091,Z1091⟩,⟨Z1733,Z5966,Z1733,Z1733⟩,⟨(R u113 Z2551 113),Z7239,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z332,Z3810,Z332,Z332⟩,⟨Z1211,(R Z5005 u106 106),Z1211,Z1211⟩,⟨(R Z1946 u40 40),Z6258,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2791,Z7555,Z2791,Z2791⟩⟩,⟨⟨Z547,Z4134,Z547,Z547⟩,⟨Z1363,(R (R Z5236 u15 15) u79 79),Z1363,Z1363⟩,⟨Z2209,(R Z6649 u64 64),Z2209,Z2209⟩,⟨(R u60 Z3006 60),Z7695,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u16 Z796 16),Z4468,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1489 93),Z5476,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2319 109),Z6849,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3375,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z932 u84 84),(R Z4596 u106 106),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1534 93),Z5603,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2385 45),Z6960,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R Z188 u84 84),Z3635,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1137,Z4845,Z1137,Z1137⟩,⟨(R u103 Z1809 103),Z6054,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2605 113),(R Z7361 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u104 Z389 104),Z3863,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1243,Z5096,Z1243,Z1243⟩,⟨(R u103 Z2019 103),(R Z6398 u64 64),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2840,Z7590,Z2840,Z2840⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4208 u15 15) u79 79),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1406,(R (R Z5263 u15 15) u79 79),Z1406,Z1406⟩,⟨Z2241,Z6743,Z2241,Z2241⟩,⟨(R u60 Z3066 60),Z7748,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3454,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z992 20),(R Z4744 u106 106),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1604 u79 79),(R Z5718 u106 106),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u104 Z2478 104),Z7022,(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨Z267,Z3677,Z267,Z267⟩,⟨Z1167,Z4900,Z1167,Z1167⟩,⟨(R u104 Z1845 104),Z6118,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R Z2676 u84 84) u124 124),Z7502,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z475,(R (R Z3983 u15 15) u79 79),Z475,Z475⟩,⟨Z1304,(R Z5158 u106 106),Z1304,Z1304⟩,⟨(R u104 Z2070 104),Z6466,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u104 Z2878 104),Z7638,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨Z606,(R (R Z4235 u15 15) u79 79),Z606,Z606⟩,⟨(R u20 Z1424 20),(R (R (R Z5294 u15 15) u79 79) u106 106),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u60 Z2259 60),(R Z6805 u64 64),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u126 (R Z3205 u125 125) 126),(R Z7822 u64 64),(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3531,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z1008 20),(R (R Z4771 u15 15) u79 79),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R Z1658 u80 80),Z5810,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2518 113),Z7181,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z294,Z3741,Z294,Z294⟩,⟨Z1199,(R (R (R Z4930 u15 15) u79 79) u106 106),Z1199,Z1199⟩,⟨(R u104 Z1862 104),Z6198,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2757,Z7520,Z2757,Z2757⟩⟩,⟨⟨(R Z509 u106 106),(R (R Z4055 u15 15) u79 79),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1345,(R (R Z5221 u15 15) u79 79),Z1345,Z1345⟩,⟨Z2152,Z6550,Z2152,Z2152⟩,⟨(R u113 Z2939 113),Z7673,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z719 u80 80),Z4354,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1468 29),Z5438,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2301 45),(R Z6828 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3260 u125 125)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3579,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1108,(R Z4806 u106 106),Z1108,Z1108⟩,⟨Z1737,Z5986,Z1737,Z1737⟩,⟨(R u113 Z2555 113),Z7246,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3823,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1215,(R Z5037 u106 106),Z1215,Z1215⟩,⟨(R u104 Z1951 104),Z6278,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2815,(R Z7563 u64 64),Z2815,Z2815⟩⟩,⟨⟨(R Z559 u79 79),Z4151,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1375,(R (R Z5241 u15 15) u79 79),Z1375,Z1375⟩,⟨Z2217,Z6666,Z2217,Z2217⟩,⟨Z3038,Z7702,Z3038,Z3038⟩⟩,⟨⟨(R u16 (R Z802 u15 15) 16),Z4500,(R u16 (R Z802 u15 15) 16),(R u16 (R Z802 u15 15) 16)⟩,⟨(R u93 Z1494 93),(R Z5490 u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2326 109),Z6867,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3384,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z941 20),(R Z4654 u106 106),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u29 Z1554 29),Z5638,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2411 109),Z6986,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R Z192 u84 84),Z3642,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1143,Z4854,Z1143,Z1143⟩,⟨Z1821,Z6074,Z1821,Z1821⟩,⟨(R u113 Z2616 113),(R Z7382 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u104 Z398 104),Z3875,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R Z1250 u84 84),Z5110,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R u104 (R u103 Z2058 103) 104),Z6410,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R Z2862 u64 64),(R Z7604 u64 64),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z581,(R (R Z4212 u15 15) u79 79),Z581,Z581⟩,⟨Z1410,(R (R (R Z5270 u15 15) u79 79) u106 106),Z1410,Z1410⟩,⟨(R u60 Z2245 60),Z6759,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7761,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3472,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z996 20),(R (R Z4751 u15 15) u79 79),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1637,Z5738,Z1637,Z1637⟩,⟨(R u113 Z2506 113),Z7084,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z275,Z3710,Z275,Z275⟩,⟨Z1175,Z4911,Z1175,Z1175⟩,⟨(R u104 Z1850 104),Z6134,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R (R Z2680 u84 84) u124 124),Z7507,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z483,Z3994,Z483,Z483⟩,⟨Z1323,Z5183,Z1323,Z1323⟩,⟨(R u104 Z2074 104),Z6482,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u104 Z2882 104),Z7643,(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4240 u15 15) u79 79),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u60 (R u20 Z1431 20) 60),(R (R Z5302 u15 15) u79 79),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨Z2273,Z6812,Z2273,Z2273⟩,⟨(R u126 (R Z3209 u125 125) 126),(R Z7832 u64 64),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3539,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1042,(R (R Z4775 u15 15) u79 79),Z1042,Z1042⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5846 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2525 49),Z7206,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z298,Z3760,Z298,Z298⟩,⟨Z1203,(R (R Z4936 u15 15) u79 79),Z1203,Z1203⟩,⟨(R u45 Z1879 45),Z6218,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u126 Z2771 126),Z7525,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z522,Z4084,Z522,Z522⟩,⟨Z1353,(R (R Z5225 u15 15) u79 79),Z1353,Z1353⟩,⟨Z2159,(R Z6566 u64 64),Z2159,Z2159⟩,⟨(R u60 Z2962 60),Z7680,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u16 Z788 16),Z4378,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u29 Z1474 29),Z5458,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2305 45),Z6833,(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R u126 Z3293 126)⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3594,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1116,Z4814,Z1116,Z1116⟩,⟨(R Z1762 u106 106),Z6006,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2575,Z7259,Z2575,Z2575⟩⟩,⟨⟨(R u16 Z355 16),Z3829,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u20 Z1219 20),(R (R Z5060 u15 15) u79 79),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u104 Z1962 104),Z6351,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u103 Z2819 103),Z7571,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z563 u79 79),Z4176,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1388,(R (R Z5247 u15 15) u79 79),Z1388,Z1388⟩,⟨Z2221,Z6681,Z2221,Z2221⟩,⟨Z3044,(R Z7717 u64 64),Z3044,Z3044⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4527 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1502 29),Z5502,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2331 45),(R Z6873 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3327⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35184 ok35184)
