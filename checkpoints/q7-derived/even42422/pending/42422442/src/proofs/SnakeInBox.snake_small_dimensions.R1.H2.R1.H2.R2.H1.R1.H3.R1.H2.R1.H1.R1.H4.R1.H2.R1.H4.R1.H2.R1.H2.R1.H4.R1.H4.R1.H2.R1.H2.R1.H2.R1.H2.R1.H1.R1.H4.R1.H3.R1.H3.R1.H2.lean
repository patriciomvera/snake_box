import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s13068 : Store4 := (node (node (node (node (node (lf 57349) (lf 12685058205) (lf 1144050110474928310) (lf 109964048695360)) (node (lf 7527046280383705464964) (lf 59928820162573) (lf 3162439) (lf 138001058660388)) (node (lf 532497) (lf 15101305037) (lf 105564056027200) (lf 140754334695542)) (node (lf 855780147877691534) (lf 16040943787) (lf 1008905283046899740) (lf 8781587017975575740452))) (node (node (lf 13221568645) (lf 1564847) (lf 14093884496544902398014) (lf 1835208)) (node (lf 1140973581) (lf 16040730823) (lf 3375485) (lf 1130534359494672422)) (node (lf 10847144907794593103878) (lf 1990891) (lf 131952335093872) (lf 9002749775282748817420)) (node (lf 3691421747) (lf 16175194343) (lf 1080981568782991388) (lf 1107999865461932080))) (node (node (lf 13356032135) (lf 1663171) (lf 141303352131776) (lf 131956428734576)) (node (lf 14161207443) (lf 14027399313) (lf 864780748316999696) (lf 138004280049768)) (node (lf 3154485291) (lf 15638241477) (lf 1008901983706660880) (lf 9003074034455920082956)) (node (lf 135802102669479) (lf 132507192107241) (lf 1080973873275338796) (lf 9076861048134287851600))) (node (node (lf 86321394720907) (lf 110514274869385) (lf 3359023) (lf 1130493675819008012)) (node (lf 237595) (lf 135254360342726) (lf 918828892922937388) (lf 140754334302278)) (node (lf 130304812884109) (lf 16577798375) (lf 8855355968876922372112) (lf 134150351650864)) (node (lf 1564843) (lf 8389566517) (lf 15033810990) (lf 1564843)))) (node (node (node (lf 1335429) (lf 4362592303) (lf 974953) (lf 8855355995265201438784)) (node (lf 1171471) (lf 130305886871693) (lf 3391821) (lf 1130533259848810532)) (node (lf 1368227) (lf 15101296848) (lf 15034024099) (lf 114358336749616)) (node (lf 1071961176664227982) (lf 62129722466349) (lf 105563585773596) (lf 9076861023945032040484))) (node (node (lf 11074183301) (lf 1441187619047702576) (lf 141304358887615) (lf 131955758268528)) (node (lf 5435957261) (lf 130855844004038) (lf 3473789) (lf 16845832240)) (node (lf 11208532105) (lf 8929278100447367282850) (lf 702640715028725776) (lf 1044912086343614476)) (node (lf 64324987412517) (lf 17114718439) (lf 123155772309532) (lf 140753326932016))) (node (node (lf 13490069641) (lf 125907840344261) (lf 3244301) (lf 137999850471462)) (node (lf 810733704834072708) (lf 123709085556937) (lf 1144003925214478352) (lf 138005219573878)) (node (lf 11745452171) (lf 16443547845) (lf 100065222246416) (lf 936826793187737614)) (node (lf 12953526455) (lf 141303419347177) (lf 15033794604) (lf 9076897092324469669996))) (node (node (lf 112710479093899) (lf 128106595131529) (lf 3359031) (lf 1130511268005314572)) (node (lf 103364630315148) (lf 778315) (lf 94568939749420) (lf 1130537660848177232)) (node (lf 1062952877763674252) (lf 16040911015) (lf 131951059927056) (lf 1108013061615042664)) (node (lf 1126004373065187498) (lf 134706416615604) (lf 13423247412) (lf 1126004373065187498)))) (node (node (node (lf 1335443) (lf 8523341871) (lf 2089211) (lf 117660630089792)) (node (lf 11745239183) (lf 121509793800333) (lf 3211625) (lf 140754334023716)) (node (lf 10773348923200854310916) (lf 1892581) (lf 112161125793868) (lf 1099008060578234476)) (node (lf 35737416622097) (lf 132507057627309) (lf 123158725361692) (lf 127555697705008))) (node (node (lf 4765048839) (lf 1153027620231151800) (lf 141304358904033) (lf 1080987069562355788)) (node (lf 114908697043081) (lf 130855441318030) (lf 3408255) (lf 138004279394352)) (node (lf 12416491657) (lf 7047258149) (lf 7527046280379342618640) (lf 7674728317161321299980)) (node (lf 134702591025301) (lf 62129856946225) (lf 8855220876281263800364) (lf 1098992670636671056))) (node (node (lf 11476770955) (lf 1026930679425286276) (lf 3227941) (lf 138001997955142)) (node (lf 810733704834072708) (lf 132506252353681) (lf 918823944650850332) (lf 1130531062973005892)) (node (lf 59926672416805) (lf 1892455) (lf 105562780467216) (lf 1044936278150021134)) (node (lf 499763) (lf 1085498367919587536) (lf 1008906383766503470) (lf 499763))) (node (node (lf 95118293082253) (lf 1044945627757707400) (lf 3350935) (lf 1130537656284774412)) (node (lf 990895282651824268) (lf 2056413) (lf 12080930868) (lf 1130537662458789992)) (node (lf 61026184060967) (lf 1908841) (lf 1080943083728535568) (lf 1108015260772515948)) (node (lf 4094074925) (lf 8523800679) (lf 1008911881861595190) (lf 4094074925)))) (node (node (node (lf 4630814725) (lf 17114341567) (lf 14020088513050675216444) (lf 1144037463540351040)) (node (lf 1171595) (lf 8117504253868195217548) (lf 3252619) (lf 1130512369261789222)) (node (lf 15369412773) (lf 1876131) (lf 131956429054064) (lf 8707502790911056789516)) (node (lf 62126769446957) (lf 1067481769849749676) (lf 8855355975473992138780) (lf 936856480001851440))) (node (node (lf 10134610055) (lf 565315) (lf 141304291786976) (lf 1835222)) (node (lf 10134659219) (lf 16174948557) (lf 774708755769425936) (lf 17181925424)) (node (lf 101166211170440) (lf 7852564517) (lf 774698309066784784) (lf 8781587004781436207116)) (node (lf 65424633258023) (lf 62129722695729) (lf 1008911881190506540) (lf 1099009163311087726))) (node (node (lf 24740957921293) (lf 14430052551) (lf 3309863) (lf 138004682309742)) (node (lf 12282159239) (lf 16309182611) (lf 783720904101576748) (lf 1130517868967493702)) (node (lf 90673421238059478307651596) (lf 7047274535) (lf 123158725263376) (lf 9076861011850404134926)) (node (lf 1564861) (lf 16443662547) (lf 1008911881324724270) (lf 1564861))) (node (node (lf 112710479093893) (lf 15772246155) (lf 3178821) (lf 137999716352036)) (node (lf 1556622) (lf 137453719142602) (lf 12886237248) (lf 140754334613612)) (node (lf 91277957943850287122169870) (lf 15638241481) (lf 1008900885000323100) (lf 1098968476816900132)) (node (lf 12953559221) (lf 1144050111280365782) (lf 918844288031883328) (lf 12953559221))))) (node (node (node (node (lf 1106053) (lf 12684992669) (lf 9372058511608756486326) (lf 1144024269400817728)) (node (lf 7527046286980976582794) (lf 100344827939109294114947084) (lf 3211591) (lf 1130511269615927332)) (node (lf 303139) (lf 15101304989) (lf 1144019869408149568) (lf 76974941143052)) (node (lf 1071961176664260774) (lf 1941613) (lf 100066027552796) (lf 9002947946860493013028))) (node (node (lf 10000375941) (lf 17114325167) (lf 14093884496544365527102) (lf 16107765872)) (node (lf 3288473615) (lf 14027382927) (lf 3391869) (lf 1130537658029604902)) (node (lf 10847144912192639614982) (lf 1925315) (lf 900805697044971536) (lf 7674593209172499939340)) (node (lf 12148170899) (lf 17114734831) (lf 117658214170652) (lf 140751447654448))) (node (node (lf 13490004103) (lf 1728707) (lf 3350935) (lf 139653010145404)) (node (lf 945853788350218387) (lf 16175079633) (lf 123156242235408) (lf 138004548485228)) (node (lf 11745468587) (lf 16443613413) (lf 8855220860888101011472) (lf 9076861010750892507148)) (node (lf 135802102669463) (lf 141303419363565) (lf 109962706518060) (lf 9076861061328427384936))) (node (node (lf 95117487743115) (lf 114912455614601) (lf 3178801) (lf 1130494775330652172)) (node (lf 1286173) (lf 118211594469526) (lf 11544059948) (lf 1130531063778312272)) (node (lf 846771849111306380) (lf 15638257863) (lf 918813497142902800) (lf 17181081648)) (node (lf 2056383) (lf 16443654372) (lf 1080987067549089838) (lf 2056383)))) (node (node (node (lf 1335431) (lf 8523358271) (lf 958569) (lf 15033958464)) (node (lf 9731956875) (lf 130306155323589) (lf 3178833) (lf 1130534359360454692)) (node (lf 1400995) (lf 17181712604) (lf 131954818441328) (lf 134149546344496)) (node (lf 35737416622125) (lf 68726792233005) (lf 963875883843059740) (lf 936839987327270950))) (node (node (lf 13221666949) (lf 141300197744825) (lf 1153061709118619838) (lf 139652339662974)) (node (lf 5436219409) (lf 114362766901390) (lf 3506557) (lf 138001863180336)) (node (lf 12416508041) (lf 1876069) (lf 6420241635954756255760) (lf 1062926485121531916)) (node (lf 1387172460931489842) (lf 17114718383) (lf 1144037461124431900) (lf 140753461166128))) (node (node (lf 900799099506311300) (lf 112713432342661) (lf 3490077) (lf 16845439024)) (node (lf 85771907383428) (lf 132506252353741) (lf 783715955829489692) (lf 17181925560)) (node (lf 8633859947400709554314) (lf 16443547813) (lf 1008906381753237520) (lf 1044913185855242254)) (node (lf 12953526453) (lf 132507057856721) (lf 1080987067414872108) (lf 1153056760912593012))) (node (node (lf 86321394720901) (lf 128107132035209) (lf 3424567) (lf 1130512367516958732)) (node (lf 120956816359564) (lf 778267) (lf 864786796906020910) (lf 1130538760359821392)) (node (lf 1062952877763625100) (lf 16577781959) (lf 9664692240) (lf 1108015260638298220)) (node (lf 4362575925) (lf 134706416615604) (lf 123158725558324) (lf 4362575925)))) (node (node (node (lf 7158066364012550996100) (lf 12953575607) (lf 2056435) (lf 1144031965982212160)) (node (lf 1187983) (lf 130305886822541) (lf 3375473) (lf 137999849750566)) (node (lf 10773348927598900822020) (lf 1925349) (lf 1753283) (lf 1108015259832991852)) (node (lf 62126769446959) (lf 1080994218402152652) (lf 112160655638556) (lf 134152767569968))) (node (node (lf 9597689991) (lf 140750441922748) (lf 141304358904001) (lf 123158993535052)) (node (lf 79724123619464) (lf 62127843418129) (lf 3441023) (lf 138004682096688)) (node (lf 15637880997) (lf 7315693637) (lf 94567664025616) (lf 7674737324360576057356)) (node (lf 6936804533563976614036) (lf 62129856913489) (lf 900819992575393836) (lf 1107999869891428432))) (node (node (lf 13624254603) (lf 1026932878448541828) (lf 3309861) (lf 138002669043792)) (node (lf 98966516703364) (lf 8855446076609772716176) (lf 10940022812) (lf 1130533261996294212)) (node (lf 59926672416781) (lf 7449944167) (lf 1008911879311458320) (lf 1098979473678565390)) (node (lf 499755) (lf 1153054011731804368) (lf 900825490267832366) (lf 499755))) (node (node (lf 112710479126669) (lf 1679563) (lf 3375425) (lf 138001058480142)) (node (lf 12751913102) (lf 1728715) (lf 123157383241780) (lf 1130538761970434152)) (node (lf 61026184060943) (lf 1621357445551800420) (lf 1143993478646038544) (lf 140753864147060)) (node (lf 8389107765) (lf 8523800631) (lf 13423263798) (lf 8389107765)))) (node (node (node (lf 9463472261) (lf 12819292335) (lf 14020088513050138345532) (lf 117661436018764)) (node (lf 1171591) (lf 8707800064226900869260) (lf 3449251) (lf 1130517866820010022)) (node (lf 99517413499013) (lf 1990887) (lf 131956429316208) (lf 81373256089612)) (node (lf 62125695672337) (lf 1080994217999302828) (lf 15033663516) (lf 1044949469739221040))) (node (node (lf 11208351879) (lf 581699) (lf 141304291786944) (lf 16107962480)) (node (lf 12013707411) (lf 14027432081) (lf 783715955024183312) (lf 138001864130628)) (node (lf 127555698213028) (lf 6778560549) (lf 6715398548333900709904) (lf 9002947933666353479692)) (node (lf 11437512784544503578662) (lf 62129722499121) (lf 918844286689706028) (lf 140753864425588))) (node (node (lf 42334217707533) (lf 13490512007) (lf 3326247) (lf 138005084962932)) (node (lf 14429642887) (lf 118211661586583) (lf 810742501865848876) (lf 1130531063107223622)) (node (lf 130303739125925) (lf 7449927719) (lf 1080973871396290576) (lf 1098968478964940836)) (node (lf 1548467) (lf 16577880275) (lf 123158725509166) (lf 1548467))) (node (node (lf 112711552966797) (lf 1679437) (lf 3195205) (lf 137999850569766)) (node (lf 12751913102) (lf 1810525) (lf 123158188548160) (lf 1130538762373087342)) (node (lf 96218744414351) (lf 16175145161) (lf 963865988238262300) (lf 936849888569327652)) (node (lf 12953559213) (lf 1144050111280365750) (lf 13423345728) (lf 12953559213))))) (node (node (node (node (lf 1138821) (lf 1564735) (lf 7986913385) (lf 963882483328843840)) (node (lf 7527046286980775231620) (lf 130305886871749) (lf 3293511) (lf 1130512369127571492)) (node (lf 319523) (lf 14832738461) (lf 112163609141324) (lf 936825697434468364)) (node (lf 1071952929991475342) (lf 68727060930637) (lf 1008906382558543900) (lf 9076734923155465437220))) (node (node (lf 11074117765) (lf 2089151) (lf 141304358953199) (lf 1638524)) (node (lf 5435957263) (lf 16040730767) (lf 3416479) (lf 1130538757541249062)) (node (lf 12282355879) (lf 1925283) (lf 85771570872336) (lf 8707610877302113878028)) (node (lf 8929043885775664726162) (lf 16175194287) (lf 1144031963566293020) (lf 1099008059235991600))) (node (node (lf 9731907717) (lf 11953940561512599404548) (lf 3514795) (lf 137998105640972)) (node (lf 99516339626131) (lf 15101206673) (lf 1080953530431176720) (lf 138004682702958)) (node (lf 11611234443) (lf 15906676933) (lf 783705508321542160) (lf 1153051256375050252)) (node (lf 135801968418967) (lf 141303419363561) (lf 1144024268058640428) (lf 1153056760107286632))) (node (node (lf 112709673787531) (lf 128106595147913) (lf 3391797) (lf 137998104920076)) (node (lf 10478164998020038606860) (lf 778333) (lf 123156846370860) (lf 1130533262801600592)) (node (lf 1062952877763674276) (lf 16577847527) (lf 14362476560) (lf 134152767832180)) (node (lf 1466539) (lf 134706416615604) (lf 1144037462332391470) (lf 1466539)))) (node (node (node (lf 1204363) (lf 4228309039) (lf 1024123) (lf 123159665180736)) (node (lf 9731956875) (lf 130306155323533) (lf 3318163) (lf 1130537657895387172)) (node (lf 1466531) (lf 140752589652176) (lf 123158994116684) (lf 1099005861554978920)) (node (lf 26941189365777) (lf 132507057873101) (lf 1008911880116764700) (lf 1098979475289178150))) (node (node (lf 2617368583) (lf 141300197728441) (lf 1153061709118554302) (lf 15034024060)) (node (lf 79724190736521) (lf 130855844003982) (lf 3359103) (lf 138001997414448)) (node (lf 15637880999) (lf 7315726437) (lf 7084324422609508073488) (lf 1098955282677366796)) (node (lf 134702591025331) (lf 9372026984762366017710) (lf 900815594528817196) (lf 140753863868464))) (node (node (lf 1006739467) (lf 918844288368394372) (lf 3178789) (lf 16845832328)) (node (lf 98966516703378) (lf 123709085556881) (lf 810737553593761820) (lf 1130512371275055172)) (node (lf 1417261) (lf 15369543845) (lf 819734305340571664) (lf 1098956382188994574)) (node (lf 105565532897460) (lf 141303419347153) (lf 123156846051372) (lf 105565532897460))) (node (node (lf 95117487743109) (lf 1044949476249747652) (lf 3359035) (lf 1130531059214909452)) (node (lf 120958896808084) (lf 1810643) (lf 11678277678) (lf 1130533264412213352)) (node (lf 1433647) (lf 16577781927) (lf 139647641436176) (lf 140753864130676)) (node (lf 4362575917) (lf 16443539636) (lf 109963243388980) (lf 4362575917)))) (node (node (node (lf 2483134469) (lf 12953575599) (lf 2056427) (lf 1080987068757049408)) (node (lf 11745239183) (lf 130306960629901) (lf 3408241) (lf 138001058676774)) (node (lf 12148121765) (lf 1990885) (lf 1835203) (lf 639588116121894924)) (node (lf 62125695688721) (lf 1080994218402152620) (lf 963882480912924700) (lf 135252279214128))) (node (node (lf 10134560903) (lf 140750441922744) (lf 141304358772929) (lf 1144037464345657420)) (node (lf 114358941237388) (lf 184725470322704) (lf 3539327) (lf 138005084799024)) (node (lf 15637717129) (lf 7315693605) (lf 1008900884195016720) (lf 8560226075896518934540)) (node (lf 9002857884217955877012) (lf 62129856913457) (lf 900825490133614636) (lf 1099008063799459948))) (node (node (lf 909820592747806859) (lf 1468229558381068294) (lf 3326245) (lf 138004279656552)) (node (lf 12282159251) (lf 16309215443) (lf 1080953531236483100) (lf 1130534361507938372)) (node (lf 59926403915789) (lf 7986815079) (lf 8855301925681393827856) (lf 8560226076996030562318)) (node (lf 417835) (lf 1153054011597586640) (lf 105564793733166) (lf 417835))) (node (node (lf 112711552868493) (lf 13758980235) (lf 3408193) (lf 1130511268139532302)) (node (lf 1228942) (lf 2056403) (lf 1080962877555081268) (lf 140754334580840)) (node (lf 61026049810471) (lf 15638257865) (lf 94568469331996) (lf 7674593222366639472676)) (node (lf 8389107757) (lf 140204310421719) (lf 123158725574710) (lf 8389107757)))) (node (node (node (lf 10000343173) (lf 1564855) (lf 2089087) (lf 123158994157644)) (node (lf 1433743) (lf 8707854109071898132620) (lf 3187075) (lf 1130531060959739942)) (node (lf 1368103) (lf 1892547) (lf 15033720956) (lf 1098959682335047692)) (node (lf 62126769446929) (lf 1957999) (lf 131951865233436) (lf 1062963868517138480))) (node (node (lf 13355835527) (lf 1614019) (lf 141304291655872) (lf 1835132)) (node (lf 14161191059) (lf 15101206729) (lf 810737552788455440) (lf 138001998348358)) (node (lf 127554490237064) (lf 15906709733) (lf 7084333429808762830864) (lf 9076734909961325903884)) (node (lf 1396180759832092722) (lf 62129454063665) (lf 117661167353900) (lf 9076861041537218084932))) (node (node (lf 42334217805837) (lf 8486466154191170060422) (lf 3391789) (lf 138005219180662)) (node (lf 14429905047) (lf 135804116164759) (lf 864785697394393132) (lf 1130534361642156102)) (node (lf 130303739125901) (lf 6912794663) (lf 1144024266179592208) (lf 140748495421476)) (node (lf 1548459) (lf 16577880243) (lf 1080973873409556526) (lf 1548459))) (node (node (lf 6346382602072256233604) (lf 59928820162629) (lf 3293509) (lf 16845537328)) (node (lf 237585) (lf 8389369933) (lf 123158390112320) (lf 140754334629998)) (node (lf 131403384971407) (lf 1080992019110461640) (lf 1008901984511967260) (lf 7674737337554715590692)) (node (lf 12953559197) (lf 1144050111280234678) (lf 123158725656640) (lf 12953559197))))) (node (node (node (node (lf 1204357) (lf 4362592311) (lf 974965) (lf 1008918479602548800)) (node (lf 7527046286980976582788) (lf 112713566560397) (lf 3342663) (lf 1130531060825522212)) (node (lf 1351843) (lf 140752589652176) (lf 1638595) (lf 936838891574001700)) (node (lf 1071961176664260750) (lf 68727060930605) (lf 900825489059872796) (lf 1153035864822644772))) (node (node (lf 13221601413) (lf 1581121) (lf 141304358953151) (lf 15034138824)) (node (lf 3288473613) (lf 16040648847) (lf 3441021) (lf 140754334040102)) (node (lf 8486322024707295297670) (lf 1990819) (lf 1008892088101863440) (lf 936825693676109836)) (node (lf 1482805) (lf 140203773485231) (lf 1080987066341130268) (lf 1108015258624950320))) (node (node (lf 13490004101) (lf 1459221259480481796) (lf 3547567) (lf 137999716253732)) (node (lf 99516339626117) (lf 16174948497) (lf 89619862355984) (lf 138005085356148)) (node (lf 15772000427) (lf 15906676901) (lf 98965710602256) (lf 9076545759876487626766)) (node (lf 135801968320663) (lf 141303419363537) (lf 1008918478260371500) (lf 9076870070726705397868))) (node (node (lf 95118293049483) (lf 114912455598217) (lf 3424565) (lf 138001058463756)) (node (lf 121506572181645) (lf 761883) (lf 1080958479508570156) (lf 1130534362313244752)) (node (lf 1062944631225090188) (lf 16040911047) (lf 15033565200) (lf 1098986071150985284)) (node (lf 2056363) (lf 16443654324) (lf 1008911881727377460) (lf 2056363)))) (node (node (node (lf 1335435) (lf 8523341879) (lf 1040507) (lf 1080981571198910528)) (node (lf 9731956871) (lf 130306960629957) (lf 3178857) (lf 1130538757407031332)) (node (lf 1351717) (lf 17181712592) (lf 1080976071694614604) (lf 1108013060809736296)) (node (lf 62125695688749) (lf 132507057823949) (lf 13423050780) (lf 9076861025044543668262))) (node (node (lf 4764852231) (lf 106115624304824) (lf 1148555360443678910) (lf 139653010751614)) (node (lf 114908697059465) (lf 130855843971214) (lf 3383707) (lf 138002668585008)) (node (lf 15637733513) (lf 7047258181) (lf 900814493138124816) (lf 1107962482066325516)) (node (lf 134702591025317) (lf 1974385) (lf 1008901985585709100) (lf 1044949475108126800))) (node (node (lf 9597722763) (lf 8412634141899923931268) (lf 3195173) (lf 138001863737412)) (node (lf 98966046916740) (lf 132506252353737) (lf 864780749122306076) (lf 1130517868833275972)) (node (lf 26941055082509) (lf 9003074085041038983332) (lf 900825488254566416) (lf 1107963581577953294)) (node (lf 516157) (lf 141303419314385) (lf 1144037462198173740) (lf 516157))) (node (node (lf 112709673787525) (lf 8560226109437932765320) (lf 3391803) (lf 1130534357749841932)) (node (lf 120958896808076) (lf 1810635) (lf 123156980588590) (lf 1130534363923857512)) (node (lf 26941189316623) (lf 15503777959) (lf 1144037460319125520) (lf 936838892513525796)) (node (lf 8389140541) (lf 2023543) (lf 15033860148) (lf 8389140541)))) (node (node (node (lf 4630618117) (lf 1581247) (lf 14020088513050675347516) (lf 123158188228672)) (node (lf 11745222795) (lf 8707854109071898132676) (lf 3482023) (lf 1130511269750145062)) (node (lf 15369347237) (lf 1876163) (lf 1335420) (lf 7674485122781442850828)) (node (lf 35737416605713) (lf 1080994218401956012) (lf 1008918477186629660) (lf 17181376560))) (node (node (lf 13355786375) (lf 140750441906360) (lf 141303419248833) (lf 9372026965513663807564)) (node (lf 114358941237384) (lf 15101206733) (lf 734172510832263184) (lf 138005219033136)) (node (lf 15637880969) (lf 7852564549) (lf 8855211853688846254096) (lf 8707800028486463782924)) (node (lf 1499191) (lf 62129856716849) (lf 963875884916801580) (lf 1108015263054217324))) (node (node (lf 1155085) (lf 1468229558381068294) (lf 3162407) (lf 138004548092012)) (node (lf 14429642899) (lf 14430134419) (lf 89620667662364) (lf 1130537660042870852)) (node (lf 90673421238059478307651620) (lf 7047274567) (lf 13422952464) (lf 9002947934765865107470)) (node (lf 94905178124558540946620442) (lf 16577896691) (lf 963875885051019310) (lf 94905178124558540946620442))) (node (node (lf 95118293049477) (lf 1663115) (lf 3522881) (lf 1130537656418992142)) (node (lf 1556630) (lf 2056395) (lf 864791194952532022) (lf 1130537662727225452)) (node (lf 91277957943850287122169894) (lf 16175145189) (lf 963864888726618140) (lf 936838887815643172)) (node (lf 8389107741) (lf 140204310192311) (lf 1144037462869262390) (lf 8389107741)))) (node (node (node (lf 11074084997) (lf 17114325175) (lf 14093884496544902529086) (lf 1080976074177642572)) (node (lf 1187857) (lf 8707854109071898083468) (lf 3219847) (lf 1130533259983028262)) (node (lf 10847144912193109418018) (lf 1892515) (lf 15033983100) (lf 7674584201973245181964)) (node (lf 11216124826914795126800) (lf 69826572574767) (lf 10469998620) (lf 1098992666072973360))) (node (node (lf 13355901063) (lf 1630403) (lf 1157564758318907584) (lf 17047486590)) (node (lf 12013723795) (lf 16174948553) (lf 819744752043212816) (lf 138002669437008)) (node (lf 127555698196616) (lf 16443580645) (lf 95667175669776) (lf 8781713105571002810380)) (node (lf 101717107859607) (lf 13577312605488510795824) (lf 123158725492780) (lf 9076861042636729712710))) (node (node (lf 80999653353768227677749252) (lf 128106595147973) (lf 3457325) (lf 17181925512)) (node (lf 963870385950048390) (lf 135804116066455) (lf 109962706837548) (lf 1130538759688732742)) (node (lf 130304812884133) (lf 16040927463) (lf 112159850332176) (lf 129752305074224)) (node (lf 2056381) (lf 16309182643) (lf 109962840735790) (lf 2056381))) (node (node (lf 7526974222789667537028) (lf 44535388872717) (lf 3342661) (lf 1130494776941264932)) (node (lf 532509) (lf 8389369885) (lf 1080969474624847936) (lf 140754334679156)) (node (lf 131403384938639) (lf 16040960235) (lf 98966515908636) (lf 8560226089090658467876)) (node (lf 12685058221) (lf 1112522164304265398) (lf 1080973874617516096) (lf 12685058221))))))
set_option maxRecDepth 524288 in
private def p13068 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x4c05c8253068a03dc0f081648057099c11e804700560c4c1c083db07be03321edc23d07520f7c14743a9847a0ea21c0c02b06fe0e040fd871487530c04129402b84ce011c01583a906ca17c40fd823507b608cc09881c9043205940b183fb05261d5a2f8c30f08510ea6133802b061e08f4021804707521c9c2f880cd043a1e443d9c10109f51d3e3a780ec8be3099c187826104d208f402180470e4e033403d82030eaa17c43c880110fca0bd417080df01ed1e4610180ef00ce03b4009874f817203da2f8c225020218642f883f30f8a102c3e5472783f60f5610b82328753099c015830f04d2011c1d48727047a011c0fd823502620f52393c23d019a080c2a383d5900a05921d4c2f1047a07840a1842b07b60ea4402825306220f541d643db83ba0784119402b84ce08f40218047009200ac1ed81fb0e4e07840ae822f02621d3c3c8879586060c22235c49b08d51e4607b80d70c711da61b2842507f51d5e11e831504a51d5611e834904a51d3e0fd816b047a05740f381e10e1a1d3614382910e971f8c17c472787b607ec015871582ca04c4387c217045d151e1a6823d07bf01ec12943db84ce0f6c40b8309074610f21edc02b04c209a4133823d0086011c02482ed0752094c18a831106920c641a683db0e1a07fc1ef85468e1b05940b5814500fd1bce11084988a8f092c0e6821d02be03dc06a801302ba013c0b343df884a0f7c09d83f987f60fe40e382e287bf07341fc81c305c50f6e023823d0752094c1a6831906920c44176826904ce010c101816502d607940ae814301ce06d406183db03ca0f7c06144298202182a1efc0d50399057e0af80a501561d343a584050e9d0f6e09d8127038e092a1d4c07b0602033216cc1cb07d90a3e18480cc850b028c050872684bf013c03f402b868a099c11e80470056094a0afc15f01461d54205875682bf057c3cd4255814a02a4055871484971ecc05587950f21057608581450025056e3e680c881830d7404dc23b04a901060848369065100ae0ae80410056030404d84070e19026e1e1835f068a0df4125825f05260a3c142823d02b6200c208842905f20c2422081fb02c61f940a2832905b2026a060c28f0786151c14783c3102e0a4c0fd822f0182079c1ed40c183f608bc010828f050a0a4c11e87e5018100ae020828f050a0a4c1a283c3075200ac18f835f0e1e205c2a383de817b02f417c4547885220421efc1fb00421bcc11e822f01830be407b80c1006a004c0a283db8262058a015c23d068a0a4c02083c3050a0a3c1d4815b1006104421482f910320f7c3f2814506520b64015837d04be092c04dc2ab0136004a12dc54707c215aa015c25b00561da212dc23d04a2004c12d82ab00661c3a1d4c23d07b501061d4804090470dcc090882188ee123a231c49d08c5207e05580a70e750ea614783c30752204240ec4170915206e0a1818080830a3c1428293068a0f0c0ad804087bf104421487e503d20be41ef83288083200c2088429008220643f2480388760eb40fd8802808308f4194841305f20b6440d814500820084128801304c20b5601982aa8083206c0a2823d0652104c17c82d505b210a41b88817103a092c0208012903b0774117823d04a2000c07b81c901bd206e0b1881983f6205e18484408faf026c04c801282bf1e7c20287a08083010409e415b851e0a141a2823d0786041c0af815b0652104c3eb8429102d1f5e20983ad0fae205e0f483df05f10f6e212836508760eb40fd814302c6041c0b0c32908260f6c17c415d86860f0c1c9815d051e0a140b04813841208a2407c1ef0529091611c8244882f127424043e381fa15f21ecc10302210a5620684168513029c0558734835b00d4025404180760104155416187c6104c407415d87860d0c1c9815d08720c04408415d885210441e18343072a0e4c4098289052a05740b0830905f207a422083d9045e06b41f2481388520d0c1e1839310260c0422087cd07d9205611c832f0489204e139829890230c2421c480f87b20be2065c0b901951f46112842c8107020c002808685bb07d41c5841a846f0bf41c287d081a7104421a82190859033607e81010b19001e066800701a508d611b81d90469014e006805301be0b7417c40f381be013c079479588121e52406c33102210ffe1b583d703860ffa405c02b019d1ece3d784090f65202610181e8900f02e406f442f882210ba402c345051e094a401c14302c511f6246847c88ab127c227444388861152400c30104e60adc14c47ff85460a840c347fd8822049c1b4836d085d1fee08481268ff30c0c22547f7813a061a3fac32107c9126604e80f8875710441d5842c88931264224447b893e11ea22ec4a508b91fce23e848d08a501ee182807a8fe311ec24f84908fdf0f840f984188fdb0dfc1ca44ad895a0efa3f5c14303051fa61b283fa895b12b425784928fcf01e407747e5821604340f447df817e004a2adc7df0ab6065c2e047e3818203da232c4a508c91f86120824305f11f7e0cc819d0a5d1f7625184748a4703fc08085228fb703bc0758201019d1f661a4825088ef127422b4447888e11da3ebc223042a10ea3eac1790926118625784608fa702e400947d1877e106c24a84a3894a128a3e7c4af09591f360e581f9045d01ee03d844b840603ba222c4450895) (ReplayFast.packedGroup 6 0x1f0c14f845f8f1e116e09587b688b3006c025445782621eda227c33b07b21fcc11c442d814e14ba14fc26104c60a7a215c01906620dcc248847b08aa09141ec827b029a029220cc03300950a7e3e087bd0eb21e9c0acc35902b10a6e14d82ef053d10061ae803102e209d20bfc17f06d21fea06ac0d50025005e20c801682b3088c1de84008137026c1d9815887d3123c0bdc4170181005e00b83e88247048c0bd809a868300841a0824e88470e9415741a383fa03b2061c1a30185108601082518682094220fc21d01f5106e34282f888331fc41ff440190420ffa111c02d04450ffe197837287fb0d5c1de809b103a0ad2125c17b04950fa613f8814805f00bc1f4427584ea03021fcc06100250fb621b823481d70c0c07543e981820d740b78275890e09d408243e7844a03e206fc0df043a03e21edc36d07f108de206823686430d64190404383ea010a16ec1090ff9044611e81108207040c4064121881a0b72089c3050fcd0396081811281c303840724105820a048208fc105023d0f5e207841e8757103c21043a9881a1fba1d0c40d08310e6e206841a872f103c21143818936119a0ebc4a503ad0cde2528488865712bc23441d788de075a125c0310495030601880c0853b1044215425d882210b2126c23d0499069608681a4849f08f4127403f86d600fa11dc4110fa105ae0b5877d047600c43ba870702561dea0b5c76f04ba1024205877b0f0a1e0c16f83fe82cf059c0ee816a84771dbc3be870704ba1dec204840b0f0a1e0c3c3812b03860f5c11d877484ab0d1412a427588e2116a12bc01d006a012c05c80cb002601cc1828275053908ee12e87690f021ddc0828357047605c4090845b08e2121c12b4321820a05c41da8822848f20841b9415982b20dca006c305001906c60d88050847308e41234123820a048a18ac3570135052e082814a84470d641114313865e0d4c1da8372851f00e407c425d8ef60a3c3bf403f847e00fc16f825c851f04dc383419f851e067a16cc4af08da075a111c10504450aae0fd816284a308f4128429183fa03a2147c46308ad095611e802704a90a2613982ac82f705ec24242558526093a125c10506ba048a111c16f0241071e11280f682f7123422c415f86420eb20acc417091d052e0b88120824f08e419b824682230f5c1a48328817b08f43ec40a5803602b4124409784b20b82043c2c3061901a611183aa80a709cc155405187da0c541f3400d801a01a43ed404787360c4c1cb4043881a0bf402d82dd07160564254849708bd00ae021802b04d2099c023804900a210a40ec81fd00a608d407c809900fa02f41a482d880a707f40fc822d04960a4405280bd009e01f2028c043005609a413380470092014418483a9069202f2028c11103b203e2021c02b04c209a41338043008e012402880530262025c0434111809e1c3404040878e1a1e5411e828f010e0ea4402832b0692044405480a70a8d044612a80ab0221025e029830f045610d40e4830901ee0bb417883a90fca0c54188831307f60b8406f800d017e07a424c814a80a708f418482f106060c041d4808706320c441a68053049604ec0af80f7038e049c0bd809682bf08741108126814b057c0528288812f025c3ef81e885c70c4418983ac85131d44205875284a7085c07c415f8f5e102c3d8405184c209a4133823d008e01440af82e301de0c14402875504a60cac1a685470223029c144871f0e661cdc1ab810304760ee40a883730922123c24f849d089e1204088800104ad0b8e06682170f9a0b8c05382890816102439d82910e790b8e3cd854708120d241ed87a082bf02a4055872902be033410b87cd08161024396872f05230d241ed415f81de0c1405480ab0e521d540af4287842e1f3407b82858172033a05ec0bd015202ac12ac72902bf102c39640bd8a8e029c144840b0e75014e12a82850e2e029c3a44051805609a41338043008e012402881e3047a085c06687b3043a0894029804f010202f40094053847a0a1c076829102be03d405c805300250a4611e83490eaa01a400980c5039a17c41f44287847a0a441298755062a0c441fd815e80a300ac130826904ce08f4021804700921d5c0284249809e0202028c23d00a208cc06687b304920bc407680f701f202e4027801284930f7c11987b3047a0922028c23d00a21ecc07983df049302043a6801281e7104421e40518f9a08bc0e48051050e03cc12480810eaa0034007804f02be0e0420882e284931f3411e8249052203b40678011017607a42088413082a10e419483a107a103ce03e800d01e50a1e143807d07bf013c07c4287850e033c07682ed05e20b843f282e383d20f740d24287801a0b5c040829101da02e41714051847a079c08580510026020403e80bd850e0a4405e80ec87b70f5c1f4438187fa0c6c200402b84c2099c11e8043008e00ac1c081fb07be085c11781310f8a1c543c8816502ba0f6c3a747c581fa166a3cfc0fd0b4d1e4611e8757868a0a4c129471580f608f4077880504a60d340b543df8702099c023804907be1c3618083088be30f5c12543df83f60f7c18445478f3e102c3cd43df847a0c0c1d48805069a1c321c0c267070200ac13083db06110e06023804304ce09841c0802b07b70bbc1544381819a080c03d87b3047a03bc076854700ce)) (q (ReplayFast.packedGroup 6 0x1e7a22ec29509410f5610b80f683131eb40c487a883530e1c0d4439b83de0ff2175c1ef07350a560f981758f9e05d4175826482c30dac0b041d783fa0f520d4c3e10529055e22e81d70352055a254c7ed06fe0c42195c5b90c2e185430c832b0bb1127e24f86330b9a0e24320449f893e0e14254449f893e172a256c4ad094e1762286c1fb04651216110809d090905d60d081748963041c084813a894f12b40ca861486230c441d64175881e0fcc0ba446586c60ca2108c20904221862219c4330ba2083c2f241ab834212c423281aa894b0cfc1f241b3801e002403f4025804a008c0d9449f871618c212ec49f0b72066c30a40d9821604240c140d581b20352078c305040203c2089c7e104b90016100830502260014253810e88c31f84182850c86570e7c19582e30f550cae1c3839f0f521fb43d542d9894a17640c8818d0b7105de108846102ed05d610687cf065605d416c41bb843206ea219c20d042217da0ddc43303750a0e159819504220e7c14141d5841a075208dc1ff023614aa1b4c3690759150e03380548a7b1f5c07a452f82760f2411a43b38766058a147c28f01ed14b60ff80c700ee03a2249c25905510d861b083fa82f30e7c1c282b3046e0efc0e9849301f211840bc452b8036058a26fc2170f990cde1108336895f0fcc1eb403b844a00ea0bcc08902f111d61d1842e866f0e943fb425d8fae03e20eac3f3066d05d60ba83d683770e8c12e41b9874a027423a4177837205da0bac1d502ea06ea078c0c701e10b7606280c7002500ee16e803b01f112b60c8819d0bc512a61c385c685ff0bf417f8596894f031400944a58322065c2d7448d84121232124c0ef01da008c124448d840e1742120c2410919127e0ce81970b9511a61c28468821f0804076400d86ae043a002c0050019056600c815884c3080c130441f81ba107a1cbc301056e0c1a0dcc7cf072e0f5c17581b905b112760c988128437024c07c412584360492227c225053910861d1823a83b707940ed844e830f060c0c3804f0841126e18280ee81f7089407d428b86860a2a24cc035100d091e0d38050813700c404d4105848e0412122c33b0489125e03a839284eb00c413a42458032091224ac01906760f621d9c39100fd091612287f307b109d61ae827486b70d6c1d9801684cf0bfc0fb839a833f05c40cf814a849b006419d84950499093e1a2802104ce093a24ac7f30489123611f82a88917058c02344898912122c296818f0aa9122e0c581930a6d12262958543033214f2243c03106410a2e1bf8040849f0a2c127438f809204f2097c12f02050e361c6838f0651108e15f8259013a108a242c10b02120602241c0d701b6004a0a4c149030d120610e80dd01ed03c603c80f088eb0ae4144422988ea08a20c4c3430fea0e520c2c18903c2061223ec095074a061a23cc5bd0c520e2430d447187c21892021c141031a010a18dc2b70611057e18d815e88d30bf41cd40bb87ba02ea118c1f90461084e109846888930c0c224446f8606021a236c2bb01690cde1cf83d682430bf4090408d84ee0232174c09503010a0e19b83bf05d20a0c24a4469839208ba233c06d00c6004a046c08d00a9118e1c2845f84521f741cd445b83420e060f9838088af0b0c18443a984060ea2229c3a503050ea61818260874312841d4438183560e0425383a088a301c4074444f822a0592162c2c5061d1126162830c884300ec00943fd856608da1d5c3e10bd10d0615287a286730c0c19c4337895a0e5a141c33705050ce621b80868123088404842b5843210d4119429f842a08ca132c20f07e60eaa048c09101f1098603880ee84af058c0a38392824b04940c04251860603ba126c33b00bd00e601c87d2817702ec0d2417f807605fa091c1b7024506b61988353076a04bc02f409b86a6026a026c04d0e25052e1ad814a82b30cec122410f877a0dca071c2450fe20dca065c033017b02b4025405f802a053c1ec404d809a115c3c4404d817a1e9c087804d00be02bc05687c10e86059c00a814f01961efc07182690f860cc41de810306ae04be22a849106e5038e05e805f015e0134056810f02ce1e9c3a1814f004208f426f87710ed6095c12640cb8042098415382510f4e1f043e383b707a2170202fc04d017a1e9c3ac805f0f8202c43a18015029e038c3e1810301961132071c26705760d0202fc759009a017c016845e80bf02f404f805f01c610843e140e3817a027c3d383bd056a122c065c4770446117a02fc7a704c209a43df83fd0f8501363b887bd017a01343a180ad01621d643db87bd0f82017c095878e80bf1e9c0ac81370f8501363d3826500320cec05e809f029e0f642288453089211f4122876b04fe032c3e080e3015e017c0268758817b09943b881ad0f7e115c14f87c30f1204bc19d83390f7a1f2413480bc825f0a7c3e1812f0f110fa60bd844c825f0fa4241812f01821e3a1f4c03508f608e41f487bc8473006411c43e984d2012a14fc78904ca1edc1988357006a1e9c025812b0f1e00c414f87bd04ce1f041de83e906e50a7e00c8331089e08e423c847b08ee1244082818f06e506b60d68265803a1daa0d6c771053e1d6411f80350f4e116c3c781ad04c2099413187bd0f861f041ac83bd002e1d0c027842b0f121dac08387d2853f1dc404481ad04ca) (ReplayFast.packedGroup 6 0x7c0f381df02ca10542098351065208e434386e302a209f4270423982120d6434d827d0a0904de017804d05e20bdc14b801f03ce077c0b28239026e0d541ac824704fa16ec0a8868f02f219fa123c6eb02f21a6a11cc01f03ce077c0b2802f03631a1c371816182a209f42dd4137825e007c0d88678825f0ee4199801902a204ba026c01f0dca1a2437683bd00320cec09b804d07fe124422a824701c901361aa8359009a05e434f4137847a1bb400f841508260d3c09b835106b20ca4084869e826f007c344812986760ffc08bc49108f608e2017c12d007e10540f381e3082200bc0948135022d04a61b182a7078a06041d64117803e10540f381df03c60bc42088137022e060c0b281610cb20a3400f816b0d361b940a88171076204a2146c01f076e1924323865702e20544094c5b109b204a20b0c1370c9504a61bb8128805f00fc20a81e703c60bc4208802f078a0d7c21c83ad03020a94184402f803e079c01f802f03be10441788415022e059417a82e105ee104c15483cf087210ec11f81cb094a11e40b04117867a0f2421c83950726058c1468308805f045c0e1802e807f00fc37a86cb026e197a01fc31b0d9605e4353803f0dc20b7c37e801f0d220cc418e42df807e1b84209841105ea0b7c35383db06350b7e16f831a863b121c35c43078b8a0fcc2d942a18436012a09ac2a301f102c60588458807f08f401f870108121bd41b1841508260bc418e83290a120c1c1cb86b905420b0c09a86fd0a160ec437c431d867e101c37f431b88121c0201fc03f005d0b7e1b28122855f11c41d585ec81f703ec16f82ae862f0864217406f882210ea032c23d00ca01ba188c23d00d60fe216ac2150fd50a16038816284ff007c0b581510d5d090e0f3824284db0cbc00c80e2849707ec15a4243803e0592120c01f03ce077c0b2423d8a2a141c12082cf047a092c1874241847a0c7418b837d06460af41878241063a1bcc1d68425048508fe180831a847b08fc11e827f04da141a13fc2bd0a0d098e10a881a849b0c0c1854235826e08d2121c23f04860b84289424b878a0902111c33106e5084613f824c801b0cc400641c186fe0c441c9411186d604420d7c2f705a9067e15380f882f3104c208836d03820fea0b0c6f7080e013209ac41507960e4a098c0cd0aa603fc293402d876a00b40cf411988161b1a00fc01f02620464099c40b0cb5046608c8413035e05e2098c1190266007c32a40c184960302091c35d0062104c208812307f504a620a8413047e119208fc3650cb1046600f864c822f104c2088360803f04c409a86c1003e00be0f180f6803f04a4017835106b2007c1d3402f82620e343548477005e045c111838d08ee052c09886730d8a0a9c0bd86bc822f04a40988694803f04a411f801f082a104c083832902320a1433d402f826a04a4098838d0d5200bc248847b08ee105417b841305e21044083800107ba0f8c11f836b05be00fc0b0834d0806098c02483470696045c0db811f0d2e049c351411f8446047c0b68171042219d409386768423077c0f1821107a21b9c11780ab09110f8e09481310d7a00c434a43dd82620e6a1d0c1e301f10e3609886a9091e04c40948135005e1b021a6c4150826041c11e834d065100be20a82f705e2041c017823f071a0d340b0839a871b10540f381e308221a5435d835906260ffc36283af077a0d9c1d687ff0d7d00be1c683a10d7a1a5435d832f001a1afc152802f0ce50e9e1ab83590d310e8620a8413020e08f41a6832906ca0e6e20486c8871b1af436284010d290416018810482df00b40b7810486830d042b8838b0ac10d061c483870ac504161ac8104810f0c040434187857a0c2206cc0d9030d0a5611f810905290cae17b82ac8563041c15842f385ee0aa2158c10b02c90a561b7838c84bb072c21e40278402031c01380e882730a5405480ab0e0502160838138804b0094042406f80de004a11dc319064a0e6205bc049016d04e6084813883b701cc24d41c585e60ac20d2c21d0435062604983e682fb085c10d40bb817607a20bcc34b07c902fe31e83e10bdd00160bc822501ee0f9c0c481d70476113c2088005095a09741d3817d040601ec3f281e9034a02fc29681db0fae0c5c1c94005838a06240eb8179082208ec1ce832b044a0a3c1f385550f2e073410087e5000a16f41598340838b05e411280f70312075c2278411038a0e6c256825d028620221cdc179089e089407b81c30f2d0cae230851f0a360e6c27e41a5838a069214ac705014e1c220c4c0cd031205e410c850c84230a9c152826c834b02fc1ee81a48313033422e85470f3e0e1c0cd8179043208c41f183e1031105e60bc821102021862108c1d702f203f42d541a9852a0e820bcc1a902f2040430b4179835215e40bc832b032a1bcc108432b83520334195807b0b7a1bcc1c282fd05660844219839f07f905e62bc81a9019a0cac03d85bd043a1bcc10884a702f1084608085d882f308440bc45bd8202181a195c6f303520974080832a8af306a42aac1010c2914ae3ee881287fb0a0c1fe83bf0142074c3ea41a98e4e085c0d4823103ae0f8a118c1cb04610f8e07e85808353075c295845d0aaa06a437983e28aab072411a454781fa15e222ec0fd0b5106a60f9854701fa15e422e81a88a8f03f42c2452b83ae))) (q (q (ReplayFast.packedGroup 6 0x4ae1928319075e0e5419383e5014e066c0728740825314741c384e4824f042c08681fb03d1048e27a83e10a41047e27983e10a39047626383e1097904660fd80090216041c00783b30561045e18181868223040407e84ce820b0c9418c807b04060e4c1584103832e067427340f389e20f8428b40e589b60f84274403f868214c429b83850a71007e00f81e70486058c1e1803e81b3024c07a40d5844200e2065c18b102503060fe830304a203b405ec3d5009e094a01cc0f9007203da027c04f004600e2058c0f903b203ba057c37f06ce00ba04dc411044a1d2a01cc23d007101be11e82dc80bf08f406a404d847a14f2020c23d0fad00fe11e80d8806f08f42414033847a119a018c23d02b900be11e8328802708f4009401988720012006c5230a9e03f42c340018032000420a8031021200341cd8119022200ba006c03100320004006802f8826104417a83db07350036000801f0d0200c400c8001007e105420886bb0d5200340178033075e0ed41b486c480671aa435d803700821b1401981ad0ccd010635486bb003e079c17b81df05e20f1c1e186bf0d86059414b816080671b140198353079a04bc3614037882a10441b485dd0d8a05cc1a981ad0ce610ac333402f8d52079c0ef81e305e210443ff86bf077a08443338033074a00ba019c6c506560d4c215400d86e20032018c001003e00641b8813a805f08bc184843e803300fc000801903c6077c11782f1082210ec07983cf061100b619e802187920e5200cc0010d81003600f813e800300bc000800d00321b6c32a86b1074202bc019801f0d0e02c4025812b0cda008434e814f0da200c424a844d08ee052c15286ee801b003400cc00103c604d2006c00d00320004017803f003e079c0ef81e3005a026c02680370cfe03dc07c8035015e02c40b180410cc5013600f81e703be078c34280f701f200d405780b102c619ac020c14f085900de1f7841105ea03041f982e10c5500b600f802d0c92191c32e86510662048c243811e805b007c0168041006e0cc4197832d0d06093c3444041803e104c0f1867f01ee00d40e180b10ed2198c0d686a0806f007c17b82f105ea00dc20d8123090e0d9434540378826078c01b80f7006a070c05887690cd606b436e403783c6048c243836501ee03e401a80bd0cde0fa402f402d803e078c352868f0dbe00c419880f906420a9437d4019801a04ac0bc865d003e191c0f180f701f206fc0bf8659035a191400c810504aa193a00cc01f03ce077c208816500820c1a006c001005e006400686928033007c08e813d03c603e401980af0096007433e401783960142000c017005e026c016802f0002005c00c82f7055a00cc049804b0d261abc359802100361aac1ad8664805b00bc00086b080331a4c00c86ad01821ac42098411036e1fa420486b68033078c0cf401780020036095864a8003005c000800d0042078c150400d8196000600b8019005e00fc00f802d006e0134323801f082219542e2813d001a12442478455082e040c00083150ca1003600686e50db20ee41ab8222801b0ef4006822307e205e436f404d803210541a2839507860bca01bc01f00820954323814f0c8900b600b802f007e00b401b8041803e191c0a88656807b09fc37240378ca602ac32a801f003200b41de8037007a0a9c1e88537027a0dbc037809503921fea01bc655013608f41958415082601041a48132805b006400f841508260d141ca8399052a04f200cc01f03ce077c0b182550485005e01780170da200b432a81e703be007c0b1814d0d0e0cec00c812b0d3a0f64226817b0db6006c0f18037009602b407c402d805e005c368801f0d0e0cec00c804d082a00b41cc827b02b211fc22180e5034e104c1f5862507c21bc2016c02f003e1a1c19d801906861bc4093847f088611c40724017809a00fc00f8415002e05ac3678019067600b43738353076a045c189826d092209ec22a839901ca0d0c23886e8822f007c0b586cf00320534081845509220c4a016c3c30ca604a400f81e705ee077c1788136802f013401f801f03ce0bdc0ef82f1005a045c00b83c3025204de14c848a8253032c0f381e3025206c405ec01b017904a620881810951032e01b81ae802f005c0658136802f04a41a983bd003e005c33080cb8036078c06580f882530d4c1de8128826f007c34582110cdd04160828658822f08f401f802f009a00b4209809b020a19641458132820b007c323832f022e0c4a04dc01f027900b61de801f0d0600b40a786690136193c34b801f0d060cc400d816f019619d204dc12b0c9d00b632781e703be007c09b81630d060cc41de801b020a1b54095869701361b3401b804b013e02b40168674820b079c0ef801f02c60f0c0c0812b0209060600d841508220eb40e0836700a601d420c41058d2e007c341833103ce078c0b68181054e04143664137877a04dc32741b18256060209bc1e703c617041e1812b0daa1a5c0c181710b590136017801f03ce0bdc0ef82f102ca0a5c02686cf0d061b4436983bd066a05442dd82810cd2193c09580a50d2e05bc33a404d85e20bdc14b802f003e013409b834f047206c4123812f02d5091e11e81b10772007c20a841304fa187c097850507a21a341948365080a1a3a0d8c01f03ce077c0b281b0847308f417882f7052e) (ReplayFast.packedGroup 6 0x4400a8009000213ec00581190985002e08581070206016403e40018022002c00a800100b213e40c584ec8017004400a800b05860414015400b8f2a0042004c01100920c0c0108085014e03bc3ca81090012042c0058107001e0b3c165804b010204f41e58164814f004410080d106320c9c10083e501e61d82042c011004200f616887948043004400a81050606008421d818900220c0c0c3803c80430c641928395061a1ea401082cd059200f2024c015064a0c640248105072a02a403fc4410f51012600a8109020e14241bd813d0092021203ec07d09f5005618c8015064e041405381cb07ca0534000807f01e61eb203fc319064e0f9400a8437045601fc08f86b4814f00540fd82b10212041c2974011814e042c08380ab01be005408881fb029a05940d9827b0526038c0e58319064e0f9400480110192041c079875b048a1d9a071c0a70156037c00a81fb0e1d02ae0848107023a0054088821701c607ec393824101ca094c1e480aa823b029c27c4119832e0002088c10b020e0aac00a410d8402076a039c073060a024c05840d18012004406740a98252146203fc2030fc900b60f88156803f103c0bb40018002138c084810b0152007c0ec81fb0406114c016401f8012004403f80d1003e0ce427740d18216041c0b1807f00e2034427581010975021604284fa81a3042c19b407f85620e44085810702c60024007807f01a2016401640d180120044086801f853e085400f80d0821b13bc056c4370e4d02a600084e3020a02b407280a9021a132c07e84ba821b041408e40ad820a07ec054c485005b029c275400189c600b4083810b0206029c271800109f100b600084f9000202a4016808508de029a016c001015a02a4086802d014d043600080ad0152037c016c203056200b41e687950879037e08884c0815305b409184ff01521302056c0ad01be0392056c0ad01bf076410d40ad820e042c0818001063e042419382b102c600b41c183c9015a081410e80a7099e140c28084f707f6099c1f984a10f9e0f5c0b8817301261d1a056c109020e03e4055c0ad02790006085810703f60ac40b180df072202ac39383c902160434000812703d100060848107071e0002055c009001e01fc05581d7086e130a055c0ab042e0462093c22b0961046608480e304660f0c1e686e702e21a6a06fc1fb05620e0c09580e5020a0464093826709421f3c07e8213098a037c264412b82160434208821903d1046608c84c7032a1482093c4b70232065426a41238322064c262411d82da0424004810b020e0b5406881fb04c609040b1825f04f60a4c1538109020e047413a867f048a1a5a08ec685048a1b32081c2030509039619283190216041c0b184970561038e093801481bf075425f40d1842a049a054c19d032a13aa053c0ff09a5028e2188420810f024c06f40858202130a03ec4e5031613ba02cc10902160884174403d863e0c6408480090016041c025837d027900b620882250fc900ae015810309720664262402b898213fc0cd84dc802b085c18c8327002a10440ef87cd07ca00ac01e823308720ebc07983250212041c34686a30d6a053c0a886710dee08ec016827b05261bc436b835904d900f600a81df046600ac3e68319064e00541f28325086e0e54042807d00b20adc290803d077603cc35a408586320c9c1f280f30ded016618c832707ca041c1c381230d1a054435a402b8f9a0c64193801507ca0c9427480e50d6a1bfc2728437072a139c37b83850776138415b86e8804301f427484e7070a138200ac319064e00543f281f903fa08b41f2802101e61db2010c0090022032200ac021002a0e0c18f83190012003c11781fd005613a4258808509ce0e1402c84e0810b0fb4272402b805608ba03ec07d0a420e24288407d87160e1c287402b804200540fc81fd010a0e1c19384b1094a021c18f83190012041c007812306fa00ac024807c810f0c9c25884a507da002400880c9023e1d92042c4b1010a0fb428e408587060c7c18c8009001e14841c4851100b30df4024826904d601f414d402b805605540a9877880571c840a8872c80430054010802b03fa07e418c800900220c9c083815b07ca1db4072875d02a21d8a015c2330043042c08681e9045a021200ac7e503f207f400a817d063200240088327020e003c03e84b902b60f9408e871d0eb6053c3b040158fca07f4004801100b200540ad875e802b1f940fe8009001e027c03e83250632002c1ca823b010e02a415c8139002a1e64015804a802b08ec13d832506320e541d78015004208d200ac10702d60cec00a81090f161e6c1ac80e2810f1f940fe81f900120044068871a80b31f940fc81fd00b20024007809f00fa0c9418c80a70156028c1ca823b075e09ec15c8139010e0f0439a80ab0212029c3918359020e05ac04f80090016012c015826d0e61021e0558109014e1c8c0858183010e1ce2051c0a30156029c39b8719054a042405387250216060c39f808782e213ba02cc009001e027c03e8319064e0f94095808700b2029c05587410e6e0b0c0914087864a0c641ca823b00b710dc043405982560c6419383e50012003c04f807d0e561e94054812301ca1e7402d805905961342095c319064e0f94004800f013e01f419283af072a04ac39587a501ca016426683e109ad)) (q (ReplayFast.packedGroup 6 0x1840018013003f03fc2d34013801e0b1c04980b5001e00440be860b00c2024c016822108fa0e940a481e503ba009412e80948023003c049817d0c160184001804101b2035c06d80ff0aea169c16380b5006601ac2cb400f89be1bcc00784290ade15042a981310902021406380310a9600840098011019214d407c827700b607b40a0806f03c6039c23982f9003e0b6c025400f8ace003c10080cc801f0334076800f060a0404065402b8f1a1ee40b88792805310f4057400f80620332001c00f031205f43798003005218f41d7843f00e601343d48387009215d2007c00302fa0ebc3798029093e011c03f40038de618f40be806700e2000c034860c8007000c033863d00e20bfc0be86f300d2181c2f3858d00b207cc255844501c2036402b8093011a0112001c00300130234049821b01b2078406b80db0022046c007400382fa18f4379806700e21834001806300da0364015848d005e01d2001c3af00ce0364001811503fe059c0548162800707fc05c80090006021a004c07d00aa02cc01a800880e301dc0388093011a0364022c0b3008a004203bc071012e069404980c280eb0bfc0f7845f070a03fc2cb406981fe07bc17f857d0b2e064c104846280cf01d4049846c80ab0514031805504f2026a00dc01b0c12019c00d8609001603f42cc406782fa15a200dc01b020215a200dc01b031218da00dc0670c621074113801a80cf03fc2cc40018402094406783e70002071a014c0290b72064c2d7404981fe16e2020c61701fe16a2017c193005b03fc2be4029831e06642ec401d831200740be83af08760b1200ec01d0de6176a013c38703ea081c0cc845e803b18b40d285f5041a00742c8800b0bfa064c01385bf02820e1c01685eb021a01ac30e40278c5a00742c8800b0bfa07bc0c981a50bea0834130807b05f6118c30e401d82fa03fc2fe401b8876112200cc20f0141002e10b821b0082159c10b807701ee07f400e806901d2002c00d8286801701dc00c81bb0082007439381fd042e03dc03480ef05e203a404f80d70092094c018813905a60a8c152831707ea02ec0a3800b0111006602080190c7d007602480190082007403381bb093e011c0138077042e0a3c1298041013202ac00d875f005e00a2033c6350b9e010c3214029817e01443884027832a06342e540198032007602086f30bc1006620e807704a6085c055801900ce00a410b807701ee01a412980ab003601040eb816702720f3421c4019842e01dc12980ab0036010400c85c88037007400d8290803301040c68019017e0144385401983fa01dc024809f04a6092410b80ab083a02c40528231042e01dc12980ab004e010417780190c420afc12c826f078a124a033c04100ce0a4203bc0410c71019e033821700ee020431c409d813a0302032c065038d03462be85850b5616a40d48580819f0c0c08740cb8b72185c30380430bb102ee21383f7017502be02880ae81930b642a9853503161502062c1ef08c5017e15e805e811b018c04640898112033a005c37506f2002a024c1fd060a068c02480ee815f02fc3dd405383e202bc037404d81260aec144804d00a500b60f7802d0451003e00780b2811b051404640a183aa12d422384b308d60fcc24e81d10379017e18482ed05de017c187407985fa0e1403c80a1050502be0ba8472815302a40f280ae818703d424c80b2816f0b0405b4095812a0e941638185025a0f4a026c15f009903060a18124806f035c06d80368117089404983a3058e03ec23a4081802203da037c1ed019501ae0f7808a80c30214040806b00c201f40374081810a02c4040801100fa016a058c201018e03a202dc0f903c2016c058404d85c6013205ec1fb042502be1a181b4813705a404d8392815703dc06b80128153095c0b3409b82d20d1c0b1406980ce01a2044c80b003a09c2034c0770021016e17780548063021429680210026036c00880310155012e1ce81c4802b00542b280af002a18e42b280fd0082168a00ac0150202159201cc3030095008e1018022802b005401c856501fa18e4034805b0aca18e40348595086e085c2868577008602a2034c63900d208fc31c40698b4215942ca8253011201a42d280a900f30e7c03c406984a602240698435073a01e4034857a80f30e141598195046e0efc0e981cf0fa900e600a856501fa162a00ac6f30c7200541618794802b18e402085d70aca01043078303007216dc0218605072e09cc21d809b0822089400a807901e203ac405880080730104181820300f6112c076860500ae019c03b82fd070a00e414182250c2500b6251840d05d6203c173802c815f040430840ab84ee150a054c6f30af5013e0d081ab04ca0b941c04023860609440768023043a0f7c02740a783fa0ad2047c21f07ee023a002c4410009025e1018450811f0a7421783a30881022e090818b0a55021616b80d7018a030a040c0f500fb023c045800880df004407a404b84061fe403380ed00ee012a032c30304061fe400080ec80bf124c212809680b30e14133404f805603da000c001009d013600080ae8097000406a4039800200e2024c0010179010600080c0806f0004188403380020192017c00100dd00ae000805e8043000402640158002044a009c001008100460008036801f0004019400b800200ba004c0130003) (q (ReplayFast.packedGroup 5 0x12c00a4001805a001c01680010a66000c0108023000a00b42b485730a8a00642a64001800a00b4017855f0ad205340cc8389002e011c014800100a2096c3d24029800a00cc113843b0069005e016800781fe14a2002c02d007600e401e802b0052005c01981cb000e001407e802b007600e4014803d002e00cc0e5804d0f5a00b4015803b007200a401e81cb006200cc00b804d103e0114041403b805600ec008401d803a03f42cf401d81fa164c0d3804d0b3a0e1417e8051003a116c2c1401d839202f402387b4802300b400881010039002601680090a7e064c2a8402d805a0032026c59f07c215fa00fc2fd0ad5000e00f80028047008c00140018002000a025c05f000501260538002808b02b40014043849a000a020c24b000500f61f6800280771e540014039886e000a01bc435000500d6185800280670c0c00140318602000a017c23f000500b604980b680570b0c0014029861a000a012c1170005008601c8002803b03f42c4401380261594240855f03ee11a425087cf003a07542a4401d8036083c257401b8de614ea009c39f0de614fa001c0030c71003e17e80c4801b003c00685fa801f05f400a8013001e004c2c780fd003610dc16285568037006c00e86228037004c2c780fd0aad004e005800d0bfa0084006801300360c0c00584570bfd006e006801a80270034009801b801617f2009c00b001a17e4300800d003600341d7801300f2010c30185b5003f01941f3401b8de6174a006c01f0036028c0128015004a006c1f3801f044e0034032855b000212040e68051055e1e4a012c1890037006c07f858e8037007c113801b089200f421d401b804a006c2ae4021856e1e5200fc01f034a17cc01081890c5d009601085f309021074113862706060c24126843b05a20052010c0210202155a010c6210042024407f858f075200942ef80530b8500960f583e1009d008600e80ff0b1e0c0c2f480610c520b44184401f8202156200dc1010016180a009c5ff003a153a008c55101fe1492004c195033a1752002c25b0ed9000e007800b00060024008808f000a02fc02881cd07461884211803b00561782008c00f0016002421e80bf00a200a40e680dd0ee5003e3e280038ace000c0be800f0c820b1c0088040801f159c001800f002601cc00882c70035004e2b3817d0c1603fc2cd400f8ace05f43058093083e0024007808b01fe0b1c00882fd0de60342008c09301b200dc05a400f800618ea004c0090016003a004c0090c1604040c48566801f003c00482250f9a04c2007c1890013003c0048011001e05f430580610006004c00f81b90059004e007817d0c16) (ReplayFast.packedGroup 3 0x1780050016000400282170f9a001400580030afd0016008802500190006002801d0001000e07e8001800a00b40018001005e15a40048013000d0026016856a800f002c2924003805a15b401680050002012401b802f000614cc01f8047005a00bc041855f0e8a01742924003808200060168551005a001c0018001001e082c2b64003800a00b42b48227033214cc0048005005a15a40c9800300350026002802d0ad202740044007801a00b40034003800a00b41138569005e157c00f8001004e14cc07f802d0a4a0014001843b0085003e0168005005e15a4007855e800f)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13068 : (runProg 6 (evenMask 217) (s13068,get4 s13068 0) p13068).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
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
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h44 h60 h64 h76 h79 h80 h84 h88 h103 h106 h124 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u44 (R u16 (R u12 Z572 12) 16) 44)
  have u10 := (R u44 (R u16 (R u12 Z578 12) 16) 44)
  have u4 := (R u44 (R u16 (R u12 Z583 12) 16) 44)
  have u28 := (R u44 (R u16 (R u12 Z584 12) 16) 44)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u108 := (R u44 Z2242 44)
  have u43 := (R u60 (R u44 (R u12 Z2252 12) 44) 60)
  have u42 := (R u60 (R u44 (R u12 Z2258 12) 44) 60)
  have u48 := (R u60 (R u44 (R u12 Z2261 12) 44) 60)
  have u36 := (R u60 (R u44 (R u12 Z2262 12) 44) 60)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s13068 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u93 Z1532 93),(R Z3050 u124 124),(R (R Z5715 u36 36) u126 126)⟩,⟨Z296,Z1940,Z3642,(R Z6360 u28 28)⟩,⟨(R u16 (R u12 Z794 12) 16),(R u109 Z2357 109),(R Z4546 u126 126),(R Z6712 u64 64)⟩,⟨(R Z1195 u88 88),(R u113 Z2720 113),(R Z5122 u48 48),Z7542⟩⟩,⟨⟨(R u65 Z65 65),(R u93 (R u79 Z1593 79) 93),(R Z3234 u64 64),(R (R (R (R Z5769 u36 36) u42 42) u48 48) u106 106)⟩,⟨(R u16 Z355 16),(R u103 Z2009 103),Z3873,Z6436⟩,⟨(R Z959 u20 20),(R u113 Z2515 113),(R Z4714 u126 126),Z6956⟩,⟨(R u29 Z1255 29),(R u103 Z2819 103),(R Z5179 u43 43),(R Z7665 u88 88)⟩⟩,⟨⟨(R u65 Z130 65),(R u113 (R u65 Z1704 65) 113),(R (R Z3316 u124 124) u126 126),(R (R Z5864 u48 48) u126 126)⟩,⟨(R u65 Z447 65),(R u103 Z2063 103),Z4006,(R Z6512 u28 28)⟩,⟨(R u29 Z1044 29),(R u113 Z2551 113),(R Z4821 u48 48),Z7028⟩,⟨Z1395,Z2867,(R Z5469 u36 36),Z7810⟩⟩,⟨⟨Z275,Z1848,Z3536,Z6048⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z2236 u108 108) u111 111),Z4334,(R Z6600 u64 64)⟩,⟨Z1141,(R u113 Z2603 113),Z4872,(R (R Z7235 u10 10) u88 88)⟩,⟨(R u93 Z1490 93),(R u60 Z2959 60),(R (R (R Z5567 u42 42) u48 48) u106 106),(R u93 Z1490 93)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u29 Z1555 29),(R u60 (R u44 Z3060 44) 60),Z5721⟩,⟨Z300,Z1960,Z3672,Z6384⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z2483 u80 80) u108 108) u111 111),(R (R Z4570 u36 36) u48 48),(R (R Z6821 u4 4) u88 88)⟩,⟨(R Z1199 u88 88),Z2750,(R (R Z5141 u42 42) u106 106),Z7559⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1628 u28 28) u64 64),Z3246,(R (R Z5775 u36 36) u43 43)⟩,⟨(R u16 Z368 16),(R (R u103 Z2024 103) u111 111),Z3877,(R (R Z6452 u28 28) u88 88)⟩,⟨(R u84 Z1018 84),(R u113 Z2521 113),(R Z4766 u126 126),(R Z6976 u88 88)⟩,⟨Z1316,(R u103 Z2830 103),(R (R Z5185 u48 48) u126 126),(R (R Z7681 u64 64) u88 88)⟩⟩,⟨⟨(R u84 Z186 84),Z1750,Z3375,(R Z5980 u4 4)⟩,⟨(R Z506 u76 76),Z2067,Z4046,(R Z6528 u28 28)⟩,⟨(R u93 Z1082 93),(R u113 Z2556 113),(R (R Z4842 u42 42) u106 106),(R Z7110 u88 88)⟩,⟨(R u84 Z1444 84),Z2877,(R (R (R Z5489 u42 42) u48 48) u106 106),Z7846⟩⟩,⟨⟨Z282,Z1860,Z3572,Z6064⟩,⟨(R (R Z718 u77 77) u80 80),(R u45 Z2303 45),(R Z4362 u126 126),Z6620⟩,⟨(R Z1145 u88 88),(R u113 Z2614 113),(R (R Z4885 u42 42) u106 106),(R Z7281 u10 10)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z2996 u106 106) u124 124),(R (R (R Z5610 u36 36) u42 42) u106 106),(R u93 (R Z1499 u77 77) 93)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u29 Z1568 29),(R u109 (R u93 Z3147 93) 109),(R (R Z5741 u43 43) u126 126)⟩,⟨(R u79 Z334 79),Z1968,Z3794,(R Z6400 u64 64)⟩,⟨(R Z906 u20 20),(R u113 Z2506 113),(R Z4614 u126 126),(R Z6875 u4 4)⟩,⟨Z1209,Z2776,(R (R Z5152 u36 36) u48 48),(R (R Z7637 u28 28) u88 88)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1655 u80 80),Z3298,(R Z5807 u48 48)⟩,⟨Z392,(R (R u103 Z2029 103) u111 111),Z3882,(R Z6472 u88 88)⟩,⟨(R u84 Z1029 84),(R u49 Z2526 49),Z4804,Z6993⟩,⟨Z1349,Z2844,Z5427,(R Z7709 u28 28)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1762 u106 106),Z3491,(R Z5996 u4 4)⟩,⟨(R Z510 u106 106),Z2076,Z4154,Z6548⟩,⟨Z1108,Z2575,(R (R Z4852 u42 42) u106 106),(R Z7122 u28 28)⟩,⟨(R u29 Z1469 29),(R Z2889 u88 88),(R Z5527 u48 48),(R u29 Z1469 29)⟩⟩,⟨⟨Z287,(R Z1868 u108 108),Z3613,Z6092⟩,⟨(R Z722 u77 77),(R u109 Z2316 109),(R (R Z4442 u42 42) u106 106),Z6664⟩,⟨Z1155,Z2628,(R Z4899 u126 126),(R Z7390 u11 11)⟩,⟨(R u29 Z1505 29),(R u60 Z3004 60),(R Z5658 u48 48),(R u29 Z1505 29)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u93 Z1583 93),(R Z3181 u64 64),(R Z5746 u48 48)⟩,⟨(R u103 (R u79 Z341 79) 103),Z1972,Z3854,Z6416⟩,⟨(R u84 Z924 84),(R u113 Z2510 113),(R Z4694 u48 48),Z6896⟩,⟨Z1216,(R Z2785 u126 126),Z5161,(R Z7644 u88 88)⟩⟩,⟨⟨(R u65 Z125 65),(R u49 (R u1 Z1669 1) 49),(R (R Z3311 u124 124) u126 126),(R (R (R (R Z5838 u42 42) u43 43) u48 48) u106 106)⟩,⟨(R u65 Z434 65),(R u103 Z2059 103),Z3990,(R (R Z6492 u64 64) u88 88)⟩,⟨(R (R u84 Z1036 84) u88 88),(R u49 Z2531 49),(R Z4811 u126 126),Z7012⟩,⟨Z1375,Z2853,(R Z5459 u48 48),(R Z7727 u28 28)⟩⟩,⟨⟨Z261,(R u103 Z1796 103),Z3505,(R Z6016 u4 4)⟩,⟨(R u79 Z555 79),(R u109 Z2128 109),Z4314,Z6572⟩,⟨Z1119,(R u49 Z2579 49),(R (R Z4863 u36 36) u48 48),Z7165⟩,⟨(R u93 Z1484 93),(R u113 Z2927 113),(R Z5537 u48 48),(R u93 Z1484 93)⟩⟩,⟨⟨Z291,(R u109 Z1917 109),Z3632,(R Z6180 u10 10)⟩,⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R Z4526 u42 42) u106 106),(R Z6688 u64 64)⟩,⟨Z1172,(R u84 Z2670 84),(R Z5097 u48 48),(R Z7509 u88 88)⟩,⟨(R u93 Z1527 93),(R Z3046 u124 124),(R Z5708 u36 36),(R u93 Z1527 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u93 Z1534 93),Z3051,(R Z5716 u36 36)⟩,⟨Z297,Z1948,Z3644,Z6364⟩,⟨(R u49 (R u1 Z840 1) 49),(R u109 Z2359 109),Z4550,(R (R Z6719 u4 4) u88 88)⟩,⟨(R Z1196 u88 88),Z2734,(R (R Z5131 u42 42) u106 106),Z7543⟩⟩,⟨⟨(R u65 Z66 65),(R u93 Z1594 93),(R Z3235 u64 64),(R (R (R Z5770 u36 36) u42 42) u106 106)⟩,⟨(R u16 Z361 16),(R u103 Z2010 103),Z3874,Z6440⟩,⟨(R Z960 u20 20),(R u113 Z2516 113),(R Z4758 u36 36),Z6963⟩,⟨(R u93 Z1286 93),(R u103 Z2821 103),(R (R Z5181 u43 43) u126 126),(R (R Z7666 u64 64) u88 88)⟩⟩,⟨⟨(R u84 Z177 84),(R u113 (R u65 Z1705 65) 113),Z3328,(R (R Z5868 u48 48) u126 126)⟩,⟨(R Z455 u77 77),(R u103 Z2064 103),(R Z4030 u48 48),(R Z6516 u28 28)⟩,⟨(R u93 Z1070 93),(R u113 Z2553 113),Z4822,Z7029⟩,⟨Z1396,Z2868,(R (R Z5471 u36 36) u126 126),Z7835⟩⟩,⟨⟨Z276,Z1851,Z3545,Z6052⟩,⟨Z671,(R (R Z2237 u108 108) u111 111),(R (R Z4342 u42 42) u106 106),Z6608⟩,⟨(R Z1142 u88 88),(R u113 Z2604 113),(R Z4874 u126 126),(R (R (R Z7237 u10 10) u64 64) u88 88)⟩,⟨(R u93 Z1492 93),(R (R (R Z2993 u106 106) u124 124) u126 126),(R Z5577 u48 48),(R u93 Z1492 93)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u29 Z1557 29),(R u60 (R u44 Z3066 44) 60),(R (R (R Z5733 u42 42) u48 48) u106 106)⟩,⟨(R u79 Z328 79),Z1962,Z3689,Z6388⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z2484 u80 80) u108 108) u111 111),(R Z4574 u36 36),(R (R Z6826 u4 4) u88 88)⟩,⟨Z1203,Z2754,(R Z5142 u43 43),(R Z7570 u88 88)⟩⟩,⟨⟨(R u65 Z70 65),Z1639,(R Z3260 u111 111),(R (R Z5778 u36 36) u43 43)⟩,⟨(R u16 Z373 16),(R (R u103 Z2025 103) u111 111),Z3878,(R Z6456 u88 88)⟩,⟨(R u84 Z1023 84),Z2522,Z4799,(R Z6977 u88 88)⟩,⟨(R (R Z1330 u10 10) u28 28),(R u103 Z2833 103),(R Z5186 u48 48),(R (R Z7684 u64 64) u88 88)⟩⟩,⟨⟨(R Z189 u76 76),Z1751,Z3456,(R (R Z5984 u4 4) u88 88)⟩,⟨(R (R Z507 u76 76) u106 106),Z2070,Z4134,(R (R Z6532 u28 28) u64 64)⟩,⟨Z1091,(R u113 Z2557 113),(R Z4844 u48 48),(R Z7112 u88 88)⟩,⟨(R u84 Z1450 84),Z2878,(R Z5499 u48 48),(R Z7852 u64 64)⟩⟩,⟨⟨Z284,Z1863,Z3575,Z6068⟩,⟨(R (R Z719 u77 77) u80 80),(R u45 Z2305 45),Z4378,Z6624⟩,⟨(R Z1147 u88 88),(R u113 Z2615 113),(R (R (R Z4887 u42 42) u106 106) u126 126),(R Z7285 u10 10)⟩,⟨(R u29 Z1501 29),(R (R Z2997 u106 106) u126 126),(R (R Z5612 u36 36) u48 48),(R u29 Z1501 29)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u93 Z1580 93),(R u109 (R u93 Z3150 93) 109),(R Z5742 u43 43)⟩,⟨(R u103 (R u79 Z335 79) 103),Z1969,Z3826,(R Z6404 u88 88)⟩,⟨(R Z907 u20 20),(R u113 Z2507 113),(R (R (R Z4652 u42 42) u43 43) u106 106),(R Z6876 u4 4)⟩,⟨Z1210,(R Z2781 u126 126),(R (R Z5158 u42 42) u106 106),(R (R Z7640 u28 28) u88 88)⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1656 u80 80) u88 88),Z3299,(R (R Z5809 u48 48) u126 126)⟩,⟨(R (R Z400 u80 80) u88 88),Z2046,Z3883,(R Z6480 u88 88)⟩,⟨(R u84 Z1030 84),(R u49 Z2528 49),(R (R Z4806 u42 42) u106 106),Z7001⟩,⟨Z1354,Z2846,(R Z5444 u36 36),(R Z7710 u28 28)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1763 u106 106),Z3495,(R Z6000 u4 4)⟩,⟨(R (R Z511 u76 76) u106 106),Z2082,(R (R Z4162 u42 42) u106 106),Z6552⟩,⟨Z1111,(R u49 Z2576 49),(R Z4854 u48 48),(R Z7125 u28 28)⟩,⟨(R u29 Z1470 29),(R Z2891 u88 88),(R Z5532 u36 36),(R u29 Z1470 29)⟩⟩,⟨⟨Z288,(R u109 (R u103 Z1899 103) 109),Z3614,(R Z6128 u28 28)⟩,⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R u109 Z2322 109),(R Z4450 u48 48),Z6668⟩,⟨Z1158,(R (R Z2651 u20 20) u36 36),(R Z4903 u126 126),(R (R Z7396 u11 11) u64 64)⟩,⟨(R u29 Z1507 29),(R u60 Z3006 60),(R (R (R Z5665 u36 36) u42 42) u106 106),(R u29 Z1507 29)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u93 Z1590 93),(R Z3182 u64 64),(R (R Z5755 u36 36) u43 43)⟩,⟨(R u103 (R u79 Z344 79) 103),Z1973,Z3861,Z6420⟩,⟨Z926,(R u113 Z2512 113),(R Z4696 u48 48),(R (R Z6905 u10 10) u88 88)⟩,⟨Z1217,(R Z2786 u126 126),(R (R (R Z5173 u42 42) u48 48) u106 106),(R Z7661 u88 88)⟩⟩,⟨⟨(R u65 Z126 65),(R u49 (R u1 Z1675 1) 49),(R (R Z3312 u124 124) u126 126),(R (R (R Z5843 u42 42) u48 48) u106 106)⟩,⟨(R u65 Z440 65),(R u103 Z2060 103),Z3994,(R Z6496 u28 28)⟩,⟨(R (R u84 Z1037 84) u88 88),(R u49 Z2532 49),Z4814,Z7013⟩,⟨(R Z1382 u28 28),Z2856,(R Z5464 u36 36),(R (R Z7731 u28 28) u64 64)⟩⟩,⟨⟨Z263,(R u103 Z1798 103),Z3506,(R Z6020 u4 4)⟩,⟨(R u79 Z556 79),Z2230,Z4318,Z6580⟩,⟨Z1128,(R u49 Z2588 49),(R Z4864 u36 36),(R Z7212 u10 10)⟩,⟨(R u93 Z1485 93),(R u113 Z2933 113),(R (R Z5546 u36 36) u48 48),(R u93 Z1485 93)⟩⟩,⟨⟨Z293,Z1924,Z3633,(R Z6184 u10 10)⟩,⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z2329,(R Z4534 u48 48),Z6696⟩,⟨Z1186,(R u84 Z2673 84),(R Z5109 u43 43),(R Z7514 u28 28)⟩,⟨(R u93 Z1528 93),(R Z3047 u124 124),(R (R (R Z5710 u36 36) u42 42) u106 106),(R u93 Z1528 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z1553,(R u60 Z3054 60),(R Z5719 u43 43)⟩,⟨Z298,Z1956,Z3649,Z6368⟩,⟨(R u49 (R u1 Z846 1) 49),(R u109 Z2364 109),(R Z4554 u36 36),(R Z6723 u4 4)⟩,⟨(R Z1197 u88 88),Z2748,(R Z5133 u48 48),Z7544⟩⟩,⟨⟨(R u65 Z67 65),(R u93 (R u79 Z1595 79) 93),Z3242,(R (R (R (R Z5772 u36 36) u42 42) u106 106) u126 126)⟩,⟨(R u16 Z362 16),(R u103 Z2013 103),Z3875,Z6444⟩,⟨(R u84 Z967 84),(R u113 Z2517 113),(R (R Z4761 u42 42) u106 106),Z6966⟩,⟨Z1304,(R u103 Z2823 103),(R Z5182 u43 43),(R Z7679 u88 88)⟩⟩,⟨⟨(R u84 Z179 84),(R Z1735 u36 36),Z3337,(R Z5956 u4 4)⟩,⟨Z491,(R u103 Z2065 103),Z4034,(R Z6520 u28 28)⟩,⟨(R u93 Z1076 93),(R u113 Z2554 113),(R Z4824 u126 126),(R Z7030 u64 64)⟩,⟨Z1402,Z2871,(R Z5472 u36 36),(R Z7842 u64 64)⟩⟩,⟨⟨Z277,Z1854,Z3564,(R Z6056 u88 88)⟩,⟨(R Z696 u10 10),(R u45 Z2297 45),(R Z4350 u48 48),Z6612⟩,⟨(R Z1143 u88 88),(R u113 Z2612 113),(R (R (R Z4883 u42 42) u43 43) u106 106),(R (R Z7245 u10 10) u28 28)⟩,⟨(R u93 Z1493 93),(R (R Z2994 u124 124) u126 126),(R Z5580 u48 48),(R u93 Z1493 93)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u29 Z1564 29),(R u45 (R u29 Z3115 29) 45),(R (R Z5738 u43 43) u48 48)⟩,⟨(R u103 Z330 103),Z1966,Z3756,Z6392⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z2485 u80 80) u111 111),(R Z4604 u48 48),(R Z6871 u4 4)⟩,⟨Z1204,Z2763,(R Z5143 u48 48),(R Z7585 u28 28)⟩⟩,⟨⟨(R u1 Z100 1),Z1645,(R Z3261 u111 111),(R (R (R Z5781 u36 36) u48 48) u126 126)⟩,⟨Z380,(R (R u103 Z2027 103) u111 111),Z3880,(R Z6460 u88 88)⟩,⟨(R u84 Z1024 84),(R u49 Z2523 49),Z4802,(R Z6979 u88 88)⟩,⟨Z1337,Z2835,(R Z5421 u36 36),(R (R Z7686 u64 64) u88 88)⟩⟩,⟨⟨(R u1 Z195 1),(R Z1760 u106 106),Z3488,(R (R Z5988 u4 4) u28 28)⟩,⟨(R (R Z508 u76 76) u106 106),Z2071,Z4138,Z6536⟩,⟨Z1095,(R u113 Z2558 113),(R Z4847 u126 126),(R Z7115 u88 88)⟩,⟨(R (R Z1462 u76 76) u124 124),Z2880,(R (R Z5501 u48 48) u126 126),(R (R Z1462 u76 76) u124 124)⟩⟩,⟨⟨Z285,(R Z1865 u108 108),Z3589,Z6080⟩,⟨(R (R Z720 u77 77) u80 80),(R u109 Z2314 109),(R (R Z4394 u42 42) u106 106),Z6656⟩,⟨Z1148,(R u113 Z2616 113),(R (R Z4888 u42 42) u106 106),(R (R Z7291 u10 10) u64 64)⟩,⟨(R u29 Z1502 29),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R Z5615 u36 36) u126 126),(R u29 Z1502 29)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u93 Z1581 93),(R u109 (R u93 Z3151 93) 109),(R Z5743 u48 48)⟩,⟨(R u103 Z336 103),Z1970,Z3827,(R Z6408 u28 28)⟩,⟨(R u84 Z920 84),(R u113 Z2508 113),(R (R (R Z4656 u42 42) u48 48) u106 106),(R Z6889 u88 88)⟩,⟨Z1211,(R Z2782 u126 126),(R Z5159 u43 43),(R (R Z7641 u28 28) u88 88)⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1657 u80 80) u88 88),Z3300,(R Z5810 u48 48)⟩,⟨(R (R Z403 u80 80) u88 88),(R (R (R Z2055 u36 36) u39 39) u48 48),Z3886,(R Z6484 u88 88)⟩,⟨(R u84 Z1031 84),(R u49 Z2529 49),(R Z4808 u48 48),Z7010⟩,⟨Z1358,Z2847,(R Z5454 u36 36),(R Z7724 u28 28)⟩⟩,⟨⟨(R Z244 u77 77),(R (R Z1788 u36 36) u39 39),Z3496,(R Z6008 u4 4)⟩,⟨(R u79 Z550 79),(R u109 Z2121 109),Z4174,Z6556⟩,⟨Z1114,(R u49 Z2577 49),Z4855,Z7146⟩,⟨(R u29 Z1477 29),(R Z2892 u88 88),(R (R Z5535 u42 42) u106 106),(R u29 Z1477 29)⟩⟩,⟨⟨Z289,(R u109 Z1906 109),Z3615,Z6132⟩,⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R u109 Z2323 109),Z4454,(R Z6672 u64 64)⟩,⟨Z1161,(R u84 Z2664 84),(R (R Z5095 u42 42) u106 106),Z7493⟩,⟨(R u29 Z1509 29),Z3037,(R (R Z5667 u36 36) u48 48),(R u29 Z1509 29)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u93 (R u79 Z1591 79) 93),Z3211,(R (R Z5756 u36 36) u48 48)⟩,⟨(R u103 (R u79 Z346 79) 103),Z1974,Z3866,Z6428⟩,⟨Z936,(R u113 Z2513 113),(R (R Z4702 u48 48) u126 126),(R Z6914 u10 10)⟩,⟨Z1221,Z2787,(R (R Z5174 u42 42) u106 106),(R Z7662 u88 88)⟩⟩,⟨⟨(R u65 Z127 65),(R u113 (R u65 Z1695 65) 113),(R (R Z3313 u124 124) u126 126),(R (R (R (R Z5845 u42 42) u48 48) u106 106) u126 126)⟩,⟨(R u65 Z441 65),(R u103 Z2061 103),Z3998,(R Z6500 u28 28)⟩,⟨(R (R u84 Z1038 84) u88 88),(R u113 Z2549 113),Z4815,Z7014⟩,⟨(R (R Z1383 u11 11) u28 28),Z2859,(R (R Z5467 u36 36) u43 43),Z7761⟩⟩,⟨⟨Z267,Z1815,Z3528,(R Z6024 u4 4)⟩,⟨(R u79 Z557 79),Z2231,Z4326,Z6588⟩,⟨Z1131,(R u49 Z2591 49),(R Z4867 u36 36),(R (R Z7214 u10 10) u64 64)⟩,⟨(R u93 Z1486 93),(R u113 Z2934 113),(R Z5547 u36 36),(R u93 Z1486 93)⟩⟩,⟨⟨Z294,Z1936,Z3639,(R (R Z6188 u10 10) u88 88)⟩,⟨(R u16 (R u12 Z788 12) 16),(R u45 Z2337 45),(R Z4536 u48 48),(R Z6700 u64 64)⟩,⟨Z1190,(R Z2675 u124 124),(R Z5110 u48 48),Z7531⟩,⟨(R u93 Z1529 93),(R Z3048 u124 124),(R (R Z5712 u36 36) u48 48),(R u93 Z1529 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u29 Z1554 29),(R u60 (R u44 Z3055 44) 60),(R Z5720 u48 48)⟩,⟨Z299,Z1957,Z3651,Z6380⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z2482 u108 108) u111 111),(R (R (R Z4564 u36 36) u42 42) u106 106),(R Z6798 u4 4)⟩,⟨(R Z1198 u88 88),Z2749,(R Z5138 u36 36),(R Z7545 u64 64)⟩⟩,⟨⟨(R u65 Z68 65),Z1606,Z3244,(R (R (R Z5774 u36 36) u43 43) u48 48)⟩,⟨(R u16 Z367 16),(R u103 Z2022 103),Z3876,(R Z6448 u64 64)⟩,⟨Z988,(R u113 Z2519 113),(R Z4763 u48 48),(R Z6974 u88 88)⟩,⟨Z1307,Z2828,(R Z5183 u48 48),(R Z7680 u88 88)⟩⟩,⟨⟨(R u84 Z183 84),(R (R Z1736 u36 36) u42 42),Z3339,(R Z5976 u4 4)⟩,⟨Z502,(R u103 Z2066 103),(R Z4042 u126 126),(R Z6524 u28 28)⟩,⟨(R u93 Z1077 93),(R u113 Z2555 113),(R (R Z4831 u42 42) u106 106),Z7105⟩,⟨Z1406,Z2874,(R Z5476 u48 48),Z7844⟩⟩,⟨⟨Z281,Z1857,Z3566,(R Z6060 u28 28)⟩,⟨Z715,(R u45 Z2301 45),Z4354,Z6616⟩,⟨(R Z1144 u88 88),(R u113 Z2613 113),(R (R (R Z4884 u42 42) u48 48) u106 106),(R Z7254 u10 10)⟩,⟨(R u93 Z1497 93),(R (R (R Z2995 u106 106) u124 124) u126 126),(R Z5603 u48 48),(R u93 Z1497 93)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u29 Z1566 29),(R u45 (R u29 Z3121 29) 45),(R Z5739 u43 43)⟩,⟨(R u79 Z331 79),Z1967,Z3793,Z6396⟩,⟨Z883,(R (R (R Z2486 u80 80) u108 108) u111 111),Z4606,(R Z6872 u4 4)⟩,⟨Z1205,Z2772,(R (R (R Z5150 u36 36) u42 42) u106 106),Z7625⟩⟩,⟨⟨(R u1 Z101 1),(R (R Z1653 u80 80) u88 88),(R Z3263 u111 111),(R (R Z5782 u36 36) u48 48)⟩,⟨Z386,(R (R u103 Z2028 103) u111 111),Z3881,(R Z6464 u88 88)⟩,⟨(R u84 Z1025 84),(R u49 Z2525 49),(R Z4803 u36 36),(R Z6980 u88 88)⟩,⟨Z1348,Z2840,(R Z5426 u48 48),(R Z7706 u28 28)⟩⟩,⟨⟨(R u65 Z221 65),Z1761,Z3489,(R Z5992 u4 4)⟩,⟨(R (R Z509 u76 76) u106 106),Z2073,Z4146,Z6540⟩,⟨Z1107,Z2574,(R Z4849 u36 36),(R Z7116 u88 88)⟩,⟨(R u29 Z1468 29),Z2883,(R Z5502 u48 48),(R u29 Z1468 29)⟩⟩,⟨⟨Z286,Z1867,Z3591,Z6088⟩,⟨(R (R Z721 u77 77) u80 80),(R u109 Z2315 109),(R Z4402 u48 48),Z6660⟩,⟨Z1154,(R u113 Z2617 113),(R Z4897 u48 48),(R Z7312 u11 11)⟩,⟨(R u29 Z1504 29),Z2999,(R (R (R Z5633 u42 42) u48 48) u106 106),(R u29 Z1504 29)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u93 (R u79 Z1582 79) 93),(R Z3180 u64 64),(R (R Z5745 u48 48) u126 126)⟩,⟨(R u79 Z340 79),Z1971,Z3830,Z6412⟩,⟨(R u84 Z922 84),(R u113 Z2509 113),(R (R (R Z4666 u42 42) u106 106) u126 126),Z6893⟩,⟨Z1215,(R Z2784 u126 126),(R Z5160 u48 48),(R (R (R Z7642 u28 28) u64 64) u88 88)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1658 u80 80) u88 88),Z3310,Z5813⟩,⟨(R (R Z404 u80 80) u88 88),(R u103 Z2058 103),Z3978,(R Z6488 u88 88)⟩,⟨(R u84 Z1035 84),(R u49 Z2530 49),Z4809,Z7011⟩,⟨Z1360,Z2850,(R Z5458 u43 43),(R Z7725 u28 28)⟩⟩,⟨⟨Z247,(R (R Z1789 u36 36) u43 43),Z3498,(R Z6012 u4 4)⟩,⟨(R u79 Z551 79),(R u109 Z2122 109),(R Z4182 u126 126),Z6560⟩,⟨Z1117,(R u49 Z2578 49),(R (R (R Z4861 u36 36) u42 42) u106 106),Z7149⟩,⟨(R u29 Z1483 29),(R u113 Z2921 113),(R Z5536 u43 43),(R u29 Z1483 29)⟩⟩,⟨⟨Z290,(R u109 (R u103 Z1912 103) 109),Z3619,Z6160⟩,⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R u109 Z2325 109),Z4470,Z6680⟩,⟨Z1170,(R u84 Z2667 84),(R Z5096 u43 43),(R Z7504 u88 88)⟩,⟨(R u29 Z1510 29),Z3044,(R Z5701 u48 48),(R u29 Z1510 29)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u93 Z1592 93),(R Z3233 u64 64),(R Z5757 u36 36)⟩,⟨Z353,Z1976,Z3868,Z6432⟩,⟨(R Z958 u20 20),(R u113 Z2514 113),(R (R Z4704 u48 48) u126 126),Z6951⟩,⟨(R Z1224 u20 20),Z2796,(R (R (R Z5176 u42 42) u106 106) u126 126),(R Z7664 u88 88)⟩⟩,⟨⟨(R u65 Z129 65),(R u113 (R u65 Z1701 65) 113),(R Z3314 u126 126),(R (R (R Z5846 u42 42) u48 48) u106 106)⟩,⟨(R u65 Z446 65),(R u103 Z2062 103),Z4002,(R Z6504 u28 28)⟩,⟨(R (R u84 Z1041 84) u88 88),(R u113 Z2550 113),(R (R Z4819 u42 42) u106 106),Z7027⟩,⟨Z1394,(R Z2864 u64 64),(R (R Z5468 u36 36) u48 48),Z7789⟩⟩,⟨⟨Z268,Z1847,Z3531,(R (R Z6028 u4 4) u64 64)⟩,⟨(R Z562 u76 76),Z2235,(R Z4330 u36 36),Z6596⟩,⟨Z1139,(R u113 Z2602 113),(R (R Z4869 u42 42) u106 106),(R (R Z7233 u10 10) u88 88)⟩,⟨(R u93 Z1488 93),(R u113 Z2939 113),(R (R Z5549 u36 36) u126 126),(R u93 Z1488 93)⟩⟩,⟨⟨Z295,Z1937,Z3641,Z6352⟩,⟨(R u16 (R u12 Z789 12) 16),(R u45 Z2339 45),Z4538,(R Z6708 u64 64)⟩,⟨Z1193,(R u113 Z2708 113),(R (R Z5120 u42 42) u106 106),Z7540⟩,⟨(R u93 Z1531 93),(R Z3049 u124 124),(R Z5713 u36 36),(R u93 Z1531 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13068 ok13068)
